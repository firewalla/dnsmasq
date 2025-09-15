/**
 * this is a simple L1 cache implementation
 * not like the normal dnsmasq cache, L1 cache is based on
 * <domain>+<client address>, it is designed to handle frequent
 * queries from the same client for the same domain.
 * L1 cache will be searched before matching rules and should be 
 * much faster than the normal dnsmasq cache.
 * L1 cache is designed to cache not only the successful responses,
 * but also the negative responses, such as NXDOMAIN, NODATA, etc.
 */

#include "dnsmasq.h"

static void get_printable_addr(struct crec *cache, char *addr_buff);

#define FNV_OFFSET_BASIS 0xcbf29ce484222325
#define FNV_PRIME        0x100000001b3

uint64_t hash_client_domain(const char *domain,
                            const union mysockaddr *client_addr)
{
    if (!client_addr || !domain) return 0; /* should not happen */

    uint64_t hash = FNV_OFFSET_BASIS;
    const unsigned char *ip = NULL;
    int ip_len = 0;

    if (client_addr->sa.sa_family == AF_INET) {
        ip = (const unsigned char *)&client_addr->in.sin_addr;
        ip_len = INADDRSZ;
    } else if (client_addr->sa.sa_family == AF_INET6) {
        ip = (const unsigned char *)&client_addr->in6.sin6_addr;
        ip_len = IN6ADDRSZ;
    } else {
        return 0; /* should not happen */
    }


    for (int i = 0; i < ip_len; ++i) {
        hash ^= ip[i];
        hash *= FNV_PRIME;
    }

    unsigned char c;
    while ((c = (unsigned char)*domain++)) {
        if (c >= 'A' && c <= 'Z')
            c += 'a' - 'A';
        hash ^= c;
        hash *= FNV_PRIME;
    }

    return hash;
}

uint64_t hash_client_addr(const union mysockaddr *client_addr,
                          const union all_addr *addr, const int addrlen)
{
    uint64_t hash = FNV_OFFSET_BASIS;
    const unsigned char *ip = NULL;
    int ip_len = 0;

    if (client_addr->sa.sa_family == AF_INET) {
        ip = (const unsigned char *)&client_addr->in.sin_addr;
        ip_len = INADDRSZ;
    } else if (client_addr->sa.sa_family == AF_INET6) {
        ip = (const unsigned char *)&client_addr->in6.sin6_addr;
        ip_len = IN6ADDRSZ;
    } else {
        return 0; /* should not happen */
    }


    for (int i = 0; i < ip_len; ++i) {
        hash ^= ip[i];
        hash *= FNV_PRIME;
    }

    unsigned char *addr_ptr = (unsigned char *)addr;
    for (int i = 0; i < addrlen; ++i) {
        hash ^= addr_ptr[i];
        hash *= FNV_PRIME;
    }

    return hash;
}

static struct crec **l1_hash_bucket_domain(const char *name,
                                           union mysockaddr *addr)
{

    uint64_t val = hash_client_domain(name, addr);
    return &g_l1_cache->hash_table[val & (g_l1_cache->hash_size - 1)];
}

static struct crec **l1_hash_bucket_addr(const union all_addr *addr,
                                         const int addrlen,
                                         union mysockaddr *client_addr)
{

    uint64_t val = hash_client_addr(client_addr, addr, addrlen);
    return &g_l1_cache->hash_table[val & (g_l1_cache->hash_size - 1)];
}

static void l1_cache_blockdata_free(struct crec *crecp)
{
    if (!(crecp->flags & F_NEG)) {
        if (crecp->flags & F_SRV)
            blockdata_free(g_l1_cache->bc, crecp->addr.srv.target);
    }
}

void reset_crec(struct crec *crecp)
{
    /* retrieve big name for further use. */
    if (crecp->flags & F_BIGNAME) {
        crecp->name.bname->next = g_l1_cache->big_free;
        g_l1_cache->big_free = crecp->name.bname;
        crecp->flags &= ~F_BIGNAME;
    }
    if (crecp->matched_label) {
        free(crecp->matched_label);
        crecp->matched_label = NULL;
    }
    l1_cache_blockdata_free(crecp);

    memset(crecp, 0, sizeof(struct crec));
}


/* start, cache list operations */
/* insert a new cache entry at the head of the list (youngest entry) */
static void l1_cache_link(struct crec *crecp)
{

    if (g_l1_cache->active_list.head) /* check needed for init code */
        g_l1_cache->active_list.head->prev = crecp;
    crecp->next = g_l1_cache->active_list.head;
    crecp->prev = NULL;
    g_l1_cache->active_list.head = crecp;
    if (!g_l1_cache->active_list.tail)
        g_l1_cache->active_list.tail = crecp;
}

/* remove an arbitrary cache entry for promotion */
static void l1_cache_unlink(struct crec *crecp)
{
    if (crecp->prev)
        crecp->prev->next = crecp->next;
    else if (g_l1_cache->active_list.head == crecp)
        g_l1_cache->active_list.head = crecp->next;

    if (crecp->next)
        crecp->next->prev = crecp->prev;
    else if (g_l1_cache->active_list.tail == crecp)
        g_l1_cache->active_list.tail = crecp->prev;
}


static void l1_unlink_hashed_crec(struct crec *crecp)
{
    struct crec **up;
    if (crecp->flags & F_REVERSE) {
        int ip_len = (crecp->flags & F_IPV4) ? INADDRSZ : IN6ADDRSZ;
        up = l1_hash_bucket_addr(&crecp->addr, ip_len, &crecp->peer_addr);
    } else {
        up = l1_hash_bucket_domain(cache_get_name(crecp), &crecp->peer_addr);
    }

    // if the entry is the first in the hash chain, remove it
    if (*up == NULL) {
        return; // not found in hash chain
    }
    if (*up == crecp) {
        *up = crecp->hash_next;
        return;
    } else {
        // search for the entry in the hash chain
        struct crec *prev = NULL;
        struct crec *next = *up;
        while (next && next != crecp) {
            prev = next;
            next = next->hash_next;
        }
        if (!next) {
            return; // not found in hash chain
        }
        prev->hash_next = next->hash_next;
        crecp->hash_next = NULL; // clear the hash_next pointer
        return;
    }
}

static void l1_cache_free(struct crec *crecp)
{
    crecp->flags &= ~F_FORWARD;
    crecp->flags &= ~F_REVERSE;
    crecp->uid = UID_NONE; /* invalidate CNAMES pointing to this. */

    // remove from hash chain
    // l1_unlink_hashed_crec(crecp);

    reset_crec(crecp);
    // append to the tail of the cache list, free to be reused
    if (g_l1_cache->active_list.tail) {
        g_l1_cache->active_list.tail->next = crecp;
    } else if (!g_l1_cache->active_list.head) {
        g_l1_cache->active_list.head = crecp;
    }
    crecp->prev = g_l1_cache->active_list.tail;
    g_l1_cache->active_list.tail = crecp;
}




static void l1_cache_hash(struct crec *crecp)
{
    struct crec **up;
    if (crecp->flags & F_REVERSE) {
        int ip_len = (crecp->flags & F_IPV4) ? INADDRSZ : IN6ADDRSZ;
        up = l1_hash_bucket_addr(&crecp->addr, ip_len, &crecp->peer_addr);
    } else {
        up = l1_hash_bucket_domain(cache_get_name(crecp), &crecp->peer_addr);
    }

    crecp->hash_next = *up;
    *up = crecp;
}

static void rehash(int size)
{
    struct crec **new, **old, *p, *tmp;
    int i, new_size, old_size;

    /* hash_size is a power of two. */
    for (new_size = 64; new_size < size / 10; new_size = new_size << 1)
        ;

    /* must succeed in getting first instance, failure later is non-fatal */
    if (!g_l1_cache->hash_table)
        new = safe_malloc(new_size * sizeof(struct crec *));
    else if (new_size <= g_l1_cache->hash_size ||
             !(new = whine_malloc(new_size * sizeof(struct crec *))))
        return;

    for (i = 0; i < new_size; i++)
        new[i] = NULL;

    old = g_l1_cache->hash_table;
    old_size = g_l1_cache->hash_size;
    g_l1_cache->hash_table = new;
    g_l1_cache->hash_size = new_size;

    if (old) {
        for (i = 0; i < old_size; i++)
            for (p = old[i]; p; p = tmp) {
                tmp = p->hash_next;
                l1_cache_hash(p);
            }
        free(old);
    }
}

void l1_cache_init(int size)
{
    int i;
    struct leveled_cache *lc = safe_malloc(sizeof(struct leveled_cache));
    lc->size = size;
    lc->bignames_left = size / 10;
    g_l1_cache = lc;
    for (i = 0; i < lc->size; i++) {
        struct crec *crecp = safe_malloc(sizeof(struct crec));
        l1_cache_link(crecp);
    }
    rehash(size);
}

static int is_expired(time_t now, struct crec *crecp)
{
    if (crecp->flags & F_IMMORTAL)
        return 0;

    if (difftime(now, crecp->ttd) < 0)
        return 0;

    return 1;
}

static int is_outdated_cname_pointer(struct crec *crecp)
{
    if (!(crecp->flags & F_CNAME) || crecp->addr.cname.is_name_ptr)
        return 0;

    /* NB. record may be reused as DS or DNSKEY, where uid is 
     overloaded for something completely different */
    if (crecp->addr.cname.target.cache &&
        !(crecp->addr.cname.target.cache->flags & (F_DNSKEY | F_DS)) &&
        crecp->addr.cname.uid == crecp->addr.cname.target.cache->uid)
        return 0;

    return 1;
}

/**
 * l1_cache_find_by_name_advanced - find a crec by name and address
 * @crecp: current crec, or NULL to start searching from the beginning
 * @name: name to search for
 * @now: current time
 * @prot: protocol to search for
 * @peer_addr: address of the peer
 *
 * This function searches for a crec by name and address.
 * It returns the first crec found, or NULL if no match is found.
 * The crec is moved to the top of the active list, so that it is the most
 * recently used entry.
 */
struct crec *l1_cache_find_by_name_advanced(struct crec *crecp, char *name,
                                            time_t now, unsigned int prot,
                                            union mysockaddr *peer_addr)
{
    struct crec *ans;

    prot &= ~F_NO_RR;

    if (crecp) /* iterating */
        ans = crecp->next;
    else {
        /* first search, look for relevant entries and push to top of list
        also free anything which has expired */
        struct crec *hash_prev = NULL, *hash_next = NULL;
        struct crec **up = NULL;

        up = l1_hash_bucket_domain(name, peer_addr);
        for (crecp = *up; crecp; crecp = hash_next) {
            hash_next = crecp->hash_next;
            // move matching entries to top of active list, and free expired ones
            if (!is_expired(now, crecp) && !is_outdated_cname_pointer(crecp)) {
                if ((crecp->flags & F_FORWARD) && (crecp->flags & prot) &&
                    hostname_isequal(cache_get_name(crecp), name) &&
                    (!peer_addr ||
                     ipaddr_isequal(&crecp->peer_addr, peer_addr))) {
                    // move to top of active list
                    l1_cache_unlink(crecp);
                    l1_cache_link(crecp);
                    hash_prev = crecp;
                }
            } else {
                // crecp is expired or outdated, remove it no need to change hash_prev
                if (hash_prev) {
                    hash_prev->hash_next = crecp->hash_next;
                } else {
                    *up = crecp->hash_next;
                }
                l1_cache_unlink(crecp);
                l1_cache_free(crecp);
            }
            
        }
        ans = g_l1_cache->active_list.head;
    }

    if (ans && (ans->flags & F_FORWARD) && (ans->flags & prot) &&
        hostname_isequal(cache_get_name(ans), name) &&
        (!peer_addr || ipaddr_isequal(&ans->peer_addr, peer_addr)))
        return ans;

    return NULL;
}

struct crec *l1_cache_find_by_addr_advanced(struct crec *crecp,
                                         union all_addr *addr, time_t now,
                                         unsigned int prot,
                                         union mysockaddr *peer_addr)
{
    struct crec *ans;
    int addrlen = (prot == F_IPV6) ? IN6ADDRSZ : INADDRSZ;

    if (crecp) /* iterating */
        ans = crecp->next;
    else {
        /* first search, look for relevant entries and push to top of list
        also free anything which has expired. */
        struct crec *hash_prev = NULL, *hash_next = NULL;
        struct crec **up = NULL;

        up = l1_hash_bucket_addr(addr, addrlen, peer_addr);
        for (crecp = *up; crecp; crecp = hash_next) {
            hash_next = crecp->hash_next;
            if (!is_expired(now, crecp)) {
                if ((crecp->flags & prot) && (crecp->flags & F_REVERSE) &&
                    memcmp(&crecp->addr, addr, addrlen) == 0 &&
                    (!peer_addr ||
                     ipaddr_isequal(&crecp->peer_addr, peer_addr))) {
                    l1_cache_unlink(crecp);
                    l1_cache_link(crecp);
                }
                up = &crecp->hash_next;
                hash_prev = crecp;
            } else {
                // remove expired entry, no need to change hash_prev
                if (hash_prev) {
                    hash_prev->hash_next = crecp->hash_next;
                } else {
                    *up = crecp->hash_next;
                }
                l1_cache_unlink(crecp);
                l1_cache_free(crecp);
            }
            
        }

        ans = g_l1_cache->active_list.head;
    }

    if (ans && (ans->flags & F_REVERSE) && (ans->flags & prot) &&
        memcmp(&ans->addr, addr, addrlen) == 0 &&
        (!peer_addr || ipaddr_isequal(&ans->peer_addr, peer_addr)))
        return ans;

    return NULL;
}


// keep same interface as cache_scan_free
static struct crec *
l1_cache_scan_free(char *name, union all_addr *addr, unsigned short class,
                time_t now, uint64_t flags, struct crec **target_crec,
                unsigned int *target_uid, union mysockaddr *peer_addr)
{
    /* Scan and remove old entries.
    If (flags & F_FORWARD) then remove any forward entries for name and any expired
    entries but only in the same hash bucket as name.
    If (flags & F_REVERSE) then remove any reverse entries for addr and any expired
    entries but only in the same hash bucket as name.
    If (flags == 0) remove any expired entries in the whole cache. 
    
    If we free a crec which is a CNAME target, return the entry and uid in target_crec and target_uid.
    This entry will get re-used with the same name, to preserve CNAMEs. */

    struct crec *crecp = NULL, *hash_prev = NULL, *hash_next = NULL;
    struct crec **up = NULL;

    (void)class;

    if (!(flags & F_REVERSE)) {
        up = l1_hash_bucket_domain(name, peer_addr);
        for (crecp = *up; crecp; crecp = hash_next) {
            hash_next = crecp->hash_next;
             int remove_crec = 0;
            if (hostname_isequal(cache_get_name(crecp), name) &&
                (!peer_addr ||
                 ipaddr_isequal(&crecp->peer_addr, peer_addr))) {
                remove_crec = 1;
            } else if (is_expired(now, crecp) || is_outdated_cname_pointer(crecp)) {
                remove_crec = 1;
            }
            if (remove_crec) { // remove this entry, no need to change hash_prev
                if (hash_prev) {
                    hash_prev->hash_next = crecp->hash_next;
                } else {
                    *up = crecp->hash_next;
                }
                l1_cache_unlink(crecp);
                l1_cache_free(crecp);
            } else {
                hash_prev = crecp;
            }
        }
    } else {
        
        int addrlen = (flags & F_IPV6) ? IN6ADDRSZ : INADDRSZ;

        up = l1_hash_bucket_addr(addr, addrlen, peer_addr);
        for (crecp = *up; crecp; crecp = hash_next) {
            hash_next = crecp->hash_next;
            int remove_crec = 0;
            if (is_expired(now, crecp)) {
                remove_crec = 1;
            } else if ((flags & crecp->flags & (F_IPV4 | F_IPV6)) &&
                       memcmp(&crecp->addr, addr, addrlen) == 0 &&
                       (!peer_addr ||
                        ipaddr_isequal(&crecp->peer_addr, peer_addr))) {
                remove_crec = 1;
            }
            if (remove_crec) { // remove this entry, no need to change hash_prev
                if (hash_prev) {
                    hash_prev->hash_next = crecp->hash_next;
                } else {
                    *up = crecp->hash_next;
                }
                l1_cache_unlink(crecp);
                l1_cache_free(crecp);
            } else {
                hash_prev = crecp;
            }
        }
    }

    return NULL;
}

/* Note: The normal calling sequence is
l1_cache_start_insert
l1_cache_insert * n
l1_cache_end_insert

but an abort can cause the cache_end_insert to be missed 
in which can the next cache_start_insert cleans things up. */

void l1_cache_start_insert(void)
{

    while (g_l1_cache->new_chain) {
        struct crec *tmp = g_l1_cache->new_chain->next;
        l1_cache_free(g_l1_cache->new_chain);
        g_l1_cache->new_chain = tmp;
    }
    g_l1_cache->new_chain = NULL;
    g_l1_cache->insert_error = 0;

}



static struct crec *l1_really_insert(
    char *name, union all_addr *addr, unsigned short class, time_t now,
    unsigned long ttl, uint64_t flags, union mysockaddr *peer_addr,
    int policy_id, char *matched_label)
{
    struct crec *new = NULL, *target_crec = NULL;
    union bigname *big_name = NULL;

    int free_avail = 0;
    int force_removed = 0;
    unsigned int target_uid = 0;

    /* if previous insertion failed give up now. */
    if (g_l1_cache->insert_error) {
        my_syslog(LOG_ERR, "previous insertion failed, return NULL");
        return NULL;
    }

    /* we don't cache zero-TTL records. */
    if (ttl == 0) {
        g_l1_cache->insert_error = 1;
        my_syslog(LOG_ERR, "zero TTL record, return NULL");
        return NULL;
    }

    /* First remove any expired entries and entries for the name/address we
       are currently inserting. */
    l1_cache_scan_free(name, addr, class, now, flags, &target_crec,
                    &target_uid, peer_addr);

    /* Now get a cache entry from the end of the LRU list */
    if (!target_crec) {
        while (1) {
            if (!(new = g_l1_cache->active_list.tail)) {
                /* tail is empty, not likely to happen. */
                g_l1_cache->insert_error = 1;
                my_syslog(LOG_ERR, _("L1 cache internal error: no tail entry"));
                return NULL;
            }

            /* Free entry at end of LRU list, use it. */
            if (!(new->flags &(F_FORWARD | F_REVERSE)))
                break;

            /* End of LRU list is still in use: if we didn't scan all the hash
             chains for expired entries do that now. If we already tried that
             then it's time to start spilling things. */

            /* If free_avail set, we believe that an entry has been freed.
             Bugs have been known to make this not true, resulting in
             a tight loop here. If that happens, abandon the
             insert. Once in this state, all inserts will probably fail. */
            if (force_removed) {
                my_syslog(LOG_ERR, "force_removed is set, but no entry was freed, aborting insert");
                g_l1_cache->insert_error = 1;
                return NULL;
            } else if (free_avail) {
                if ((option_bool(OPT_DEBUG) || option_bool(OPT_LOG)))
                    my_syslog(LOG_NOTICE, "free_avail is set but no entry was freed, force remove last entry");
                l1_unlink_hashed_crec(new);
                l1_cache_unlink(new);
                l1_cache_free(new);
                force_removed = 1; /* Must be free space now. */
            }

            // char peer_addr_buf[ADDRSTRLEN];
            // char addr_buf[ADDRSTRLEN];
            // prettyprint_addr(&new->peer_addr, peer_addr_buf);
            
            // get_printable_addr(new, addr_buf);

            // my_syslog(LOG_NOTICE, "try to free cache entry %s, addr: %s, flags: %lx, uid: %u, peer_addr: %s",
            //           cache_get_name(new), addr_buf, new->flags, new->uid, peer_addr_buf);
            l1_cache_scan_free(cache_get_name(new), &new->addr, new->uid, now,
                            new->flags, NULL, NULL, &new->peer_addr);
            daemon->metrics[METRIC_DNS_CACHE_LIVE_FREED]++;
            free_avail = 1; /* Must be free space now. */
            // my_syslog(LOG_NOTICE, _("free_avail is set."));
        }
    }

    /* Check if we need to and can allocate extra memory for a long name.
         If that fails, give up now, always succeed for DNSSEC records. */
    if (name && (strlen(name) > SMALLDNAME - 1)) {
        if (g_l1_cache->big_free) {
            big_name = g_l1_cache->big_free;
            g_l1_cache->big_free = g_l1_cache->big_free->next;
        } else if ((g_l1_cache->bignames_left == 0 && !(flags & (F_DS | F_DNSKEY))) ||
                   !(big_name = (union bigname *)whine_malloc(
                         sizeof(union bigname)))) {
            g_l1_cache->insert_error = 1;
            my_syslog(LOG_ERR, "not able to allocate memory for big name");
            return NULL;
        } else if (g_l1_cache->bignames_left != 0)
            g_l1_cache->bignames_left--;
    }

    /* If we freed a cache entry for our name which was a CNAME target, use that.
         and preserve the uid, so that existing CNAMES are not broken. */
    if (target_crec) {
        new = target_crec;
        new->uid = target_uid;
    }

    if (!new) {
        my_syslog(LOG_ERR, "not able to free a cache entry");
        return NULL;
    }

    /* Got the rest: finally grab entry. */
    l1_cache_unlink(new);

    new->flags = flags;
    if (big_name) {
        new->name.bname = big_name;
        new->flags |= F_BIGNAME;
    }

    if (name)
        strcpy(cache_get_name(new), name);
    else
        *cache_get_name(new) = 0;

    if (addr)
        new->addr = *addr;
    if (!(flags & F_NEG) && flags & F_SRV) {
        // for l1 cache, we need reallocate the target blockdata, since the original
        // blockdata will be used by the l2 cache, and may be freed.
        struct blockdata *srv_target = addr->srv.target;
        if (!srv_target) {
            g_l1_cache->insert_error = 1;
            my_syslog(LOG_ERR, "srv target is NULL");
            return NULL;
        }

        new->addr.srv.target = blockdata_alloc(
                      g_l1_cache->bc, srv_target->key, addr->srv.targetlen);
        if (!new->addr.srv.target) {
            g_l1_cache->insert_error = 1;
            my_syslog(LOG_ERR, "not able to allocate memory for srv target");
            return NULL;
        }
    }

    if (peer_addr)
        memcpy(&new->peer_addr, peer_addr, sizeof(new->peer_addr));

    new->ttd = now + (time_t)ttl;
    new->policy_id = policy_id;
    if (matched_label) {
        size_t matched_label_len = strlen(matched_label);
        if (matched_label_len > 0) {
            new->matched_label = whine_malloc(matched_label_len + 1);
            if (!new->matched_label) {
                g_l1_cache->insert_error = 1;
                my_syslog(LOG_ERR, "not able to allocate memory for matched label");
                return NULL;
            }
            strcpy(new->matched_label, matched_label);
        } else {
            new->matched_label = NULL;
        }
    } else {
        new->matched_label = NULL;
    }

    new->next = g_l1_cache->new_chain;
    g_l1_cache->new_chain = new;

    return new;
}

struct crec *l1_cache_insert(char *name, union all_addr *addr,
                             unsigned short class, time_t now,
                             unsigned long ttl, uint64_t flags,
                             union mysockaddr *peer_addr, int policy_id, char *matched_label)
{

    /* Don't log DNSSEC records here, done elsewhere */
    // log_query(flags | F_UPSTREAM, name, addr, NULL);
    if (daemon->max_l1_cache_ttl != 0 && daemon->max_l1_cache_ttl < ttl)
        ttl = daemon->max_l1_cache_ttl;
    if (daemon->min_l1_cache_ttl != 0 && daemon->min_l1_cache_ttl > ttl)
        ttl = daemon->min_l1_cache_ttl;

    return l1_really_insert(name, addr, class, now, ttl, flags, peer_addr, 
                            policy_id, matched_label);
}

/* after end of insertion, commit the new entries */
void l1_cache_end_insert(void)
{
    if (g_l1_cache->insert_error)
        return;

    while (g_l1_cache->new_chain) {
        struct crec *tmp = g_l1_cache->new_chain->next;
        /* drop CNAMEs which didn't find a target. */
        if (is_outdated_cname_pointer(g_l1_cache->new_chain))
            l1_cache_free(g_l1_cache->new_chain);
        else {
            l1_cache_hash(g_l1_cache->new_chain);
            l1_cache_link(g_l1_cache->new_chain);
            daemon->metrics[METRIC_DNS_CACHE_INSERTED]++;

            /* If we're a child process, send this cache entry up the pipe to the master.
	     The marshalling process is rather nasty. */
            if (daemon->pipe_to_parent != -1) {
                int mtype = L1_CACHE_INSERT;
                read_write(daemon->pipe_to_parent, (unsigned char *)&mtype,
                           sizeof(mtype), 0);
                char *name = cache_get_name(g_l1_cache->new_chain);
                ssize_t m = strlen(name);
                uint64_t flags = g_l1_cache->new_chain->flags;

                read_write(daemon->pipe_to_parent, (unsigned char *)&m,
                           sizeof(m), 0);
                read_write(daemon->pipe_to_parent, (unsigned char *)name, m, 0);
                read_write(daemon->pipe_to_parent,
                           (unsigned char *)&g_l1_cache->new_chain->ttd,
                           sizeof(g_l1_cache->new_chain->ttd), 0);
                read_write(daemon->pipe_to_parent, (unsigned char *)&flags,
                           sizeof(flags), 0);
                read_write(daemon->pipe_to_parent, (unsigned char *)&g_l1_cache->new_chain->peer_addr, sizeof(g_l1_cache->new_chain->peer_addr), 0);
                read_write(daemon->pipe_to_parent,
                           (unsigned char *)&g_l1_cache->new_chain->policy_id,
                           sizeof(g_l1_cache->new_chain->policy_id), 0);
                if (g_l1_cache->new_chain->matched_label) {
                    size_t matched_label_len = strlen(g_l1_cache->new_chain->matched_label);
                    read_write(daemon->pipe_to_parent,
                               (unsigned char *)&matched_label_len,
                               sizeof(matched_label_len), 0);
                    if (matched_label_len > 0) {
                        read_write(daemon->pipe_to_parent,
                                   (unsigned char *)g_l1_cache->new_chain->matched_label,

                                   matched_label_len, 0);
                    }
                } else {
                    size_t matched_label_len = 0;
                    read_write(daemon->pipe_to_parent,
                               (unsigned char *)&matched_label_len,
                               sizeof(matched_label_len), 0);
                }

                if (flags & (F_IPV4 | F_IPV6 | F_DNSKEY | F_DS | F_SRV))
                    read_write(daemon->pipe_to_parent,
                               (unsigned char *)&g_l1_cache->new_chain->addr,
                               sizeof(g_l1_cache->new_chain->addr), 0);
                if (flags & F_SRV) {
                    /* A negative SRV entry is possible and has no data, obviously. */
                    if (!(flags & F_NEG))
                        blockdata_write(g_l1_cache->new_chain->addr.srv.target,
                                        g_l1_cache->new_chain->addr.srv.targetlen,
                                        daemon->pipe_to_parent);
                }
            }
        }

        g_l1_cache->new_chain = tmp;
    }


    g_l1_cache->new_chain = NULL;
}

void l1_next_uid(struct crec *crecp)
{
    static unsigned int uid = 0;

    if (crecp->uid == UID_NONE) {
        uid++;

        /* uid == 0 used to indicate CNAME to interface name. */
        if (uid == UID_NONE)
            uid++;

        crecp->uid = uid;
    }
}

int l1_cache_recv_insert(time_t now, int fd)
{
    ssize_t m;
    union all_addr addr;
    union mysockaddr peer_addr;
    unsigned long ttl;
    time_t ttd;
    uint64_t flags;
    struct crec *crecp = NULL;
    int policy_id = -1;
    int matched_label_len = 0;
    char *matched_label = NULL;

    l1_cache_start_insert();

    if (!read_write(fd, (unsigned char *)&m, sizeof(m), 1))
        return 0;

    if (!read_write(fd, (unsigned char *)daemon->namebuff, m, 1) ||
        !read_write(fd, (unsigned char *)&ttd, sizeof(ttd), 1) ||
        !read_write(fd, (unsigned char *)&flags, sizeof(flags), 1) ||
        !read_write(fd, (unsigned char *)&peer_addr, sizeof(peer_addr), 1) ||
        !read_write(fd, (unsigned char *)&policy_id, sizeof(policy_id), 1) ||
        !read_write(fd, (unsigned char *)&matched_label_len, sizeof(matched_label_len), 1))
        return 0;

    daemon->namebuff[m] = 0;

    ttl = difftime(ttd, now);
    if (matched_label_len > 0) {
        matched_label = whine_malloc(matched_label_len + 1);
        if (!matched_label)
            return 0;
        if (!read_write(fd, (unsigned char *)matched_label, matched_label_len, 1)) {
            free(matched_label);
            return 0;
        }
        matched_label[matched_label_len] = 0;
    }

    if (flags & (F_IPV4 | F_IPV6 | F_DNSKEY | F_DS | F_SRV)) {
        unsigned short class = C_IN;

        if (!read_write(fd, (unsigned char *)&addr, sizeof(addr), 1))
            return 0;

        if ((flags & F_SRV) && !(flags & F_NEG) &&
            !(addr.srv.target = blockdata_read(g_l1_cache->bc, fd, addr.srv.targetlen)))
            return 0;

        crecp = l1_really_insert(daemon->namebuff, &addr, class, now, ttl,
                                 flags, &peer_addr, policy_id, matched_label);
    } else if (flags & F_CNAME) {
        struct crec *newc = l1_really_insert(daemon->namebuff, NULL, C_IN, now,
                                             ttl, flags, &peer_addr, policy_id, matched_label);
        /* This relies on the fact that the target of a CNAME immediately precedes
	     it because of the order of extraction in extract_addresses, and
	     the order reversal on the new_chain. */
        if (newc) {
            newc->addr.cname.is_name_ptr = 0;

            if (!crecp)
                newc->addr.cname.target.cache = NULL;
            else {
                l1_next_uid(crecp);
                newc->addr.cname.target.cache = crecp;
                newc->addr.cname.uid = crecp->uid;
            }
        }
    }
    return 1;
}

static char *sanitise(char *name)
{
    unsigned char *r;
    if (name)
        for (r = (unsigned char *)name; *r; r++)
            if (!isprint((int)*r))
                return "<name unprintable>";

    return name;
}

static void get_printable_addr(struct crec *cache, char *addr_buff)
{
    char *a = addr_buff;
    *addr_buff = 0;
    if ((cache->flags & F_CNAME) && !is_outdated_cname_pointer(cache)) {
        a = sanitise(cache_get_cname_target(cache));
        strcpy(addr_buff, a);
    } else if ((cache->flags & F_SRV) && !(cache->flags & F_NEG)) {
        int targetlen = cache->addr.srv.targetlen;
        ssize_t len = sprintf(a, "%u %u %u ", cache->addr.srv.priority,
                              cache->addr.srv.weight, cache->addr.srv.srvport);

        if (targetlen > (40 - len))
            targetlen = 40 - len;
        blockdata_retrieve(cache->addr.srv.target, targetlen, a + len);
        a[len + targetlen] = 0;
    }
#ifdef HAVE_DNSSEC
    else if (cache->flags & F_DS) {
        if (!(cache->flags & F_NEG))
            sprintf(a, "%5u %3u %3u", cache->addr.ds.keytag,
                    cache->addr.ds.algo, cache->addr.ds.digest);
    } else if (cache->flags & F_DNSKEY)
        sprintf(a, "%5u %3u %3u", cache->addr.key.keytag, cache->addr.key.algo,
                cache->addr.key.flags);
#endif
    else if (!(cache->flags & F_NEG) || !(cache->flags & F_FORWARD)) {
        if (cache->flags & F_IPV4)
            inet_ntop(AF_INET, &cache->addr, a, ADDRSTRLEN);
        else if (cache->flags & F_IPV6)
            inet_ntop(AF_INET6, &cache->addr, a, ADDRSTRLEN);
    }
}

void l1_dump_cache(time_t now)
{
    int i;
    struct crec *cache;

    my_syslog(LOG_NOTICE, _("L1 cache dump at time %lu"), (unsigned long)now);


    blockdata_report(g_l1_cache->bc);

    my_syslog(LOG_NOTICE, "Hash distribution of L1 cache, totoal buckets: %d", g_l1_cache->hash_size);
    my_syslog(LOG_NOTICE, "%-10s%-10s\n", "Bucket", "Entries");
    
    for (i = 0; i < g_l1_cache->hash_size; i++){
        int count = 0;
        for (cache = g_l1_cache->hash_table[i]; cache; cache = cache->hash_next) {
            count++;
        }
        my_syslog(LOG_NOTICE, "%-10d%-10d", i, count);
    }

    if (option_bool(OPT_DEBUG) || option_bool(OPT_LOG)) {
        struct crec *cache;
        int i;
        char addr_buff[ADDRPORTSTRLEN] = {0};
        my_syslog(LOG_NOTICE, "%-30s %-40s %-40s Flags      Expires",
                            "Host", "Address", "ClientAddress");

        for (i = 0; i < g_l1_cache->hash_size; i++)
            for (cache = g_l1_cache->hash_table[i]; cache; cache = cache->hash_next) {
                char *t = " ";
                char *a = daemon->addrbuff, *p = daemon->namebuff,
                     *n = cache_get_name(cache);
                *a = 0;
                if (strlen(n) == 0 && !(cache->flags & F_REVERSE))
                    n = "<Root>";
                p += sprintf(p, "%-30.30s ", sanitise(n));

                get_printable_addr(cache, a);

                if (cache->flags & F_IPV4)
                    t = "4";
                else if (cache->flags & F_IPV6)
                    t = "6";
                else if (cache->flags & F_CNAME)
                    t = "C";
                else if (cache->flags & F_SRV)
                    t = "V";
#ifdef HAVE_DNSSEC
                else if (cache->flags & F_DS)
                    t = "S";
                else if (cache->flags & F_DNSKEY)
                    t = "K";
#endif
                prettyprint_addr_port(&cache->peer_addr, addr_buff, ADDRPORTSTRLEN);
                p += sprintf(p, "%-40s %-40s %s%s%s%s%s%s%s%s%s  ", a, addr_buff, t,
                             cache->flags & F_FORWARD ? "F" : " ",
                             cache->flags & F_REVERSE ? "R" : " ",
                             cache->flags & F_IMMORTAL ? "I" : " ",
                             cache->flags & F_DHCP ? "D" : " ",
                             cache->flags & F_NEG ? "N" : " ",
                             cache->flags & F_NXDOMAIN ? "X" : " ",
                             cache->flags & F_HOSTS ? "H" : " ",
                             cache->flags & F_DNSSECOK ? "V" : " ");
#ifdef HAVE_BROKEN_RTC
                p += sprintf(p, "%lu",
                             cache->flags & F_IMMORTAL
                                 ? 0
                                 : (unsigned long)(cache->ttd - now));
#else
                p += sprintf(p, "%s",
                             cache->flags & F_IMMORTAL ? "\n"
                                                       : ctime(&(cache->ttd)));
                /* ctime includes trailing \n - eat it */
                *(p - 1) = 0;
#endif
                my_syslog(LOG_NOTICE, "%s", daemon->namebuff);
            }
    }
}