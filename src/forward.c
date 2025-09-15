/* dnsmasq is Copyright (c) 2000-2020 Simon Kelley

   This program is free software; you can redistribute it and/or modify
   it under the terms of the GNU General Public License as published by
   the Free Software Foundation; version 2 dated June, 1991, or
   (at your option) version 3 dated 29 June, 2007.
 
   This program is distributed in the hope that it will be useful,
   but WITHOUT ANY WARRANTY; without even the implied warranty of
   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
   GNU General Public License for more details.
     
   You should have received a copy of the GNU General Public License
   along with this program.  If not, see <http://www.gnu.org/licenses/>.
*/

#include "dnsmasq.h"
#include "crypto.h"
#include <time.h>
#include <stdbool.h>
#include <openssl/sha.h>
#include <openssl/bio.h>
#include <openssl/evp.h>
#include <openssl/buffer.h>
#include <time.h>
#include "redis-match.h"
#include "tre/tre.h"

static struct frec *lookup_frec(unsigned short id, int fd, int family,
                                void *hash);
static struct frec *lookup_frec_by_sender(unsigned short id,
                                          union mysockaddr *addr, void *hash);
static struct frec *lookup_frec_by_query(void *hash, uint64_t flags);

static unsigned short get_id(void);
static void free_frec(struct frec *f);

static union mysockaddr pending_addr;
static struct timespec pending_time;

size_t get_subdomains(const char *domain, char out[][MAX_DOMAIN_LEN],
                      size_t out_size)
{
    if (!domain) {
        return 0;
    }

    size_t domain_len = strlen(domain);
    if (domain_len == 0 || !out || out_size <= 0) {
        return 0;
    }

    size_t dots = 0, cnt = 0;
    bool is_at_dot = false;
    int i = 0;

    for (i = (int)domain_len; i >= 0; i--) {
        is_at_dot = false;
        if (domain[i] == '.') {
            dots++;
            is_at_dot = true;
        }

        // beware that TLD alone does not count into sub domians
        if (dots <= 1 || !is_at_dot) {
            continue;
        }

        char *dn = out[cnt];
        memset(dn, 0, MAX_DOMAIN_LEN);
        strncpy(dn, domain + i + 1, MAX_DOMAIN_LEN - 2);

        if (++cnt >= out_size - 1) {
            break;
        }
    }
    // ensure the last element is domain itself
    strncpy(out[cnt], domain, MAX_DOMAIN_LEN - 2);
    cnt++;

    return cnt;
}

/* Send a UDP packet with its source address set as "source" 
   unless nowild is true, when we just send it with the kernel default */
int send_from(int fd, int nowild, char *packet, size_t len,
              union mysockaddr *to, union all_addr *source, unsigned int iface)
{
    struct msghdr msg;
    struct iovec iov[1];
    union {
        struct cmsghdr align; /* this ensures alignment */
#if defined(HAVE_LINUX_NETWORK)
        char control[CMSG_SPACE(sizeof(struct in_pktinfo))];
#elif defined(IP_SENDSRCADDR)
        char control[CMSG_SPACE(sizeof(struct in_addr))];
#endif
        char control6[CMSG_SPACE(sizeof(struct in6_pktinfo))];
    } control_u;

    iov[0].iov_base = packet;
    iov[0].iov_len = len;

    msg.msg_control = NULL;
    msg.msg_controllen = 0;
    msg.msg_flags = 0;
    msg.msg_name = to;
    msg.msg_namelen = sa_len(to);
    msg.msg_iov = iov;
    msg.msg_iovlen = 1;

    if (!nowild) {
        struct cmsghdr *cmptr;
        msg.msg_control = &control_u;
        msg.msg_controllen = sizeof(control_u);
        cmptr = CMSG_FIRSTHDR(&msg);

        if (to->sa.sa_family == AF_INET) {
#if defined(HAVE_LINUX_NETWORK)
            struct in_pktinfo p;
            p.ipi_ifindex = 0;
            p.ipi_spec_dst = source->addr4;
            msg.msg_controllen = CMSG_SPACE(sizeof(struct in_pktinfo));
            memcpy(CMSG_DATA(cmptr), &p, sizeof(p));
            cmptr->cmsg_len = CMSG_LEN(sizeof(struct in_pktinfo));
            cmptr->cmsg_level = IPPROTO_IP;
            cmptr->cmsg_type = IP_PKTINFO;
#elif defined(IP_SENDSRCADDR)
            msg.msg_controllen = CMSG_SPACE(sizeof(struct in_addr));
            memcpy(CMSG_DATA(cmptr), &(source->addr4), sizeof(source->addr4));
            cmptr->cmsg_len = CMSG_LEN(sizeof(struct in_addr));
            cmptr->cmsg_level = IPPROTO_IP;
            cmptr->cmsg_type = IP_SENDSRCADDR;
#endif
        } else {
            struct in6_pktinfo p;
            p.ipi6_ifindex =
                iface; /* Need iface for IPv6 to handle link-local addrs */
            p.ipi6_addr = source->addr6;
            msg.msg_controllen = CMSG_SPACE(sizeof(struct in6_pktinfo));
            memcpy(CMSG_DATA(cmptr), &p, sizeof(p));
            cmptr->cmsg_len = CMSG_LEN(sizeof(struct in6_pktinfo));
            cmptr->cmsg_type = daemon->v6pktinfo;
            cmptr->cmsg_level = IPPROTO_IPV6;
        }
    }

    while (retry_send(sendmsg(fd, &msg, 0)))
        ;

    if (errno != 0) {
#ifdef HAVE_LINUX_NETWORK
        /* If interface is still in DAD, EINVAL results - ignore that. */
        if (errno != EINVAL)
            my_syslog(LOG_ERR, _("failed to send packet: %s"), strerror(errno));
#endif
        return 0;
    }

    return 1;
}

static bool domain_re_match(const char *target, regex_t *regex,
                            const char *expr)
{
    struct timespec start;
    struct timespec end;
    clock_gettime(CLOCK_MONOTONIC, &start);
    int rc = tre_regexec(regex, target, 0, NULL, 0);
    clock_gettime(CLOCK_MONOTONIC, &end);
    const int cost = (end.tv_sec - start.tv_sec) * 1000000 +
                     (end.tv_nsec - start.tv_nsec) / 1000;
    if (cost > 5000) {
        my_syslog(LOG_INFO, "slow re match: %s to %s (%ld us)", target, expr,
                  cost);
    }

    if (rc == 0) {
        return true;
    } else {
        return false;
    }
}

static bool subdomain_redis_set_match(char subdomains[][256],
                                      size_t subdomain_cnt, const char *setName,
                                      unsigned int *match_len)
{
    char d[256];
    memset(d, '\0', 256);
    if (subdomain_cnt > 0) {
        // subdomains are in ascending order, i.e., from shorter suffix to longer suffix, need to find the longest matched suffix
        for (size_t i = subdomain_cnt - 1; i <= subdomain_cnt - 1;
             i--) { // unsigned int wrap-around
            char *subdomain = subdomains[i];
            int len = strlen(subdomain);
            // use *. to do suffix match
            d[0] = '*';
            d[1] = '.';
            strncpy(d + 2, subdomain, len);
            d[len + 2] = '\0';
            int result = redis_is_target_in_set(d, setName);
            if (result) {
                if (match_len)
                    *match_len = len;
                return true;
            }
            if (i == subdomain_cnt - 1) {
                // last element is always domain itself, additionally do an exact match
                strncpy(d, subdomain, len);
                d[len] = '\0';
                result = redis_is_target_in_set(d, setName);
                if (result) {
                    if (match_len)
                        *match_len = len;
                    return true;
                }
            }
        }
    }
    return false;
}

static bool subdomain_hashes_matched(struct server *serv, unsigned int qtype,
                                     char hash_qdomains[][MAX_DOMAIN_LEN],
                                     size_t hash_qdomains_len,
                                     size_t *match_times,
                                     size_t *matched_hash_index)
{
    bool matched = false;
    if (serv->flags & SERV_HASH_DOMAIN && qtype & (F_IPV4 | F_IPV6)) {
        // hash_qdomains are in ascending order, i.e., from shorter suffix to longer suffix, need to find the longest matched suffix
        for (size_t i = 0; i < hash_qdomains_len; i++) {
            (*match_times)++;
            //my_syslog (LOG_DEBUG, "matching hashed_domain [%s] with hash [%s]", hash_qdomains[i], serv->domain);
            if ((serv->flags & SERV_REDIS_MATCH) &&
                redis_is_target_in_set(hash_qdomains[i], serv->domain)) {
                matched = true;
                *matched_hash_index = i;
            } else if (hostname_isequal(hash_qdomains[i], serv->domain)) {
                matched = true;
                *matched_hash_index = i;
            }
        }
    }
    //my_syslog (LOG_DEBUG, "any hash matched? : %c", matched ? 'Y' : 'N');
    return matched;
}

static bool subdomain_redis_zset_match(char subdomains[][256],
                                       size_t subdomain_cnt,
                                       const char *setName,
                                       unsigned int *match_len,
                                       bool exact_match, int *score)
{
    char d[256];
    memset(d, '\0', 256);
    if (subdomain_cnt > 0) {
        // subdomains are in ascending order, i.e., from shorter suffix to longer suffix, need to find the longest matched suffix
        for (size_t i = subdomain_cnt - 1; i <= subdomain_cnt - 1;
             i--) { // unsigned int wrap-around
            char *subdomain = subdomains[i];
            int len = strlen(subdomain);
            int result = 0;
            if (!exact_match) {
                // use *. to do suffix match
                d[0] = '*';
                d[1] = '.';
                strncpy(d + 2, subdomain, len);
                d[len + 2] = '\0';
                int result = redis_is_target_in_zset(d, setName);
                if (result) {
                    if (score)
                        *score = result;
                    if (match_len)
                        *match_len = len;
                    return true;
                }
            }
            if (i == subdomain_cnt - 1) {
                // last element is always domain itself, additionally do an exact match
                strncpy(d, subdomain, len);
                d[len] = '\0';
                result = redis_is_target_in_zset(d, setName);
                if (result) {
                    if (score)
                        *score = result;
                    if (match_len)
                        *match_len = len;
                    return true;
                }
            }
        }
    }
    return false;
}

static bool subdomain_bloom_match_one(char subdomains[][256], size_t subdomain_cnt,
                                  void *filter, unsigned int *match_len,
                                  bool exact_match)
{
    char d[256];
    memset(d, '\0', 256);
    if (subdomain_cnt > 0) {
        // subdomains are in ascending order, i.e., from shorter suffix to longer suffix, need to find the longest matched suffix
        for (size_t i = subdomain_cnt - 1; i <= subdomain_cnt - 1;
             i--) { // unsigned int wrap-around
            char *subdomain = subdomains[i];
            int len = strlen(subdomain);
            int result = 0;
            if (!exact_match) {
                // use *. to do suffix match
                d[0] = '*';
                d[1] = '.';
                strncpy(d + 2, subdomain, len);
                d[len + 2] = '\0';

                int result = dnsproxy_check(filter, d, strlen(d));
                if (result) {
                    if (match_len)
                        *match_len = len;
                    return true;
                }
            }
            if (i == subdomain_cnt - 1) {
                // last element is always domain itself, additionally do an exact match
                strncpy(d, subdomain, len);
                d[len] = '\0';
                result = dnsproxy_check(filter, d, strlen(d));
                if (result) {
                    if (match_len)
                        *match_len = len;
                    return true;
                }
            }
        }
    }
    return false;
}

static bool subdomain_bloom_match(char subdomains[][256], size_t subdomain_cnt,
    bloom_filter_t *filters, unsigned int *match_len,
    bool exact_match, bloom_filter_t **matched_bf)
{
    int tmp_match_len = 0;
    bool matched = false;

    while (filters) {
        bool result = 0;
        result = subdomain_bloom_match_one(subdomains, subdomain_cnt, filters->bf, &tmp_match_len, exact_match);
        if (result) {
            if (tmp_match_len > *match_len) {
                *match_len = tmp_match_len;
                *matched_bf = filters;
            }
            matched = true;
        }
        filters = filters->next;
    }
    return matched;
}


void convert_mac_and_ipv4(union mysockaddr *source_addr, time_t now,
                          char *mac_str, struct in_addr **ipv4,
                          struct in6_addr **ipv6, char *v4_str, char *v6_str)
{
    int maclen;
    unsigned char mac[DHCP_CHADDR_MAX];
    maclen = find_mac(
        source_addr, mac, 1,
        now); // use lazy find, this will not hit kernel lookup each time addr is not found in internal arp cache. Internal cache is refreshed once every 90 seconds
    if (maclen == 0) {
        memcpy(
            mac_str, "FF:FF:FF:FF:FF:FF",
            18); // cannot find mac address, this will only match global mac address identifier
    } else {
        print_mac(mac_str, mac, maclen);
    }

    if (source_addr != NULL && source_addr->sa.sa_family == AF_INET) {
        *ipv4 = &source_addr->in.sin_addr;
        if (v4_str)
            inet_ntop(AF_INET, *ipv4, v4_str, INET_ADDRSTRLEN);
    }
    if (source_addr != NULL && source_addr->sa.sa_family == AF_INET6) {
        *ipv6 = &source_addr->in6.sin6_addr;
        if (v6_str)
            inet_ntop(AF_INET6, *ipv6, v6_str, INET6_ADDRSTRLEN);
    }
}

static bool match_ip_address(struct in_addr *label_address,
                             struct in_addr *match_address, int mask)
{
    in_addr_t labelIP = ntohl(label_address->s_addr);
    in_addr_t matchIP = ntohl(match_address->s_addr);
    if ((labelIP & ~(0xFFFFFFFFUL >> mask)) ==
        (matchIP & ~(0xFFFFFFFFUL >> mask))) {
        return true;
    } else {
        return false;
    }
}

static bool match_ip_address_in_redis(struct ip_address_label *label_address,
                                      struct in_addr *match_address,
                                      char *v4_str)
{
    if (!label_address || !match_address)
        return false;
    if (label_address->use_redis == 1) {
        return redis_is_target_in_set(v4_str, label_address->ip_str);
    } else {
        return match_ip_address(&label_address->ip_address, match_address,
                                label_address->mask);
    }
}

struct label_match_desc *get_matched_labels(char *mac_str, struct in_addr *ipv4,
                                            char *v4_str, char *qdomain,
                                            char subdomains[][MAX_DOMAIN_LEN],
                                            size_t *subdomain_cnt)
{
    struct label_match_desc *result = NULL;
    unsigned int namelen = strlen(qdomain);
    for (struct mac_address_label *p = daemon->mac_addr_labels; p != NULL;
         p = p->next) { // mac-address-tag
        if (p->macAddress &&
            (strncasecmp(p->macAddress, mac_str, 18) == 0 ||
             strncasecmp(p->macAddress, "FF:FF:FF:FF:FF:FF", 18) == 0 ||
             strncasecmp(p->macAddress, "00:00:00:00:00:00", 18) ==
                 0)) { // FF:FF:FF:FF:FF:FF matches all globally, 00:00:00:00:00:00 matches all in network, this is just for differentiating effective scope
            unsigned int matchlen = 0;
            if (p->domain != NULL) {
                // need to match qdomain
                if (p->use_redis) {
                    if (*subdomain_cnt == 0)
                        *subdomain_cnt = get_subdomains(qdomain, subdomains,
                                                        MAX_SUB_DOMAINS);
                    if (!subdomain_redis_set_match(subdomains, *subdomain_cnt,
                                                   p->domain, &matchlen))
                        continue;
                } else {
                    unsigned int domainlen = strlen(p->domain);
                    char *matchstart = qdomain + namelen - domainlen;
                    if (!(namelen >= domainlen &&
                          hostname_isequal(matchstart, p->domain) &&
                          (domainlen == 0 || namelen == domainlen ||
                           *(matchstart - 1) == '.')))
                        continue;
                    matchlen = domainlen;
                }
            }
            for (struct label_t *l = p->labels; l != NULL; l = l->next) {
                struct label_match_desc *match_desc =
                    whine_malloc(sizeof(struct label_match_desc));
                memset(match_desc, 0, sizeof(struct label_match_desc));
                match_desc->label = l;
                match_desc->match_len = matchlen;
                if (strncasecmp(p->macAddress, "FF:FF:FF:FF:FF:FF", 18) == 0) {
                    match_desc->match_type = MATCH_ALL;
                }
                if (strncasecmp(p->macAddress, "00:00:00:00:00:00", 18) == 0) {
                    match_desc->match_type = MATCH_NET;
                }
                if (strncasecmp(p->macAddress, "FF:FF:FF:FF:FF:FF", 18) != 0 &&
                    strncasecmp(p->macAddress, mac_str, 18) == 0) {
                    match_desc->match_type = MATCH_MAC;
                }
                match_desc->policy_id = p->policy_id;
                match_desc->next = result;
                result = match_desc;
            }
        }
    }

    for (struct mac_address_label *p = daemon->mac_addr_groups; p != NULL;
         p = p->next) { // mac-address-group
        if (p->macAddress &&
            (strncasecmp(p->macAddress, mac_str, 18) == 0 ||
             strncasecmp(p->macAddress, "FF:FF:FF:FF:FF:FF", 18) == 0 ||
             strncasecmp(p->macAddress, "00:00:00:00:00:00", 18) == 0)) {
            for (struct label_t *g = p->labels; g != NULL; g = g->next) {
                for (struct group_label *gl = daemon->group_labels; gl != NULL;
                     gl = gl->next) { // group-tag
                    if (strcmp(g->name, gl->name) == 0) {
                        unsigned int matchlen = 0;
                        if (gl->domain != NULL) {
                            // need to match qdomain
                            if (gl->use_redis) {
                                if (*subdomain_cnt == 0)
                                    *subdomain_cnt = get_subdomains(
                                        qdomain, subdomains, MAX_SUB_DOMAINS);
                                if (!subdomain_redis_set_match(
                                        subdomains, *subdomain_cnt, gl->domain,
                                        &matchlen))
                                    continue;
                            } else {
                                unsigned int domainlen = strlen(gl->domain);
                                char *matchstart =
                                    qdomain + namelen - domainlen;
                                if (!(namelen >= domainlen &&
                                      hostname_isequal(matchstart,
                                                       gl->domain) &&
                                      (domainlen == 0 || namelen == domainlen ||
                                       *(matchstart - 1) == '.')))
                                    continue;
                                matchlen = domainlen;
                            }
                        }
                        for (struct label_t *l = gl->labels; l != NULL;
                             l = l->next) {
                            struct label_match_desc *match_desc =
                                whine_malloc(sizeof(struct label_match_desc));
                            memset(match_desc, 0,
                                   sizeof(struct label_match_desc));
                            match_desc->label = l;
                            match_desc->match_len = matchlen;
                            if (strncasecmp(p->macAddress, "FF:FF:FF:FF:FF:FF",
                                            18) == 0) {
                                match_desc->match_type = MATCH_ALL;
                            }
                            if (strncasecmp(p->macAddress, "00:00:00:00:00:00",
                                            18) == 0) {
                                match_desc->match_type = MATCH_NET_GROUP;
                            }
                            if (strncasecmp(p->macAddress, "FF:FF:FF:FF:FF:FF",
                                            18) != 0 &&
                                strncasecmp(p->macAddress, mac_str, 18) == 0) {
                                match_desc->match_type = MATCH_MAC_GROUP;
                            }
                            match_desc->policy_id = gl->policy_id;
                            match_desc->next = result;
                            result = match_desc;
                        }
                    }
                }
            }
        }
    }

    for (struct ip_address_label *p = daemon->src_addr_groups; p != NULL;
         p = p->next) { // src-address-group

        if (match_ip_address_in_redis(p, ipv4, v4_str)) {
            for (struct label_t *g = p->labels; g != NULL; g = g->next) {
                for (struct group_label *gl = daemon->group_labels; gl != NULL;
                     gl = gl->next) { // group-tag
                    if (strcmp(g->name, gl->name) == 0) {
                        unsigned int matchlen = 0;
                        if (gl->domain != NULL) {
                            // need to match qdomain
                            if (gl->use_redis) {
                                if (*subdomain_cnt == 0)
                                    *subdomain_cnt = get_subdomains(
                                        qdomain, subdomains, MAX_SUB_DOMAINS);
                                if (!subdomain_redis_set_match(
                                        subdomains, *subdomain_cnt, gl->domain,
                                        &matchlen))
                                    continue;
                            } else {
                                unsigned int domainlen = strlen(gl->domain);
                                char *matchstart =
                                    qdomain + namelen - domainlen;
                                if (!(namelen >= domainlen &&
                                      hostname_isequal(matchstart,
                                                       gl->domain) &&
                                      (domainlen == 0 || namelen == domainlen ||
                                       *(matchstart - 1) == '.')))
                                    continue;
                                matchlen = domainlen;
                            }
                        }
                        for (struct label_t *l = gl->labels; l != NULL;
                             l = l->next) {
                            struct label_match_desc *match_desc =
                                whine_malloc(sizeof(struct label_match_desc));
                            memset(match_desc, 0,
                                   sizeof(struct label_match_desc));
                            match_desc->label = l;
                            match_desc->match_len = matchlen;
                            match_desc->match_type = MATCH_MAC;
                            match_desc->policy_id = gl->policy_id;
                            match_desc->next = result;
                            result = match_desc;
                        }
                    }
                }
            }
        }
    }

    return result;
}

bool per_device_domain_matched(char *mac,
                               struct mac_address_label *source_mac_addrs,
                               struct label_t *labels,
                               struct label_match_desc *label_match_descs,
                               int *match_type, unsigned int *match_len,
                               int *policy_id)
{
    if (source_mac_addrs == NULL &&
        labels ==
            NULL) { // always match if neither source mac address nor labels is set
        *match_type = MATCH_ALL;
        return true;
    }

    // match source mac addresses
    for (struct mac_address_label *p = source_mac_addrs; p != NULL;
         p = p->next) {
        char *mac_addr = p->macAddress;
        if (strncasecmp(mac_addr, mac, 18) == 0) {
            *match_type = MATCH_MAC;
            return true;
        }
    }

    if (labels != NULL) {
        int aggr_mac_matched = 0;
        int aggr_mac_group_matched = 0;
        int aggr_network_matched = 0;
        int aggr_network_group_matched = 0;
        int aggr_global_matched = 0;
        unsigned int aggr_mac_match_len = 0;
        unsigned int aggr_mac_group_match_len = 0;
        unsigned int aggr_network_match_len = 0;
        unsigned int aggr_network_group_match_len = 0;
        unsigned int aggr_global_match_len = 0;
        int pid_aggr_mac_matched = 0;
        int pid_aggr_mac_group_matched = 0;
        int pid_aggr_network_matched = 0;
        int pid_aggr_network_group_matched = 0;
        int pid_aggr_global_matched = 0;
        bool all_matched = true;
        for (struct label_t *l1 = labels; l1 != NULL; l1 = l1->next) {
            int mac_matched =
                0; // 0 means no positive match, nor negative match
            int mac_group_matched = 0;
            int network_matched = 0;
            int network_group_matched = 0;
            int global_matched = 0;
            unsigned int mac_match_len = 0;
            unsigned int mac_group_match_len = 0;
            unsigned int network_match_len = 0;
            unsigned int network_group_match_len = 0;
            unsigned int global_match_len = 0;
            int pid_mac_matched = 0;
            int pid_mac_group_matched = 0;
            int pid_network_matched = 0;
            int pid_network_group_matched = 0;
            int pid_global_matched = 0;
            bool matched = false;
            if (l1->negation == 1)
                matched = true;
            for (struct label_match_desc *desc = label_match_descs;
                 desc != NULL; desc = desc->next) {
                struct label_t *l2 = desc->label;
                if (strcmp(l1->name, l2->name) == 0) {
                    if (desc->match_type == MATCH_ALL) {
                        if (desc->match_len > global_match_len ||
                            (desc->match_len == global_match_len &&
                             (l2->negation == 1 || global_matched == 0))) {
                            global_matched =
                                l1->negation == l2->negation ? 1 : -1;
                            global_match_len = desc->match_len;
                            pid_global_matched = desc->policy_id;
                        }
                    }
                    if (desc->match_type == MATCH_NET_GROUP) {
                        if (desc->match_len > network_group_match_len ||
                            (desc->match_len == network_group_match_len &&
                             (l2->negation == 1 ||
                              network_group_matched == 0))) {
                            network_group_matched =
                                l1->negation == l2->negation ? 1 : -1;
                            network_group_match_len = desc->match_len;
                            pid_network_group_matched = desc->policy_id;
                        }
                    }
                    if (desc->match_type == MATCH_NET) {
                        if (desc->match_len > network_match_len ||
                            (desc->match_len == network_match_len &&
                             (l2->negation == 1 || network_matched == 0))) {
                            network_matched =
                                l1->negation == l2->negation ? 1 : -1;
                            network_match_len = desc->match_len;
                            pid_network_matched = desc->policy_id;
                        }
                    }
                    if (desc->match_type == MATCH_MAC_GROUP) {
                        if (desc->match_len > mac_group_match_len ||
                            (desc->match_len == mac_group_match_len &&
                             (l2->negation == 1 || mac_group_matched == 0))) {
                            mac_group_matched =
                                l1->negation == l2->negation ? 1 : -1;
                            mac_group_match_len = desc->match_len;
                            pid_mac_group_matched = desc->policy_id;
                        }
                    }
                    if (desc->match_type == MATCH_MAC) {
                        if (desc->match_len > mac_match_len ||
                            (desc->match_len == mac_match_len &&
                             (l2->negation == 1 || mac_matched == 0))) {
                            mac_matched = l1->negation == l2->negation ? 1 : -1;
                            mac_match_len = desc->match_len;
                            pid_mac_matched = desc->policy_id;
                        }
                    }
                }
            }
            if (global_matched != 0) {
                if (aggr_global_matched != -1) {
                    if (l1->match_only == 0 ||
                        global_matched ==
                            -1) { // if match_only is set, it will not change the match type result, so positive match will not be recorded
                        aggr_global_matched = global_matched;
                        aggr_global_match_len = global_match_len;
                        pid_aggr_global_matched = pid_global_matched;
                    }
                }
                matched = global_matched == 1;
            }
            if (network_group_matched != 0) {
                if (aggr_network_group_matched != -1) {
                    if (l1->match_only == 0 || network_group_matched == -1) {
                        aggr_network_group_matched = network_group_matched;
                        aggr_network_group_match_len = network_group_match_len;
                        pid_aggr_network_group_matched =
                            pid_network_group_matched;
                    }
                }
                matched = network_group_matched == 1;
            }
            if (network_matched != 0) {
                if (aggr_network_matched != -1) {
                    if (l1->match_only == 0 || network_matched == -1) {
                        aggr_network_matched = network_matched;
                        aggr_network_match_len = network_match_len;
                        pid_aggr_network_matched = pid_network_matched;
                    }
                }
                matched = network_matched == 1;
            }
            if (mac_group_matched != 0) {
                if (aggr_mac_group_matched != -1) {
                    if (l1->match_only == 0 || mac_group_matched == -1) {
                        aggr_mac_group_matched = mac_group_matched;
                        aggr_mac_group_match_len = mac_group_match_len;
                        pid_aggr_mac_group_matched = pid_mac_group_matched;
                    }
                }
                matched = mac_group_matched == 1;
            }
            if (mac_matched != 0) {
                if (aggr_mac_matched != -1) {
                    if (l1->match_only == 0 || mac_matched == -1) {
                        aggr_mac_matched = mac_matched;
                        aggr_mac_match_len = mac_match_len;
                        pid_aggr_mac_matched = pid_mac_matched;
                    }
                }
                matched = mac_matched == 1;
            }
            if (!matched) {
                // not matched means a positive match is not matched or a negative match is matched
                all_matched = false;
                break;
            }
        }

        if (all_matched) {
            // all_matched means all positive matches are matched and no negative match is matched in labels
            if (aggr_mac_matched != 0) {
                *match_type = MATCH_MAC;
                *policy_id = pid_aggr_mac_matched;
                *match_len = aggr_mac_match_len;
                return aggr_mac_matched == 1;
            }
            if (aggr_mac_group_matched != 0) {
                *match_type = MATCH_MAC_GROUP;
                *policy_id = pid_aggr_mac_group_matched;
                *match_len = aggr_mac_group_match_len;
                return aggr_mac_group_matched == 1;
            }
            if (aggr_network_matched != 0) {
                *match_type = MATCH_NET;
                *policy_id = pid_aggr_network_matched;
                *match_len = aggr_network_match_len;
                return aggr_network_matched == 1;
            }
            if (aggr_network_group_matched != 0) {
                *match_type = MATCH_NET_GROUP;
                *policy_id = pid_aggr_network_group_matched;
                *match_len = aggr_network_group_match_len;
                return aggr_network_group_matched == 1;
            }
            if (aggr_global_matched != 0) {
                *match_type = MATCH_ALL;
                *policy_id = pid_aggr_global_matched;
                *match_len = aggr_global_match_len;
                return aggr_global_matched == 1;
            }
        }
    }

    *match_type = 0;
    return false;
}

void free_label_match_desc(struct label_match_desc *desc)
{
    while (desc != NULL) {
        struct label_match_desc *next = desc->next;
        free(desc);
        desc = next;
    }
}

static bool bloom_match_target_with_suffix(void *b,
                                           char subdomains[][MAX_DOMAIN_LEN],
                                           size_t subdomain_cnt,
                                           unsigned int *match_len)
{
    bool matched = false;
    if (subdomain_cnt > 0) {
        for (size_t i = 0; i < subdomain_cnt; i++) {
            char *subdomain = subdomains[i];
            int len = strlen(subdomain);
            int result = dnsproxy_check(b, subdomain, len);
            if (result == 1) {
                if (match_len)
                    *match_len = len;
                matched = true;
            }
        }
    }
    return matched;
}

static unsigned int
search_servers(time_t now, union all_addr **addrpp, unsigned int qtype,
               char *qdomain, int *type, char **domain, int *norebind,
               union mysockaddr *source_addr, struct dns_header *header,
               struct server **selected_server, unsigned int *mark, int *policy_id, char **matched_label)

{
    /* If the query ends in the domain in one of our servers, set
     domain to point to that name. We find the largest match to allow both
     domain.org and sub.domain.org to exist. */

    struct timespec start, end;
    clock_gettime(CLOCK_MONOTONIC, &start);

    unsigned int namelen = strlen(qdomain);
    struct server *serv;
    uint64_t flags = 0;
    static union all_addr zero;
    struct mark_label *ml;

    size_t match_times = 0;

    // cache for qdomain hash
    char hash_qdomains[MAX_SUB_DOMAINS][MAX_DOMAIN_LEN];
    char subdomains[MAX_SUB_DOMAINS][MAX_DOMAIN_LEN];
    bool domain_hashed = false;
    size_t subdomain_cnt = 0;
    int flag_match_type = MATCH_ALL;
    int addr_match_type = MATCH_ALL;
    int server_match_type = MATCH_ALL;
    int mark_match_type = MATCH_ALL;
    unsigned int flag_match_len = 0;
    unsigned int addr_match_len = 0;
    unsigned int server_match_len = 0;
    unsigned int mark_match_len = 0;
    bool domain_allowed = false;
    unsigned int addr_match_prio = 0;
    unsigned int flag_match_prio = 0;
    unsigned int server_match_prio = 0;
    int flag_match_policy_id = 0;
    struct label_t *block_match_label = NULL;
    struct label_t *allow_match_label = NULL;

    struct server *blackhole_server = NULL;

    char mac_str[18];
    struct in_addr *ipv4_addr = NULL;
    struct in6_addr *ipv6_addr = NULL;
    char v4_str[INET_ADDRSTRLEN];
    char v6_str[INET6_ADDRSTRLEN];
    memset(v4_str, 0, INET_ADDRSTRLEN);
    memset(v6_str, 0, INET6_ADDRSTRLEN);
    bloom_filter_t *matched_bf = NULL;

    convert_mac_and_ipv4(source_addr, now, mac_str, &ipv4_addr, &ipv6_addr,
                         v4_str, v6_str);

    struct label_match_desc *desc = get_matched_labels(
        mac_str, ipv4_addr, v4_str, qdomain, subdomains, &subdomain_cnt);

    for (ml = daemon->mark_labels; ml; ml = ml->next) {
        int match_type = MATCH_ALL;
        int match_policy_id = 0;
        unsigned int match_len = 0;
        if (source_addr != NULL) {
            bool matched = per_device_domain_matched(
                mac_str, NULL, ml->labels, desc, &match_type, &match_len,
                &match_policy_id);
            if (!matched)
                continue;
        }
        if (match_type < mark_match_type ||
            (match_type == mark_match_type && match_len > mark_match_len)) {
            mark_match_type = match_type;
            mark_match_len = match_len;
            *mark = ml->mark;
        }
    }

    for (serv = daemon->servers; serv; serv = serv->next) {
        if (qtype == F_DNSSECOK && !(serv->flags & SERV_DO_DNSSEC))
            continue;
        int match_type = MATCH_ALL;
        int match_policy_id = 0;
        unsigned int match_len = 0;
        if (source_addr != NULL) {
            bool matched = per_device_domain_matched(
                mac_str, serv->source_mac_addrs, serv->labels, desc,
                &match_type, &match_len, &match_policy_id);
            if (!matched)
                // no need to proceed if this server/address entry is not matched
                continue;
        }
        /* domain matches take priority over NODOTS matches */
        if ((serv->flags & SERV_FOR_NODOTS) && *type != SERV_HAS_DOMAIN &&
            !strchr(qdomain, '.') && namelen != 0) {
            unsigned int sflag =
                serv->addr.sa.sa_family == AF_INET ? F_IPV4 : F_IPV6;
            *type = SERV_FOR_NODOTS;
            *selected_server = serv;
            if (serv->flags & SERV_NO_ADDR) {
                flags = F_NXDOMAIN;
                block_match_label = serv->labels;
            } else if (serv->flags & SERV_LITERAL_ADDRESS) {
                if (sflag & qtype) {
                    flags = sflag;
                    if (serv->addr.sa.sa_family == AF_INET)
                        *addrpp = (union all_addr *)&serv->addr.in.sin_addr;
#ifdef HAVE_IPV6
                    else
                        *addrpp = (union all_addr *)&serv->addr.in6.sin6_addr;
#endif
                } else if (!flags || (flags & F_NXDOMAIN))
                    flags = F_NOERR;
            }
        } else if (serv->flags & SERV_HAS_DOMAIN) {
            bool matched = false;
            unsigned int match_len = 0;

            if (serv->flags & (SERV_REDIS_MATCH | SERV_HASH_DOMAIN |
                               SERV_BF_MATCH | SERV_REDIS_ZSET)) {
                if (subdomain_cnt == 0)
                    subdomain_cnt =
                        get_subdomains(qdomain, subdomains, MAX_SUB_DOMAINS);
            }

            if (serv->flags & SERV_REDIS_MATCH &&
                !(serv->flags & SERV_HASH_DOMAIN)) {
                matched = subdomain_redis_set_match(subdomains, subdomain_cnt,
                                                    serv->domain, &match_len);
            }
            if (serv->flags & SERV_REDIS_ZSET) {
                matched = subdomain_redis_zset_match(
                    subdomains, subdomain_cnt, serv->domain, &match_len,
                    serv->exact_match, &match_policy_id);
            }

            if (serv->flags & SERV_RE_MATCH) {
                if (domain_re_match(qdomain, &serv->regex, serv->domain)) {
                    matched = true;
                    match_len = strlen(qdomain);
                }
            }

            if ((serv->flags & SERV_BF_MATCH) && serv->bf &&
                serv->fallthrough_set) {
                // match bloom filter and not in fallthrough set
                matched =
                    subdomain_bloom_match(subdomains, subdomain_cnt, serv->bf,
                                          &match_len, serv->exact_match, &matched_bf) &&
                    !subdomain_redis_zset_match(subdomains, subdomain_cnt,
                                                serv->fallthrough_set, NULL,
                                                serv->exact_match, NULL);
            }

            if (serv->flags & SERV_HASH_DOMAIN && qtype & (F_IPV4 | F_IPV6) &&
                !domain_hashed) {
                if (subdomain_cnt > 0) {
                    for (size_t i = 0; i < subdomain_cnt; i++) {
                        if (option_bool(OPT_EXTRALOG))
                            my_syslog(LOG_INFO,
                                      "[%d] converting domain %s to hash",
                                      subdomain_cnt, subdomains[i]);

                        // generate base64 of sha256 hash of the subdomain
                        char subdomain[MAX_DOMAIN_LEN];
                        memset(subdomain, '\0', MAX_DOMAIN_LEN);
                        strncpy(subdomain, subdomains[i], MAX_DOMAIN_LEN - 2);
                        strcat(subdomain, "/");
                        unsigned char *sha256_input =
                            (unsigned char *)subdomain;
                        unsigned char sha256_output[SHA256_DIGEST_LENGTH];
                        size_t input_len = strlen(subdomain);
                        SHA256(sha256_input, input_len, sha256_output);
                        int ret =
                            b64_encode(sha256_output, SHA256_DIGEST_LENGTH,
                                       hash_qdomains[i], MAX_DOMAIN_LEN - 1);
                        hash_qdomains[i][ret] = '\0';

                        if (option_bool(OPT_EXTRALOG))
                            my_syslog(LOG_INFO, "Converted hash: %s",
                                      hash_qdomains[i]);
                        domain_hashed = true;
                    }
                } else {
                    if (option_bool(OPT_EXTRALOG))
                        my_syslog(LOG_INFO, "Unsupported domain %s for hash",
                                  qdomain);
                    domain_hashed = false;
                }
            }
            // this is usually caused by illegal config entry, e.g., address=/http://www.letv.com/$av_block, this will create 3 serv entries with empty domain, refer to option.c for more detail
            if (!serv->domain)
                continue;
            unsigned int domainlen = strlen(serv->domain);

            // domainlen: length of domain in filter list
            // qdomain: domain to be searched
            // namelen: the length of qdomain
            // matched_hash_index: if hash matching is matched and if so, this is the index of the matched hash in the hash list
            size_t matched_hash_index = 0;

            char *matchstart = qdomain + namelen - domainlen;
            if ((namelen >= domainlen &&
                 hostname_isequal(matchstart, serv->domain) &&
                 (domainlen == 0 || namelen == domainlen ||
                  *(matchstart - 1) == '.')) ||
                matched ||
                (domain_hashed && subdomain_hashes_matched(
                                      serv, qtype, hash_qdomains, subdomain_cnt,
                                      &match_times, &matched_hash_index))) {
                if ((serv->flags & SERV_NO_REBIND) && norebind)
                    *norebind = 1;
                else {
                    unsigned int sflag =
                        serv->addr.sa.sa_family == AF_INET ? F_IPV4 : F_IPV6;
                    /* implement priority rules for --address and --server for same domain.
		     --address wins if the address is for the correct AF
                     --server wins otherwise. */
                    /*
                     implement priority rules for NXDOMAIN, --server and --address on the same match level and same domain
                     --server(USE_RESOLV) > NXDOMAIN > --address > --server(~USE_RESOLV)
                  */

                    if ((serv->flags & SERV_HASH_DOMAIN) &&
                        matched_hash_index != 0 &&
                        matched_hash_index < MAX_SUB_DOMAINS) {
                        // use the len of matched subdomain as match_len, dnsmasq will use the longest match as the final match
                        match_len = strlen(subdomains[matched_hash_index]);
                        // my_syslog (LOG_INFO, "Matched len: %s, %s, %d", qdomain, subdomains[matched_hash_index], strlen(subdomains[matched_hash_index]));
                    }

                    if (match_len != 0)
                        domainlen = match_len;

                    if ((serv->flags & (SERV_NO_ADDR | SERV_USE_RESOLV |
                                        SERV_LITERAL_ADDRESS)) &&
                        !(serv->flags & SERV_BF_MATCH)) {
                        if (serv->flags & SERV_LITERAL_ADDRESS &&
                            !(serv->flags & SERV_NO_ADDR)) {
                            // real literal address, change addrpp and IPV4/IPV6 flag accordingly
                            if (serv->prio > addr_match_prio ||
                                (serv->prio == addr_match_prio &&
                                 (match_type < addr_match_type ||
                                  (match_type == addr_match_type &&
                                   (domainlen > addr_match_len ||
                                    domainlen == addr_match_len &&
                                        (sflag & qtype)))))) {
                                addr_match_prio = serv->prio;
                                addr_match_len = domainlen;
                                addr_match_type = match_type;
                                if (sflag & qtype) {
                                    flags &= ~F_NOERR;
                                    flags |= sflag;
                                    block_match_label = serv->labels;
                                    if (serv->addr.sa.sa_family == AF_INET)
                                        *addrpp = (union all_addr *)&serv->addr
                                                      .in.sin_addr;
#ifdef HAVE_IPV6
                                    else
                                        *addrpp = (union all_addr *)&serv->addr
                                                      .in6.sin6_addr;
#endif
                                } else {
                                    if (!flags && (qtype & (F_IPV4 | F_IPV6)))
                                        flags = F_NOERR;
                                }
                            }
                        }
                        if (serv->flags & SERV_NO_ADDR ||
                            serv->flags & SERV_USE_RESOLV) {
                            // block or allow rule entry
                            if (serv->prio > flag_match_prio ||
                                (serv->prio == flag_match_prio &&
                                 (match_type < flag_match_type ||
                                  (match_type == flag_match_type &&
                                   !domain_allowed)))) {
                                flag_match_prio = serv->prio;
                                flag_match_len = domainlen;
                                flag_match_type = match_type;
                                flag_match_policy_id = match_policy_id;
                                if (serv->flags & SERV_NO_ADDR) {
                                    domain_allowed = false;
                                    flags |= F_NXDOMAIN;
                                    block_match_label = serv->labels;
                                }
                                if (serv->flags & SERV_USE_RESOLV) {
                                    domain_allowed = true;
                                    flags &= ~F_NXDOMAIN;
                                    blackhole_server = NULL;
                                    allow_match_label = serv->labels;
                                }
                            }
                        }
                    } else {
                        if (serv->flags & SERV_BF_MATCH) {
                            // server-bf option
                            bool allowed = false;
                            bool blocked = false;
                            if (serv->allow_set)
                                allowed = subdomain_redis_zset_match(
                                    subdomains, subdomain_cnt, serv->allow_set,
                                    &match_len, serv->exact_match, NULL);
                            if (allowed) {
                                domainlen = match_len;
                            } else {
                                if (serv->block_set)
                                    blocked = subdomain_redis_zset_match(
                                        subdomains, subdomain_cnt,
                                        serv->block_set, &match_len,
                                        serv->exact_match, NULL);

                                if (blocked)
                                    domainlen = match_len;
                            }
                            if (allowed || blocked ||
                                serv->flags & SERV_NO_ADDR ||
                                serv->flags & SERV_USE_RESOLV) {
                                if (serv->prio > flag_match_prio ||
                                    (serv->prio == flag_match_prio &&
                                     (match_type < flag_match_type ||
                                      (match_type == flag_match_type &&
                                       !domain_allowed)))) {
                                    flag_match_prio = serv->prio;
                                    flag_match_len = domainlen;
                                    flag_match_type = match_type;
                                    flag_match_policy_id = match_policy_id;
                                    if (blocked ||
                                        (!allowed &&
                                         (serv->flags & SERV_NO_ADDR))) {
                                        domain_allowed = false;
                                        flags |= F_NXDOMAIN;
                                        block_match_label = serv->labels;
                                    }
                                    if (allowed ||
                                        (!blocked &&
                                         (serv->flags & SERV_USE_RESOLV))) {
                                        domain_allowed = true;
                                        flags &= ~F_NXDOMAIN;
                                        allow_match_label = serv->labels;
                                        blackhole_server = NULL;
                                    }
                                }
                            } else {
                                if (serv->prio > flag_match_prio ||
                                    (serv->prio == flag_match_prio &&
                                     (match_type < flag_match_type ||
                                      (match_type == flag_match_type &&
                                       domainlen > flag_match_len)))) {
                                    flag_match_prio = serv->prio;
                                    flag_match_type = match_type;
                                    flag_match_len = domainlen;
                                    // a special handling for active protect strict mode bf rule,
                                    // because another high priority block rule will be created for each matched domains in active protect strict mode
                                    // if this condition is not checked, it will always trigger blackhole logic because priority of bf rule is higher than block rule (uhigh > high)
                                    if (serv->prio != PRIO_UHIGH) {
                                        // query domain matching bf will eventually be added to block or passthrough set of this bf rule after confirmation
                                        flag_match_policy_id = match_policy_id;
                                        domain_allowed = true;
                                        flags &= ~F_NXDOMAIN;
                                    }
                                    blackhole_server = serv;
                                }
                            }
                        } else {
                            // a normal --server directive with domain
                            if (serv->prio > server_match_prio ||
                                (serv->prio == server_match_prio &&
                                 (match_type < server_match_type ||
                                  (match_type == server_match_type &&
                                   domainlen > server_match_len)))) {
                                server_match_prio = serv->prio;
                                server_match_type = match_type;
                                server_match_len = domainlen;
                                *selected_server = serv;
                                *type = serv->flags &
                                        (SERV_HAS_DOMAIN | SERV_USE_RESOLV |
                                         SERV_NO_REBIND | SERV_DO_DNSSEC);
                                *domain = serv->domain;
                            }
                        }
                    }
                }
            }
        } // else if (serv->flags & SERV_HAS_DOMAIN)
        else {
            if (serv->flags & (SERV_NO_ADDR | SERV_USE_RESOLV)) {
                if (serv->prio > flag_match_prio ||
                    (serv->prio == flag_match_prio &&
                     (match_type < flag_match_type ||
                      (match_type == flag_match_type && !domain_allowed)))) {
                    flag_match_prio = serv->prio;
                    flag_match_type = match_type;
                    flag_match_policy_id = match_policy_id;
                    flag_match_len = 0;
                    if (serv->flags & SERV_NO_ADDR) {
                        domain_allowed = false;
                        flags |= F_NXDOMAIN;
                        block_match_label = serv->labels;
                    }
                    if (serv->flags & SERV_USE_RESOLV) {
                        domain_allowed = true;
                        flags &= ~F_NXDOMAIN;
                        blackhole_server = NULL;
                        allow_match_label = serv->labels;
                    }
                }
            } else {
                // a normal --server directive without domain
                if (serv->prio > server_match_prio ||
                    (serv->prio == server_match_prio &&
                     (match_type < server_match_type ||
                      (match_type == server_match_type &&
                       (match_len > server_match_len ||
                        *selected_server == NULL))))) {
                    server_match_prio = serv->prio;
                    server_match_type = match_type;
                    server_match_len = match_len;
                    *selected_server = serv;
                    *type = serv->flags &
                            (SERV_USE_RESOLV | SERV_NO_REBIND | SERV_DO_DNSSEC);
                    *domain = NULL;
                }
            }
        }
    } // for (serv = daemon->servers; serv; serv = serv->next)

    if (blackhole_server != NULL) {
        // blocked by bf
        *selected_server = blackhole_server;
        *type = blackhole_server->flags & (SERV_HAS_DOMAIN | SERV_USE_RESOLV |
                                           SERV_NO_REBIND | SERV_DO_DNSSEC);
        *domain = blackhole_server->domain;

        // update the pending address to currently disable forward cache for this addr/port.
        memcpy(&pending_addr, source_addr, sizeof(union mysockaddr));
        clock_gettime(CLOCK_REALTIME, &pending_time);
    }

    // if ((server_match_type == MATCH_MAC ||
    //      server_match_type == MATCH_MAC_GROUP) &&
    //     header) {
    //     // device specific --server is explicitly matched/rejected, cache read/write should be disabled on this request
    //     header->hb4 |= HB4_CD;
    // }

    // clock_gettime(CLOCK_MONOTONIC, &end);

    // double elapsed_ms = (double)(end.tv_sec - start.tv_sec) * 1000.0 +
    //                  (double)(end.tv_nsec - start.tv_nsec) / 1000000.0;

    // if (elapsed_ms > 100.0) {
    //     my_syslog(LOG_WARNING,
    //               "[QTime DBG] search_server takes too long, Match times: %lu, Total time taken by CPU: %lf ms, query domain: %s\n",
    //               match_times, elapsed_ms, qdomain);
    // }

    if (flags == 0 && !(qtype & (F_QUERY | F_DNSSECOK)) &&
        option_bool(OPT_NODOTS_LOCAL) && !strchr(qdomain, '.') && namelen != 0)
        /* don't forward A or AAAA queries for simple names, except the empty name */
        flags = F_NOERR;

    if (flags == F_NXDOMAIN && check_for_local_domain(qdomain, now))
        flags = F_NOERR;

    if (flags) {
        if (flags & F_NXDOMAIN)
            flags = F_NXDOMAIN;
        if (flags == F_NXDOMAIN || flags == F_NOERR)
            log_query(flags | qtype | F_NEG | F_CONFIG | F_FORWARD, qdomain,
                      NULL, NULL);
        else {
            /* handle F_IPV4 and F_IPV6 set on ANY query to 0.0.0.0/:: domain. */
            if (flags & F_IPV4)
                log_query((flags | F_CONFIG | F_FORWARD) & ~F_IPV6, qdomain,
                          *addrpp, NULL);
            if (flags & F_IPV6)
                log_query((flags | F_CONFIG | F_FORWARD) & ~F_IPV4, qdomain,
                          *addrpp, NULL);
        }
    } else if ((*type) & SERV_USE_RESOLV) {
        *type = 0; /* use normal servers for this domain */
        *domain = NULL;
    }
    free_label_match_desc(desc);

    if (flags == 0 && (*selected_server != NULL && matched_bf != NULL &&
                       (*selected_server)->flags & SERV_BF_MATCH)) {
        // publish message to redis if a bloom filter server is matched
        char msg[1024];
        memset(msg, 0, 1024);
        snprintf(msg, 1024,
                 "{\"mac\":\"%s\",\"bf_path\":\"%s\",\"domain\":\"%s\",\"ip4\":"
                 "\"%s\",\"ip6\":\"%s\"}",
                 mac_str, matched_bf->path, qdomain, v4_str, v6_str);
        redis_publish(REDIS_CHANNEL_BF_SERV_MATCH, msg);
    }
    if (flags == F_NXDOMAIN) {
        // use common [ACL] prefix for allow/block logs, which can be used in rsyslog filter rules
        char *label = NULL;
        if (block_match_label != NULL) {
            label = block_match_label->name;
            *matched_label = label;
        }
        my_syslog(
            LOG_INFO,
            _("[ACL][Blocked]ts=%lu mac=%s sh=%s sh6=%s dn=%s lbl=%s pid=%d"),
            now, mac_str, v4_str, v6_str, qdomain, label,
            flag_match_policy_id);
    } else if (flags == 0 || flags == F_IPV4 || flags == F_IPV6) {
        if (allow_match_label != NULL) {
            *matched_label = allow_match_label->name;
        }
        my_syslog(LOG_INFO,
                  _("[ACL][Allowed]ts=%lu mac=%s sh=%s sh6=%s dn=%s pid=%d"),
                  now, mac_str, v4_str, v6_str, qdomain,
                  flag_match_policy_id);
    }
    *policy_id = flag_match_policy_id;

    clock_gettime(CLOCK_MONOTONIC, &end);

    double elapsed_ms = (double)(end.tv_sec - start.tv_sec) * 1000.0 +
                     (double)(end.tv_nsec - start.tv_nsec) / 1000000.0;

    if (elapsed_ms > 100.0 && (option_bool(OPT_DEBUG) || option_bool(OPT_LOG))) {
        my_syslog(LOG_WARNING,
                  "[QTime DBG] before return, search_server takes too long, Match times: %lu, Total time taken by CPU: %lf ms, query domain: %s\n",
                  match_times, elapsed_ms, qdomain);
    }
    

    return flags;
}

static int forward_query(int udpfd, union mysockaddr *udpaddr,
                         union all_addr *dst_addr, unsigned int dst_iface,
                         struct dns_header *header, size_t plen, time_t now,
                         struct frec *forward, int ad_reqd, int do_bit,
                         int lookup_cache, char *limit,
                         struct in_addr local_addr,
                         struct in_addr local_netmask, int have_psuedoheader)
{
    char *domain = NULL;
    int type = SERV_DO_DNSSEC, norebind = 0;
    union all_addr *addrp = NULL;
    uint64_t flags = 0;
    unsigned int fwd_flags = 0;
    struct server *start = NULL;
    struct server *selected_server = NULL;
    unsigned int fwmark = 0;
    int policy_id = -1;
    char *matched_label = NULL;
    void *hash = hash_questions(header, plen, daemon->namebuff);
#ifdef HAVE_DNSSEC
    int do_dnssec = 0;
#endif
    unsigned int gotname =
        extract_request(header, plen, daemon->namebuff, NULL);
    unsigned char *oph =
        find_pseudoheader(header, plen, NULL, NULL, NULL, NULL);
    (void)do_bit;

    if (header->hb4 & HB4_CD)
        fwd_flags |= FREC_CHECKING_DISABLED;
    if (ad_reqd)
        fwd_flags |= FREC_AD_QUESTION;
    if (oph)
        fwd_flags |= FREC_HAS_PHEADER;
#ifdef HAVE_DNSSEC
    if (do_bit)
        fwd_flags |= FREC_DO_QUESTION;
#endif

    /* may be no servers available. */
    if (forward ||
        (forward = lookup_frec_by_sender(ntohs(header->id), udpaddr, hash))) {
        /* If we didn't get an answer advertising a maximal packet in EDNS,
	 fall back to 1280, which should work everywhere on IPv6.
	 If that generates an answer, it will become the new default
	 for this server */
        forward->flags |= FREC_TEST_PKTSZ;

#ifdef HAVE_DNSSEC
        /* If we've already got an answer to this query, but we're awaiting keys for validation,
	 there's no point retrying the query, retry the key query instead...... */
        if (forward->blocking_query) {
            int fd, is_sign;
            unsigned char *pheader;

            forward->flags &= ~FREC_TEST_PKTSZ;

            while (forward->blocking_query)
                forward = forward->blocking_query;

            blockdata_retrieve(forward->stash, forward->stash_len,
                               (void *)header);
            plen = forward->stash_len;

            forward->flags |= FREC_TEST_PKTSZ;
            if (find_pseudoheader(header, plen, NULL, &pheader, &is_sign,
                                  NULL) &&
                !is_sign)
                PUTSHORT(SAFE_PKTSZ, pheader);

            if (forward->sentto->addr.sa.sa_family == AF_INET)
                log_query(F_NOEXTRA | F_DNSSEC | F_IPV4, "retry",
                          (union all_addr *)&forward->sentto->addr.in.sin_addr,
                          "dnssec");
            else
                log_query(
                    F_NOEXTRA | F_DNSSEC | F_IPV6, "retry",
                    (union all_addr *)&forward->sentto->addr.in6.sin6_addr,
                    "dnssec");

            if (forward->sentto->sfd)
                fd = forward->sentto->sfd->fd;
            else {
                if (forward->sentto->addr.sa.sa_family == AF_INET6)
                    fd = forward->rfd6->fd;
                else
                    fd = forward->rfd4->fd;
            }

            while (retry_send(sendto(fd, (char *)header, plen, 0,
                                     &forward->sentto->addr.sa,
                                     sa_len(&forward->sentto->addr))))
                ;

            return 1;
        }
#endif

        /* retry on existing query, send to all available servers  */
        domain = forward->sentto->domain;
        forward->sentto->failed_queries++;
        if (!option_bool(OPT_ORDER)) {
            forward->forwardall = 1;
            daemon->last_server = NULL;
        }
        type = forward->sentto->flags & SERV_TYPE;
#ifdef HAVE_DNSSEC
        do_dnssec = forward->sentto->flags & SERV_DO_DNSSEC;
#endif

        if (forward->pref)
            selected_server = forward->pref;

        if (forward->pref && !(forward->pref->flags & SERV_FROM_RESOLV)) {
            // lock on preferred server that is not in resolv conf file
            start = forward->pref;
        } else {
            if (!(start = forward->sentto->next))
                start = daemon->servers; /* at end of list, recycle */
        }
        header->id = htons(forward->new_id);
    } else {
        // try l1 cache first
        size_t m = answer_request_with_leveled_cache(header, limit, plen, local_addr,
            local_netmask, now, udpaddr, ad_reqd,
            do_bit, have_psuedoheader, NULL, true);
        if (m > 0 && udpfd != -1) {
            send_from(udpfd,
                      option_bool(OPT_NOWILD) ||
                          option_bool(OPT_CLEVERBIND),
                      (char *)header, m, udpaddr, dst_addr, dst_iface);
            return 0;
        }


        if (gotname)
            flags = search_servers(now, &addrp, gotname, daemon->namebuff,
                                   &type, &domain, &norebind, udpaddr, header,
                                   &selected_server, &fwmark, &policy_id, &matched_label);
        // if (selected_server) {
        //     int port = prettyprint_addr(&selected_server->addr, daemon->addrbuff);
        //     my_syslog(LOG_INFO, "name server address: %s, domain: %s, type:%d, port:%d", daemon->addrbuff,
        //         daemon->namebuff, type, port);
        // }

#ifdef HAVE_DNSSEC
        do_dnssec = type & SERV_DO_DNSSEC;
#endif
        type &= ~SERV_DO_DNSSEC;

        if (!flags && lookup_cache && selected_server) {
            // return answer from cache if available, match cname labels
            size_t m = answer_request_advanced(header, limit, plen, local_addr,
                                      local_netmask, now, udpaddr, ad_reqd,
                                      do_bit, have_psuedoheader, &selected_server->addr);

            if (m > 0 && udpfd != -1) {
                send_from(udpfd,
                          option_bool(OPT_NOWILD) ||
                              option_bool(OPT_CLEVERBIND),
                          (char *)header, m, udpaddr, dst_addr, dst_iface);
                return 0;
            }
        }

        if (daemon->servers && !flags)
            forward = get_new_frec(now, NULL, NULL);
        /* table full - flags == 0, return REFUSED */

        if (forward) {
            if (flags == F_NXDOMAIN)
                forward->flags |= FREC_ACL_BLOCK;
            else if (flags == 0 || flags == F_IPV4 ||
                     flags == F_IPV6)
                forward->flags |= FREC_ACL_ALLOW;
            forward->matched_label = matched_label;
            forward->policy_id = policy_id;
            
            forward->mark = fwmark;
            forward->frec_src.source = *udpaddr;
            forward->frec_src.orig_id = ntohs(header->id);
            forward->frec_src.dest = *dst_addr;
            forward->frec_src.iface = dst_iface;
            forward->frec_src.next = NULL;
            forward->new_id = get_id();
            forward->fd = udpfd;
            memcpy(forward->hash, hash, HASH_SIZE);
            forward->forwardall = 0;
            forward->flags |= fwd_flags;
            if (norebind)
                forward->flags |= FREC_NOREBIND;
            if (header->hb4 & HB4_CD)
                forward->flags |= FREC_CHECKING_DISABLED;
            if (ad_reqd)
                forward->flags |= FREC_AD_QUESTION;
#ifdef HAVE_DNSSEC
            forward->work_counter = DNSSEC_WORK;
            if (do_bit)
                forward->flags |= FREC_DO_QUESTION;
#endif

            header->id = htons(forward->new_id);

            /* In strict_order mode, always try servers in the order 
	     specified in resolv.conf, if a domain is given 
	     always try all the available servers,
	     otherwise, use the one last known to work. */

            if (type == 0) {
                if (option_bool(OPT_ORDER))
                    start = daemon->servers;
                else if (!(start = daemon->last_server) ||
                         daemon->forwardcount++ > FORWARD_TEST ||
                         difftime(now, daemon->forwardtime) > FORWARD_TIME) {
                    start = daemon->servers;
                    forward->forwardall = 1;
                    daemon->forwardcount = 0;
                    daemon->forwardtime = now;
                }
            } else {
                start = daemon->servers;
                if (!option_bool(OPT_ORDER))
                    forward->forwardall = 1;
            }
        }
    }

    /* check for send errors here (no route to host) 
     if we fail to send to all nameservers, send back an error
     packet straight away (helps modem users when offline)  */

    if (!flags && forward) {
        struct server *firstsentto = start;
        int subnet, cacheable, forwarded = 0;
        size_t edns0_len;
        unsigned char *pheader;

        /* If a query is retried, use the log_id for the retry when logging the answer. */
        forward->frec_src.log_id = daemon->log_id;

        plen = add_edns0_config(
            header, plen, ((unsigned char *)header) + PACKETSZ,
            &forward->frec_src.source, now, &subnet, &cacheable);

        if (subnet)
            forward->flags |= FREC_HAS_SUBNET;

        if (!cacheable)
            forward->flags |= FREC_NO_CACHE;

#ifdef HAVE_DNSSEC
        if (option_bool(OPT_DNSSEC_VALID) && do_dnssec) {
            plen =
                add_do_bit(header, plen, ((unsigned char *)header) + PACKETSZ);

            /* For debugging, set Checking Disabled, otherwise, have the upstream check too,
	     this allows it to select auth servers when one is returning bad data. */
            if (option_bool(OPT_DNSSEC_DEBUG))
                header->hb4 |= HB4_CD;
        }
#endif

        if (find_pseudoheader(header, plen, &edns0_len, &pheader, NULL, NULL)) {
            /* If there wasn't a PH before, and there is now, we added it. */
            if (!oph)
                forward->flags |= FREC_ADDED_PHEADER;

            /* If we're sending an EDNS0 with any options, we can't recreate the query from a reply. */
            if (edns0_len > 11)
                forward->flags |= FREC_HAS_EXTRADATA;

            /* Reduce udp size on retransmits. */
            if (forward->flags & FREC_TEST_PKTSZ)
                PUTSHORT(SAFE_PKTSZ, pheader);
        }

        char mac_str[18];
        struct in_addr *ipv4_addr = NULL;
        struct in6_addr *ipv6_addr = NULL;
        char v4_str[INET_ADDRSTRLEN];
        char v6_str[INET6_ADDRSTRLEN];
        memset(v4_str, 0, INET_ADDRSTRLEN);
        memset(v6_str, 0, INET6_ADDRSTRLEN);
        char subdomains[MAX_SUB_DOMAINS][MAX_DOMAIN_LEN];
        size_t subdomain_cnt = 0;

        convert_mac_and_ipv4(udpaddr, now, mac_str, &ipv4_addr, &ipv6_addr,
                             v4_str, v6_str);

        struct label_match_desc *desc =
            get_matched_labels(mac_str, ipv4_addr, v4_str, daemon->namebuff,
                               subdomains, &subdomain_cnt);

        bool try_server_cache = udpfd != -1; // only try server cache if we have a valid udpfd(listen fd)
        while (1) {
            /* only send to servers dealing with our domain.
	     domain may be NULL, in which case server->domain 
	     must be NULL also. */

            int match_type = 0;
            int policy_id = 0;
            unsigned int match_len = 0;
            if (type == (start->flags & SERV_TYPE) &&
                (type != SERV_HAS_DOMAIN ||
                 hostname_isequal(domain, start->domain)) &&
                (selected_server == NULL ||
                 (selected_server->flags & start->flags & SERV_FROM_RESOLV) ||
                 start == selected_server) &&
                !(start->flags & (SERV_LITERAL_ADDRESS | SERV_LOOP)) &&
                per_device_domain_matched(
                    mac_str, start->source_mac_addrs, start->labels, desc,
                    &match_type, &match_len,
                    &policy_id) // mac address is not set or matches the source mac address of this request
            ) {
                //try search cache with domain + server
                if (try_server_cache) { // only try server cache if we have a valid udpfd(listen fd)
                    size_t m = answer_request_advanced(
                        header, limit, plen, local_addr, local_netmask, now,
                        udpaddr, ad_reqd, do_bit, have_psuedoheader, &start->addr);

                    if (m > 0) {
                        //revert id to original
                        header->id = htons(forward->frec_src.orig_id);

                        send_from(udpfd,
                                  option_bool(OPT_NOWILD) ||
                                      option_bool(OPT_CLEVERBIND),
                                  (char *)header, m, udpaddr, dst_addr,
                                  dst_iface);
                        free_frec(forward);
                        free_label_match_desc(desc);

                        return 0; // return 0 here to indicate that we have sent the answer from local cache
                    }

                } else {
                    int fd;

                    /* find server socket to use, may need to get random one. */
                    if (start->sfd)
                        fd = start->sfd->fd;
                    else {
                        if (start->addr.sa.sa_family == AF_INET6) {
                            if (!forward->rfd6 &&
                                !(forward->rfd6 = allocate_rfd(AF_INET6)))
                                break;
                            daemon->rfd_save = forward->rfd6;
                            fd = forward->rfd6->fd;
                        } else {
                            if (!forward->rfd4 &&
                                !(forward->rfd4 = allocate_rfd(AF_INET)))
                                break;
                            daemon->rfd_save = forward->rfd4;
                            fd = forward->rfd4->fd;
                        }

#ifdef HAVE_CONNTRACK
                        /* Copy connection mark of incoming query to outgoing connection. */
                        if (option_bool(OPT_CONNTRACK)) {
                            unsigned int mark;
                            if (get_incoming_mark(&forward->frec_src.source,
                                                  &forward->frec_src.dest, 0,
                                                  &mark))
                                setsockopt(fd, SOL_SOCKET, SO_MARK, &mark,
                                           sizeof(unsigned int));
                        }
#endif
                        if (forward->mark != 0)
                            setsockopt(fd, SOL_SOCKET, SO_MARK, &forward->mark,
                                       sizeof(unsigned int));
                    }

#ifdef HAVE_DNSSEC
                    if (option_bool(OPT_DNSSEC_VALID) &&
                        (forward->flags & FREC_ADDED_PHEADER)) {
                        /* Difficult one here. If our client didn't send EDNS0, we will have set the UDP
		     packet size to 512. But that won't provide space for the RRSIGS in many cases.
		     The RRSIGS will be stripped out before the answer goes back, so the packet should
		     shrink again. So, if we added a do-bit, bump the udp packet size to the value
		     known to be OK for this server. We check returned size after stripping and set
		     the truncated bit if it's still too big. */
                        unsigned char *pheader;
                        int is_sign;
                        if (find_pseudoheader(header, plen, NULL, &pheader,
                                              &is_sign, NULL) &&
                            !is_sign)
                            PUTSHORT(start->edns_pktsz, pheader);
                    }
#endif

                    if (retry_send(sendto(fd, (char *)header, plen, 0,
                                          &start->addr.sa,
                                          sa_len(&start->addr))))
                        continue;

                    if (errno == 0) {
#ifdef HAVE_DUMPFILE
                        dump_packet(DUMP_UP_QUERY, (void *)header, plen, NULL,
                                    &start->addr);
#endif

                        /* Keep info in case we want to re-send this packet */
                        daemon->srv_save = start;
                        daemon->packet_len = plen;

                        if (!gotname)
                            strcpy(daemon->namebuff, "query");
                        if (start->addr.sa.sa_family == AF_INET)
                            log_query(
                                F_SERVER | F_IPV4 | F_FORWARD, daemon->namebuff,
                                (union all_addr *)&start->addr.in.sin_addr,
                                NULL);
                        else
                            log_query(
                                F_SERVER | F_IPV6 | F_FORWARD, daemon->namebuff,
                                (union all_addr *)&start->addr.in6.sin6_addr,
                                NULL);
                        start->queries++;
                        forwarded = 1;
                        forward->sentto = start;
                        if (selected_server)
                            forward->pref = selected_server;
                        else
                            forward->pref = NULL;
                        if (!forward->forwardall)
                            break;
                        forward->forwardall++;
                    }
                }
            }

            if (!(start = start->next))
                start = daemon->servers;

            if (start == firstsentto)
                if (try_server_cache)
                    try_server_cache = false;  // no cache found for all servers, try again without cache
                else
                    break; /* no more servers */
        }

        if (forwarded) {
            free_label_match_desc(desc);
            return 1;
        }

        /* could not send on, prepare to return */
        header->id = htons(forward->frec_src.orig_id);
        free_frec(forward); /* cancel */
        free_label_match_desc(desc);
    }

    /* could not send on, return empty answer or address if known for whole domain */
    if (udpfd != -1) {
        plen = setup_reply(header, plen, addrp, flags, daemon->local_ttl);
        if (oph)
            plen = add_pseudoheader(header, plen,
                                    ((unsigned char *)header) + PACKETSZ,
                                    daemon->edns_pktsz, 0, NULL, 0, do_bit, 0);
        send_from(udpfd, option_bool(OPT_NOWILD) || option_bool(OPT_CLEVERBIND),
                  (char *)header, plen, udpaddr, dst_addr, dst_iface);
    }

    return 0;
}

static size_t process_reply(struct dns_header *header, time_t now,
                            struct server *server, size_t n, int check_rebind,
                            int no_cache, int cache_secure, int bogusanswer,
                            int ad_reqd, int do_bit, int added_pheader,
                            int check_subnet, union mysockaddr *query_source,
                            int policy_id, char *matched_label,
                            uint64_t acl_flags)
{
    unsigned char *pheader, *sizep;
    char **sets = 0;
    int munged = 0, is_sign;
    unsigned int rcode = RCODE(header);
    size_t plen;
    char subdomains[MAX_SUB_DOMAINS][MAX_DOMAIN_LEN];
    size_t subdomain_cnt = 0;
    unsigned int match_len = 0;

    (void)ad_reqd;
    (void)do_bit;
    (void)bogusanswer;

#ifdef HAVE_IPSET
    if (daemon->ipsets && extract_request(header, n, daemon->namebuff, NULL)) {
        /* Similar algorithm to search_servers. */
        struct ipsets *ipset_pos;
        unsigned int namelen = strlen(daemon->namebuff);
        int num_of_changed_sets = 0;
        subdomain_cnt =
            get_subdomains(daemon->namebuff, subdomains, MAX_SUB_DOMAINS);

        for (ipset_pos = daemon->ipsets; ipset_pos;
             ipset_pos = ipset_pos->next) {
            unsigned int domainlen = strlen(ipset_pos->domain);
            int use_redis = ipset_pos->use_redis;
            char *matchstart = daemon->namebuff + namelen - domainlen;
            struct label_t *labels = ipset_pos->labels;
            bool matched = (labels == NULL ? true : false);
            while (labels) {
                if (matched_label && strcmp(labels->name, matched_label) == 0) {
                    if (labels->negation) {
                        matched = false;
                    } else {
                        matched = true;
                    }
                    break;
                }
                labels = labels->next;
            }
            if (!matched) {
                continue;
            }
            if ((use_redis == 0 && namelen >= domainlen &&
                 hostname_isequal(matchstart, ipset_pos->domain) &&
                 (domainlen == 0 || namelen == domainlen ||
                  *(matchstart - 1) == '.')) ||
                (use_redis == 1 &&
                 subdomain_redis_set_match(subdomains, subdomain_cnt,
                                           ipset_pos->domain, &match_len))) {
                if (!sets) {
                    sets = whine_malloc(
                        sizeof(char *) *
                        6); // hard limit, add ip addresses to at most 5 ipsets
                    memset(sets, 0, sizeof(char *) * 6);
                }
                for (size_t i = 0;
                     *(ipset_pos->sets + i) != NULL && num_of_changed_sets < 6;
                     i++) {
                    *(sets + num_of_changed_sets) = *(ipset_pos->sets + i);
                    num_of_changed_sets++;
                }
            }
        }
    }
#endif

    if ((pheader =
             find_pseudoheader(header, n, &plen, &sizep, &is_sign, NULL))) {
        /* Get extended RCODE. */
        rcode |= sizep[2] << 4;

        if (check_subnet &&
            !check_source(header, plen, pheader, query_source)) {
            my_syslog(LOG_WARNING,
                      _("discarding DNS reply: subnet option mismatch"));
            return 0;
        }

        if (!is_sign) {
            if (added_pheader) {
                /* client didn't send EDNS0, we added one, strip it off before returning answer. */
                n = rrfilter(header, n, 0);
                pheader = NULL;
            } else {
                unsigned short udpsz;

                /* If upstream is advertising a larger UDP packet size
		 than we allow, trim it so that we don't get overlarge
		 requests for the client. We can't do this for signed packets. */
                GETSHORT(udpsz, sizep);
                if (udpsz > daemon->edns_pktsz) {
                    sizep -= 2;
                    PUTSHORT(daemon->edns_pktsz, sizep);
                }

#ifdef HAVE_DNSSEC
                /* If the client didn't set the do bit, but we did, reset it. */
                if (option_bool(OPT_DNSSEC_VALID) && !do_bit) {
                    unsigned short flags;
                    sizep += 2; /* skip RCODE */
                    GETSHORT(flags, sizep);
                    flags &= ~0x8000;
                    sizep -= 2;
                    PUTSHORT(flags, sizep);
                }
#endif
            }
        }
    }

    /* RFC 4035 sect 4.6 para 3 */
    if (!is_sign && !option_bool(OPT_DNSSEC_PROXY))
        header->hb4 &= ~HB4_AD;

    if (OPCODE(header) != QUERY)
        return resize_packet(header, n, pheader, plen);

    if (rcode != NOERROR && rcode != NXDOMAIN) {
        union all_addr a;
        a.log.rcode = rcode;
        log_query(F_UPSTREAM | F_RCODE, "error", &a, NULL);

        return resize_packet(header, n, pheader, plen);
    }

    /* Complain loudly if the upstream server is non-recursive. */
    if (!(header->hb4 & HB4_RA) && rcode == NOERROR && server &&
        !(server->flags & SERV_WARNED_RECURSIVE)) {
        (void)prettyprint_addr(&server->addr, daemon->namebuff);
        my_syslog(LOG_WARNING,
                  _("nameserver %s refused to do a recursive query"),
                  daemon->namebuff);
        if (!option_bool(OPT_LOG))
            server->flags |= SERV_WARNED_RECURSIVE;
    }

    if (daemon->bogus_addr && rcode != NXDOMAIN &&
        check_for_bogus_wildcard(
            header, n, daemon->namebuff, daemon->bogus_addr, now, &server->addr,
            query_source, policy_id, matched_label, acl_flags)) {
        munged = 1;
        SET_RCODE(header, NXDOMAIN);
        header->hb3 &= ~HB3_AA;
        cache_secure = 0;
    } else {
        int doctored = 0;

        if (rcode == NXDOMAIN &&
            extract_request(header, n, daemon->namebuff, NULL) &&
            check_for_local_domain(daemon->namebuff, now)) {
            /* if we forwarded a query for a locally known name (because it was for 
	     an unknown type) and the answer is NXDOMAIN, convert that to NODATA,
	     since we know that the domain exists, even if upstream doesn't */
            munged = 1;
            header->hb3 |= HB3_AA;
            SET_RCODE(header, NOERROR);
            cache_secure = 0;
        }

        if (extract_addresses_wrapper(header, n, daemon->namebuff, now, sets, is_sign,
                              check_rebind, no_cache, cache_secure, &doctored,
                              &server->addr, query_source, policy_id, matched_label, acl_flags)) {
            my_syslog(LOG_WARNING, _("possible DNS-rebind attack detected: %s"),
                      daemon->namebuff);
            munged = 1;
            cache_secure = 0;
        }

        if (sets)
            free(sets);

        if (doctored)
            cache_secure = 0;
    }

#ifdef HAVE_DNSSEC
    if (bogusanswer && !(header->hb4 & HB4_CD) &&
        !option_bool(OPT_DNSSEC_DEBUG)) {
        /* Bogus reply, turn into SERVFAIL */
        SET_RCODE(header, SERVFAIL);
        munged = 1;
    }

    if (option_bool(OPT_DNSSEC_VALID)) {
        header->hb4 &= ~HB4_AD;

        if (!(header->hb4 & HB4_CD) && ad_reqd && cache_secure)
            header->hb4 |= HB4_AD;

        /* If the requestor didn't set the DO bit, don't return DNSSEC info. */
        if (!do_bit)
            n = rrfilter(header, n, 1);
    }
#endif

    /* do this after extract_addresses. Ensure NODATA reply and remove
     nameserver info. */

    if (munged) {
        header->ancount = htons(0);
        header->nscount = htons(0);
        header->arcount = htons(0);
        header->hb3 &= ~HB3_TC;
    }

    /* the bogus-nxdomain stuff, doctor and NXDOMAIN->NODATA munging can all elide
     sections of the packet. Find the new length here and put back pseudoheader
     if it was removed. */
    return resize_packet(header, n, pheader, plen);
}

/* sets new last_server */
void reply_query(int fd, int family, time_t now)
{
    /* packet from peer server, extract data for cache, and send to
     original requester */
    struct dns_header *header;
    union mysockaddr serveraddr;
    struct frec *forward;
    socklen_t addrlen = sizeof(serveraddr);
    ssize_t n = recvfrom(fd, daemon->packet, daemon->packet_buff_sz, 0,
                         &serveraddr.sa, &addrlen);
    size_t nn;
    struct server *server;
    void *hash;

    /* packet buffer overwritten */
    daemon->srv_save = NULL;

    /* Determine the address of the server replying  so that we can mark that as good */
    if ((serveraddr.sa.sa_family = family) == AF_INET6)
        serveraddr.in6.sin6_flowinfo = 0;

    header = (struct dns_header *)daemon->packet;

    if (n < (int)sizeof(struct dns_header) || !(header->hb3 & HB3_QR))
        return;

    /* spoof check: answer must come from known server, */
    for (server = daemon->servers; server; server = server->next)
        if (!(server->flags & (SERV_LITERAL_ADDRESS | SERV_NO_ADDR)) &&
            sockaddr_isequal(&server->addr, &serveraddr))
            break;

    if (!server)
        return;

    /* If sufficient time has elapsed, try and expand UDP buffer size again. */
    if (difftime(now, server->pktsz_reduced) > UDP_TEST_TIME)
        server->edns_pktsz = daemon->edns_pktsz;

    hash = hash_questions(header, n, daemon->namebuff);

    if (!(forward = lookup_frec(ntohs(header->id), fd, family, hash)))
        return;

#ifdef HAVE_DUMPFILE
    dump_packet((forward->flags & (FREC_DNSKEY_QUERY | FREC_DS_QUERY))
                    ? DUMP_SEC_REPLY
                    : DUMP_UP_REPLY,
                (void *)header, n, &serveraddr, NULL);
#endif

    /* log_query gets called indirectly all over the place, so 
     pass these in global variables - sorry. */
    daemon->log_display_id = forward->frec_src.log_id;
    daemon->log_source_addr = &forward->frec_src.source;

    if (daemon->ignore_addr && RCODE(header) == NOERROR &&
        check_for_ignored_address(header, n, daemon->ignore_addr))
        return;

    /* Note: if we send extra options in the EDNS0 header, we can't recreate
     the query from the reply. */
    if ((option_bool(OPT_DEBUG) || option_bool(OPT_LOG)) && (RCODE(header) == NOERROR || RCODE(header) == NXDOMAIN)) {
        double time_used = difftime(now, forward->time);
        if (time_used > 1) {
            (void)prettyprint_addr(&forward->sentto->addr, daemon->addrbuff);
            extract_request(header, n, daemon->namebuff, NULL);
            my_syslog(LOG_WARNING,
                      _("[QTime DBG] Nameserver:%s reply took too long: %lf seconds, "
                        "qname: %s"),
                      daemon->addrbuff, time_used, daemon->namebuff);
        }
    }
    if ((RCODE(header) == REFUSED || RCODE(header) == SERVFAIL) &&
        forward->forwardall == 0 && !(forward->flags & FREC_HAS_EXTRADATA) &&
        !forward
             ->pref) // do not attempt to send to another server if frec has preferred server
    /* for broken servers, attempt to send to another one. */
    {
        unsigned char *pheader;
        size_t plen;
        int is_sign;

#ifdef HAVE_DNSSEC
        if (forward->flags & (FREC_DNSKEY_QUERY | FREC_DS_QUERY)) {
            struct server *start;

            blockdata_retrieve(forward->stash, forward->stash_len,
                               (void *)header);
            plen = forward->stash_len;

            forward->forwardall = 2; /* only retry once */
            start = forward->sentto;

            /* for non-domain specific servers, see if we can find another to try. */
            if ((forward->sentto->flags & SERV_TYPE) == 0)
                while (1) {
                    if (!(start = start->next))
                        start = daemon->servers;
                    if (start == forward->sentto)
                        break;

                    if ((start->flags & SERV_TYPE) == 0 &&
                        (start->flags & SERV_DO_DNSSEC))
                        break;
                }

            fd = -1;

            if (start->sfd)
                fd = start->sfd->fd;
            else {
                if (start->addr.sa.sa_family == AF_INET6) {
                    /* may have changed family */
                    if (forward->rfd6 ||
                        (forward->rfd6 = allocate_rfd(AF_INET6)))
                        fd = forward->rfd6->fd;
                } else {
                    /* may have changed family */
                    if (forward->rfd4 ||
                        (forward->rfd4 = allocate_rfd(AF_INET)))
                        fd = forward->rfd4->fd;
                }
            }

            /* Can't get socket. */
            if (fd == -1)
                return;

#ifdef HAVE_DUMPFILE
            dump_packet(DUMP_SEC_QUERY, (void *)header, (size_t)plen, NULL,
                        &start->addr);
#endif

            while (retry_send(sendto(fd, (char *)header, plen, 0,
                                     &start->addr.sa, sa_len(&start->addr))))
                ;

            if (start->addr.sa.sa_family == AF_INET)
                log_query(F_NOEXTRA | F_DNSSEC | F_IPV4, "retry",
                          (union all_addr *)&start->addr.in.sin_addr, "dnssec");
            else
                log_query(F_NOEXTRA | F_DNSSEC | F_IPV6, "retry",
                          (union all_addr *)&start->addr.in6.sin6_addr,
                          "dnssec");

            return;
        }
#endif

        /* In strict order mode, there must be a server later in the chain
	 left to send to, otherwise without the forwardall mechanism,
	 code further on will cycle around the list forwever if they
	 all return REFUSED. Note that server is always non-NULL before 
	 this executes. */
        if (option_bool(OPT_ORDER))
            for (server = forward->sentto->next; server; server = server->next)
                if (!(server->flags &
                      (SERV_LITERAL_ADDRESS | SERV_HAS_DOMAIN |
                       SERV_FOR_NODOTS | SERV_NO_ADDR | SERV_LOOP)))
                    break;

        /* recreate query from reply */
        pheader =
            find_pseudoheader(header, (size_t)n, &plen, NULL, &is_sign, NULL);
        if (!is_sign && server) {
            header->ancount = htons(0);
            header->nscount = htons(0);
            header->arcount = htons(0);
            if ((nn = resize_packet(header, (size_t)n, pheader, plen))) {
                header->hb3 &= ~(HB3_QR | HB3_AA | HB3_TC);
                header->hb4 &= ~(HB4_RA | HB4_RCODE | HB4_CD | HB4_AD);
                if (forward->flags & FREC_CHECKING_DISABLED)
                    header->hb4 |= HB4_CD;
                if (forward->flags & FREC_AD_QUESTION)
                    header->hb4 |= HB4_AD;
                if (forward->flags & FREC_DO_QUESTION)
                    add_do_bit(header, nn, (unsigned char *)pheader + plen);
                struct in_addr netmask, dst_addr_4;
                forward_query(-1, NULL, NULL, 0, header, nn, now, forward,
                              forward->flags & FREC_AD_QUESTION,
                              forward->flags & FREC_DO_QUESTION, 0, 0,
                              dst_addr_4, netmask, 0);
                return;
            }
        }
    }

    server = forward->sentto;
    if ((forward->sentto->flags & SERV_TYPE) == 0) {
        if (RCODE(header) == REFUSED)
            server = NULL;
        else {
            struct server *last_server;

            /* find good server by address if possible, otherwise assume the last one we sent to */
            for (last_server = daemon->servers; last_server;
                 last_server = last_server->next)
                if (!(last_server->flags &
                      (SERV_LITERAL_ADDRESS | SERV_HAS_DOMAIN |
                       SERV_FOR_NODOTS | SERV_NO_ADDR)) &&
                    sockaddr_isequal(&last_server->addr, &serveraddr)) {
                    server = last_server;
                    break;
                }
        }
        if (!option_bool(OPT_ALL_SERVERS))
            daemon->last_server = server;
    }

    /* We tried resending to this server with a smaller maximum size and got an answer.
     Make that permanent. To avoid reduxing the packet size for a single dropped packet,
     only do this when we get a truncated answer, or one larger than the safe size. */
    if (forward->sentto->edns_pktsz > SAFE_PKTSZ &&
        (forward->flags & FREC_TEST_PKTSZ) &&
        ((header->hb3 & HB3_TC) || n >= SAFE_PKTSZ)) {
        forward->sentto->edns_pktsz = SAFE_PKTSZ;
        forward->sentto->pktsz_reduced = now;
        (void)prettyprint_addr(&forward->sentto->addr, daemon->addrbuff);
        my_syslog(LOG_WARNING,
                  _("reducing DNS packet size for nameserver %s to %d"),
                  daemon->addrbuff, SAFE_PKTSZ);
    }

    /* If the answer is an error, keep the forward record in place in case
     we get a good reply from another server. Kill it when we've
     had replies from all to avoid filling the forwarding table when
     everything is broken */
    if (forward->forwardall == 0 || --forward->forwardall == 1 ||
        RCODE(header) != REFUSED) {
        int check_rebind = 0, no_cache_dnssec = 0, cache_secure = 0,
            bogusanswer = 0;

        if (option_bool(OPT_NO_REBIND))
            check_rebind = !(forward->flags & FREC_NOREBIND);

        /*   Don't cache replies where DNSSEC validation was turned off, either
	   the upstream server told us so, or the original query specified it.  */
        if ((header->hb4 & HB4_CD) || (forward->flags & FREC_CHECKING_DISABLED))
            no_cache_dnssec = 1;

#ifdef HAVE_DNSSEC
        if ((forward->sentto->flags & SERV_DO_DNSSEC) &&
            option_bool(OPT_DNSSEC_VALID) &&
            !(forward->flags & FREC_CHECKING_DISABLED)) {
            int status = 0;

            /* We've had a reply already, which we're validating. Ignore this duplicate */
            if (forward->blocking_query)
                return;

            /* Truncated answer can't be validated.
	      If this is an answer to a DNSSEC-generated query, we still
	      need to get the client to retry over TCP, so return
	      an answer with the TC bit set, even if the actual answer fits.
	   */
            if (header->hb3 & HB3_TC)
                status = STAT_TRUNCATED;

            while (1) {
                /* As soon as anything returns BOGUS, we stop and unwind, to do otherwise
		 would invite infinite loops, since the answers to DNSKEY and DS queries
		 will not be cached, so they'll be repeated. */
                if (status != STAT_BOGUS && status != STAT_TRUNCATED &&
                    status != STAT_ABANDONED) {
                    if (forward->flags & FREC_DNSKEY_QUERY)
                        status = dnssec_validate_by_ds(
                            now, header, n, daemon->namebuff, daemon->keyname,
                            forward->class);
                    else if (forward->flags & FREC_DS_QUERY)
                        status =
                            dnssec_validate_ds(now, header, n, daemon->namebuff,
                                               daemon->keyname, forward->class);
                    else
                        status = dnssec_validate_reply(
                            now, header, n, daemon->namebuff, daemon->keyname,
                            &forward->class,
                            !option_bool(OPT_DNSSEC_IGN_NS) &&
                                (forward->sentto->flags & SERV_DO_DNSSEC),
                            NULL, NULL, NULL);
#ifdef HAVE_DUMPFILE
                    if (status == STAT_BOGUS)
                        dump_packet((forward->flags &
                                     (FREC_DNSKEY_QUERY | FREC_DS_QUERY))
                                        ? DUMP_SEC_BOGUS
                                        : DUMP_BOGUS,
                                    header, (size_t)n, &serveraddr, NULL);
#endif
                }

                /* Can't validate, as we're missing key data. Put this
		 answer aside, whilst we get that. */
                if (status == STAT_NEED_DS || status == STAT_NEED_KEY) {
                    struct frec *new, *orig;

                    /* Free any saved query */
                    if (forward->stash)
                        blockdata_free(g_block_cache, forward->stash);

                    /* Now save reply pending receipt of key data */
                    if (!(forward->stash = blockdata_alloc(g_block_cache, (char *)header, n)))
                        return;
                    forward->stash_len = n;

                    /* Find the original query that started it all.... */
                    for (orig = forward; orig->dependent;
                         orig = orig->dependent)
                        ;

                    /* Make sure we don't expire and free the orig frec during the
		     allocation of a new one. */
                    if (--orig->work_counter == 0 ||
                        !(new = get_new_frec(now, NULL, orig)))
                        status = STAT_ABANDONED;
                    else {
                        int querytype, fd, type = SERV_DO_DNSSEC;
                        struct frec *next = new->next;
                        char *domain;
                        struct server *selected_server = NULL;
                        unsigned int fwmark = 0;

                        *new = *forward; /* copy everything, then overwrite */
                        new->next = next;
                        new->blocking_query = NULL;

                        /* Find server to forward to. This will normally be the 
			 same as for the original query, but may be another if
			 servers for domains are involved. */
                        if (search_servers(now, NULL, F_DNSSECOK,
                                           daemon->keyname, &type, &domain,
                                           NULL, NULL, NULL, &selected_server,
                                           &fwmark) == 0) {
                            struct server *start, *new_server = NULL;
                            start = server = forward->sentto;

                            while (1) {
                                if (type == (start->flags &
                                             (SERV_TYPE | SERV_DO_DNSSEC)) &&
                                    ((type & SERV_TYPE) != SERV_HAS_DOMAIN ||
                                     hostname_isequal(domain, start->domain)) &&
                                    !(start->flags &
                                      (SERV_LITERAL_ADDRESS | SERV_LOOP))) {
                                    new_server = start;
                                    if (server == start) {
                                        new_server = NULL;
                                        break;
                                    }
                                }

                                if (!(start = start->next))
                                    start = daemon->servers;
                                if (start == server)
                                    break;
                            }

                            if (new_server)
                                server = new_server;
                        }

                        new->sentto = server;
                        new->rfd4 = NULL;
                        new->rfd6 = NULL;
                        new->frec_src.next = NULL;
                        new->flags &= ~(FREC_DNSKEY_QUERY | FREC_DS_QUERY |
                                        FREC_HAS_EXTRADATA);
                        new->forwardall = 0;

                        new->dependent =
                            forward; /* to find query awaiting new one. */
                        forward->blocking_query =
                            new; /* for garbage cleaning */
                        /* validate routines leave name of required record in daemon->keyname */
                        if (status == STAT_NEED_KEY) {
                            new->flags |= FREC_DNSKEY_QUERY;
                            querytype = T_DNSKEY;
                        } else {
                            new->flags |= FREC_DS_QUERY;
                            querytype = T_DS;
                        }

                        nn = dnssec_generate_query(
                            header,
                            ((unsigned char *)header) + server->edns_pktsz,
                            daemon->keyname, forward->class, querytype,
                            server->edns_pktsz);

                        if (server->addr.sa.sa_family == AF_INET)
                            log_query(
                                F_NOEXTRA | F_DNSSEC | F_IPV4, daemon->keyname,
                                (union all_addr *)&(server->addr.in.sin_addr),
                                querystr("dnssec-query", querytype));
                        else
                            log_query(
                                F_NOEXTRA | F_DNSSEC | F_IPV6, daemon->keyname,
                                (union all_addr *)&(server->addr.in6.sin6_addr),
                                querystr("dnssec-query", querytype));

                        memcpy(new->hash,
                               hash_questions(header, nn, daemon->namebuff),
                               HASH_SIZE);
                        new->new_id = get_id();
                        header->id = htons(new->new_id);
                        /* Save query for retransmission */
                        new->stash = blockdata_alloc(g_block_cache, (char *)header, nn);
                        new->stash_len = nn;

                        /* Don't resend this. */
                        daemon->srv_save = NULL;

                        if (server->sfd)
                            fd = server->sfd->fd;
                        else {
                            fd = -1;
                            if (server->addr.sa.sa_family == AF_INET6) {
                                if (new->rfd6 ||
                                    (new->rfd6 = allocate_rfd(AF_INET6)))
                                    fd = new->rfd6->fd;
                            } else {
                                if (new->rfd4 ||
                                    (new->rfd4 = allocate_rfd(AF_INET)))
                                    fd = new->rfd4->fd;
                            }
                        }

                        if (fd != -1) {
#ifdef HAVE_CONNTRACK
                            /* Copy connection mark of incoming query to outgoing connection. */
                            if (option_bool(OPT_CONNTRACK)) {
                                unsigned int mark;
                                if (get_incoming_mark(&orig->frec_src.source,
                                                      &orig->frec_src.dest, 0,
                                                      &mark))
                                    setsockopt(fd, SOL_SOCKET, SO_MARK, &mark,
                                               sizeof(unsigned int));
                            }
#endif
                            if (orig->mark != 0) {
                                setsockopt(fd, SOL_SOCKET, SO_MARK, &orig->mark,
                                           sizeof(unsigned int));
                            }

#ifdef HAVE_DUMPFILE
                            dump_packet(DUMP_SEC_QUERY, (void *)header,
                                        (size_t)nn, NULL, &server->addr);
#endif

                            while (retry_send(sendto(fd, (char *)header, nn, 0,
                                                     &server->addr.sa,
                                                     sa_len(&server->addr))))
                                ;
                            server->queries++;
                        }
                    }
                    return;
                }

                /* Validated original answer, all done. */
                if (!forward->dependent)
                    break;

                /* validated subsidiary query, (and cached result)
		 pop that and return to the previous query we were working on. */
                struct frec *prev = forward->dependent;
                free_frec(forward);
                forward = prev;
                forward->blocking_query = NULL; /* already gone */
                blockdata_retrieve(forward->stash, forward->stash_len,
                                   (void *)header);
                n = forward->stash_len;
            }

            no_cache_dnssec = 0;

            if (status == STAT_TRUNCATED)
                header->hb3 |= HB3_TC;
            else {
                char *result, *domain = "result";

                if (status == STAT_ABANDONED) {
                    result = "ABANDONED";
                    status = STAT_BOGUS;
                } else
                    result = (status == STAT_SECURE
                                  ? "SECURE"
                                  : (status == STAT_INSECURE ? "INSECURE"
                                                             : "BOGUS"));

                if (status == STAT_BOGUS &&
                    extract_request(header, n, daemon->namebuff, NULL))
                    domain = daemon->namebuff;

                log_query(F_SECSTAT, domain, NULL, result);
            }

            if (status == STAT_SECURE)
                cache_secure = 1;
            else if (status == STAT_BOGUS) {
                no_cache_dnssec = 1;
                bogusanswer = 1;
            }
        }

#endif

        /* restore CD bit to the value in the query */
        if (forward->flags & FREC_CHECKING_DISABLED)
            header->hb4 |= HB4_CD;
        else
            header->hb4 &= ~HB4_CD;

        /* Never cache answers which are contingent on the source or MAC address EDSN0 option,
	 since the cache is ignorant of such things. */
        if (forward->flags & FREC_NO_CACHE)
            no_cache_dnssec = 1;

        uint64_t acl_flags = 0;
        acl_flags |= forward->flags & FREC_ACL_ALLOW ? F_ACL_ALLOW : 0;
        acl_flags |= forward->flags & FREC_ACL_BLOCK ? F_ACL_BLOCK : 0;

        if ((nn = process_reply(header, now, forward->sentto, (size_t)n,
                                check_rebind, no_cache_dnssec, cache_secure,
                                bogusanswer, forward->flags & FREC_AD_QUESTION,
                                forward->flags & FREC_DO_QUESTION,
                                forward->flags & FREC_ADDED_PHEADER,
                                forward->flags & FREC_HAS_SUBNET,
                                &forward->frec_src.source, forward->policy_id, forward->matched_label, acl_flags))) {
            struct frec_src *src;

            header->id = htons(forward->frec_src.orig_id);
            header->hb4 |= HB4_RA; /* recursion if available */
#ifdef HAVE_DNSSEC
            /* We added an EDNSO header for the purpose of getting DNSSEC RRs, and set the value of the UDP payload size
	     greater than the no-EDNS0-implied 512 to have space for the RRSIGS. If, having stripped them and the EDNS0
             header, the answer is still bigger than 512, truncate it and mark it so. The client then retries with TCP. */
            if (option_bool(OPT_DNSSEC_VALID) &&
                (forward->flags & FREC_ADDED_PHEADER) && (nn > PACKETSZ)) {
                header->ancount = htons(0);
                header->nscount = htons(0);
                header->arcount = htons(0);
                header->hb3 |= HB3_TC;
                nn = resize_packet(header, nn, NULL, 0);
            }
#endif

            for (src = &forward->frec_src; src; src = src->next) {
                header->id = htons(src->orig_id);

#ifdef HAVE_DUMPFILE
                dump_packet(DUMP_REPLY, daemon->packet, (size_t)nn, NULL,
                            &src->source);
#endif

                send_from(
                    forward->fd,
                    option_bool(OPT_NOWILD) || option_bool(OPT_CLEVERBIND),
                    daemon->packet, nn, &src->source, &src->dest, src->iface);

                if (option_bool(OPT_EXTRALOG) && src != &forward->frec_src) {
                    daemon->log_display_id = src->log_id;
                    daemon->log_source_addr = &src->source;
                    log_query(F_UPSTREAM, "query", NULL, "duplicate");
                }
            }
        }

        free_frec(forward); /* cancel */
    }
}

void receive_query(struct listener *listen, time_t now)
{
    struct dns_header *header = (struct dns_header *)daemon->packet;
    union mysockaddr source_addr;
    unsigned char *pheader;
    unsigned short type, udp_size = PACKETSZ; /* default if no EDNS0 */
    union all_addr dst_addr;
    struct in_addr netmask, dst_addr_4;
    size_t m;
    ssize_t n;
    int if_index = 0, auth_dns = 0, do_bit = 0, have_pseudoheader = 0;
#ifdef HAVE_AUTH
    int local_auth = 0;
#endif
    struct iovec iov[1];
    struct msghdr msg;
    struct cmsghdr *cmptr;
    union {
        struct cmsghdr align; /* this ensures alignment */
        char control6[CMSG_SPACE(sizeof(struct in6_pktinfo))];
#if defined(HAVE_LINUX_NETWORK)
        char control[CMSG_SPACE(sizeof(struct in_pktinfo))];
#elif defined(IP_RECVDSTADDR) && defined(HAVE_SOLARIS_NETWORK)
        char control[CMSG_SPACE(sizeof(struct in_addr)) +
                     CMSG_SPACE(sizeof(unsigned int))];
#elif defined(IP_RECVDSTADDR)
        char control[CMSG_SPACE(sizeof(struct in_addr)) +
                     CMSG_SPACE(sizeof(struct sockaddr_dl))];
#endif
    } control_u;
    int family = listen->addr.sa.sa_family;
    /* Can always get recvd interface for IPv6 */
    int check_dst = !option_bool(OPT_NOWILD) || family == AF_INET6;

    /* packet buffer overwritten */
    daemon->srv_save = NULL;

    dst_addr_4.s_addr = dst_addr.addr4.s_addr = 0;
    netmask.s_addr = 0;

    if (option_bool(OPT_NOWILD) && listen->iface) {
        auth_dns = listen->iface->dns_auth;

        if (family == AF_INET) {
            dst_addr_4 = dst_addr.addr4 = listen->iface->addr.in.sin_addr;
            netmask = listen->iface->netmask;
        }
    }

    iov[0].iov_base = daemon->packet;
    iov[0].iov_len = daemon->edns_pktsz;

    msg.msg_control = control_u.control;
    msg.msg_controllen = sizeof(control_u);
    msg.msg_flags = 0;
    msg.msg_name = &source_addr;
    msg.msg_namelen = sizeof(source_addr);
    msg.msg_iov = iov;
    msg.msg_iovlen = 1;

    if ((n = recvmsg(listen->fd, &msg, 0)) == -1)
        return;

    if (n < (int)sizeof(struct dns_header) || (msg.msg_flags & MSG_TRUNC) ||
        (header->hb3 & HB3_QR))
        return;

    /* Clear buffer beyond request to avoid risk of
     information disclosure. */
    memset(daemon->packet + n, 0, daemon->edns_pktsz - n);

    source_addr.sa.sa_family = family;

    if (family == AF_INET) {
        /* Source-port == 0 is an error, we can't send back to that. 
	  http://www.ietf.org/mail-archive/web/dnsop/current/msg11441.html */
        if (source_addr.in.sin_port == 0)
            return;
    } else {
        /* Source-port == 0 is an error, we can't send back to that. */
        if (source_addr.in6.sin6_port == 0)
            return;
        source_addr.in6.sin6_flowinfo = 0;
    }

    /* We can be configured to only accept queries from at-most-one-hop-away addresses. */
    if (option_bool(OPT_LOCAL_SERVICE)) {
        struct addrlist *addr;

        if (family == AF_INET6) {
            for (addr = daemon->interface_addrs; addr; addr = addr->next)
                if ((addr->flags & ADDRLIST_IPV6) &&
                    is_same_net6(&addr->addr.addr6, &source_addr.in6.sin6_addr,
                                 addr->prefixlen))
                    break;
        } else {
            struct in_addr netmask;
            for (addr = daemon->interface_addrs; addr; addr = addr->next) {
                netmask.s_addr = htonl(~(in_addr_t)0 << (32 - addr->prefixlen));
                if (!(addr->flags & ADDRLIST_IPV6) &&
                    is_same_net(addr->addr.addr4, source_addr.in.sin_addr,
                                netmask))
                    break;
            }
        }
        if (!addr) {
            static int warned = 0;
            if (!warned) {
                my_syslog(LOG_WARNING,
                          _("Ignoring query from non-local network"));
                warned = 1;
            }
            return;
        }
    }

    if (check_dst) {
        struct ifreq ifr;

        if (msg.msg_controllen < sizeof(struct cmsghdr))
            return;

#if defined(HAVE_LINUX_NETWORK)
        if (family == AF_INET)
            for (cmptr = CMSG_FIRSTHDR(&msg); cmptr;
                 cmptr = CMSG_NXTHDR(&msg, cmptr))
                if (cmptr->cmsg_level == IPPROTO_IP &&
                    cmptr->cmsg_type == IP_PKTINFO) {
                    union {
                        unsigned char *c;
                        struct in_pktinfo *p;
                    } p;
                    p.c = CMSG_DATA(cmptr);
                    dst_addr_4 = dst_addr.addr4 = p.p->ipi_spec_dst;
                    if_index = p.p->ipi_ifindex;
                }
#elif defined(IP_RECVDSTADDR) && defined(IP_RECVIF)
        if (family == AF_INET) {
            for (cmptr = CMSG_FIRSTHDR(&msg); cmptr;
                 cmptr = CMSG_NXTHDR(&msg, cmptr)) {
                union {
                    unsigned char *c;
                    unsigned int *i;
                    struct in_addr *a;
#ifndef HAVE_SOLARIS_NETWORK
                    struct sockaddr_dl *s;
#endif
                } p;
                p.c = CMSG_DATA(cmptr);
                if (cmptr->cmsg_level == IPPROTO_IP &&
                    cmptr->cmsg_type == IP_RECVDSTADDR)
                    dst_addr_4 = dst_addr.addr4 = *(p.a);
                else if (cmptr->cmsg_level == IPPROTO_IP &&
                         cmptr->cmsg_type == IP_RECVIF)
#ifdef HAVE_SOLARIS_NETWORK
                    if_index = *(p.i);
#else
                    if_index = p.s->sdl_index;
#endif
            }
        }
#endif

        if (family == AF_INET6) {
            for (cmptr = CMSG_FIRSTHDR(&msg); cmptr;
                 cmptr = CMSG_NXTHDR(&msg, cmptr))
                if (cmptr->cmsg_level == IPPROTO_IPV6 &&
                    cmptr->cmsg_type == daemon->v6pktinfo) {
                    union {
                        unsigned char *c;
                        struct in6_pktinfo *p;
                    } p;
                    p.c = CMSG_DATA(cmptr);

                    dst_addr.addr6 = p.p->ipi6_addr;
                    if_index = p.p->ipi6_ifindex;
                }
        }

        /* enforce available interface configuration */

        if (!indextoname(listen->fd, if_index, ifr.ifr_name))
            return;

        if (!iface_check(family, &dst_addr, ifr.ifr_name, &auth_dns)) {
            if (!option_bool(OPT_CLEVERBIND))
                enumerate_interfaces(0);
            if (!loopback_exception(listen->fd, family, &dst_addr,
                                    ifr.ifr_name) &&
                !label_exception(if_index, family, &dst_addr))
                return;
        }

        if (family == AF_INET && option_bool(OPT_LOCALISE)) {
            struct irec *iface;

            /* get the netmask of the interface which has the address we were sent to.
	     This is no necessarily the interface we arrived on. */

            for (iface = daemon->interfaces; iface; iface = iface->next)
                if (iface->addr.sa.sa_family == AF_INET &&
                    iface->addr.in.sin_addr.s_addr == dst_addr_4.s_addr)
                    break;

            /* interface may be new */
            if (!iface && !option_bool(OPT_CLEVERBIND))
                enumerate_interfaces(0);

            for (iface = daemon->interfaces; iface; iface = iface->next)
                if (iface->addr.sa.sa_family == AF_INET &&
                    iface->addr.in.sin_addr.s_addr == dst_addr_4.s_addr)
                    break;

            /* If we failed, abandon localisation */
            if (iface)
                netmask = iface->netmask;
            else
                dst_addr_4.s_addr = 0;
        }
    }

    /* log_query gets called indirectly all over the place, so 
     pass these in global variables - sorry. */
    daemon->log_display_id = ++daemon->log_id;
    daemon->log_source_addr = &source_addr;

#ifdef HAVE_DUMPFILE
    dump_packet(DUMP_QUERY, daemon->packet, (size_t)n, &source_addr, NULL);
#endif

    if (extract_request(header, (size_t)n, daemon->namebuff, &type)) {
#ifdef HAVE_AUTH
        struct auth_zone *zone;
#endif
        char *types = querystr(auth_dns ? "auth" : "query", type);

        if (family == AF_INET)
            log_query(F_QUERY | F_IPV4 | F_FORWARD, daemon->namebuff,
                      (union all_addr *)&source_addr.in.sin_addr, types);
        else
            log_query(F_QUERY | F_IPV6 | F_FORWARD, daemon->namebuff,
                      (union all_addr *)&source_addr.in6.sin6_addr, types);

#ifdef HAVE_AUTH
        /* find queries for zones we're authoritative for, and answer them directly */
        if (!auth_dns && !option_bool(OPT_LOCALISE))
            for (zone = daemon->auth_zones; zone; zone = zone->next)
                if (in_zone(zone, daemon->namebuff, NULL)) {
                    auth_dns = 1;
                    local_auth = 1;
                    break;
                }
#endif

#ifdef HAVE_LOOP
        /* Check for forwarding loop */
        if (detect_loop(daemon->namebuff, type))
            return;
#endif
    }

    if (find_pseudoheader(header, (size_t)n, NULL, &pheader, NULL, NULL)) {
        unsigned short flags;

        have_pseudoheader = 1;
        GETSHORT(udp_size, pheader);
        pheader += 2; /* ext_rcode */
        GETSHORT(flags, pheader);

        if (flags & 0x8000)
            do_bit = 1; /* do bit */

        /* If the client provides an EDNS0 UDP size, use that to limit our reply.
	 (bounded by the maximum configured). If no EDNS0, then it
	 defaults to 512 */
        if (udp_size > daemon->edns_pktsz)
            udp_size = daemon->edns_pktsz;
        else if (udp_size < PACKETSZ)
            udp_size =
                PACKETSZ; /* Sanity check - can't reduce below default. RFC 6891 6.2.3 */
    }

#ifdef HAVE_AUTH
    if (auth_dns) {
        m = answer_auth(header, ((char *)header) + udp_size, (size_t)n, now,
                        &source_addr, local_auth, do_bit, have_pseudoheader);
        if (m >= 1) {
            send_from(listen->fd,
                      option_bool(OPT_NOWILD) || option_bool(OPT_CLEVERBIND),
                      (char *)header, m, &source_addr, &dst_addr, if_index);
            daemon->metrics[METRIC_DNS_AUTH_ANSWERED]++;
        }
    } else
#endif
    {
        int ad_reqd = do_bit;
        /* RFC 6840 5.7 */
        if (header->hb4 & HB4_AD)
            ad_reqd = 1;

        if (forward_query(listen->fd, &source_addr, &dst_addr, if_index, header,
                          (size_t)n, now, NULL, ad_reqd, do_bit, 1,
                          ((char *)header) + udp_size, dst_addr_4, netmask,
                          have_pseudoheader))
            daemon->metrics[METRIC_DNS_QUERIES_FORWARDED]++;
        else
            daemon->metrics[METRIC_DNS_LOCAL_ANSWERED]++;
    }
}

#ifdef HAVE_DNSSEC
/* Recurse up the key hierarchy */
static int tcp_key_recurse(time_t now, int status, struct dns_header *header,
                           size_t n, int class, char *name, char *keyname,
                           struct server *server, int have_mark,
                           unsigned int mark, int *keycount)
{
    int new_status;
    unsigned char *packet = NULL;
    unsigned char *payload = NULL;
    struct dns_header *new_header = NULL;
    u16 *length = NULL;

    while (1) {
        int type = SERV_DO_DNSSEC;
        char *domain;
        size_t m;
        unsigned char c1, c2;
        struct server *selected_server = NULL;
        struct server *firstsendto = NULL;
        unsigned int fwmark = 0;

        /* limit the amount of work we do, to avoid cycling forever on loops in the DNS */
        if (--(*keycount) == 0)
            new_status = STAT_ABANDONED;
        else if (status == STAT_NEED_KEY)
            new_status =
                dnssec_validate_by_ds(now, header, n, name, keyname, class);
        else if (status == STAT_NEED_DS)
            new_status =
                dnssec_validate_ds(now, header, n, name, keyname, class);
        else
            new_status =
                dnssec_validate_reply(now, header, n, name, keyname, &class,
                                      !option_bool(OPT_DNSSEC_IGN_NS) &&
                                          (server->flags & SERV_DO_DNSSEC),
                                      NULL, NULL, NULL);

        if (new_status != STAT_NEED_DS && new_status != STAT_NEED_KEY)
            break;

        /* Can't validate because we need a key/DS whose name now in keyname.
	 Make query for same, and recurse to validate */
        if (!packet) {
            packet = whine_malloc(65536 + MAXDNAME + RRFIXEDSZ + sizeof(u16));
            payload = &packet[2];
            new_header = (struct dns_header *)payload;
            length = (u16 *)packet;
        }

        if (!packet) {
            new_status = STAT_ABANDONED;
            break;
        }

        m = dnssec_generate_query(
            new_header, ((unsigned char *)new_header) + 65536, keyname, class,
            new_status == STAT_NEED_KEY ? T_DNSKEY : T_DS, server->edns_pktsz);

        *length = htons(m);

        /* Find server to forward to. This will normally be the 
	 same as for the original query, but may be another if
	 servers for domains are involved. */
        if (search_servers(now, NULL, F_DNSSECOK, keyname, &type, &domain, NULL,
                           NULL, NULL, &selected_server, &fwmark) != 0) {
            new_status = STAT_ABANDONED;
            break;
        }

        while (1) {
            int data_sent = 0;

            if (!firstsendto)
                firstsendto = server;
            else {
                if (!(server = server->next))
                    server = daemon->servers;
                if (server == firstsendto) {
                    /* can't find server to accept our query. */
                    new_status = STAT_ABANDONED;
                    break;
                }
            }

            if (type != (server->flags & (SERV_TYPE | SERV_DO_DNSSEC)) ||
                (type == SERV_HAS_DOMAIN &&
                 !hostname_isequal(domain, server->domain)) ||
                (server->flags & (SERV_LITERAL_ADDRESS | SERV_LOOP)))
                continue;

        retry:
            /* may need to make new connection. */
            if (server->tcpfd == -1) {
                if ((server->tcpfd = socket(server->addr.sa.sa_family,
                                            SOCK_STREAM, 0)) == -1)
                    continue; /* No good, next server */

#ifdef HAVE_CONNTRACK
                /* Copy connection mark of incoming query to outgoing connection. */
                if (have_mark)
                    setsockopt(server->tcpfd, SOL_SOCKET, SO_MARK, &mark,
                               sizeof(unsigned int));
#endif

                if (fwmark != 0)
                    setsockopt(server->tcpfd, SOL_SOCKET, SO_MARK, &fwmark,
                               sizeof(unsigned int));

                if (!local_bind(server->tcpfd, &server->source_addr,
                                server->interface, 0, 1)) {
                    close(server->tcpfd);
                    server->tcpfd = -1;
                    continue; /* No good, next server */
                }

#ifdef MSG_FASTOPEN
                while (retry_send(sendto(server->tcpfd, packet, m + sizeof(u16),
                                         MSG_FASTOPEN, &server->addr.sa,
                                         sa_len(&server->addr))))
                    ;

                if (errno == 0)
                    data_sent = 1;
#endif

                if (!data_sent && connect(server->tcpfd, &server->addr.sa,
                                          sa_len(&server->addr)) == -1) {
                    close(server->tcpfd);
                    server->tcpfd = -1;
                    continue; /* No good, next server */
                }

                server->flags &= ~SERV_GOT_TCP;
            }

            if ((!data_sent &&
                 !read_write(server->tcpfd, packet, m + sizeof(u16), 0)) ||
                !read_write(server->tcpfd, &c1, 1, 1) ||
                !read_write(server->tcpfd, &c2, 1, 1) ||
                !read_write(server->tcpfd, payload, (c1 << 8) | c2, 1)) {
                close(server->tcpfd);
                server->tcpfd = -1;
                /* We get data then EOF, reopen connection to same server,
		 else try next. This avoids DoS from a server which accepts
		 connections and then closes them. */
                if (server->flags & SERV_GOT_TCP)
                    goto retry;
                else
                    continue;
            }

            if (server->addr.sa.sa_family == AF_INET)
                log_query(F_NOEXTRA | F_DNSSEC | F_IPV4, keyname,
                          (union all_addr *)&(server->addr.in.sin_addr),
                          querystr("dnssec-query", new_status == STAT_NEED_KEY
                                                       ? T_DNSKEY
                                                       : T_DS));
            else
                log_query(F_NOEXTRA | F_DNSSEC | F_IPV6, keyname,
                          (union all_addr *)&(server->addr.in6.sin6_addr),
                          querystr("dnssec-query", new_status == STAT_NEED_KEY
                                                       ? T_DNSKEY
                                                       : T_DS));

            server->flags |= SERV_GOT_TCP;

            m = (c1 << 8) | c2;
            new_status =
                tcp_key_recurse(now, new_status, new_header, m, class, name,
                                keyname, server, have_mark, mark, keycount);
            break;
        }

        if (new_status != STAT_OK)
            break;
    }

    if (packet)
        free(packet);

    return new_status;
}
#endif

/* The daemon forks before calling this: it should deal with one connection,
   blocking as necessary, and then return. Note, need to be a bit careful
   about resources for debug mode, when the fork is suppressed: that's
   done by the caller. */
unsigned char *tcp_request(int confd, time_t now, union mysockaddr *local_addr,
                           struct in_addr netmask, int auth_dns)
{
    size_t size = 0;
    int norebind = 0;
#ifdef HAVE_AUTH
    int local_auth = 0;
#endif
    int checking_disabled, do_bit, added_pheader = 0, have_pseudoheader = 0;
    int check_subnet, cacheable, no_cache_dnssec = 0, cache_secure = 0,
                                 bogusanswer = 0;
    size_t m;
    unsigned short qtype;
    unsigned int gotname;
    unsigned char c1, c2;
    /* Max TCP packet + slop + size */
    unsigned char *packet =
        whine_malloc(65536 + MAXDNAME + RRFIXEDSZ + sizeof(u16));
    unsigned char *payload = &packet[2];
    /* largest field in header is 16-bits, so this is still sufficiently aligned */
    struct dns_header *header = (struct dns_header *)payload;
    u16 *length = (u16 *)packet;
    struct server *last_server;
    struct in_addr dst_addr_4;
    union mysockaddr peer_addr;
    socklen_t peer_len = sizeof(union mysockaddr);
    int query_count = 0;
    unsigned char *pheader;
    unsigned int mark = 0;
    int have_mark = 0;
    struct server *selected_server = NULL;
    unsigned int fwmark = 0;
    int policy_id = -1;
    char *matched_label = NULL;

    (void)mark;
    (void)have_mark;

    if (getpeername(confd, (struct sockaddr *)&peer_addr, &peer_len) == -1)
        return packet;

#ifdef HAVE_CONNTRACK
    /* Get connection mark of incoming query to set on outgoing connections. */
    if (option_bool(OPT_CONNTRACK)) {
        union all_addr local;

        if (local_addr->sa.sa_family == AF_INET6)
            local.addr6 = local_addr->in6.sin6_addr;
        else
            local.addr4 = local_addr->in.sin_addr;

        have_mark = get_incoming_mark(&peer_addr, &local, 1, &mark);
    }
#endif

    /* We can be configured to only accept queries from at-most-one-hop-away addresses. */
    if (option_bool(OPT_LOCAL_SERVICE)) {
        struct addrlist *addr;

        if (peer_addr.sa.sa_family == AF_INET6) {
            for (addr = daemon->interface_addrs; addr; addr = addr->next)
                if ((addr->flags & ADDRLIST_IPV6) &&
                    is_same_net6(&addr->addr.addr6, &peer_addr.in6.sin6_addr,
                                 addr->prefixlen))
                    break;
        } else {
            struct in_addr netmask;
            for (addr = daemon->interface_addrs; addr; addr = addr->next) {
                netmask.s_addr = htonl(~(in_addr_t)0 << (32 - addr->prefixlen));
                if (!(addr->flags & ADDRLIST_IPV6) &&
                    is_same_net(addr->addr.addr4, peer_addr.in.sin_addr,
                                netmask))
                    break;
            }
        }
        if (!addr) {
            my_syslog(LOG_WARNING, _("Ignoring query from non-local network"));
            return packet;
        }
    }

    char mac_str[18];
    struct in_addr *ipv4_addr = NULL;
    struct in6_addr *ipv6_addr = NULL;
    char v4_str[INET_ADDRSTRLEN];
    char v6_str[INET6_ADDRSTRLEN];
    memset(v4_str, 0, INET_ADDRSTRLEN);
    memset(v6_str, 0, INET6_ADDRSTRLEN);
    char subdomains[MAX_SUB_DOMAINS][MAX_DOMAIN_LEN];
    size_t subdomain_cnt = 0;
    convert_mac_and_ipv4(&peer_addr, now, mac_str, &ipv4_addr, &ipv6_addr,
                         v4_str, v6_str);
    struct label_match_desc *desc =
        get_matched_labels(mac_str, ipv4_addr, v4_str, daemon->namebuff,
                           subdomains, &subdomain_cnt);
    bool l1_cache_tried = false;

    while (1) {
        if (query_count == TCP_MAX_QUERIES || !packet ||
            !read_write(confd, &c1, 1, 1) || !read_write(confd, &c2, 1, 1) ||
            !(size = c1 << 8 | c2) || !read_write(confd, payload, size, 1)) {
            free_label_match_desc(desc);
            return packet;
        }

        if (size < (int)sizeof(struct dns_header))
            continue;

        /* Clear buffer beyond request to avoid risk of
	 information disclosure. */
        memset(payload + size, 0, 65536 - size);

        query_count++;

        /* log_query gets called indirectly all over the place, so 
	 pass these in global variables - sorry. */
        daemon->log_display_id = ++daemon->log_id;
        daemon->log_source_addr = &peer_addr;

        /* save state of "cd" flag in query */
        if ((checking_disabled = header->hb4 & HB4_CD))
            no_cache_dnssec = 1;

        if ((gotname = extract_request(header, (unsigned int)size,
                                       daemon->namebuff, &qtype))) {
#ifdef HAVE_AUTH
            struct auth_zone *zone;
#endif
            char *types = querystr(auth_dns ? "auth" : "query", qtype);

            if (peer_addr.sa.sa_family == AF_INET)
                log_query(F_QUERY | F_IPV4 | F_FORWARD, daemon->namebuff,
                          (union all_addr *)&peer_addr.in.sin_addr, types);
            else
                log_query(F_QUERY | F_IPV6 | F_FORWARD, daemon->namebuff,
                          (union all_addr *)&peer_addr.in6.sin6_addr, types);

#ifdef HAVE_AUTH
            /* find queries for zones we're authoritative for, and answer them directly */
            if (!auth_dns && !option_bool(OPT_LOCALISE))
                for (zone = daemon->auth_zones; zone; zone = zone->next)
                    if (in_zone(zone, daemon->namebuff, NULL)) {
                        auth_dns = 1;
                        local_auth = 1;
                        break;
                    }
#endif
        }

        if (local_addr->sa.sa_family == AF_INET)
            dst_addr_4 = local_addr->in.sin_addr;
        else
            dst_addr_4.s_addr = 0;

        do_bit = 0;

        if (find_pseudoheader(header, (size_t)size, NULL, &pheader, NULL,
                              NULL)) {
            unsigned short flags;

            have_pseudoheader = 1;
            pheader += 4; /* udp_size, ext_rcode */
            GETSHORT(flags, pheader);

            if (flags & 0x8000)
                do_bit = 1; /* do bit */
        }

        uint64_t flags = 0;
        union all_addr *addrp = NULL;
        int type = SERV_DO_DNSSEC;
        char *domain = NULL;
        int ad_reqd;
        m = 0;

        ad_reqd = do_bit;
        /* RFC 6840 5.7 */
        if (header->hb4 & HB4_AD)
            ad_reqd = 1;

        if (!l1_cache_tried) {
            m = answer_request_with_leveled_cache(
                header, ((char *)header) + 65536, (size_t)size,
                dst_addr_4, netmask, now, &peer_addr, ad_reqd, do_bit,
                have_pseudoheader, NULL, true);
        }
        if (m > 0) {
            
        } else {
            l1_cache_tried = true;
        

            if (gotname)
                flags = search_servers(now, &addrp, gotname, daemon->namebuff,
                                       &type, &domain, &norebind, &peer_addr,
                                       header, &selected_server, &fwmark, &policy_id, &matched_label);

            if (!flags) {
#ifdef HAVE_AUTH
            if (auth_dns)
                m = answer_auth(header, ((char *)header) + 65536, (size_t)size,
                                now, &peer_addr, local_auth, do_bit,
                                have_pseudoheader);
            else
#endif
            {
                ad_reqd = do_bit;
                /* RFC 6840 5.7 */
                if (header->hb4 & HB4_AD)
                    ad_reqd = 1;
                if (selected_server) {
                    /* m > 0 if answered from cache */
                    m = answer_request_advanced(
                        header, ((char *)header) + 65536, (size_t)size,
                        dst_addr_4, netmask, now, &peer_addr, ad_reqd, do_bit,
                        have_pseudoheader, &selected_server->addr);
                }
            }
        }
        }
        if (!flags && m == 0) {
            check_log_writer(1);
            unsigned char *oph =
                find_pseudoheader(header, size, NULL, NULL, NULL, NULL);

            size = add_edns0_config(header, size,
                                    ((unsigned char *)header) + 65536,
                                    &peer_addr, now, &check_subnet, &cacheable);

#ifdef HAVE_DNSSEC
            if (option_bool(OPT_DNSSEC_VALID) && (type & SERV_DO_DNSSEC)) {
                size =
                    add_do_bit(header, size, ((unsigned char *)header) + 65536);

                /* For debugging, set Checking Disabled, otherwise, have the upstream check too,
		     this allows it to select auth servers when one is returning bad data. */
                if (option_bool(OPT_DNSSEC_DEBUG))
                    header->hb4 |= HB4_CD;
            }
#endif

            /* Check if we added a pheader on forwarding - may need to
		 strip it from the reply. */
            if (!oph && find_pseudoheader(header, size, NULL, NULL, NULL, NULL))
                added_pheader = 1;

            type &= ~SERV_DO_DNSSEC;

            if (type != 0 || option_bool(OPT_ORDER) || !daemon->last_server)
                last_server = daemon->servers;
            else
                last_server = daemon->last_server;

            if (!flags && last_server) {
                struct server *firstsendto = NULL;
                unsigned char hash[HASH_SIZE];
                memcpy(hash,
                       hash_questions(header, (unsigned int)size,
                                      daemon->namebuff),
                       HASH_SIZE);

                /* Loop round available servers until we succeed in connecting to one.
		     Note that this code subtly ensures that consecutive queries on this connection
		     which can go to the same server, do so. */
                bool try_server_cache = true;
                while (1) {
                    int data_sent = 0;

                    if (!firstsendto)
                        firstsendto = last_server;
                    else {
                        if (!(last_server = last_server->next))
                            last_server = daemon->servers;

                        if (last_server == firstsendto)
                            if (try_server_cache)
                                try_server_cache = false; // no cache found try forwarding
                            else
                                break;
                    }

                    /* server for wrong domain */
                    int match_type = 0;
                    int policy_id = 0;
                    unsigned int match_len = 0;
                    if (type != (last_server->flags & SERV_TYPE) ||
                        (type == SERV_HAS_DOMAIN &&
                         !hostname_isequal(domain, last_server->domain)) ||
                        (selected_server != NULL &&
                         !(selected_server->flags & last_server->flags &
                           SERV_FROM_RESOLV) &&
                         last_server != selected_server) ||
                        (last_server->flags &
                         (SERV_LITERAL_ADDRESS | SERV_LOOP)) ||
                        !per_device_domain_matched(
                            mac_str, last_server->source_mac_addrs,
                            last_server->labels, desc, &match_type, &match_len,
                            &policy_id))
                        continue;


                    // try lookup cache with domain + server
                    if (try_server_cache) {
                        /* m > 0 if answered from cache */
                        m = answer_request_advanced(header, ((char *)header) + 65536,
                                           (size_t)size, dst_addr_4, netmask, now,
                                           &peer_addr, ad_reqd, do_bit,
                                           have_pseudoheader, &last_server->addr);
                        if (m > 0) {
                            break; // found in cache
                        }
                    } else {
retry:
                        *length = htons(size);

                        if (last_server->tcpfd == -1) {
                            if ((last_server->tcpfd =
                                     socket(last_server->addr.sa.sa_family,
                                            SOCK_STREAM, 0)) == -1)
                                continue;

#ifdef HAVE_CONNTRACK
                            /* Copy connection mark of incoming query to outgoi
                            ng connection. */
                            if (have_mark)
                                setsockopt(last_server->tcpfd, SOL_SOCKET,
                                           SO_MARK, &mark,
                                           sizeof(unsigned int));
#endif
                            if (fwmark != 0) {
                                setsockopt(last_server->tcpfd, SOL_SOCKET,
                                           SO_MARK, &fwmark,
                                           sizeof(unsigned int));
                            }

                            if ((!local_bind(last_server->tcpfd,
                                             &last_server->source_addr,
                                             last_server->interface, 0, 1))) {
                                close(last_server->tcpfd);
                                last_server->tcpfd = -1;
                                continue;
                            }

#ifdef MSG_FASTOPEN
                            while (retry_send(sendto(
                                last_server->tcpfd, packet, size + sizeof(u16),
                                MSG_FASTOPEN, &last_server->addr.sa,
                                sa_len(&last_server->addr))))
                                ;

                            if (errno == 0)
                                data_sent = 1;
#endif

                            if (!data_sent &&
                                connect(last_server->tcpfd,
                                        &last_server->addr.sa,
                                        sa_len(&last_server->addr)) == -1) {
                                close(last_server->tcpfd);
                                last_server->tcpfd = -1;
                                continue;
                            }

                            last_server->flags &= ~SERV_GOT_TCP;
                        }

                        /* get query name again for logging - may have been overwritten */
                        if (!(gotname =
                                  extract_request(header, (unsigned int)size,
                                                  daemon->namebuff, &qtype)))
                            strcpy(daemon->namebuff, "query");

                        if ((!data_sent &&
                             !read_write(last_server->tcpfd, packet,
                                         size + sizeof(u16), 0)) ||
                            !read_write(last_server->tcpfd, &c1, 1, 1) ||
                            !read_write(last_server->tcpfd, &c2, 1, 1) ||
                            !read_write(last_server->tcpfd, payload,
                                        (c1 << 8) | c2, 1)) {
                            close(last_server->tcpfd);
                            last_server->tcpfd = -1;
                            /* We get data then EOF, reopen connection to same server,
			     else try next. This avoids DoS from a server which accepts
			     connections and then closes them. */
                            if (last_server->flags & SERV_GOT_TCP)
                                goto retry;
                            else
                                continue;
                        }

                        last_server->flags |= SERV_GOT_TCP;

                        m = (c1 << 8) | c2;

                        if (last_server->addr.sa.sa_family == AF_INET)
                            log_query(F_SERVER | F_IPV4 | F_FORWARD,
                                      daemon->namebuff,
                                      (union all_addr *)&last_server->addr.in
                                          .sin_addr,
                                      NULL);
                        else
                            log_query(F_SERVER | F_IPV6 | F_FORWARD,
                                      daemon->namebuff,
                                      (union all_addr *)&last_server->addr.in6
                                          .sin6_addr,
                                      NULL);

#ifdef HAVE_DNSSEC
                        if (option_bool(OPT_DNSSEC_VALID) &&
                            !checking_disabled &&
                            (last_server->flags & SERV_DO_DNSSEC)) {
                            int keycount =
                                DNSSEC_WORK; /* Limit to number of DNSSEC questions, to catch loops and avoid filling cache. */
                            int status = tcp_key_recurse(
                                now, STAT_OK, header, m, 0, daemon->namebuff,
                                daemon->keyname, last_server, have_mark, mark,
                                &keycount);
                            char *result, *domain = "result";

                            if (status == STAT_ABANDONED) {
                                result = "ABANDONED";
                                status = STAT_BOGUS;
                            } else
                                result =
                                    (status == STAT_SECURE
                                         ? "SECURE"
                                         : (status == STAT_INSECURE ? "INSECURE"
                                                                    : "BOGUS"));

                            if (status == STAT_BOGUS &&
                                extract_request(header, m, daemon->namebuff,
                                                NULL))
                                domain = daemon->namebuff;

                            log_query(F_SECSTAT, domain, NULL, result);

                            if (status == STAT_BOGUS) {
                                no_cache_dnssec = 1;
                                bogusanswer = 1;
                            }

                            if (status == STAT_SECURE)
                                cache_secure = 1;
                        }
#endif

                        /* restore CD bit to the value in the query */
                        if (checking_disabled)
                            header->hb4 |= HB4_CD;
                        else
                            header->hb4 &= ~HB4_CD;

                        /* There's no point in updating the cache, since this process will exit and
			 lose the information after a few queries. We make this call for the alias and 
			 bogus-nxdomain side-effects. */
                        /* If the crc of the question section doesn't match the crc we sent, then
			 someone might be attempting to insert bogus values into the cache by 
			 sending replies containing questions and bogus answers. */
                        if (memcmp(hash,
                                   hash_questions(header, (unsigned int)m,
                                                  daemon->namebuff),
                                   HASH_SIZE) != 0) {
                            m = 0;
                            break;
                        }

                        /* Never cache answers which are contingent on the source or MAC address EDSN0 option,
			 since the cache is ignorant of such things. */
                        if (!cacheable)
                            no_cache_dnssec = 1;
                        
                        uint64_t acl_flags = 0;
                        if (flags == F_NXDOMAIN) {
                            acl_flags |= F_ACL_BLOCK;
                        } else if (flags == 0 || flags == F_IPV4 || flags == F_IPV6) {
                            acl_flags |= F_ACL_ALLOW;
                        }

                        m = process_reply(
                            header, now, last_server, (unsigned int)m,
                            option_bool(OPT_NO_REBIND) && !norebind,
                            no_cache_dnssec, cache_secure, bogusanswer, ad_reqd,
                            do_bit, added_pheader, check_subnet, &peer_addr, policy_id, matched_label, acl_flags);

                        break;
                    }
                }
            }
        } else {
            if (flags && m == 0) {
                m = setup_reply(header, (unsigned int)size, addrp, flags,
                                daemon->local_ttl);
                if (have_pseudoheader)
                    m = add_pseudoheader(
                        header, m, ((unsigned char *)header) + 65536,
                        daemon->edns_pktsz, 0, NULL, 0, do_bit, 0);
            }
        }

        check_log_writer(1);

        *length = htons(m);

        if (m == 0 || !read_write(confd, packet, m + sizeof(u16), 0)) {
            free_label_match_desc(desc);
            return packet;
        }
    }

    free_label_match_desc(desc);
}

static struct frec *allocate_frec(time_t now)
{
    struct frec *f;

    if ((f = (struct frec *)whine_malloc(sizeof(struct frec)))) {
        f->next = daemon->frec_list;
        f->time = now;
        f->sentto = NULL;
        f->rfd4 = NULL;
        f->flags = 0;
        f->rfd6 = NULL;
#ifdef HAVE_DNSSEC
        f->dependent = NULL;
        f->blocking_query = NULL;
        f->stash = NULL;
#endif
        daemon->frec_list = f;
    }

    return f;
}

struct randfd *allocate_rfd(int family)
{
    static int finger = 0;
    int i;

    /* limit the number of sockets we have open to avoid starvation of 
     (eg) TFTP. Once we have a reasonable number, randomness should be OK */

    for (i = 0; i < RANDOM_SOCKS; i++)
        if (daemon->randomsocks[i].refcount == 0) {
            if ((daemon->randomsocks[i].fd = random_sock(family)) == -1)
                break;

            daemon->randomsocks[i].refcount = 1;
            daemon->randomsocks[i].family = family;
            return &daemon->randomsocks[i];
        }

    /* No free ones or cannot get new socket, grab an existing one */
    for (i = 0; i < RANDOM_SOCKS; i++) {
        int j = (i + finger) % RANDOM_SOCKS;
        if (daemon->randomsocks[j].refcount != 0 &&
            daemon->randomsocks[j].family == family &&
            daemon->randomsocks[j].refcount != 0xffff) {
            finger = j;
            daemon->randomsocks[j].refcount++;
            return &daemon->randomsocks[j];
        }
    }

    return NULL; /* doom */
}

void free_rfd(struct randfd *rfd)
{
    if (rfd && --(rfd->refcount) == 0)
        close(rfd->fd);
}

static void free_frec(struct frec *f)
{
    struct frec_src *last;

    /* add back to freelist if not the record builtin to every frec. */
    for (last = f->frec_src.next; last && last->next; last = last->next)
        ;
    if (last) {
        last->next = daemon->free_frec_src;
        daemon->free_frec_src = f->frec_src.next;
    }

    f->frec_src.next = NULL;
    free_rfd(f->rfd4);
    f->rfd4 = NULL;
    f->sentto = NULL;
    f->flags = 0;
    free_rfd(f->rfd6);
    f->rfd6 = NULL;

#ifdef HAVE_DNSSEC
    if (f->stash) {
        blockdata_free(g_block_cache, f->stash);
        f->stash = NULL;
    }

    /* Anything we're waiting on is pointless now, too */
    if (f->blocking_query)
        free_frec(f->blocking_query);
    f->blocking_query = NULL;
    f->dependent = NULL;
#endif
}

/* if wait==NULL return a free or older than TIMEOUT record.
   else return *wait zero if one available, or *wait is delay to
   when the oldest in-use record will expire. Impose an absolute
   limit of 4*TIMEOUT before we wipe things (for random sockets).
   If force is non-NULL, always return a result, even if we have
   to allocate above the limit, and never free the record pointed
   to by the force argument. */
struct frec *get_new_frec(time_t now, int *wait, struct frec *force)
{
    struct frec *f, *oldest, *target;
    int count;

    if (wait)
        *wait = 0;

    for (f = daemon->frec_list, oldest = NULL, target = NULL, count = 0; f;
         f = f->next, count++)
        if (!f->sentto)
            target = f;
        else {
#ifdef HAVE_DNSSEC
            /* Don't free DNSSEC sub-queries here, as we may end up with
	       dangling references to them. They'll go when their "real" query 
	       is freed. */
            if (!f->dependent && f != force)
#endif
            {
                if (difftime(now, f->time) >= 4 * TIMEOUT) {
                    free_frec(f);
                    target = f;
                }

                if (!oldest || difftime(f->time, oldest->time) <= 0)
                    oldest = f;
            }
        }

    if (target) {
        target->time = now;
        return target;
    }

    /* can't find empty one, use oldest if there is one
     and it's older than timeout */
    if (!force && oldest && ((int)difftime(now, oldest->time)) >= TIMEOUT) {
        /* keep stuff for twice timeout if we can by allocating a new
	 record instead */
        if (difftime(now, oldest->time) < 2 * TIMEOUT &&
            count <= daemon->ftabsize && (f = allocate_frec(now)))
            return f;

        if (!wait) {
            free_frec(oldest);
            oldest->time = now;
        }
        return oldest;
    }

    /* none available, calculate time 'till oldest record expires */
    if (!force && count > daemon->ftabsize) {
        static time_t last_log = 0;

        if (oldest && wait)
            *wait = oldest->time + (time_t)TIMEOUT - now;

        if ((int)difftime(now, last_log) > 5) {
            last_log = now;
            my_syslog(
                LOG_WARNING,
                _("Maximum number of concurrent DNS queries reached (max: %d)"),
                daemon->ftabsize);
        }

        return NULL;
    }

    if (!(f = allocate_frec(now)) && wait)
        /* wait one second on malloc failure */
        *wait = 1;

    return f; /* OK if malloc fails and this is NULL */
}

static struct frec *lookup_frec(unsigned short id, int fd, int family,
                                void *hash)
{
    struct frec *f;

    for (f = daemon->frec_list; f; f = f->next)
        if (f->sentto && f->new_id == id &&
            (memcmp(hash, f->hash, HASH_SIZE) == 0)) {
            /* sent from random port */
            if (family == AF_INET && f->rfd4 && f->rfd4->fd == fd)
                return f;

            if (family == AF_INET6 && f->rfd6 && f->rfd6->fd == fd)
                return f;

            /* sent to upstream from bound socket. */
            if (f->sentto->sfd && f->sentto->sfd->fd == fd)
                return f;
        }

    return NULL;
}

static struct frec *lookup_frec_by_sender(unsigned short id,
                                          union mysockaddr *addr, void *hash)
{
    struct timespec current;
    struct frec *f;
    struct frec_src *src;

    // If we receive a request that is coming from the same addr/port that previously forwarded
    // to blackhole for comfirmation of bf hit set, disable the cache and hope the hit set is now updated.
    clock_gettime(CLOCK_REALTIME, &current);
    if (sockaddr_isequal(&pending_addr, addr) &&
        current.tv_sec - pending_time.tv_sec < 20) {
        return NULL;
    }

    for (f = daemon->frec_list; f; f = f->next)
        if (f->sentto && !(f->flags & (FREC_DNSKEY_QUERY | FREC_DS_QUERY)) &&
            memcmp(hash, f->hash, HASH_SIZE) == 0)
            for (src = &f->frec_src; src; src = src->next)
                if (src->orig_id == id && sockaddr_isequal(&src->source, addr))
                    return f;

    return NULL;
}

static struct frec *lookup_frec_by_query(void *hash, uint64_t flags)
{
    struct frec *f;

    /* FREC_DNSKEY and FREC_DS_QUERY are never set in flags, so the test below 
     ensures that no frec created for internal DNSSEC query can be returned here.
     
     Similarly FREC_NO_CACHE is never set in flags, so a query which is
     contigent on a particular source address EDNS0 option will never be matched. */

#define FLAGMASK                                                               \
    (FREC_CHECKING_DISABLED | FREC_AD_QUESTION | FREC_DO_QUESTION |            \
     FREC_HAS_PHEADER | FREC_DNSKEY_QUERY | FREC_DS_QUERY | FREC_NO_CACHE)

    for (f = daemon->frec_list; f; f = f->next)
        if (f->sentto && (f->flags & FLAGMASK) == flags &&
            memcmp(hash, f->hash, HASH_SIZE) == 0)
            return f;

    return NULL;
}

/* Send query packet again, if we can. */
void resend_query()
{
    if (daemon->srv_save) {
        int fd;

        if (daemon->srv_save->sfd)
            fd = daemon->srv_save->sfd->fd;
        else if (daemon->rfd_save && daemon->rfd_save->refcount != 0)
            fd = daemon->rfd_save->fd;
        else
            return;

        while (retry_send(sendto(fd, daemon->packet, daemon->packet_len, 0,
                                 &daemon->srv_save->addr.sa,
                                 sa_len(&daemon->srv_save->addr))))
            ;
    }
}

/* A server record is going away, remove references to it */
void server_gone(struct server *server)
{
    struct frec *f;

    for (f = daemon->frec_list; f; f = f->next)
        if (f->sentto && f->sentto == server)
            free_frec(f);

    if (daemon->last_server == server)
        daemon->last_server = NULL;

    if (daemon->srv_save == server)
        daemon->srv_save = NULL;
}

/* return unique random ids. */
static unsigned short get_id(void)
{
    unsigned short ret = 0;
    struct frec *f;

    while (1) {
        ret = rand16();

        /* ensure id is unique. */
        for (f = daemon->frec_list; f; f = f->next)
            if (f->sentto && f->new_id == ret)
                break;

        if (!f)
            return ret;
    }
}
