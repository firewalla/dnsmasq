#ifndef __REDIS_MATCH_H
#define __REDIS_MATCH_H

#include <stddef.h>
#include <stdbool.h>
 
extern int redis_publish(const char* channel, const char* msg);
extern int redis_is_target_in_zset(const char* target, const char* setName);
extern bool redis_match_target_in_zset_with_suffix(char subdomains[][256], size_t subdomain_cnt, const char* setName, unsigned int* match_len);
extern int redis_is_target_in_set(const char* target, const char* setName);

#endif
