#include "dnsmasq.h"
#include "redis-match.h"
#include "hiredis/hiredis.h"
#include <netinet/in.h>
#include <time.h>
#include <stdarg.h>
#include <stdlib.h>
#include <stdint.h>
#include <limits.h>
#include <stdio.h>

static redisContext *c = NULL;
static  struct timeval s_cmd_timeout = {0, 50000}; // 50ms timeout for commands
static struct timeval s_connect_timeout = {0, 500000}; // 500ms connect timeout

static redisContext* __get_redis_context()
{
	if ( !c || c->err ) {
		if ( c && c->err ) {
			fprintf(stderr, "Connection error: %s\n", c->errstr);
			redisFree(c);
			c = NULL;
		}
		// c = redisConnect("127.0.0.1", 6379);
    c = redisConnectWithTimeout("127.0.0.1", 6379, s_connect_timeout);
		if ( !c ) {
			fprintf(stderr, "Failed to allocate redis context");
			return NULL;
		}
		if ( c->err ) {
			fprintf(stderr, "Failed to connect to redis: %s\n", c->errstr);
			redisFree(c);
			c = NULL;
			return NULL;
		}
    // set command timeout to 50ms
    redisSetTimeout(c, s_cmd_timeout);
	}
	return c;
}

static redisReply* __send_redis_command(char* command, ...) 
{
    static pthread_mutex_t lock;
	char command_buffer[4096]; //fixme: hopefully it is enough
    va_list args;
	redisContext *c = __get_redis_context();
	if ( !c ) return NULL;
    va_start(args, command);
	vsprintf(command_buffer, command, args);
	//printf(command_buffer);
	//printf("\n");
    pthread_mutex_lock(&lock);
	redisReply *r = redisCommand(c, command_buffer);
    pthread_mutex_unlock(&lock);
    va_end(args);
	if ( r == NULL ) {
		fprintf(stderr, "redis command returned null\n");
		return NULL;
	}
	if ( r->type == REDIS_REPLY_ERROR ) {
		fprintf(stderr, "redis error: %s\n", r->str);
		fprintf(stderr, "command was: %s\n", command_buffer);
 		freeReplyObject(r);
		return NULL;	
	}
	return r;
}

extern void reset_redis_connection() {
  if (c) {
    redisFree(c);
    c = NULL;
  }
}

extern int redis_publish(const char* channel, const char* msg) {
  redisReply *r = __send_redis_command("PUBLISH %s %s", channel, msg);
  int ret = 0;
  if (!r) {
    fprintf(stderr, "redis returned null");
    return 0;
  }
  if (r->type != REDIS_REPLY_INTEGER)
    ret = 0;
  else
    ret = r->integer;
  freeReplyObject(r);
  return ret;
}

extern int redis_is_target_in_zset(const char* target, const char* setName) {
  redisReply *r = __send_redis_command("ZSCORE %s %s", setName, target);
  int ret = 0;
  if (!r) {
    fprintf(stderr, "redis returned null");
    return 0;
  }
  if (r->type != REDIS_REPLY_STRING)
    ret = 0;
  else
    ret = atoi(r->str);
  freeReplyObject(r);
  return ret;
}

extern bool redis_match_target_in_zset_with_suffix(char subdomains[][256], size_t subdomain_cnt, const char* setName, unsigned int* match_len) {
  bool matched = false;
  if (subdomain_cnt > 0) {
    // subdomains are in ascending order, i.e., from shorter suffix to longer suffix, need to find the longest matched suffix
    for (size_t i = 0; i < subdomain_cnt; i++) {
      char *subdomain = subdomains[i];
      int len = strlen(subdomain);
      int result = redis_is_target_in_zset(subdomains[i], setName);
      if (result) {
        if (match_len)
          *match_len = len;
        matched = true;
      }
    }
  }
  return matched;
}

extern int redis_is_target_in_set(const char* target, const char* setName)
{
    redisReply *r = __send_redis_command("SISMEMBER %s %s", setName, target);
    int ret = 0;
    if ( !r ) {
        fprintf(stderr, "redis returned null");
        return 0;
    }
    if ( r->type !=  REDIS_REPLY_INTEGER  ) {
        ret = 0;    // member not found
    }
    ret = r->integer;
//      my_syslog (LOG_INFO, "%s, %s, result is %d", target, setName, ret);
    freeReplyObject(r);
    return ret;
}

