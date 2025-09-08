#include "redis-match.h"
#include <unistd.h>
#include <stdio.h>

int main() {
    while(1) {
        int t = 0;           
        t = redis_is_target_in_set("google.com", "_xyz");
        printf("XXXX: %d\n", t);
        sleep(1);
    }
}