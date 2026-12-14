/* Run with the rank-three AVX2 KyberOT sources in libOTe at d26929c9. */
#include "KyberOT.h"
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <sys/random.h>
#include <time.h>
#include <errno.h>

enum { batch = 128 };
static KyberOTRecver receiver[batch];
static KyberOtRecvPKs first[batch];
static KyberOTCtxt second[batch];
static KyberOTPtxt messages[batch];

static double now_ms(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return t.tv_sec * 1000.0 + t.tv_nsec * 1e-6;
}
static void random_input(unsigned char *p, size_t n) {
    while (n) {
        ssize_t got = getrandom(p, n, 0);
        if (got < 0 && errno == EINTR) continue;
        if (got <= 0) abort();
        p += got;
        n -= (size_t)got;
    }
}
int main(void) {
    puts("trial,sender_bytes,receiver_bytes,sender_ms,receiver_ms,total_ms");
    for (int trial=0; trial<33; ++trial) {
        unsigned char choices[batch];
        random_input(choices, sizeof choices);
        for (int i=0;i<batch;++i) {
            receiver[i].b=choices[i]&1;
            for (int b=0;b<2;++b) random_input(messages[i].sot[b],16);
        }
        double a=now_ms();
        for (int i=0;i<batch;++i) KyberReceiverMessage(receiver+i,first+i);
        double b=now_ms();
        for (int i=0;i<batch;++i) KyberSenderMessage(second+i,messages+i,first+i);
        double c=now_ms();
        for (int i=0;i<batch;++i) KyberReceiverStrings(receiver+i,second+i);
        double d=now_ms();
        for (int i=0;i<batch;++i)
            if (memcmp(receiver[i].rot,messages[i].sot[receiver[i].b],16)) return 1;
        printf("%d,%zu,%zu,%.3f,%.3f,%.3f\n",trial,sizeof second,sizeof first,c-b,b-a+d-c,d-a);
    }
}
