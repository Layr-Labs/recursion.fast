#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
extern uint64_t rf_adjacent_siblings(size_t, const uint64_t *, unsigned);
static uint64_t seed=314159;
static uint64_t draw(void) {
    uint64_t x=(seed+=UINT64_C(0x9e3779b97f4a7c15));
    x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
    return x^(x>>31);
}
static int cmp(const void *a,const void *b) {
    uint64_t x=*(const uint64_t*)a, y=*(const uint64_t*)b;
    return (x>y)-(x<y);
}
static uint64_t climb(size_t n, const uint64_t *a,unsigned height) {
    uint64_t p[256], siblings=0;
    memcpy(p,a,n*sizeof(*p));
    for(unsigned h=0;h<height;++h) {
        size_t parents=0;
        for(size_t i=0;i<n;++i) {
            uint64_t parent=p[i]>>1;
            if(!parents || p[parents-1]!=parent) p[parents++]=parent;
        }
        siblings+=2*parents-n;
        n=parents;
    }
    return siblings;
}
static void check(size_t n,const uint64_t *a,unsigned h){
    if(rf_adjacent_siblings(n,a,h)!=climb(n,a,h)) exit(1);
}
static uint64_t samples[1000][35];
int main(void) {
    uint64_t a[256]; unsigned exhaustive=0;
    for(unsigned mask=0;mask<65536;++mask){
        size_t n=0;
        for(unsigned i=0;i<16;++i) if((mask>>i)&1) a[n++]=i;
        for(unsigned h=0;h<=6;++h){check(n,a,h);++exhaustive;}
    }
    for(unsigned j=0;j<30000;++j){
        size_t n=draw()%257; unsigned h=draw()%65,bits=draw()%65;
        uint64_t mask=bits==64?UINT64_MAX:((UINT64_C(1)<<bits)-1);
        for(size_t i=0;i<n;++i) a[i]=draw()&mask;
        qsort(a,n,sizeof(*a),cmp);
        size_t u=0;
        for(size_t i=0;i<n;++i) if(!u||a[i]!=a[u-1]) a[u++]=a[i];
        check(u,a,h);
    }
    printf("%u exhaustive cases and 30000 random cases passed\n",exhaustive);
    for(size_t j=0;j<1000;++j){
        for(;;){
            for(size_t i=0;i<35;++i)samples[j][i]=draw()&0x7fffff;
            qsort(samples[j],35,sizeof(uint64_t),cmp);
            unsigned i=1;while(i<35&&samples[j][i]!=samples[j][i-1])++i;
            if(i==35)break;
        }
    }
    for(unsigned trial=0;trial<4;++trial){
        uint64_t guard=0,start=clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW);
        for(unsigned j=0;j<250000;++j)
            guard+=(trial%2)?rf_adjacent_siblings(35,samples[j%1000],23):climb(35,samples[j%1000],23);
        printf("%s %.1f ns, sum %llu\n",trial%2?"adjacent":"climb",(clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW)-start)/250000.0,(unsigned long long)guard);
    }
}
