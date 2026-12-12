#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
typedef unsigned long long U;
typedef struct { U lo, hi; } E;
extern void ring_weights(E*,const E*,const E*);
static U next(U *seed) {
    U x=*seed+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL; x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
static U kmul(U a,U b) {
    U acc=0;
    for (unsigned i=0;i<64;++i) {
        if(b&1) acc^=a;
        a=(a<<1) ^ (a>>63 ? 27:0);
        b>>=1;
    }
    return acc;
}
static E refmul(E a,E b){
    U ll=kmul(a.lo,b.lo), hh=kmul(a.hi,b.hi);
    return (E){ll^hh,kmul(a.lo,b.hi)^kmul(a.hi,b.lo)^(hh<<1)^(hh>>63?27:0)};
}
static void literal(E* out,const E* c,const E* scale) {
    for(unsigned w=0;w<128;++w) {
        E p={w<64 ? 1ULL<<(w%64):0,w>=64 ? 1ULL<<(w%64):0}, a={0,0};
        for(unsigned k=0;k<64;++k) {
            E add=refmul(c[k],p); a.lo^=add.lo; a.hi^=add.hi;
            p=refmul(p,p);
        }
        out[w]=refmul(a,*scale);
    }
}
int main(){
    U seed=1278092; E c[64],actual[128],expected[128];
    for(unsigned v=0;v<40;++v){
        E scale={next(&seed),next(&seed)};
        for(unsigned k=0;k<64;++k)c[k]=(E){next(&seed),next(&seed)};
        if(v==0) scale=(E){0,0};
        if(v==1) scale=(E){1,0};
        if(v==2) scale=(E){0,1};
        if(v>=3 && v<9) for(unsigned k=0;k<64;++k) c[k]=(E){k==(v-3)*11,0};
        literal(expected,c,&scale);ring_weights(actual,c,&scale);
        for(unsigned i=0;i<128;++i) if(expected[i].lo!=actual[i].lo||expected[i].hi!=actual[i].hi) {
            printf("mismatch case %u basis %u\n",v,i);return 1;
        }
    }
    printf("40 coefficient/scale pairs, all 5120 output coordinates matched the bit-serial field reference.\n");
    return 0;
}
