/* Evaluate the protocol's linearized ring map on the polynomial coordinate basis. */
typedef unsigned long long U;
typedef __uint128_t Wide;
typedef struct { U lo, hi; } E;
#if defined(__x86_64__)
typedef long long V __attribute__((vector_size(16)));
static inline Wide carryless(U a, U b) {
    V x={(long long)a,0}, y={(long long)b,0};
    return (Wide)__builtin_ia32_pclmulqdq128(x,y,0);
}
#elif defined(__aarch64__)
#include <arm_neon.h>
static inline Wide carryless(U a,U b) { return (Wide)vmull_p64(a,b); }
#else
#error A carryless-multiply implementation is required.
#endif
static inline U reduce(Wide p) {
    U lo=p, hi=p>>64;
    U spill=(hi>>63)^(hi>>61)^(hi>>60);
    return lo ^ hi ^ (hi<<1) ^ (hi<<3) ^ (hi<<4) ^ spill ^ (spill<<1) ^ (spill<<3) ^ (spill<<4);
}
static inline E mul(E a,E b) {
    Wide p=carryless(a.lo,b.lo), q=carryless(a.hi,b.hi);
    Wide r=carryless(a.lo^a.hi,b.lo^b.hi)^p^q;
    return (E){reduce(p^q),reduce(r^(q<<1))};
}
#include "ring-orbits.h"
void ring_weights(E *out,const E *coef,const E *scale) {
    E first[64],second[64];
    for(unsigned k=0;k<64;++k) {
        first[k]=mul(coef[k],*scale);
        second[k]=mul(first[k],y_orbit[k]);
    }
    for(unsigned i=0;i<64;++i) {
        Wide a=0,b=0,c=0,d=0;
        for(unsigned k=0;k<64;++k){
            U s=basis[i][k];
            a^=carryless(s,first[k].lo);
            b^=carryless(s,first[k].hi);
            c^=carryless(s,second[k].lo);
            d^=carryless(s,second[k].hi);
        }
        out[i]=(E){reduce(a),reduce(b)};
        out[i+64]=(E){reduce(c),reduce(d)};
    }
}
