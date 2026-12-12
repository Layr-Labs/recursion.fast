/* Standalone reference calculation for dev-chain.sh. Little-endian hosts only.
 * No prover code. The domain bytes and statement fold follow Contract/Relation.lean.
 * Compile as a shared library for check-dev.py. */
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <assert.h>

typedef uint64_t u64;
typedef unsigned char byte;
typedef struct { byte d[32]; } Digest;

static u64 rol(u64 v, unsigned b) {
    return b ? (v << b) | (v >> (64-b)) : v;
}

static void keccak_f(u64 s[25]) {
    static const u64 rc[24] = {
        1, 0x8082, 0x800000000000808aULL, 0x8000000080008000ULL,
        0x808b, 0x80000001, 0x8000000080008081ULL, 0x8000000000008009ULL,
        0x8a, 0x88, 0x80008009, 0x8000000a,
        0x8000808b, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
        0x8000000000008002ULL, 0x8000000000000080ULL, 0x800a, 0x800000008000000aULL,
        0x8000000080008081ULL, 0x8000000000008080ULL, 0x80000001, 0x8000000080008008ULL
    };
    static const byte rot[25] = {0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
    for (int r=0;r<24;r++) {
        u64 b[25], c[5];
        for (int x=0;x<5;x++) c[x]=s[x]^s[x+5]^s[x+10]^s[x+15]^s[x+20];
        for (int x=0;x<5;x++) {
            u64 delta=c[(x+4)%5]^rol(c[(x+1)%5],1);
            for (int y=0;y<5;y++) {
                int i=x+5*y;
                b[y+5*((2*x+3*y)%5)]=rol(s[i]^delta,rot[i]);
            }
        }
        for (int y=0;y<25;y+=5)
            for (int x=0;x<5;x++)
                s[y+x]=b[y+x]^((~b[y+(x+1)%5])&b[y+(x+2)%5]);
        s[0]^=rc[r];
    }
}

void rf_hash(const byte *p, size_t n, byte out[32]) {
    u64 state[25]={0};
    byte *s=(byte *)state;
    while (n>=136) {
        for (int j=0;j<136;j++) s[j]^=p[j];
        keccak_f(state);
        p+=136;
        n-=136;
    }
    for (size_t j=0;j<n;j++) s[j]^=p[j];
    s[n]^=1;
    s[135]^=128;
    keccak_f(state);
    memcpy(out,s,32);
}

static u64 splitmix(u64 *s) {
    *s+=0x9e3779b97f4a7c15ULL;
    u64 z=*s;
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}

/* Binary carry stack uses only 18 digests. Each leaf is a 32-byte block. */
unsigned rf_root(u64 seed, byte out[32]) {
    const unsigned n=1u<<17;
    u64 s=seed^n;
    Digest stack[18], current;
    byte m[65];
    unsigned count=0;
    for (unsigned i=0;i<n;i++) {
        m[0]=0x48;
        for (int j=0;j<4;j++) {
            u64 v=splitmix(&s);
            memcpy(m+1+8*j,&v,8);
        }
        rf_hash(m,33,current.d);
        count++;
        int height=0;
        for (unsigned k=i;k&1;k>>=1) {
            m[0]=0x44;
            memcpy(m+1,stack[height++].d,32);
            memcpy(m+33,current.d,32);
            rf_hash(m,65,current.d);
            count++;
        }
        stack[height]=current;
    }
    memcpy(out,stack[17].d,32);
    return count;
}
