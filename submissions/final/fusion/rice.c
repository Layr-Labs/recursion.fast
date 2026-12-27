/* In-place encoder for the final proof. The caller retains the key in the proof.
   Input contains exactly the proof bytes, without the length, log or signature.
   The function returns zero on an unsupported input and leaves it unchanged.
   Only use this for a final proof that uses the shared-round layout. */
#include <stddef.h>
#include <stdint.h>
#define memcpy __builtin_memcpy
#define memset __builtin_memset

static const uint8_t widths[] = {
    11,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,7,7,7,
    7,7,8,8,8,8,8,8,8,8,8,8,7,6,7,7,7,7,7,7,
    7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,8,7,
    7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,
    7,7,7,8,7,20,21,8,23,23,23,22,17,30,11,18,18,18,17,11,
    30,11,12,12,13,12,34
};
static const uint8_t lows[] = {
    5,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,
    1,1,2,2,2,2,2,2,2,2,2,2,1,0,1,1,1,1,1,1,
    1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,
    1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
    1,1,1,2,1,13,15,1,16,16,16,15,10,23,10,11,11,11,10,5,
    23,4,5,5,6,5,23
};
_Static_assert(sizeof(widths) == 107 && sizeof(lows) == 107, "nonce count");

static uint64_t getbit(const uint8_t *p, size_t i) {
    return (p[i/8] >> (i%8)) & 1u;
}
static void setbit(uint8_t *p, size_t i) {
    p[i/8] |= (uint8_t)(1u << (i%8));
}

static size_t encode_nonces(uint8_t dst[126], const uint8_t src[126]) {
    size_t r = 0, w = 0;
    memset(dst, 0, 126);
    for (size_t i = 0; i < 107; ++i) {
        uint64_t x = 0;
        for (size_t j = 0; j < widths[i]; ++j) x |= getbit(src, r++) << j;
        uint64_t q = x >> lows[i];
        if (lows[i] + q + 1 >= 64 || w + lows[i] + q + 1 > 896) {
            memcpy(dst, src, 126);
            return 126;
        }
        for (size_t j = 0; j < lows[i]; ++j) {
            if ((x >> j) & 1u) setbit(dst, w);
            ++w;
        }
        w += (size_t)q;
        setbit(dst, w++);
    }
    return (w + 7) / 8;
}


size_t rice_terminal(uint8_t *p, size_t size) {
    if (!p || size < 20728 || size > 134217728 || p[0] != 83 || p[7] != 3) return 0;
    uint8_t nonces[126], stream[126];
    memcpy(nonces, p + 1, 6);
    memcpy(nonces + 6, p + 4792, 72);
    memcpy(nonces + 78, p + 6272, 48);
    const size_t n = encode_nonces(stream, nonces);
    if (n < 57 || n > 112) return p[6319] <= 56 ? size : 0;
    size_t shortened = size - (125 - n);
    if (shortened < 20728) return p[6319] <= 56 ? size : 0;
    memcpy(stream + n, p + shortened, 125 - n);
    memcpy(p + 4792, stream, 72);
    memcpy(p + 6272, stream + 72, 47);
    memcpy(p + 1, stream + 119, 6);
    p[6319] = (uint8_t)n;
    return shortened;
}
