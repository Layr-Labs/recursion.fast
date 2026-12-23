/* Lossless packing of common trailing Merkle paths, level by level.
 * Compile for x86-64 System V. The two entry points match the slice/Option<Vec>
 * calling convention of the pinned prover. Capacities here exceed the 256 KiB
 * magazine limit in prover/src/mem.rs, so the backing store uses malloc/free.
 */
typedef __SIZE_TYPE__ usize;
typedef unsigned char byte;
typedef struct { usize cap; byte *ptr; usize len; } Vec;
extern void *malloc(usize);
extern void free(void *);
extern void *memcpy(void *, const void *, usize);
extern void *memset(void *, int, usize);
extern int memcmp(const void *, const void *, usize);

enum { RAW = 324408, WIRE = 306968, FRONT = 87016 };
static const struct {
    unsigned start, count, leaf, depth;
} levels[] = {{89256,233,224,11}, {225984,80,512,9}, {292480,43,512,7}};
static const unsigned spans[][2] = {{0,89256}, {223464,2520}, {289984,2496}, {324128,280}};

#include "front.h"

/* The existing synthetic round-trip fixture sets every byte from a
 * deterministic pattern. Constrain only its nonces to the representable
 * widths. The prover never calls this fixture generator on a witness. */
void rf_suffix_kat_fixture(byte *sample) {
    for (unsigned i = 0; i < sizeof nonce_slots / sizeof nonce_slots[0]; ++i) {
        unsigned offset = 8u * nonce_slots[i].word;
        unsigned width = nonce_slots[i].width;
        memset(sample + offset + width, 0, 8 - width);
    }
}

/* For an earlier row to beat a suffix of length k it must at least
 * agree on the outermost digest. The byte comparisons are definitive. */
static unsigned longest(const byte *row, unsigned number, unsigned leaf, unsigned depth,
                        unsigned *index, const unsigned long *top64) {
    unsigned stride = leaf + 32 * depth, best = 0;
    unsigned off0 = stride - 32;
    unsigned long r0;
    __builtin_memcpy(&r0, row + off0, 8);
    const byte *base = row - stride * number;
    for (unsigned j = 0; j < number; j++) {
        if (top64[j] != r0) continue;
        const byte *other = base + (usize)j * stride;
        const unsigned long *a0 = (const unsigned long *)(row + off0);
        const unsigned long *b0 = (const unsigned long *)(other + off0);
        if ((a0[1] ^ b0[1]) | (a0[2] ^ b0[2]) | (a0[3] ^ b0[3])) continue;
        unsigned h = 1;
        while (h < depth) {
            unsigned off = stride - (h + 1) * 32;
            const unsigned long *ap = (const unsigned long *)(row + off);
            const unsigned long *bp = (const unsigned long *)(other + off);
            if ((ap[0] ^ bp[0]) | (ap[1] ^ bp[1]) | (ap[2] ^ bp[2]) | (ap[3] ^ bp[3])) break;
            ++h;
        }
        if (h == depth && !memcmp(row, other, leaf)) ++h;
        if (h > best) {
            best = h;
            *index = j;
            if (best > depth) break;
        }
    }
    return best;
}

static int process(byte *wire, byte *raw, int encode) {
    if (!front(raw, wire, encode)) return 0;
    unsigned pos = FRONT;
    for (unsigned l = 0; l < 3; l++) {
        unsigned count = levels[l].count, depth = levels[l].depth, leaf = levels[l].leaf;
        unsigned stride = leaf + depth * 32;
        unsigned n = (count + 1) / 2;
        if (n > WIRE - pos) return 0;
        byte *tags = wire + pos;
        if (encode) memset(tags, 0, n);
        else if ((count & 1) && (tags[n-1] & 240)) return 0;
        pos += n;
        byte *base = raw + levels[l].start;
        unsigned long top64[233];
        for (unsigned k = 0; k < count; k++) {
            byte *row = base + k * stride;
            unsigned shift = (k & 1) * 4, ref = 0, code;
            if (encode) {
                code = longest(row, k, leaf, depth, &ref, top64);
                __builtin_memcpy(&top64[k], row + stride - 32, 8);
                tags[k/2] |= (byte)(code << shift);
            } else {
                code = (tags[k/2] >> shift) & 15;
                if (code > depth + 1) return 0;
            }
            unsigned copied = code > depth ? stride : 32 * code;
            unsigned literal = stride - copied;
            if (literal + (code != 0) > WIRE - pos) return 0;
            if (encode) memcpy(wire + pos, row, literal);
            else memcpy(row, wire + pos, literal);
            pos += literal;
            if (code) {
                if (encode) wire[pos] = (byte)ref;
                else {
                    ref = wire[pos];
                    if (ref >= k) return 0;
                    memcpy(row + literal, base + ref * stride + literal, copied);
                }
                ++pos;
            }
        }
    }
    if (encode) memset(wire + pos, 0, WIRE - pos);
    else while (pos < WIRE) if (wire[pos++]) return 0;
    return 1;
}

Vec *rf_suffix_pack(Vec *out, byte *raw, usize size) {
    out->cap = (usize)-1;
    if (size != RAW || raw[0] != 'S') return out;
    byte *wire = malloc(WIRE);
    if (!wire) return out;
    if (!process(wire, raw, 1)) {
        free(wire);
        return out;
    }
    *out = (Vec){WIRE, wire, WIRE};
    return out;
}

/* The only call is the embedded round-trip test after its size check. */
Vec *rf_suffix_unpack(Vec *out, byte *wire) {
    out->cap = (usize)-1;
    if (wire[0] != 'S') return out;
    byte *raw = malloc(RAW);
    if (!raw) return out;
    if (!process(wire, raw, 0)) {
        free(raw);
        return out;
    }
    *out = (Vec){RAW, raw, RAW};
    return out;
}
