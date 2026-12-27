/* Compact transport for the every-track Mask27 front. The escape decoder is
 * adapted from soispoke's f08678ec-f64e-46ec-96b8-4b34d304b914. The vector
 * allocation and fallback conventions are those of the calling prover tier. */
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include "layout.inc"

struct byte_vec {
    uint64_t capacity;
    uint8_t *data;
    uint64_t length;
};
typedef uint8_t *(*alloc_fn)(size_t, size_t);
typedef void (*free_fn)(uint8_t *, size_t, size_t);

static uint64_t get64(const uint8_t *p) {
    uint64_t x;
    memcpy(&x, p, sizeof(x));
    return x;
}

static void put64(uint8_t *p, uint64_t x) {
    memcpy(p, &x, sizeof(x));
}

static uint64_t ones(unsigned bits) {
    return (UINT64_C(1) << bits) - 1;
}

/* Return the number of bits written. Every escape specification fits in a
 * single 64-bit window. The caller has cleared the whole destination. */
static unsigned encode(uint64_t x, const struct code *c, uint64_t *bits) {
    const uint64_t m1 = ones(c->a);
    if (x < m1) {
        *bits = x;
        return c->a;
    }
    const uint64_t m2 = ones(c->b);
    x -= m1;
    if (x < m2) {
        *bits = m1 | (x << c->a);
        return c->a + c->b;
    }
    x -= m2;
    if (x > ones(c->c)) return 0;
    *bits = ones(c->a + c->b) | (x << (c->a + c->b));
    return c->a + c->b + c->c;
}

static uint64_t decode(uint64_t bits, const struct code *c, unsigned *n) {
    uint64_t f = bits & ones(c->a);
    *n = c->a;
    if (f != ones(c->a)) return f;
    uint64_t g = (bits >> *n) & ones(c->b);
    *n += c->b;
    if (g != ones(c->b)) return f + g;
    uint64_t h = (bits >> *n) & ones(c->c);
    *n += c->c;
    return f + g + h;
}

static int compress(const uint8_t *raw, uint8_t *wire) {
    uint8_t *stream = wire + STREAM_OFFSET;
    unsigned p = 0, word = 0, field = 0, stored = 0;
    memset(stream, 0, STREAM_BYTES);
    for (unsigned i = 0; i < SEGMENTS; ++i) {
        const struct segment s = segments[i];
        if (s.kind == 0) {
            memcpy(wire + stored, raw + 8 * word, 8 * s.arg);
            stored += 8 * s.arg;
            word += s.arg;
        } else if (s.kind == 2) {
            if (get64(raw + 8 * word++) != get64(wire + s.arg)) return 0;
        } else {
            for (unsigned j = 0; j < s.arg; ++j) {
                uint64_t encoded;
                unsigned n = encode(get64(raw + 8 * word++), &codes[field++], &encoded);
                if (!n || p + n > 8 * STREAM_BYTES) return 0;
                for (unsigned k = 0; k < n; ++k)
                    stream[(p + k) >> 3] |= (uint8_t)(((encoded >> k) & 1) << ((p + k) & 7));
                p += n;
            }
        }
    }
    return word == LOGICAL_WORDS && stored == STREAM_OFFSET && field == CODED_WORDS;
}

/* The Lean decoder masks its stream word address to ten bits. Follow it
 * even on noncanonical compact proofs. The complete proof contains these
 * 1025 words; both loads are inside its checked length. */
static void expand(const uint8_t *wire, uint8_t *raw) {
    unsigned p = 0, word = 0, field = 0, stored = 0;
    for (unsigned i = 0; i < SEGMENTS; ++i) {
        const struct segment s = segments[i];
        if (s.kind == 0) {
            memcpy(raw + 8 * word, wire + stored, 8 * s.arg);
            stored += 8 * s.arg;
            word += s.arg;
        } else if (s.kind == 2) {
            put64(raw + 8 * word++, get64(wire + s.arg));
        } else {
            for (unsigned j = 0; j < s.arg; ++j) {
                const uint8_t *w = wire + STREAM_OFFSET + 8 * ((p >> 6) & 1023);
                const unsigned shift = p & 63;
                uint64_t bits = get64(w) >> shift;
                if (shift) bits |= get64(w + 8) << (64 - shift);
                unsigned n;
                put64(raw + 8 * word++, decode(bits, &codes[field++], &n));
                p += n;
            }
        }
    }
}

struct byte_vec *rf_pack_front(struct byte_vec *out, const uint8_t *raw,
                               size_t len, alloc_fn alloc, free_fn release) {
    out->capacity = UINT64_MAX;
    if (len != LOGICAL_WORDS * 8) return out;
    uint8_t *buf = alloc(SHORT_BYTES, 1);
    if (!buf) return out;
    if (!compress(raw, buf)) {
        release(buf, SHORT_BYTES, 1);
        return out;
    }
    *out = (struct byte_vec){SHORT_BYTES, buf, SHORT_BYTES};
    return out;
}

struct byte_vec *rf_expand_front(struct byte_vec *out, const uint8_t *wire,
                                 size_t len, alloc_fn alloc, free_fn release) {
    (void)release;
    out->capacity = UINT64_MAX;
    if (len < MIN_PROOF_BYTES || len > PROOF_BYTES) return out;
    uint8_t *buf = alloc(8 * LOGICAL_WORDS, 1);
    if (!buf) return out;
    expand(wire, buf);
    *out = (struct byte_vec){8 * LOGICAL_WORDS, buf, 8 * LOGICAL_WORDS};
    return out;
}

/* The setup KAT still compares all expanded bytes with its input. Supply a
 * vector in the new code's domain, including escapes on both short tiers. */
void rf_front_fixture(uint8_t *raw) {
    unsigned word = 0, field = 0, stored = 0;
    uint64_t static_words[STREAM_OFFSET / 8];
    for (unsigned i = 0; i < SEGMENTS; ++i) {
        const struct segment s = segments[i];
        if (s.kind == 0) {
            for (unsigned j = 0; j < s.arg; ++j)
                static_words[stored++] = get64(raw + 8 * word++);
        } else if (s.kind == 2) {
            put64(raw + 8 * word++, static_words[s.arg / 8]);
        } else {
            for (unsigned j = 0; j < s.arg; ++j) {
                const struct code c = codes[field];
                uint64_t x = field % 31 == 0 ? ones(c.a) + ones(c.b) + 1
                           : field % 9 == 0 ? ones(c.a) : field % 2;
                put64(raw + 8 * word++, x);
                ++field;
            }
        }
    }
}
