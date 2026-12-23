/* Bounded selection for the 3L-766 opening suffix codec. Only the three
 * draw_positions calls use this routine. In each proof the levels run
 * sequentially on one thread. Level zero starts a fresh byte budget. */
typedef unsigned long word;
typedef struct { word lanes[4]; } Digest;
typedef struct {
    word present;
    Digest digest;
    word nonce;
    word tested;
} Hit;

/* System V interfaces of the pinned assembly's Oracle methods. */
typedef void (*Ask)(Digest *, const void *, const void *, word);
typedef void (*Batch)(const void *, const void *, word, word, Digest *, word);
typedef void (*Least)(Hit *, const void *, const void *, word, word, unsigned);
static _Thread_local unsigned credit;

static unsigned savings(const Digest *first, const void *oracle, Ask ask, unsigned level, unsigned min_to_beat) {
    const unsigned height[] = {18, 15, 13}, count[] = {233, 80, 43};
    const unsigned h = height[level], n = count[level], path = 11 - 2 * level;
    unsigned positions[233], filled = 0;
    Digest current = *first;
    for (;;) {
        __uint128_t bits = ((__uint128_t)current.lanes[1] << 64) | current.lanes[0];
        for (unsigned j = 0; j < 128 / h && filled < n; ++j, bits >>= h) {
            unsigned p = (unsigned)bits & ((1u << h) - 1);
            unsigned k = filled++;
            while (k && positions[k-1] > p) {
                positions[k] = positions[k-1];
                --k;
            }
            positions[k] = p;
        }
        if (filled == n) break;
        if (min_to_beat > 0 && (n - filled) <= 30) {
            unsigned leaf = level ? 512u : 224u;
            unsigned max_inc = 32u * path - 1u + leaf;
            unsigned cur = 0;
            for (unsigned t = 1; t < filled; ++t) {
                unsigned x = positions[t-1] ^ positions[t];
                unsigned split = x ? 32 - __builtin_clz(x) : 0;
                if (split < path) cur += 32 * (path - split) - 1;
                if (!x) cur += leaf;
            }
            if (cur + (n - filled) * max_inc < min_to_beat) return 0;
        }
        Digest next;
        ask(&next, oracle, &current, sizeof current);
        current = next;
    }
    /* For each height, one literal per occupied prefix bucket. Sorted
     * neighbors count exactly the other occupants. A nonempty match costs
     * one reference byte, and a duplicate position also saves its leaf. */
    unsigned saved = 0;
    for (unsigned i = 1; i < n; ++i) {
        unsigned x = positions[i-1] ^ positions[i];
        unsigned split = x ? 32 - __builtin_clz(x) : 0;
        if (split < path) saved += 32 * (path - split) - 1;
        if (!x) saved += level ? 512 : 224;
    }
    return saved;
}

enum { WINDOW = 1024 };
static void scan(Hit *hit, const void *oracle, const void *prefix, word length,
                 word from, unsigned g, Batch batch) {
    Digest out[WINDOW];
    for (word offset = 0;; offset += WINDOW) {
        batch(oracle, prefix, length, from + offset, out, WINDOW);
        for (unsigned i = 0; i < WINDOW; ++i) {
            if (out[i].lanes[2] >> (64 - g)) continue;
            *hit = (Hit){1, out[i], from + offset + i, offset + WINDOW};
            return;
        }
    }
}

/* Ground supplies a pointer to the oracle table instead of its usual
 * initial zero nonce. The original ground code records the winning
 * digest, nonce, trace and subsequent draws exactly once. */
void rf_select(Hit *out, const void *oracle, const void *prefix, word length,
               const void *const *table, unsigned g) {
    Ask ask = (Ask)table[3];
    Batch batch = (Batch)table[5];
    Least least = (Least)table[17];
    if (g < 12 || g > 14) {
        least(out, oracle, prefix, length, 0, g);
        return;
    }
    const unsigned level = 14 - g;
    if (level == 0) credit = 0;
    const unsigned goal[] = {6453, 8671, 10083};
    unsigned best = 0;
    word from = 0, total = 0;
    for (unsigned i = 0; i < (128u << level); ++i) {
        Hit hit;
        least(&hit, oracle, prefix, length, from, g);
        if (!hit.present) scan(&hit, oracle, prefix, length, from, g, batch);
        total += hit.tested;
        unsigned saved = savings(&hit.digest, oracle, ask, level, i ? best + 1 : 0);
        if (!i || saved > best) {
            *out = hit;
            best = saved;
            if (best + credit >= goal[level]) break;
        }
        from = hit.nonce + 1;
    }
    credit += best;
    out->tested = total;
}
