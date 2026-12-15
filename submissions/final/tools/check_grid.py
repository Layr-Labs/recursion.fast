"""Independent bit-polynomial check of the fixed-grid arithmetic without rustc."""
from random import Random

MASK = (1 << 64) - 1
MODULUS = (1 << 64) | 0x1B


def mul(a, b):
    # Form the polynomial product then reduce it by binary long division.
    p = 0
    while b:
        p ^= a << ((b & -b).bit_length()-1)
        b &= b - 1
    while p > MASK:
        p ^= MODULUS << (p.bit_length()-65)
    return p


def power(a, n):
    value = 1
    for bit in bin(n)[2:]:
        value = mul(value, value)
        if bit == "1":
            value = mul(value, a)
    return value


def scale(v, x):
    return mul(v & MASK, x) | (mul(v >> 64, x) << 64)


def evaluate(h, x):
    y = 0
    for c in reversed(h):
        y = c ^ scale(y, x)
    return y


def reconstruct(values, u, v, inv, powers):
    h = [y ^ scale(u ^ scale(v,i), powers[i]) for i,y in enumerate(values)]
    for k in range(1,42):
        for i in range(41,k-1,-1):
            h[i] = scale(h[i] ^ h[i-1], inv[i^(i-k)])
    for k in range(40,0,-1):
        for i in range(k,41):
            h[i] ^= scale(h[i+1], k)
    return h + [u,v]


def matrix():
    nodes = [mul(x, x) ^ x for x in range(0, 42, 2)]
    assert len(set(nodes)) == 21 and nodes[0] == 0
    assert nodes == [mul(x, x) ^ x for x in range(1, 42, 2)]
    m = [1]
    for x in nodes:
        m = [a ^ mul(b, x) for a, b in zip([0] + m, m + [0])]
    assert len(m) == 22 and m[0] == 0 and m[-1] == 1
    cols = []
    for i, x in enumerate(nodes):
        q = []
        r = 0
        for c in reversed(m[1:]):
            r = c ^ mul(r, x)
            q.append(r)
        assert m[0] == mul(r, x)
        q.reverse()
        d = evaluate(q, x)
        inv = power(d, (1 << 64) - 2)
        assert mul(inv,d) == 1
        col = [mul(c, inv) for c in q]
        assert [evaluate(col,u) for u in nodes] == [int(i == j) for j in range(21)]
        cols.append(col)
    cols.extend([m[:-1], [0]*21, [0]*21])
    return list(zip(*cols))[1:]


def paired(values, lo, top, rows):
    b = [v ^ w for v, w in zip(values[::2], values[1::2])]
    a = [v ^ scale(w, 2*i) for i, (v, w) in enumerate(zip(values[::2], b))]
    a.extend([lo ^ top,0,0])
    b.extend([top,0,0])
    for vec in [a,b]:
        inputs = vec.copy()
        for i, row in enumerate(rows):
            total = 0
            for x, c in zip(inputs,row,strict=True):
                total ^= scale(x, c)
            vec[i+1] = total
    h = [0] * 44
    for j in range(22):
        k = j
        while True:
            h[j+k] ^= a[j]
            h[j+k+1] ^= b[j]
            if k == 0:
                break
            k = (k-1) & j
    return h


def main():
    inv = [1]*64
    for i in range(2,64):
        inv[i] = mul(inv[i-1], i)
    reciprocal = power(inv[-1], (1 << 64) - 2)
    for i in range(63,1,-1):
        inv[i] = mul(reciprocal, inv[i-1])
        reciprocal = mul(reciprocal, i)
    assert all(mul(i,inv[i]) == 1 for i in range(1,64))
    differences = {i^j for i in range(42) for j in range(i)}
    assert differences == set(range(1,64))
    powers = [power(i,42) for i in range(42)]
    rows = matrix()
    assert len(rows) == 20 and len(rows[0]) == 24
    rng = Random(0x45_8349_9387)
    for case in range(153):
        expected = [0]*44
        if case < 88:
            expected[case//2] = 1 << (64*(case%2))
        elif case > 88:
            expected = [rng.getrandbits(128) for _ in range(44)]
        values = [evaluate(expected,i) for i in range(42)]
        assert reconstruct(values,expected[42],expected[43],inv,powers) == expected, case
        assert paired(values, expected[42], expected[43], rows) == expected, case
    print("Batched and paired passed 88 basis monomials, zero, and 64 dense reconstructions.")
    print("21 Lagrange columns evaluated correctly on the full folded grid.")
    print("Padded matrix bytes", len(rows)*len(rows[0])*8)
    print("Mixed products per call, batched", 861+820+84, "paired", 2*20*24+21)
    print("Recomposition F128 XORs", sum(2<<j.bit_count() for j in range(22)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
