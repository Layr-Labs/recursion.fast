"""Compare the first compact opening to all 35 projected oracle queries.

Use python3 -IB tools/check_rows.py FILE.signed. The official verifier also
checks the opening paths, oracle signatures and the entire chain of claims.
"""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
BASIS = (ROOT / "prover/crates/verifier/src/subdomain.rs").read_text().split("pub const BASIS")[1].split("];")[0]
WORDS = [int(x, 16) for x in re.findall("0x[a-f0-9]+", BASIS)][:32]
NARROW = {6, 7, 8, 10, 12}  # positions in the 32 dynamic words, descending lane order


def projected(wire):
    """Convert five compact coordinates to their folded words in the keyed leaf."""
    assert len(wire) == 236
    wide = bytearray()
    folded = bytearray()
    offset = 0
    for i in range(32):
        if i in NARROW:
            c = int.from_bytes(wire[offset:offset + 4], "little")
            word = 0
            for j, basis in enumerate(WORDS):
                if c >> j & 1:
                    word ^= basis
            folded.extend(((word >> 32) ^ (word & 0xffffffff)).to_bytes(4, "little"))
            offset += 4
        else:
            wide.extend(wire[offset:offset + 8])
            offset += 8
    assert (offset, len(wide), len(folded)) == (236, 216, 20)
    return bytes(wide + folded + b"\x01")


def check(path):
    assert path.stat().st_size <= 1048576
    with path.open("rb") as f:
        def read(n):
            assert 0 <= n <= 1048576
            block = f.read(n)
            assert len(block) == n
            return block

        def length():
            return int.from_bytes(read(8), "little")

        proof = read(length())
        assert len(proof) in (72922, 73037, 73122, 73235, 73322, 73378, 73463, 73577, 73663, 73777)
        queries = []
        assert length() == 2201
        for _ in range(2201):
            q = read(length())
            if len(q) == 237:
                assert q[-1] == 1
                queries.append(q)
            read(32)
    assert len(queries) == 35
    offsets = {14716}
    seen = set()
    for q in queries:
        # Identical leaf queries may represent distinct positions. A repeated
        # position, however, has only one wire entry in a multiproof.
        nxt = {p + 236 for p in offsets if projected(proof[p:p + 236]) == q}
        if q in seen:
            nxt.update(offsets)
        assert nxt, "wire row does not match the projected oracle query"
        offsets = nxt
        seen.add(q)
    print(path.name, len(proof), "bytes,", len(queries), "queries,", len(seen), "distinct projected leaves")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+")
    for path in parser.parse_args().files:
        check(path)
