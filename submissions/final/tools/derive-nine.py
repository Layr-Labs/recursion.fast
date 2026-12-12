"""Historical generator for the 77,266-byte parent. Compares tiers when run in that parent checkout."""
import argparse
import hashlib
import re
from pathlib import Path

HERE = Path(__file__).resolve().parents[1] / "prover"
ORIGINALS = {'v2': '6614f271d1baf1195762a78f860f7fd83b6a82b0a3ef6a6253d6daf2a73af73c', 'v4': '5d7781b952727b22cebc80198be55b89a5076526e1e42aa254ec77c9cb1851cd', 'v4p': 'd4d6b8ff238aadc4d9b18dfaeab599edf48ef82ce3faf85640127e518c0aefcd'}

def derive(original, tier):
    if hashlib.sha256(original).hexdigest() != ORIGINALS[tier]:
        raise ValueError("expected w43 from 22959cbbbc57a58b4bf44ee18e24b2a20585a2a6")
    src = original.decode()
    section = f"9open_impl_lvm_{tier}:"
    assert src.count(section) == 1
    start = src.index(section)
    end = src.index("10Transcript6ground_lvm_" + tier, start)
    body = src[start:end]
    # Shape.qs = 2148 identifies terminal B, while the streaming shape uses 4284.
    # Enforce the same stack bound as the new Lean verifier before opening.
    guard = re.search(r"\tcmpq\t48\((%\w+)\), (%\w+)\n\tja\t(\.LBB\w+)", body)
    sh, count, fail = guard.groups()
    label = ".Lnine_stream_" + tier
    body = body[:guard.start()] + (
        f"\tcmpq\t$2148, 80({sh})\n\tjne\t{label}\n"
        f"\tcmpq\t$9, {count}\n\tja\t{fail}\n{label}:\n"
    ) + body[guard.start():]
    # Only the batch challenge changes. The old field allocator still reserves
    # 23 bits for the nonce, exactly as in the new Rust wire_nonce_bits.
    load = "\tmovl\t112(%rax), %edx\n"
    assert body.count(load) == 1
    label = ".Lnine_grind_" + tier
    body = body.replace(load, load +
        f"\tcmpq\t$2148, 80(%rax)\n\tjne\t{label}\n\tmovl\t$12, %edx\n{label}:\n")
    src = src[:start] + body + src[end:]
    for value, expected in ((62598,2), (62599,1), (62600,10), (77310,2)):
        src, n = re.subn(r"\$" + str(value) + r"\b", "$" + str(value - 44), src)
        assert n == expected
    # The older T0_Q35 expression added 280 to the 44-word target instead of subtracting it.
    src, n = re.subn(r"\$29871\b", "$29283", src)
    assert n == 2
    # Rust's assert_eq! panic records store two more u64 literals in .rodata.
    for marker, value in [(r'"\210\364\000\000\000\000\000"',62556),
                          (r'"\376-\001\000\000\000\000"',77266)]:
        assert src.count(marker) == 1
        src = src.replace(marker, '"' + ''.join(f'\\{b:03o}' for b in value.to_bytes(8, "little")[:7]) + '"')
    return src.encode()

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("w43_prover", type=Path, help="unmodified w43 prover directory")
    parser.add_argument("--output", type=Path, help="create a new directory for regenerated files")
    args = parser.parse_args()
    if args.output:
        args.output.mkdir()
    for t in ORIGINALS:
        filename = f"prover-{t}.s"
        result = derive((args.w43_prover / filename).read_bytes(), t)
        if args.output:
            (args.output / filename).write_bytes(result)
        elif result != (HERE / filename).read_bytes():
            raise SystemExit(f"mismatch in {filename}")
        print(filename, hashlib.sha256(result).hexdigest())
