"""Compare two full6 OUT 1 all node,pureb runs from the baseline and this entry."""
import sys
from pathlib import Path


def signed(directory, part):
    data = (Path(directory) / part / "full6.signed").read_bytes()
    size = int.from_bytes(data[:8], "little")
    if len(data) < 8 + size + 8:
        raise ValueError(f"{directory}/{part} has a truncated signed proof")
    return data[8:8 + size], data[8 + size:]


def check(baseline, candidate):
    for part in ("leaf", "leaf2"):
        if signed(baseline, part) != signed(candidate, part):
            raise ValueError(f"{part} changed")
    old, old_trace = signed(baseline, "node")
    new, new_trace = signed(candidate, "node")
    if len(new) != 116_744 or old != new + bytes(8):
        raise ValueError("expected exactly eight trailing zero bytes removed")
    if old_trace != new_trace:
        raise ValueError("final oracle trace or signature changed")
    print(f"Identical leaves, trace and signature. Final proof shrank from {len(old)} to {len(new)} bytes.")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: check-compact.py BASELINE_OUT CANDIDATE_OUT")
    check(*sys.argv[1:])
