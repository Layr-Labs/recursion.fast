#!/usr/bin/env python3
"""Deterministic Zen-4 strict backward-branch loop-header alignment (.p2align 5).

Parses a GNU-as .s file function by function, selects hot NTT/GKR/Keccak kernels,
identifies local labels targeted strictly by a backward jump (j* .L... appearing
later in the same function), and inserts `\t.p2align\t5` immediately before each
such loop header unless already preceded by `.p2align`.

Zero instructions are added, removed, or reordered — only alignment directives.
"""
import re
import sys

HOT_SUBSTRINGS = (
    "rf_chi_quad",
    "rf_fused_round",
    "rf_t24_theta",
    "GatheredPass3run",
    "Rebuild3run",
    "12warm_scratch",
)

LABEL_DEF_RE = re.compile(r"^(\.L[A-Za-z0-9_$.]+):\s*(?:#.*)?$")
BRANCH_RE = re.compile(r"^\s+j[a-z]+\s+(\.L[A-Za-z0-9_$.]+)\b")
FUNC_START_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_$.]*):\s*(?:#.*)?$")


def is_hot(fn_name: str) -> bool:
    return any(sub in fn_name for sub in HOT_SUBSTRINGS)


def process_function(fn_name: str, lines: list[str]) -> tuple[list[str], int]:
    if not fn_name or not is_hot(fn_name):
        return lines, 0

    label_pos: dict[str, int] = {}
    for idx, line in enumerate(lines):
        m = LABEL_DEF_RE.match(line)
        if m:
            label_pos[m.group(1)] = idx

    backward_targets: set[str] = set()
    for idx, line in enumerate(lines):
        m = BRANCH_RE.match(line)
        if m:
            tgt = m.group(1)
            if tgt in label_pos and label_pos[tgt] < idx:
                backward_targets.add(tgt)

    if not backward_targets:
        return lines, 0

    out: list[str] = []
    inserted = 0
    for line in lines:
        m = LABEL_DEF_RE.match(line)
        if m and m.group(1) in backward_targets:
            # Skip if previous non-comment/non-cfi line is already .p2align
            prev_aligned = False
            for prev in reversed(out):
                s = prev.strip()
                if not s or s.startswith("#") or s.startswith(".cfi_"):
                    continue
                if s.startswith(".p2align") or s.startswith(".align"):
                    prev_aligned = True
                break
            if not prev_aligned:
                out.append("\t.p2align\t5\n")
                inserted += 1
        out.append(line)
    return out, inserted


def main() -> None:
    if len(sys.argv) != 3:
        raise SystemExit("usage: zen4-align.py IN.s OUT.s")
    src, dst = sys.argv[1], sys.argv[2]
    with open(src, "r", encoding="utf-8") as fh:
        lines = fh.readlines()

    out: list[str] = []
    cur_fn = ""
    cur_lines: list[str] = []
    total_inserted = 0
    fn_counts: dict[str, int] = {}

    def flush() -> None:
        nonlocal total_inserted
        if not cur_lines:
            return
        proc, ins = process_function(cur_fn, cur_lines)
        out.extend(proc)
        if ins:
            total_inserted += ins
            fn_counts[cur_fn] = fn_counts.get(cur_fn, 0) + ins

    for line in lines:
        m = FUNC_START_RE.match(line)
        if m and not line.startswith(".L"):
            flush()
            cur_fn = m.group(1)
            cur_lines = [line]
        else:
            cur_lines.append(line)
    flush()

    with open(dst, "w", encoding="utf-8", newline="\n") as fh:
        fh.writelines(out)

    print(f"zen4-align: inserted {total_inserted} .p2align 5 directives across {len(fn_counts)} hot functions")
    for k, v in sorted(fn_counts.items(), key=lambda x: -x[1])[:15]:
        print(f"  {v:3d} : {k}")


if __name__ == "__main__":
    main()
