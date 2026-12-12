"""Postprocess a suffixed GNU assembly file from the pinned P17 build."""

from pathlib import Path
import re
import runpy
import sys

HERE = Path(__file__).resolve().parent


def tune(text, variant):
    # The aligned nonce kernel XORs the tested lane. Its generic caller
    # requires replacement. A nonzero lane must use the existing fallback.
    pattern = (
        r"^_R\w+9keccak2565lanes11first_nonce_lvm_"
        + variant
        + r":\n.{0,950}?\tcmpq\t\$16, %rsi\n\tmovq\t%rcx, 56\(%rsp\)\n\tjae\t(\.LBB\d+_1)\n"
    )
    sites = list(re.finditer(pattern, text, re.S | re.M))
    if len(sites) != 1:
        raise ValueError("Check the first_nonce ABI before rebuilding")
    match = sites[0]
    branch = f"\tcmpq\t$0, (%rdi,%rsi,8)\n\tjne\t{match[1]}\n"
    text = text[: match.end()] + branch + text[match.end() :]
    if variant == "v4":
        for name, function in (
            ("registers", "rewrite"),
            ("keccak", "transform"),
            ("chi", "patch"),
            ("gfni", "transform"),
            ("ntt", "patched"),
        ):
            text = runpy.run_path(str(HERE / (name + ".py")))[function](text)
    return text


if __name__ == "__main__":
    variant, source, output = sys.argv[1:]
    if variant not in ("v4", "v4p") or Path(source).resolve() == Path(output).resolve():
        raise SystemExit("Pass v4 or v4p, the emitted assembly, and a distinct output")
    Path(output).write_text(tune(Path(source).read_text(), variant))
