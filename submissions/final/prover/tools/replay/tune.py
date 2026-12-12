"""Reproduce the v4 release from 479c26b9, or check a new Rust export before applying the same changes."""

import argparse
import hashlib
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
BASE = "a17ea10ac138554aa88483b01f760c8c6a68544f1eb34092fbbdcac7e1e93019"
SKIP = "4b642b8c94e4be3713d70c3f5d700dfa27252388bb06573796865ef4ff2817d2"
# These are the exact five original inline kernels, including operand registers.
EXTENSIONS = (
    "1c0bc891384405f01ab86ef7156e9a69049b16d8d67c0fc6696000bc685833f8",
    "273c8046c805bbb822396781bb7672137aa82c9d23e036ef9ce51ceb6e8db3a7",
    "e20523358d04749a1ef279ee0b5bab86acfd52f6919e5d4fe5eef2f80c3c2e39",
    "7b707ad53f28125e6e8e31d89c016a4361de031679516e32a2068bdb3fad97f2",
    "12f951d738a7e3ae723bf051ecfa64bd183d6972d0c7fdad80ff8ec98b81ca7a",
)
BLOCK = re.compile(r"\t#APP\n(.*?)\t#NO_APP\n", re.S)
KERNEL = re.compile(
    r"^_R\w+keccak_gkr\d+skip_gfni9SkipBlock\w*:\n(.*?)^\s*\.size", re.M | re.S
)


def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()


def extensions(text):
    return [m for m in BLOCK.finditer(text) if len(m[1].splitlines()) >= 350]


def transform(text, rebuilt=False):
    if not rebuilt and digest(text) != BASE:
        raise ValueError("Expected the archived 479c26b9 v4 assembly.")
    # Rust crate IDs and LTO function order can depend on the build directory.
    # Require the same selector, preparation and vector loops modulo local label numbers.
    (kernel,) = [m[1] for m in KERNEL.finditer(text) if m[1].count("vgf2p8") > 80]
    num = re.search(r"^\.LBB(\d+)_", kernel, re.M)[1]
    scope = kernel[kernel.index(f".LBB{num}_21:") : kernel.index(f".LBB{num}_32:")]
    scope = re.sub(r"\.L(BB|CPI)" + num + r"_", r".L\1_", scope)
    scope = re.sub(r"\.Lanon\.[a-f0-9]{32}\.\d+", ".Lanon", scope)
    if digest(scope) != SKIP:
        raise ValueError("changed skip control flow or instruction sequence")
    original = extensions(text)
    keys = [digest(m[1]) for m in original]
    if sorted(keys) != sorted(EXTENSIONS):
        raise ValueError("changed extension kernels or register assignments")

    def module(name):
        return runpy.run_path(str(HERE / (name + ".py")))

    # The Keccak pass checks all round-output expressions before replacement.
    text = module("keccak")["transform"](text)
    text = module("gfni")["transform"](text)
    text = module("alternate")["transform"](text, num)
    pairs = dict(zip(keys, zip(original, extensions(text), strict=True), strict=True))
    # Transfer the two rewrites to the large-layer four-block path. Require a
    # register-renamed identical copy, even with the per-block digest checks.
    replacements = []
    for key, idx, regs in zip(
        EXTENSIONS[2:],
        (0, 0, 1),
        (("rdx", "rcx", "rax"), ("rdi", "rcx", "rax"), ("rax", "rdx", "rcx")),
        strict=True,
    ):
        before, after = pairs[EXTENSIONS[idx]]
        initial, target = pairs[key]
        layout = dict(zip(("rsi", "rax", "rcx"), regs, strict=True))

        def remap(code):
            return re.sub(r"\(%(\w+)\)", lambda m: "(%" + layout[m[1]] + ")", code)

        if remap(before[1]) != initial[1] or initial[1] != target[1]:
            raise ValueError("four-block extension differs from the checked kernel")
        replacements.append((target.start(1), target.end(1), remap(after[1])))
    for start, end, code in sorted(replacements, reverse=True):
        text = text[:start] + code + text[end:]
    return text


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--rebuilt",
        action="store_true",
        help="verify the hot code independently of Rust symbol ordering",
    )
    parser.add_argument("source", type=Path)
    parser.add_argument("dest", type=Path)
    args = parser.parse_args()
    if args.source.resolve() == args.dest.resolve():
        raise ValueError("Use a separate output")
    args.dest.write_text(transform(args.source.read_text(), args.rebuilt))
