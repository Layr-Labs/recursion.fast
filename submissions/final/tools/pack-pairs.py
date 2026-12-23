#!/usr/bin/env python3
"""Regenerate the Lean pair tables from the original single-layer LZ4 modules.

Use liblz4 1.10.0 for byte-identical output. Pass the original lean directory
and a separate output directory. Compare the printed lengths to the arguments
of expandPairTable in Lvm6VPhiP6.lean.
"""

import argparse
import ctypes
import ctypes.util
import hashlib
from pathlib import Path
import re

TABLES = {
    "Plain": (4324514, "553f49f66f2340527b5e94cc09626b14db3cc5b4c114f1f45fd127d65c720faf"),
    "Even": (3380790, "aa61d448bee40e2db7aeaa7998d4f27af3f822b5afbdb321c92adf62184cebca"),
    "Odd": (404426, "b2d796260f4851a10d6c2c406fddffc49549444fb1a7c11115d65e6229200ab7"),
}


def compress(lib, data):
    buffer = ctypes.create_string_buffer(lib.LZ4_compressBound(len(data)))
    size = lib.LZ4_compress_HC(data, buffer, len(data), len(buffer), 12)
    if size <= 0:
        raise ValueError("LZ4 compression failed")
    return buffer.raw[:size]


def decompress(lib, data, size):
    buffer = ctypes.create_string_buffer(size)
    if lib.LZ4_decompress_safe(data, buffer, len(data), size) != size:
        raise ValueError("unexpected LZ4 output length")
    return buffer.raw


def decode_table(data, size):
    """The original blocks may end with a match, unlike standard LZ4."""
    result = bytearray()
    pos = 0

    def length(n):
        nonlocal pos
        if n == 15:
            while True:
                byte = data[pos]
                pos += 1
                n += byte
                if byte < 255:
                    break
        return n

    while pos < len(data):
        tag = data[pos]
        pos += 1
        literals = length(tag >> 4)
        if pos + literals > len(data) or len(result) + literals > size:
            raise ValueError("invalid literal run")
        result.extend(data[pos:pos + literals])
        pos += literals
        if pos == len(data):
            break
        gap = int.from_bytes(data[pos:pos + 2], "little")
        pos += 2
        count = 4 + length(tag & 15)
        if not 0 < gap <= len(result) or pos > len(data) or len(result) + count > size:
            raise ValueError("invalid match")
        start = len(result) - gap
        pattern = result[start:start + count]
        result.extend((pattern * ((count + gap - 1) // gap))[:count])
    if len(result) != size:
        raise ValueError("wrong table length")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--lib", default=ctypes.util.find_library("lz4") or "liblz4.so")
    args = parser.parse_args()
    lib = ctypes.CDLL(args.lib)
    args.output.mkdir(parents=True, exist_ok=True)
    for name, (size, digest) in TABLES.items():
        prefix = f"Pair{name}Data"
        files = sorted(args.source.glob(prefix + "*.lean"),
                       key=lambda p: int(p.stem[len(prefix):]))
        parts = []
        for i, path in enumerate(files):
            match = re.search(rf'def pair{name}Hex{i} : String := "([^"]+)"', path.read_text())
            if not match:
                raise ValueError(f"unexpected module {path}")
            parts.append(match[1].replace(chr(92), ""))
        block = bytes.fromhex("".join(parts))
        middle = compress(lib, block)
        packed = compress(lib, middle)
        check = decompress(lib, packed, len(middle))
        check = decompress(lib, check, len(block))
        if check != block or hashlib.sha256(decode_table(check, size)).hexdigest() != digest:
            raise ValueError(f"wrong {name} table")
        print(name, len(middle), len(block), size)
        for i, start in enumerate(range(0, len(packed), 250000)):
            data = packed[start:start + 250000].hex()
            lines = (chr(92) + "\n  ").join(data[j:j + 128] for j in range(0, len(data), 128))
            with (args.output / f"{prefix}{i}.lean").open("x") as f:
                f.write(f'namespace Lvm6.V\n\ndef pair{name}Hex{i} : String := "{lines}"\n\nend Lvm6.V\n')


if __name__ == "__main__":
    main()
