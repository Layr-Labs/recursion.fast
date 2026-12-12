#!/usr/bin/env python3
"""Check full-size P17S leaves and the Compact B fold against the reference files."""
import hashlib
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

# Signed files from the unmodified 5bc05529 source with full6 seed 1.
EXPECTED = {
    "leaf": (247528, "4aae2f314f6e5faf2c28fab80eecdf3a2edfc8f1686f40846890936ee40795ad"),
    "leaf2": (247528, "3862a51e7b1adfb1eab6776c96005f88057c274af0384e9fc4db19171184b572"),
    "node": (77919, "e5ec2212ca1b93ad82a56a7367a58405ee9d7b8aa44a5bdaa7013524ffdd2aae"),
}


def check(directory):
    for name, (size, digest) in EXPECTED.items():
        data = (directory / name / "full6.signed").read_bytes()
        length = struct.unpack_from("<Q", data)[0]
        actual = hashlib.sha256(data).hexdigest()
        if (length, actual) != (size, digest):
            raise SystemExit(f"{name} mismatch, got {length} bytes and SHA-256 {actual}")
        print(f"{name} OK ({size} proof bytes, signed file SHA-256 {digest})")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Pass a prover executable or an existing full6 output directory")
    path = Path(sys.argv[1]).resolve()
    if path.is_dir():
        check(path)
    else:
        with tempfile.TemporaryDirectory() as output:
            subprocess.run([path, "full6", output, "1", "all", "node,pureb"], check=True)
            check(Path(output))
