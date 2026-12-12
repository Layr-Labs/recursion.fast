#!/usr/bin/env bash
# Run with the unmodified suffixed assembly and the final assembly.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
before=${1:?expected untuned-v4.s}
after=${2:?expected prover-v4.s}
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -I "$here/tune.py" v4 "$before" "$tmp/generated.s"
cmp "$tmp/generated.s" "$after"
as --64 -o "$tmp/verified.o" "$after"
python3 -B "$here/check_registers.py" "$before" "$after"
python3 -B "$here/check_gfni.py" "$before" "$after"
python3 -B "$here/check_ntt.py"
python3 -B "$here/check_chi.py"
python3 -B "$here/check_keccak.py" "$after"
