#!/usr/bin/env bash
# Dev proofs with the local keyed oracle and toy signatures. Requires the p17
# prover and refv binaries linked with the included circuit. No network access.
set -euo pipefail
if (( $# != 2 )); then echo "usage: bash dev-chain.sh BIN_DIR OUTPUT_DIR" >&2; exit 2; fi
bin=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
p="$bin/lvm6-prover"
v="$bin/refv"
verify() {
    local dir="$1"
    "$v" verify-full --vk "$(awk '/^vk /{print $2}' "$dir/meta.txt")" \
        --c "$(awk '/^c /{print $2}' "$dir/meta.txt")" \
        --key "$(awk '/^key /{print $2}' "$dir/meta.txt")" "$dir/full6.signed"
}
unset RF_SETUP LVM6_LEAF_FROM REFV_J0
"$p" kat
"$p" full6 "$out/step1" 42 all
prev="$out/step1"
for i in {2..15}; do
    LVM6_LEAF_FROM="$prev" "$p" full6 "$out/step$i" "$((40+i))" all node
    prev="$out/step$i/node"
done
for pass in step16 repeat16; do
    LVM6_LEAF_FROM="$prev" LVM6_B_CHECK=1 "$p" full6 "$out/$pass" 56 all node,pureb
    verify "$out/$pass/node"
done
for sub in leaf2 node; do
    cmp "$out/step16/$sub/full6.signed" "$out/repeat16/$sub/full6.signed"
done
"$v" kat-codec --in "$out/step16/node"
python3 - "$out" <<'PY'
import sys, struct, hashlib
from pathlib import Path
root=Path(sys.argv[1])
for i in range(1,17):
    d=root/f"step{i}"
    if i>1: d=d/"node"
    raw=(d/'full6.signed').read_bytes()
    size=struct.unpack_from('<Q', raw)[0]
    queries=struct.unpack_from('<Q',raw,size+8)[0]
    assert (size == 248168 and queries == 4284) if i < 16 else (76980 - size in [0, 30, 58, 87, 115, 144, 172, 201, 229, 258, 315, 372, 486] and queries == 2148)
    print(i, size, queries, hashlib.sha256(raw).hexdigest())
PY
