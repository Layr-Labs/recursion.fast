#!/usr/bin/env bash
# Rebuild all submitted native tiers away from the checkout, compare bytes, link and run KAT.
# Use the pinned Rust toolchain and an offline Cargo cache. Override GCC to select Ubuntu 24.04.
set -euo pipefail
export LC_ALL=C
tools=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$tools/../.." && pwd)
work=${1:?Pass an unused directory outside the entry}
mkdir "$work"
work=$(cd "$work" && pwd)
src=$work/src
obj=$work/out
cp -a "$root/prover" "$src"
gcc=${GCC:-/usr/bin/gcc}
(cd "$src"; rustc --version; cargo --version)
"$gcc" --version | sed -n '1p'
bash "$src/build-asm.sh" --variants 'v4 v4p v2' --shape p17 \
  --q-asm "$src/qblob.s" --verify-shrink "$obj"
mkdir "$work/selected"
cp "$obj"/build/{dispatch.s,prover-v2.s,prover-v4p.s,qblob.s} "$work/selected/"
python3 -I "$tools/align.py" "$obj" "$work/selected/prover-v4.s" \
  --headers "$tools/headers.txt" --dqu
for s in "$work/selected"/*.s; do
  cmp "$s" "$root/prover/$(basename "$s")"
done
(cd "$work/selected"; sha256sum -c "$tools/assembly.sha256")
"$gcc" -static -O2 -pthread "$work/selected"/*.s -o "$work/prover" -lm -Wl,-v
sha256sum "$work/prover"
"$work/prover" kat
lean "$tools/RowMap.lean"
lean "$tools/FoldLane.lean"
if [[ -f "$tools/SlabLayout.lean" ]]; then lean "$tools/SlabLayout.lean"; fi
printf 'Match confirmed for all assembly inputs. Tested binary %s\n' "$work/prover"
