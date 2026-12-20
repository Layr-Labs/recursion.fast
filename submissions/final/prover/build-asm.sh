#!/usr/bin/env bash
# build-asm.sh [--variants "v2 v4p v4"] [--install DIR] [--q QBIN | --q-asm QBLOB_S] [--shape p18|p17|every] [--verify-shrink] WORK_DIR
#
# Emit the `lvm6-prover` binary of this workspace as GNU-as files, one per CPU tier, and link them exactly as the
# runner does (PROVER.md §1): `gcc -static -O2 -pthread /build/*.s -o /build/prover -lm`, here in WORK_DIR/build.
# Adapted from season 1 (archive/season-1/wide-packs/prover/build-asm.sh); what differs:
#   - a Cargo workspace (leanVM's crates vendored as crates, not as modules): the tier's target flags and the path
#     remaps go to EVERY crate through RUSTFLAGS (leanVM selects kernels with `cfg(target_feature)` in primitives,
#     pcs, keccak_gkr and keccak256, resolved when each crate is compiled); only the final crate gets `--emit asm`
#     and `-align-all-functions` (`cargo rustc -- …`), and fat LTO makes its output the whole program;
#   - no `rm`/`cargo clean`: the binary crate is re-run by touching prover/src/main.rs, and the raw `.s` is checked
#     to be newer than a stamp written just before.
#
#   prover-v2.s   -C target-cpu=x86-64-v2                                           the portable fallback
#   prover-v4.s   -C target-cpu=x86-64-v4 +pclmulqdq,+vpclmulqdq,+gfni,+avx512vbmi   the evaluation machine (Zen 4)
#   prover-v4p.s  -C target-cpu=x86-64-v4 +pclmulqdq                                AVX-512 without GFNI/VPCLMUL
#   dispatch.s    the hand-written `main` (season 1's, unchanged): cpuid/XCR0, then `lvm_main_<v>`
#
# Per tier: tools/asm-compat.py (the core's harness/tools/asm-compat.py, byte-identical), then tools/suffix-asm.py
# (every defined symbol suffixed `_lvm_<v>`, `main` -> `lvm_main_<v>`, start-up code checked vector-free), then
# tools/shrink-asm.py (packaging: the Rust-mangled symbols, their section names and the anonymous constants' labels
# get short names, leading blanks go; no instruction, data byte or order changes). `--verify-shrink` links the
# unshortened files as well (WORK_DIR/build-long) and requires the two programs to be equal after `strip` with the
# build-id note removed (the note hashes the symbol table too).
# Cargo's target directories are WORK_DIR/target-<v>; the build is offline (no crates.io dependency).
#
# R8: `--q QBIN` (the compact circuit `Q`, `lvm6-prover qpack BLOB QBIN`) builds every tier with the feature
# `embedded-q` and writes `qblob.s` (tools/qblob-asm.py: `.rodata` `.quad` lines, symbols `lvm6_qblob` /
# `lvm6_qblob_len`), one file shared by the tiers; the shipped binary then reads no blob file (`prover setup` writes
# its raw form to the setup directory). `GCC=…` replaces /usr/bin/gcc in the link (e.g. Ubuntu 24.04's gcc 13.3).
#
# R9: `--shape p17` builds every tier with the feature `p17` (n = 2^17, `fs6::params::SHAPE = P17`); the default
# `p18` adds no feature, so a P18 build is unchanged. One binary is one shape; `--q` must be a qbin of the same shape
# (its magic's last byte, 17 for P17; a qbin of the other shape is refused when the binary loads it).
# H7: the `p17` feature now builds the shape `P17S` (`fs6::params::SHAPE`), whose qbin tag is 83 (0x53, 'S').
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
variants="v2 v4p v4"; install=""; work=""; qbin=""; qasm=""; shape=p18; verify_shrink=""
while [ $# -gt 0 ]; do
  case "$1" in
    --variants) variants=$2; shift 2 ;;
    --install) install=$2; shift 2 ;;
    --q) qbin=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); shift 2 ;;
    --q-asm) qasm=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); shift 2 ;;
    --shape) shape=$2; shift 2 ;;
    --verify-shrink) verify_shrink=1; shift ;;
    *) work=$1; shift ;;
  esac
done
[ -n "$work" ] || { echo "usage: build-asm.sh [--variants LIST] [--install DIR] [--q QBIN | --q-asm QBLOB_S] [--shape p18|p17|every] [--verify-shrink] WORK_DIR" >&2; exit 2; }
[ -z "$qbin" ] || [ -z "$qasm" ] || { echo "build-asm: pass at most one of --q and --q-asm" >&2; exit 2; }
case "$shape" in p18|p17|every) ;; *) echo "build-asm: --shape must be p18, p17, or every" >&2; exit 2 ;; esac
mkdir -p "$work"
work=$(cd "$work" && pwd)

flags_v2="-C target-cpu=x86-64-v2"
flags_v4="-C target-cpu=x86-64-v4 -C target-feature=+pclmulqdq,+vpclmulqdq,+gfni,+avx512vbmi,-fast-gather,+prefer-no-gather,+prefer-no-scatter"
flags_v4p="-C target-cpu=x86-64-v4 -C target-feature=+pclmulqdq,-fast-gather,+prefer-no-gather,+prefer-no-scatter"
remap="--remap-path-prefix=$here=lvm6/prover-src --remap-path-prefix=$HOME=~"
feats=""; qlink=""
[ "$shape" = p17 ] && feats="p17"
[ "$shape" = every ] && feats="p17,every"
has_q=""
if [ -n "$qbin" ]; then
  has_q=1
  # cargo links the final crate besides emitting its assembly: give that (discarded) link the data's object
  feats="embedded-q${feats:+,$feats}"
  # the qbin's magic ends in its shape tag (0: P18, 17 = 0x11: CONV-CROWN-24 / Strike 2B-RMFE P17); refuse a qbin of another shape here, not at run time
  tag=$(od -An -tu1 -j7 -N1 "$qbin" | tr -d ' ')
  want=0; [ "$shape" = p17 ] && want=17; [ "$shape" = every ] && want=17
  [ "$tag" = "$want" ] || { echo "build-asm: $qbin has shape tag $tag, --shape $shape needs $want" >&2; exit 1; }
  python3 -I "$here/tools/qblob-asm.py" "$qbin" "$work/qblob.s"
  as -o "$work/qblob.o" "$work/qblob.s"
  qlink="-C link-arg=$work/qblob.o"
elif [ -n "$qasm" ]; then
  has_q=1
  feats="embedded-q${feats:+,$feats}"
  cp "$qasm" "$work/qblob.s"
  as -o "$work/qblob.o" "$work/qblob.s"
  qlink="-C link-arg=$work/qblob.o"
fi
features=""; [ -z "$feats" ] || features="--features $feats"
gcc=${GCC:-/usr/bin/gcc}

emit() {
  local v=$1 flags_var="flags_$1" raw="$work/raw-$1.s" stamp="$work/stamp-$1"
  : > "$stamp"
  sleep 1
  touch "$here/prover/src/main.rs"
  # run from this directory so that rustup takes the toolchain of `rust-toolchain.toml`
  (cd "$here" && CARGO_TARGET_DIR="$work/target-$v" LVM_VARIANT="$v" RUSTFLAGS="${!flags_var} $remap" \
    cargo rustc --manifest-path "$here/Cargo.toml" -p lvm6-prover --bin lvm6-prover \
    --release --offline --locked $features \
    --config 'profile.release.lto="fat"' --config 'profile.release.codegen-units=1' \
    --config 'profile.release.panic="abort"' --config 'profile.release.debug=false' \
    --config 'profile.release.incremental=false' \
    -- --emit "asm=$raw" -C llvm-args=-align-all-functions=6 $qlink)
  if [ ! -s "$raw" ] || [ ! "$raw" -nt "$stamp" ]; then
    echo "build-asm: rustc wrote no fresh assembly for $v" >&2; exit 1
  fi
  python3 -I "$here/tools/asm-compat.py" "$raw" "$work/compat-$v.s"
  python3 -I "$here/tools/suffix-asm.py" "$v" "$work/compat-$v.s" "$work/long-$v.s"
  python3 -I "$here/tools/shrink-asm.py" "$v" "$work/long-$v.s" "$work/prover-$v.s"
  # Loop-header alignment (v4 and v4p, both required): the listed loop labels start on a 32-byte boundary.
  # Directives only. The labels are those of this source tree's build: each list carries the sha256 of the
  # compiler output it was made for, and the script stops on any other input, so a changed source needs new lists.
  # The script and lists live in the entry root's tools/align/ (prover/ is capped at 256 files).
  if [ "$v" = v4 ] || [ "$v" = v4p ]; then
    al="$here/../tools/align"
    [ -f "$al/align-sites-$v.txt" ] || { echo "build-asm: tools/align/align-sites-$v.txt is missing" >&2; exit 1; }
    mv "$work/prover-$v.s" "$work/prover-$v.unaligned.s"
    python3 -I "$al/align-loops.py" "$work/prover-$v.unaligned.s" "$al/align-sites-$v.txt" "$work/prover-$v.s"
    # the same labels in the unshortened text (shrink-asm keeps `.LBB` labels), for --verify-shrink
    mv "$work/long-$v.s" "$work/long-$v.unaligned.s"
    python3 -I "$al/align-loops.py" "$work/long-$v.unaligned.s" "$al/align-sites-$v.txt" "$work/long-$v.s"
  fi
}

# H7: every function starts on a 64-byte boundary (`-align-all-functions=6`, was 4). The hot GKR code's speed on
# Skylake-SP depends on its placement mod 32/64 (JCC erratum / µop-cache windows): with 16-byte alignment, any size
# change upstream of it (another tier, an unrelated function) moved it by a non-multiple of 64 and cost the tree
# phase +0.03–0.04 s a proof (h7-work/LOG-P.md, gate T). With 64-byte alignment a function's internal layout relative
# to the cache line is fixed by its own code alone. Code placement only: the proofs are byte-identical.
for v in $variants; do emit "$v"; done

mkdir -p "$work/build"
for f in "$work"/build/*.s; do
  [ -e "$f" ] || continue
  case "$(basename "$f")" in
    dispatch.s) ;;
    qblob.s) [ -n "$has_q" ] || { echo "build-asm: $f is from an embedded-q build; move it away first" >&2; exit 1; } ;;
    prover-*.s) case " $variants " in *" $(basename "$f" .s | sed 's/^prover-//') "*) ;; *)
      echo "build-asm: $f is from another variant set; move it away first (this script deletes nothing)" >&2; exit 1 ;; esac ;;
    *) echo "build-asm: unexpected $f in the build directory" >&2; exit 1 ;;
  esac
done
cp "$here/dispatch.s" "$work/build/dispatch.s"
for v in $variants; do cp "$work/prover-$v.s" "$work/build/prover-$v.s"; done
[ -z "$has_q" ] || cp "$work/qblob.s" "$work/build/qblob.s"
# The runner's link step, verbatim but for the directory. The runner's glob sorts in C order (dispatch.s,
# prover-v2.s, prover-v4.s, prover-v4p.s); the link order changes the binary's layout, so sort in C order too.
(cd "$work/build" && LC_ALL=C $gcc -static -O2 -pthread $(LC_ALL=C ls -d -- "$work"/build/*.s) -o "$work/build/prover" -lm)
if [ -n "$verify_shrink" ]; then
  # the same link over the unshortened tier files: equal programs but for the symbol tables and the build-id note
  mkdir -p "$work/build-long"
  cp "$here/dispatch.s" "$work/build-long/dispatch.s"
  for v in $variants; do cp "$work/long-$v.s" "$work/build-long/prover-$v.s"; done
  [ -z "$has_q" ] || cp "$work/qblob.s" "$work/build-long/qblob.s"
  (cd "$work/build-long" && LC_ALL=C $gcc -static -O2 -pthread $(LC_ALL=C ls -d -- "$work"/build-long/*.s) -o "$work/build-long/prover" -lm)
  strip -s -R .note.gnu.build-id -o "$work/bare-short" "$work/build/prover"
  strip -s -R .note.gnu.build-id -o "$work/bare-long" "$work/build-long/prover"
  cmp "$work/bare-short" "$work/bare-long" || { echo "build-asm: the shortened tiers link to a different program" >&2; exit 1; }
  echo "build-asm: verify-shrink: the shortened and the unshortened tiers link to the same program"
fi
if [ -n "$install" ]; then
  mkdir -p "$install"
  cp "$here/dispatch.s" "$install/dispatch.s"
  for v in $variants; do cp "$work/prover-$v.s" "$install/prover-$v.s"; done
  [ -z "$has_q" ] || cp "$work/build/qblob.s" "$install/qblob.s"
fi
for f in $(LC_ALL=C ls -d -- "$work"/build/*.s); do
  echo "build-asm: $(basename "$f") $(wc -c < "$f") bytes, sha256 $(sha256sum "$f" | cut -d' ' -f1)"
done
echo "build-asm: $work/build/prover $(wc -c < "$work/build/prover") bytes, sha256 $(sha256sum "$work/build/prover" | cut -d' ' -f1)"
