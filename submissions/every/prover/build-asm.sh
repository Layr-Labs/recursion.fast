#!/usr/bin/env bash
# build-asm.sh [--variants "v2 v4p v4"] [--install DIR] [--q QBIN [--rel RELQBIN] | --q-asm QBLOB_S] [--shape p18|p17|every] [--verify-shrink] WORK_DIR
#
# Emit the `lvm6-prover` binary of this workspace as GNU-as files, one per CPU tier, and link them exactly as the
# runner does (PROVER.md §1): `gcc -static -O2 -pthread /build/*.s -o /build/prover -lm`, here in WORK_DIR/build.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
variants="v2 v4p v4"; install=""; work=""; qbin=""; relqbin=""; qasm=""; shape=p18; verify_shrink=""
while [ $# -gt 0 ]; do
  case "$1" in
    --variants) variants=$2; shift 2 ;;
    --install) install=$2; shift 2 ;;
    --q) qbin=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); shift 2 ;;
    --rel) relqbin=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); shift 2 ;;
    --q-asm) qasm=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); shift 2 ;;
    --shape) shape=$2; shift 2 ;;
    --verify-shrink) verify_shrink=1; shift ;;
    *) work=$1; shift ;;
  esac
done
[ -n "$work" ] || { echo "usage: build-asm.sh [--variants LIST] [--install DIR] [--q QBIN [--rel RELQBIN] | --q-asm QBLOB_S] [--shape p18|p17|every] [--verify-shrink] WORK_DIR" >&2; exit 2; }
[ -z "$qbin" ] || [ -z "$qasm" ] || { echo "build-asm: pass at most one of --q and --q-asm" >&2; exit 2; }
[ -z "$relqbin" ] || [ -n "$qbin" ] || { echo "build-asm: --rel requires --q" >&2; exit 2; }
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
  feats="embedded-q${feats:+,$feats}"
  tag=$(od -An -tu1 -j7 -N1 "$qbin" | tr -d ' ')
  want=0; [ "$shape" = p17 ] && want=17; [ "$shape" = every ] && want=17
  [ "$tag" = "$want" ] || { echo "build-asm: $qbin has shape tag $tag, --shape $shape needs $want" >&2; exit 1; }
  if [ -n "$relqbin" ]; then
    rtag=$(od -An -tu1 -j7 -N1 "$relqbin" | tr -d ' ')
    [ "$rtag" = "$want" ] || { echo "build-asm: $relqbin has shape tag $rtag, --shape $shape needs $want" >&2; exit 1; }
    python3 -I "$here/tools/qblob-asm.py" "$qbin" "$work/qblob.s" --rel "$relqbin"
  else
    python3 -I "$here/tools/qblob-asm.py" "$qbin" "$work/qblob.s"
  fi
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
}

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
(cd "$work/build" && LC_ALL=C $gcc -static -O2 -pthread $(LC_ALL=C ls -d -- "$work"/build/*.s) -o "$work/build/prover" -lm)
if [ -n "$verify_shrink" ]; then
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
