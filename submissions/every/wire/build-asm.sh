#!/bin/sh
# build-asm.sh: regenerate y4tab.h and prover/y4iowrap.s, the generated proof-file converter.
#   sh wire/build-asm.sh [W_FILE...]      (run from anywhere; W files are optional samples for the table check)
# iowrap.c is compiled with the flags below; harness/tools/asm-compat.py (path in ASM_COMPAT) then makes the output
# acceptable to binutils 2.42 (with GCC 14.2 it changes nothing). The default is the repository's copy, relative to
# this directory. The output is named to sort after the tier files: the harness links prover/*.s in name order, with the converter last.
# front.c is the parent's reference source of the front codec that its tiers have compiled in; it is not built here.
set -e
cd "$(dirname "$0")"
: "${ASM_COMPAT:=../../../harness/tools/asm-compat.py}"
FLAGS="-O2 -Wall -Wextra -Werror -fno-asynchronous-unwind-tables -fno-stack-protector -fcf-protection=none -fno-pic -fno-pie -march=x86-64 -mtune=generic -S"
python3 gen_y4tab.py wire-spec.json layout.inc y4tab.h "$@"
T=$(mktemp -d)
gcc $FLAGS iowrap.c -o "$T/iowrap.raw.s"
python3 "$ASM_COMPAT" "$T/iowrap.raw.s" "$T/iowrap.s"
if cmp -s "$T/iowrap.raw.s" "$T/iowrap.s"; then echo "y4iowrap.s: asm-compat changed nothing"; else echo "y4iowrap.s: asm-compat CHANGED the compiler's output"; fi
cp "$T/iowrap.s" ../prover/y4iowrap.s
rm -rf "$T"
