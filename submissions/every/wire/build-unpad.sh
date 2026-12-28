#!/bin/sh
# build-unpad.sh: compile wire/unpad_iowrap.c to prover/z_unpad_iowrap.s on x86-64 Linux.
# Sorts after prover-{v2,v4,v4p}.s so the harness links it last and overrides glibc's weak I/O symbols.
set -e
cd "$(dirname "$0")"
: "${ASM_COMPAT:=../../../harness/tools/asm-compat.py}"
FLAGS="-O2 -Wall -Wextra -Werror -fno-asynchronous-unwind-tables -fno-stack-protector -fcf-protection=none -fno-pic -fno-pie -march=x86-64 -mtune=generic -S"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
gcc $FLAGS unpad_iowrap.c -o "$T/unpad.raw.s"
python3 "$ASM_COMPAT" "$T/unpad.raw.s" "$T/unpad.s"
cp "$T/unpad.s" ../prover/z_unpad_iowrap.s
echo "built ../prover/z_unpad_iowrap.s ($(wc -c < ../prover/z_unpad_iowrap.s) bytes)"
