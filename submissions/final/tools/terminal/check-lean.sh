#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
r="$PWD/lemmas"
export LEAN_NUM_THREADS=3 DEVELOPER_DIR=/Library/Developer/CommandLineTools
ulimit -s 65520
cd "${1:?Pass a built entry Lake root}"
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH";cd "$1";shift;for n in "$@";do lean -s 65520 -o "$n.olean" "$n.lean"; done' _ "$r" \
  Branch180 Risk180 Address180 Cover180 Replay180 Excess180 Pair180 Width180 Late180 Frontier180 Shape180 Binding180 Front180 Gates180 Projection180
