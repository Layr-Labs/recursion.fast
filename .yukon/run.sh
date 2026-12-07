#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
track=${1:-final}
case "$track" in
  final|every) ;;
  *) echo "Usage: bash .yukon/run.sh [final|every] [--smoke]" >&2; exit 2 ;;
esac
if [[ $# -gt 0 ]]; then shift; fi
# Also clear on a missing/old Python, before the Python entry point can start.
rm -f ".yukon/$track-score.json" ".yukon/$track-smoke-score.json"
python3 -I -c 'import sys; sys.exit(0 if sys.version_info >= (3, 11) else "Python 3.11 or newer is required.")'
exec python3 -I .yukon/benchmark.py run "$track" "$@"
