#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
c++ -O3 -std=c++17 laws50.cpp -o laws50
python3 -B freeze.py >regen.log
python3 -B trial50.py >trial-replay.log
cmp trial50.log trial-replay.log
cat regen.log trial-replay.log
