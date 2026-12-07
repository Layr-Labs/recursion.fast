#!/usr/bin/env bash
# Prepare the pinned organiser and proof checkers on an already provisioned Linux runner.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I -c 'import sys; sys.exit(0 if sys.version_info >= (3, 11) else "Python 3.11 or newer is required.")'
python3 -I .yukon/benchmark.py check

# Never fetch a cache into shared packages or change the dependency lockfiles.
python3 -I - <<'PY'
from pathlib import Path
import json
root = Path.cwd()
manifest = json.loads(Path("lake-manifest.json").read_text())
packages = root / (manifest.get("packagesDir") or ".lake/packages")
if not packages.resolve().is_relative_to(root) or any(
    p.is_symlink() for p in [root / ".lake", packages, *packages.glob("*")]
):
    raise SystemExit("Cache download refused: .lake/packages must be a private, local directory.")
PY
timeout 300 lake exe cache get
timeout 1500 bash harness/org-setup.sh "$PWD"
mkdir -p .yukon/kernels
timeout 240 bash harness/ci/build-kernels.sh "$PWD/.yukon/kernels" > .yukon/kernels/env
python3 -I .yukon/benchmark.py check --prepared
