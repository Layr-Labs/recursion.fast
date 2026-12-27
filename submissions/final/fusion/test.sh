#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
base=.lake/fusion/baseline
if [[ ! -f $base/Cargo.toml ]]; then
    mkdir -p "$base"
    git archive 58c98d9ae4a8b44c6fe79f7a75d7cfe06b75bc13:submissions/final/prover -- Cargo.toml Cargo.lock crates prover tools | tar -xf - -C "$base"
fi
# The pinned macOS topology probe references libc without declaring it.
# Add the build dependency in the local, ignored copy only.
manifest="$base/crates/parallel/Cargo.toml"
if [[ $(uname -s) == Darwin ]] && ! grep -q '^libc =' "$manifest"; then
    printf '\n[dependencies]\nlibc = "0.2"\n' >> "$manifest"
fi
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}"
export CARGO_TARGET_DIR="$PWD/.lake/fusion/target"
export SHARED_FIXTURES="$PWD/.lake/fusion"
cargo test --manifest-path submissions/final/fusion/Cargo.toml --release --offline -- "$@"
