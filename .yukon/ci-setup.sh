#!/usr/bin/env bash
# Validate a provisioned persistent runner; host installation belongs to its administrator.
set -euo pipefail
[[ "${GITHUB_ACTIONS:-}" == true && $(id -u) != 0 ]] || {
  echo "ci-setup.sh requires an unprivileged Actions runner." >&2; exit 1;
}
cd "$(dirname "$0")/.."
lean_ver="$(tr -d '\r\n' < lean-toolchain)"
lean_ver="${lean_ver##*:v}"
lean_bin="/opt/recursion/toolchains/lean/bin"
if [[ "$lean_ver" =~ ^[0-9]+(\.[0-9]+)+$ && -d "/opt/recursion/lean-${lean_ver}/bin" ]]; then
  lean_bin="/opt/recursion/lean-${lean_ver}/bin"
fi
export PATH="${lean_bin}:/opt/recursion/toolchains/rust/bin:/usr/bin:/bin"
export XDG_RUNTIME_DIR=/run/user/$(id -u)
export DBUS_SESSION_BUS_ADDRESS=unix:path=$XDG_RUNTIME_DIR/bus
export HOME
HOME=$(mktemp -d "$RUNNER_TEMP/recursion-home.XXXXXX")
export CARGO_HOME="$HOME/.cargo"
mkdir "$CARGO_HOME"
unset ELAN_HOME ELAN_TOOLCHAIN RUSTUP_HOME RUSTUP_TOOLCHAIN
# Export first so the executor can clean this job's private home even if preflight fails.
{
  echo "PATH=$PATH"
  echo "XDG_RUNTIME_DIR=$XDG_RUNTIME_DIR"
  echo "DBUS_SESSION_BUS_ADDRESS=$DBUS_SESSION_BUS_ADDRESS"
  echo "CARGO_HOME=$CARGO_HOME"
  echo "HOME=$HOME"
  echo "ELAN_HOME=$HOME/.elan"
  echo "RUSTUP_HOME=$HOME/.rustup"
} >> "$GITHUB_ENV"
# A missing toolchain must fail without invoking a downloader or a user-owned proxy.
python3 -I .yukon/benchmark.py check --preinstalled
