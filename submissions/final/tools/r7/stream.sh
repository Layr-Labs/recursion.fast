#!/usr/bin/env bash
# stream.sh OUT [VAR=VAL ...]: one untimed 16-step keyed stream (fresh keys, n = 2^17) of this entry's prover through
# `prover/tools/run-local.py`, then the Lean badge on all 16 proofs. R7's gate: 16/16 byte-identical replays and
# `accept 16/16`. With `LVM6_B_TAMPER=<name>` (dev negative controls: rA, rwfin, rtau:J, vW, am0:1, zrow) step 16 must
# be rejected: `accept 15/16`.
# Needs: PROVER (the built binary), ORACLE (`rf-oracle`), RF_SETUP (a `prover setup` directory), QXVERIFY (the dev
# badge: `tools/r7/QxVerify.lean.txt` built as a `lean_exe` in the entry tree). RUN, if set, prefixes each job (a
# cpu-pinning or locking wrapper).
set -u
W=$1; shift; T=$(cd "$(dirname "$0")/.." && pwd)
[ -e "$W" ] && { echo "$W exists"; exit 1; }
env RF_SETUP="$RF_SETUP" RUN_LOCAL_LOG=1 "$@" ${RUN:-} python3 -I "$T/../prover/tools/run-local.py" "$PROVER" "$ORACLE" "$W" --n 131072 --M 16 --pi snark > "$W.log" 2>&1
echo "run-local rc=$?"; grep -E "run-local:" "$W.log" | tail -n 2
python3 - "$W" "$W.log" > "$W.batch" <<'PY'
import sys, re, os
w, log = sys.argv[1], open(sys.argv[2]).read().split("\n")
for k, l in enumerate(log):
    m = re.match(r"svc step (\d+):", l)
    if m and k + 1 < len(log) and " c " in log[k + 1]:
        d = os.path.join(w, f"svc-s{m.group(1)}")
        print(open(os.path.join(d, "vk.hex")).read().strip(), log[k + 1].split(" c ")[1].split()[0], os.path.join(d, "proof.bin"))
PY
echo "batch lines $(wc -l < "$W.batch")"
for i in $(seq 1 16); do echo "s$i $(stat -c %s "$W/svc-s$i/proof.bin" 2>/dev/null) $(cmp -s "$W/svc-s$i/proof.bin" "$W/replay-t0-s$i/proof.bin" && echo same || echo DIFF)"; done > "$W.pi"
echo "pi_16 $(sed -n 16p "$W.pi"); replays same $(grep -c same "$W.pi")/16"
${RUN:-} "$QXVERIFY" --batch "$W.batch" > "$W.badge" 2>&1
echo "badge accept $(grep -c '^accept' "$W.badge")/16 reject $(grep -c '^reject' "$W.badge")"
