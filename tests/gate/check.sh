#!/usr/bin/env bash
# The gate's fixtures. Usage: tests/gate/check.sh (from anywhere)
# Needs the organiser built (`lake build`), the harness tools (harness/lean-tools: `lake build gate`)
# and the olean manifest of `harness/org-setup.sh` (.lake/rf/manifest.sha256; generated here
# without the closure restriction if it is missing).
#   ws        the witness-sending submission: PASS, rule 4 writing its badge's C
#   masked    the masked-leaf submission (Controls/MaskedLeaf: V asks the oracle, E reads the log),
#             its CertificateR: PASS, rule 4 writing its badge's C
#   backdoor  the backdoor submission (Controls/Backdoor), noncomputable as a whole: REJECT for rule
#             4 alone (the badge runs the compiled submission)
#   comppoly  tests/gate/GateCompPoly.lean, importing CompPoly's BF64/Ext3: PASS, rule 4's badge
#             initialising the pinned field's modules
#   neg       tests/gate/GateNeg.lean: `badS` (a noncomputable extractor) REJECT for rule 4; `implS`
#             (`@[implemented_by]`) PASS, its badge's C compiled from the kernel's term, never calling
#             the substitute; the `partial` definition REJECT (rule 2)
#   manifest-dup  the manifest with one more line, a core module's path under a pinned package's
#             tag: the gate refuses it (a path's class must not depend on the line order)
#   tamper    a copy of the organiser module RecursionFast.Contract.Tree with one more theorem,
#             compiled under the same module name into a directory that precedes LEAN_PATH (a
#             stale or tampered organiser .olean): REJECT for rule 5 alone, rule 4 not run
#   import    tests/gate/GateImport.lean, importing Lean.Compiler.LCNF.PhaseExt (outside the
#             allowlist), with --allowed-imports: REJECT for rule 6 alone (the direct import and
#             rule 6t's transitive reach)
#   meta      tests/gate/GateMeta.lean, a definition whose value is Lean.modifyEnv, reached through
#             allowlisted imports, with --allowed-imports: REJECT for rule 7 alone
# (tests/harness/recompile/run.py runs rule 4's badges against a forgery of compiled code.)
set -euo pipefail
HERE=$(cd "$(dirname "$0")/../.." && pwd); cd "$HERE"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "gate fixtures: $*"; exit 1; }
M=.lake/rf/manifest.sha256
[[ -f $M ]] || { M=$T/manifest.sha256; python3 -I scripts/olean-manifest.py gen "$M" > "$T/manifest.log"; }
A=.lake/rf/allowlist.txt; [[ -f $A ]] || fail "run harness/org-setup.sh first (the allowlist)"
G=${RF_TEST_GATE:-$HERE/harness/lean-tools/.lake/build/bin/gate}
[[ -x $G ]] || fail "build the gate first (harness/lean-tools)"
gate() { lake env bash -c "LEAN_PATH=${GP:-$T/olean}:\$LEAN_PATH $G $*"; }   # GP: the search path prefix
mkdir -p "$T/olean"
lake env lean -o "$T/olean/GateNeg.olean" tests/gate/GateNeg.lean

pass() {  # NAME GATE_ARGS...: PASS, and rule 4 wrote the badge's C into $T/NAME (--badge CONST $T/NAME)
  local name=$1; shift; mkdir -p "$T/$name"
  gate "$@" > "$T/$name.log" 2>&1 || { cat "$T/$name.log"; fail "$name: rejected"; }
  grep -q "^gate: PASS" "$T/$name.log" || { cat "$T/$name.log"; fail "$name: no PASS"; }
  [[ -s $T/$name/RFBadgeVerify.c && -s $T/$name/RFBadgeLink.lean ]] || { cat "$T/$name.log"; fail "$name: no badge C"; }
  echo "$name: PASS ($(grep '^gate: rule 4' "$T/$name.log" | cut -c7-))"
}
C=RecursionFast.Controls.Certificate
pass ws $C $C.ws_certificate --manifest "$M" --allowed-imports "$A" --badge RecursionFast.WitnessSending.submission "$T/ws"
ML=RecursionFast.Controls.MaskedLeaf
pass masked $ML $ML.certificateR --manifest "$M" --allowed-imports "$A" --badge $ML.submission "$T/masked"
lake env lean -o "$T/olean/GateCompPoly.olean" tests/gate/GateCompPoly.lean
pass comppoly GateCompPoly compS_fact --manifest "$M" --allowed-imports "$A" --badge compS "$T/comppoly"
grep -q "^import CompPoly.Fields.Binary.BF64.Ext3$" "$T/comppoly/RFBadgeLink.lean" \
  || { cat "$T/comppoly/RFBadgeLink.lean"; fail "comppoly: the badge does not initialise the pinned field"; }
pass implS GateNeg implS_fact --manifest "$M" --allowed-imports "$A" --badge implS "$T/implS"
grep -q "gateNegAcceptAll" "$T/implS/RFBadgeVerify.c" && fail "implS: the badge's C calls the @[implemented_by] substitute"
grep -q "WitnessSending_check" "$T/implS/RFBadgeVerify.c" \
  || fail "implS: the badge's C does not call the kernel's decision"
echo "implS: its badge's C calls WitnessSending.check, not gateNegAcceptAll"

rej() {  # NAME EXPECTED_SUBSTRING GATE_ARGS...: REJECT, every REJECT line holding EXPECTED_SUBSTRING
  local name=$1 want=$2; shift 2
  if gate "$@" > "$T/$name.log" 2>&1; then cat "$T/$name.log"; fail "$name: ACCEPTED"; fi
  local rejs; rejs=$(grep "^gate: REJECT" "$T/$name.log" || true)
  grep -qF -- "$want" <<< "$rejs" || { cat "$T/$name.log"; fail "$name: not rejected for $want"; }
  [[ -z $(grep -vF -- "$want" <<< "$rejs") ]] || { cat "$T/$name.log"; fail "$name: rejected by another rule too"; }
  echo "$name: REJECT ($(grep -m1 -F -- "$want" <<< "$rejs" | cut -c14-160))"
}
B=RecursionFast.Controls.Backdoor
mkdir -p "$T/backdoor" "$T/badS"
rej backdoor "the badge's code does not compile here from the kernel's terms" $B $B.certified --manifest "$M" \
  --allowed-imports "$A" --badge $B.S "$T/backdoor"
rej badS "the badge's code does not compile here from the kernel's terms" GateNeg badS_fact --manifest "$M" \
  --allowed-imports "$A" --badge badS "$T/badS"
rej partialS "opaque (or partial) constant spin" GateNeg partialS_fact --manifest "$M"
# the manifest: two keys with one module path (the class would follow the line order) are an error
{ cat "$M"; grep -m1 "  core/Init/Prelude.olean$" "$M" | sed 's#  core/#  packages/CompPoly/#'; } > "$T/dup.sha256"
gate GateNeg badS_fact --manifest "$T/dup.sha256" > "$T/dup.log" 2>&1 && { cat "$T/dup.log"; fail "manifest-dup: ACCEPTED"; }
grep -qF "packages/CompPoly/Init/Prelude.olean have one module path Init/Prelude.olean" "$T/dup.log" \
  || { cat "$T/dup.log"; fail "manifest-dup: not refused for the duplicate path"; }
echo "manifest-dup: error ($(grep -m1 -oF "manifest keys core/Init/Prelude.olean and packages/CompPoly/Init/Prelude.olean have one module path Init/Prelude.olean" "$T/dup.log"))"
# rule 5: a tampered (or stale) organiser .olean, found before the organiser's own (Lean resolves
# a module's package root `RecursionFast` on the search path, so the tampered tree is a copy of the
# organiser's with one module recompiled)
mkdir -p "$T/tamper" "$T/tsrc/RecursionFast/Contract"
cp -r .lake/build/lib/lean/RecursionFast "$T/tamper/"
{ cat RecursionFast/Contract/Tree.lean; echo; echo "theorem gateTampered : True := trivial"; } > "$T/tsrc/RecursionFast/Contract/Tree.lean"
lake env lean --root="$T/tsrc" -o "$T/tamper/RecursionFast/Contract/Tree.olean" "$T/tsrc/RecursionFast/Contract/Tree.lean"
mkdir -p "$T/tamper-badge"   # rule 4 does not run (it would run the imported modules' initialisers)
GP=$T/tamper:$T/olean rej tamper "organiser module RecursionFast.Contract.Tree: .olean does not match the manifest" \
  RecursionFast.Contract.Tree gateTampered --manifest "$M" --allowed-imports "$A" --badge gateTampered "$T/tamper-badge"
[[ -z $(ls "$T/tamper-badge") ]] || fail "tamper: rule 4 ran"
# rule 6: an import outside the allowlist
lake env lean -o "$T/olean/GateImport.olean" tests/gate/GateImport.lean
rej import "outside the allowed imports" GateImport importS_fact --manifest "$M" --allowed-imports "$A"
# rule 7: a definition over the environment's API, through allowlisted imports
lake env lean -o "$T/olean/GateMeta.olean" tests/gate/GateMeta.lean
rej meta "module GateMeta: wipeEnv refers to the compiler/environment API" GateMeta meta_fact --manifest "$M" --allowed-imports "$A"

echo "gate fixtures OK"
