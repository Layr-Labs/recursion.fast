#!/usr/bin/env python3
"""The badge compiled from the kernel's terms (gate rule 4) against a forgery of compiled code.

  python3 tests/harness/recompile/run.py     (from the repository root, after `lake build` and
                                              `harness/org-setup.sh` steps 2-3)

Builds `RecompileSub` and `RecompileGuards` (`tests/harness/recompile/`) as one Lake package in
`.lake/rf/recompile`, and from it, for proofs signed under one key with an empty trace (every badge is
built by `evaluate.build_badge` beside a tree holding a planted accept-all `verify`,
`tests/harness/recompiled.py`):
1. the negative control's premise: the badge linked with this module's own compiled code (as the
   badge was built before rule 4: its per-entry module `main := RFBadge.main forgeS` importing the
   module) accepts a 5-byte proof, which the kernel's `forgeS` rejects: the forgery is real;
2. the negative control: the gate passes `forgeS` and rule 4's badge rejects that proof, and
   accepts a 3-byte one;
3. smart unfolding off: rule 4's badge of `sunS` (in `RecompileGuards`) rejects a 5-byte proof and accepts a 3-byte one;
4. the positive control: rule 4's badge of `recS` (structural and well-founded recursion, compiled
   from their unfolding theorems) accepts the proof `[1, 2, 3]` and rejects `[1, 2, 4]` and `[6]`;
5. the forgeries of `RecompileGuards`, one per check of rule 4: the gate rejects each, naming it;
   and `privS`, whose code needs one of two private definitions of one name: the gate rejects it.
Exit 1 on any failure.
"""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from recompiled import ROOT, badge, package, signed  # noqa: E402

D = os.path.join(ROOT, ".lake", "rf", "recompile")
# the forgeries of `RecompileGuards.lean` and what the gate's REJECT line must say
GUARDS = [("sorryS", "RFRecompile.g1.eq_def uses [sorryAx]"),
          ("shapeS", "RFRecompile.g2.eq_def is not"),
          ("outsideS", "RFRecompile.outside: compiled for RFRecompile.outsideS but not in its kernel closure"),
          ("opaqueS", "RFRecompile.opq: unsafe, partial, opaque or an axiom"),
          ("clashS", "RFBadge.hexVal: a reserved or organiser name"),
          ("unsafeRecS", "RFRecompile.h._unsafe_rec: a reserved or organiser name"),
          ("casesS", "RFRecompile.T.casesOn: "),
          ("sparseS", "RFRecompile.S.sp: "),
          ("sparseCoreS", "RFRecompile.U.sp._sparseCasesOn_1: "),
          ("redArgS", "RFRecompile.fr._redArg: a reserved or organiser name"),
          ("natS", "Lean.reduceBool: native reduction in the badge's code"),
          ("privS", "RFRecompile.helper: Unknown constant")]


def main():
    package(D, "RecompileSub", [os.path.join(HERE, f"{m}.lean") for m in
                                ("RecompileSub", "RecompileGuards", "RecompilePrivA", "RecompilePrivB")])
    # 1. the badge as built before rule 4, linking the module's own compiled code
    open(os.path.join(D, "src", "RFOldBadge.lean"), "w").write(
        "import RecompileSub\nimport RecursionFast.Badge\n\n"
        "def main : List String → IO UInt32 := RFBadge.main RFRecompile.forgeS\n")
    with open(os.path.join(D, "lakefile.toml"), "a") as f:
        f.write('[[lean_exe]]\nname = "old"\nsrcDir = "src"\nroot = "RFOldBadge"\n')
    subprocess.run(["lake", "build", "old"], cwd=D, check=True, timeout=3600)
    fails = 0
    built = {}
    for exe, mod, thm, sub in (("forge", "RecompileSub", "forgeS_fact", "forgeS"), ("rec", "RecompileSub", "recS_fact", "recS"),
                               ("sun", "RecompileGuards", "fact", "sunS")):
        ok, log = badge(D, exe, mod, f"RFRecompile.{thm}", f"RFRecompile.{sub}")
        tail = (log.strip().splitlines() or [""])
        good = ok and "gate: PASS" in log and any(l.startswith("gate: rule 4: compiled") for l in tail)
        fails += not good
        print(f"{'ok  ' if good else 'FAIL'} gate rule 4 on RFRecompile.{sub}: "
              f"{next((l for l in tail if l.startswith('gate: rule 4')), tail[-1])}")
        built[exe] = ok
    c = bytes(32).hex()
    cases = [("old", bytes(5), "accept"), ("old", bytes(3), "accept"),
             ("forge", bytes(5), "reject"), ("forge", bytes(3), "accept"),
             ("sun", bytes(5), "reject"), ("sun", bytes(3), "accept"),
             ("rec", bytes([1, 2, 3]), "accept"), ("rec", bytes([1, 2, 4]), "reject"), ("rec", bytes([6]), "reject")]
    for exe, pi, want in cases:
        if exe != "old" and not built[exe]:
            fails += 1
            continue
        vk, data = signed(pi)
        f = os.path.join(D, f"{exe}-{pi.hex() or 'empty'}.bin")
        open(f, "wb").write(data)
        b = os.path.join(D, ".lake", "build", "bin", exe) if exe == "old" else os.path.join(D, exe, "badge", "verify")
        r = subprocess.run([b, vk.hex(), c, f], capture_output=True, text=True, timeout=600)
        got = (r.stdout.split() or ["none"])[0]
        good = got == want
        fails += not good
        print(f"{'ok  ' if good else 'FAIL'} {exe:6} π = {pi.hex():10} {got:7} (must {want})")
    for sub, why in GUARDS:
        ok, log = badge(D, sub, "RecompileGuards", "RFRecompile.fact", f"RFRecompile.{sub}")
        line = next((l for l in log.splitlines() if l.startswith("gate: REJECT")), "")
        good = not ok and why in line and "the submission's code ran in the gate" not in log   # `natS`'s `c`
        fails += not good
        print(f"{'ok  ' if good else 'FAIL'} gate rule 4 on RFRecompile.{sub}: {line[:160] or log.strip()[-160:]}")
    print("recompile:", "OK" if not fails else f"{fails} failure(s)")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
