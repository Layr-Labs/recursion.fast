#!/usr/bin/env python3
"""`evaluate.py`'s fresh tree refuses an entry module root `Challenge`.

The certificate's tree holds the rendered `Challenge` and the entry's modules as two libraries of
one Lake package, and Lake resolves a module to the last library that declares it, so an entry
file `lean/Challenge.lean` would stand in for the rendered challenge. `mkfresh` refuses the root
`Challenge` (and a dotted name under it) as it refuses `RFBadge*`; names that only share a prefix
are fresh roots. No Lean run (the toolchain prefix is stubbed).

  python3 -I tests/harness/test_entry_modules.py
"""
import importlib.util
import json
import os
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "harness"))
spec = importlib.util.spec_from_file_location("evaluate", os.path.join(ROOT, "harness", "evaluate.py"))
ev = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ev)
FAILS = []


def check(cond, what):
    print(("ok   " if cond else "FAIL ") + what)
    cond or FAILS.append(what)


def reason(run):
    """The text of the `Reject` that `run()` raises, or None if it returns."""
    try:
        run()
    except ev.Reject as e:
        return str(e)


with tempfile.TemporaryDirectory(prefix="rf-entrymods-") as tmp:
    org = os.path.join(tmp, "org")
    os.makedirs(os.path.join(org, "pk"))
    open(os.path.join(org, "lean-toolchain"), "w").write("leanprover/lean4:v4.36.0\n")
    json.dump({"packagesDir": "pk", "packages": []}, open(os.path.join(org, "lake-manifest.json"), "w"))
    ev.lean_prefix = lambda o: os.path.join(tmp, "prefix")      # an empty toolchain prefix
    challenge = os.path.join(tmp, "Challenge.rendered.lean")
    open(challenge, "w").write("-- the rendered challenge\n")
    for i, (names, bad) in enumerate([(["Solution.lean", "Challenge.lean"], True),
                                      (["Solution.lean", "Challenge.Fake.lean"], True),
                                      (["Solution.lean", "RFBadgeX.lean"], True),
                                      (["Solution.lean", "ChallengeX.lean", "MyChallenge.lean"], False),
                                      (["Solution.lean"], False)]):
        entry = os.path.join(tmp, f"entry{i}")
        os.makedirs(os.path.join(entry, "lean"))
        for n in names:
            open(os.path.join(entry, "lean", n), "w").write("theorem certified : True := trivial\n")
        why = reason(lambda: ev.mkfresh(os.path.join(tmp, f"tree{i}"), org, entry, challenge, ev.entry_modules(entry)))
        check((why is not None and "reserved" in why) if bad else why is None,
              f"{names}: {'refused' if bad else 'allowed'} ({why})")

    # an entry's file names are its text too: a name holding a line break is quoted, so no line of
    # a reason starts with a workflow command
    forged = "\n::error::forged"
    for i, (link, run) in enumerate([(False, lambda e: ev.mkfresh(os.path.join(tmp, "treeF"), org, e, challenge,
                                                                  ev.entry_modules(e))),
                                     (True, ev.entry_modules),
                                     (True, lambda e: ev.entry_caps(e, {})),
                                     (False, lambda e: ev.entry_caps(e, {"file_bytes": 0}))]):
        entry = os.path.join(tmp, f"forged{i}")
        os.makedirs(os.path.join(entry, "lean"))
        open(os.path.join(entry, "lean", "Solution.lean"), "w").write("")
        name = os.path.join(entry, "lean", f"RFBadge{forged}.lean")
        os.symlink("Solution.lean", name) if link else open(name, "w").write("x")
        why = reason(lambda: run(entry))
        check(why is not None and "::error::" in why and "\n" not in why, f"a forged file name, quoted: {why!r}")

    # the same for a prover source that is not a regular file (refused before any sandbox runs)
    from rfh.prover import build
    os.makedirs(os.path.join(tmp, "prover", f"a{forged}.s"))
    open(os.path.join(tmp, "prover", "m.s"), "w").write("")
    ok, info = build(os.path.join(tmp, "prover"), os.path.join(tmp, "pout"), 1 << 28, 10)
    why = info.get("error", "")
    check(not ok and "::error::" in why and "\n" not in why, f"a forged prover source name, quoted: {why!r}")

print(f"test_entry_modules: {'FAIL' if FAILS else 'PASS'}")
sys.exit(1 if FAILS else 0)
