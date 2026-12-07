"""Badges built as the certificate job builds them (`harness/evaluate.py` steps 5 and 6), for the
harness tests: the gate's rule 4 (unsandboxed) compiles `main := RFBadge.main SUB` in its own
process from the kernel's terms and writes its C and the organiser modules it initialises; then
the certificate job's own `build_badge` (sandboxed) compiles the C and links it against organiser
objects only.

  package(d, name, sources)                 a Lake package in `d` that requires the organiser by
                                            path, the fixture modules `sources` as one library
  badge(d, exe, module, theorem, sub)       rule 4 on `module`, then the executable `d/exe/badge/verify`
  signed(pi)                                (vk, file bytes): `pi` with an empty trace, signed

Needs `lake build` and `harness/org-setup.sh` steps 2-4b (the gate, the manifest, the allowlist,
the objects' hashes). `RF_TEST_GATE` names another gate binary.
"""
import json
import os
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GATE = os.environ.get("RF_TEST_GATE") or os.path.join(ROOT, "harness", "lean-tools", ".lake", "build", "bin", "gate")
RF = os.path.join(ROOT, ".lake", "rf")
sys.path.insert(0, os.path.join(ROOT, "harness"))
sys.path.insert(0, os.path.join(ROOT, "tests", "service"))
import evaluate  # noqa: E402


def package(d, name, sources):
    """A fresh Lake package `name` in `d` requiring the organiser by path, so that nothing is built
    into the organiser's `.lake/build`, with the library `name` of the modules `sources` (paths),
    built."""
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(os.path.join(d, "src"))
    for f in sources:
        shutil.copy(f, os.path.join(d, "src"))
    roots = [os.path.basename(f)[:-len(".lean")] for f in sources]
    evaluate.lake_package(d, ROOT, name, f'[[lean_lib]]\nname = "{name}"\nsrcDir = "src"\nroots = {json.dumps(roots)}\n')
    subprocess.run(["lake", "build", name], cwd=d, check=True, timeout=3600)


def badge(d, exe, module, theorem, sub):
    """Rule 4 on `module` (the gate's root theorem `theorem`, the submission `sub`) into `d/exe/tree/badge`,
    then the badge `d/exe/badge/verify` from it by `evaluate.build_badge`, the tree `d/exe/tree`
    standing for the entry's: a stub `verify` that accepts everything, with a trace and a hash, is
    first planted in its `.lake/build/bin`, where an entry's build could write it (it must not
    become the badge). Returns (built, the gate's or the badge build's output)."""
    t = os.path.join(d, exe, "tree")
    shutil.rmtree(os.path.join(d, exe), ignore_errors=True)
    os.makedirs(os.path.join(t, "badge"))
    r = subprocess.run(["lake", "env", GATE, module, theorem, "--manifest", os.path.join(RF, "manifest.sha256"),
                        "--allowed-imports", os.path.join(RF, "allowlist.txt"), "--badge", sub, os.path.join(t, "badge")],
                       cwd=d, capture_output=True, text=True, timeout=3600)
    if r.returncode != 0:
        return False, r.stdout + r.stderr
    bin_ = os.path.join(t, ".lake", "build", "bin")
    os.makedirs(bin_)
    for f, text in (("verify", "#!/bin/sh\necho accept 0\n"), ("verify.trace", "{}\n"), ("verify.hash", "0\n")):
        open(os.path.join(bin_, f), "w").write(text)
    os.chmod(os.path.join(bin_, "verify"), 0o755)
    log = os.path.join(d, exe, "badge.log")
    try:
        evaluate.build_badge(evaluate.Org(ROOT), t, log, 3600, {})
    except evaluate.Reject as e:
        return False, f"{r.stdout}badge: {e}"
    return True, r.stdout


def signed(pi, seed=bytes(32)):
    """`(vk, file)`: the signed-proof file (`harness/FORMAT.md`) of `pi` with an empty trace, signed
    at index 0 under the key `vk` whose Merkle path is 16 zero digests (`tests/service/wots_ref.py`)."""
    import wots_ref as W
    from rfh.signed import Signed
    m = W.trace_digest([])
    ots, path = W.wots_sign(seed, 0, m), [bytes(32)] * 16
    vk = W.leaf(seed, 0)
    for t in range(16):
        vk = W.node(vk, path[t])
    assert W.sig_ok(vk, m, 0, ots, path)
    return vk, Signed(pi, [], 0, ots, path).encode()
