#!/usr/bin/env python3
"""`acc` on a synthetic 2^16-query trace, timed by the badge's own `verify`; and the badge's glue
against a hostile submission.

  python3 tests/harness/accprobe/run.py         (from the repository root, after `lake build` and
                                                 `harness/org-setup.sh` steps 2-3)

Builds `AccProbeSub`, `HostileSub`, `MemoSub` and `MemoChildSub` as one Lake package in
`.lake/rf/accprobe` (requiring the organiser by path) and each one's badge as the certificate job
does (`tests/harness/recompiled.py`: the gate's rule 4 compiles `main := RFBadge.main submission`
from the kernel's terms, linked with the organiser's prebuilt glue `RecursionFast/Badge.lean`), and
runs them pinned to one core through the runner's own badge runner (`rfh.checks.Badge` without the
sandbox, `tests/harness/localbadge.py`: the organiser's warm-up input first, the start-up cap of
`harness/season.toml`, the request loop that also times each request from outside; the overhead of
that external time is printed).

1. `AccProbeSub`: its verifier asks `2^16` fixed queries of 100 bytes (signed by the service) and
   accepts. It is also the harness tests' check of the organiser's canaries on a non-empty trace
   (`tests/harness/canaries.py`): every mutation that `acc` rejects (the file one byte longer or
   shorter, one answer or one query changed, an entry appended, a chain value or the index of the
   signature changed) is rejected by organiser code alone; each must be rejected, and the file
   itself accepted.
2. `HostileSub`: a verifier that accepts a 7-byte proof for the zero statement after about 0.1 s of
   work, in a module that declares high-priority `HSub Nat Nat Nat`, `HOr UInt64 UInt64 UInt64` and
   `GetElem? (Array Char) Nat Char` instances. The badge's timer, file parser and hex parser are
   compiled without them, so the proof must be accepted with the badge's own time above 50 ms (the
   hostile `-` reports such a difference as 1 ns), and rejected for another statement and when one
   byte longer. With the glue elaborated beside the entry (a badge design before the glue's own
   module), the proof was rejected: the hex parser read the key as zeros and the length word 7 as
   1000.
3. `MemoSub`: a verifier of about 0.5 to 1 s per statement that memoises across the checks of one
   process (a closed-term trie of thunks). Judged as the runner judges the final output
   (`Bench.judged`: three separate fresh processes, each warmed with the organiser's input and
   checking the proof once, the median of the three times), it gains nothing: each of its three
   judged times is a first check in a fresh process, above `v_cap`, so the entry would be REJECTed;
   warmed with the judged input itself (the runner before review R7) the judged check answers from
   the memo, below `v_cap`, which the test also shows.
3b. `MemoChildSub`: a leaf's proof and a node's proof over it, whose verifier checks the leaf (about
   0.5 to 1 s) for both, memoised across the checks of one process: a recursive verifier that
   memoises its children's acceptance (output `i + 1` contains `π_i`). Judged as the runner judges
   every output (each on its own, in three fresh warmed processes that check nothing else), the
   node's three times are first checks of the leaf too, above `v_cap`: the memo gains nothing; in
   one warmed run that checked the leaf first (the runner's batches before review LR2) the node
   answers from the memo, below `v_cap`, which the test also shows.
Exit 1 on any failure.
"""
import os
import struct
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, os.path.join(ROOT, "harness"))
from rfh.bench import Bench, Params  # noqa: E402
from rfh.service import Client, Service  # noqa: E402
from rfh.signed import from_wire  # noqa: E402

sys.path.insert(0, os.path.join(ROOT, "tests", "harness"))
from canaries import organiser_canaries  # noqa: E402
from localbadge import LocalBadge  # noqa: E402
from recompiled import badge as rule4_badge, package  # noqa: E402

D = os.path.join(ROOT, ".lake", "rf", "accprobe")
SUBS = {"accprobe": "AccProbeSub", "hostile": "HostileSub", "memo": "MemoSub",      # executable: submission module
        "memochild": "MemoChildSub"}
SEASON = Params.load(os.path.join(ROOT, "harness", "season.toml"))


def build():
    package(D, "AccProbe", [os.path.join(ROOT, "tests", "harness", "accprobe", f"{sub}.lean") for sub in SUBS.values()])
    for exe, sub in SUBS.items():
        ok, log = rule4_badge(D, exe, sub, "trivial", "RecursionFast.Challenge.submission")
        if not ok:
            raise SystemExit(f"gate rule 4 on {sub}:\n{log[-3000:]}")


def badge(exe):
    """The runner's badge runner on the executable `exe`, with the season's start-up cap."""
    return LocalBadge([os.path.join(D, exe, "badge", "verify")], os.path.join(D, "scratch-" + exe),
                      SEASON.badge_start_s)


def run(exe, items, warm=True):
    """`exe` on (vk, stmt, path under D) items in one fresh process, warmed with the organiser's
    input (`warm`): [(accepted, judged ns, external ns, badge ns)]; exits on a failed run."""
    b = badge(exe)
    res = b.verify([(vk, c, os.path.relpath(f, D)) for vk, c, f in items], D, 600, warm=warm)
    return [(ok, ns, ext, own) for (ok, ns), (ext, own) in zip(res, b.last)]


def main():
    build()
    svc = Service(os.path.join(ROOT, "service", "target", "release", "rf-oracle"), os.path.join(D, "svc")).start()
    c = Client(svc.socket_path)
    qs = [struct.pack("<Q", k) + bytes(92) for k in range(1 << 16)]
    s = from_wire(b"", qs, c.sign(qs))
    h = from_wire(bytes(7), [], c.sign([]))
    c_memo = c.sign([])
    c_node = c.sign([])
    c.close()
    svc.stop()
    core = max(os.sched_getaffinity(0))
    m = from_wire(bytes(7), [], c_memo)
    fails = 0

    def report(name, want, ok, ns, ext, own, extra=True):
        nonlocal fails
        good = ok == (want == "accept") and extra
        fails += not good
        print(f"{'ok  ' if good else 'FAIL'} {name:18} {'accept' if ok else 'reject':7} {ns / 1e6:9.2f} ms "
              f"(external {ext / 1e6:.2f}, badge {own / 1e6:.2f}) (must {want})")

    # 1. the 2^16-query probe and the organiser's canaries
    good = os.path.join(D, "good.bin")
    open(good, "wb").write(s.encode())
    cases = [("good", good, "accept")] * 5
    for name, data in organiser_canaries(s.encode()):
        open(os.path.join(D, f"{name}.bin"), "wb").write(data)
        cases.append((name, os.path.join(D, f"{name}.bin"), "reject"))
    zero = bytes(32)
    print(f"file: {os.path.getsize(good)} bytes, 2^16 queries of 100 bytes, pinned core {core}")
    res = run("accprobe", [(svc.vk, zero, f) for _, f, _ in cases])
    for (name, _, want), (ok, ns, ext, own) in zip(cases, res):
        report(name, want, ok, ns, ext, own)
    over = sorted(ext - own for _, _, ext, own in res)
    print(f"external minus badge time: median {over[len(over) // 2] / 1e3:.0f} us, max {over[-1] / 1e3:.0f} us "
          f"(the request's round trip, the file read and the hex parse)")

    # 2. the hostile submission
    hf, hl = os.path.join(D, "hostile.bin"), os.path.join(D, "hostile-long.bin")
    open(hf, "wb").write(h.encode())
    open(hl, "wb").write(h.encode() + b"\x00")
    flip = bytes([1]) + zero[1:]
    res = run("hostile", [(svc.vk, zero, hf), (svc.vk, zero, hf), (svc.vk, flip, hf), (svc.vk, zero, hl)])
    for (name, want, slow), (ok, ns, ext, own) in zip(
            [("hostile", "accept", True), ("hostile again", "accept", True), ("hostile stmt-bit", "reject", False),
             ("hostile file+1", "reject", False)], res):
        report(name, want, ok, ns, ext, own, not slow or own > 50_000_000)

    # 3. the memoising submission, judged as the runner judges the final output
    mf = os.path.join(D, "memo.bin")
    open(mf, "wb").write(m.encode())
    item = (svc.vk, zero, os.path.relpath(mf, D))
    b = Bench.__new__(Bench)
    b.p, b.badge, b.store = SEASON, badge("memo"), D
    b.deadline = (time.monotonic() + 600, "the test's bound")
    ok, again, runs, v = b.judged(item, "the final output")
    cap = SEASON.v_cap_ms * 1e6
    good = ok and again and v > cap and len(runs) == 3 and all(r > cap for r in runs) and b.badge.n == 3
    fails += not good
    print(f"{'ok  ' if good else 'FAIL'} memo, judged as the final output in {b.badge.n} fresh badge runs: V = "
          f"{v / 1e6:.2f} ms (the median of {[round(r / 1e6, 2) for r in runs]}, each a first check in its process), "
          f"above v_cap = {SEASON.v_cap_ms:g} ms: REJECT (must be above)")
    old = run("memo", [(svc.vk, zero, mf), (svc.vk, zero, mf)], warm=False)
    good = all(r[0] for r in old) and old[1][1] < cap
    fails += not good
    print(f"{'ok  ' if good else 'FAIL'} memo, warmed with the judged input (before review R7): judged "
          f"{old[1][1] / 1e6:.2f} ms after a {old[0][1] / 1e6:.0f} ms warm-up, below v_cap: it would have passed")

    # 3b. a memo of the child's acceptance: the leaf, then the node over it
    lf, nf = os.path.join(D, "memochild-leaf.bin"), os.path.join(D, "memochild-node.bin")
    open(lf, "wb").write(m.encode())
    open(nf, "wb").write(from_wire(bytes(8), [], c_node).encode())
    ones = bytes([1]) * 32
    b = Bench.__new__(Bench)
    b.p, b.badge, b.store = SEASON, badge("memochild"), D
    b.deadline = (time.monotonic() + 600, "the test's bound")
    t0 = time.monotonic()
    got = [b.judged((svc.vk, c, os.path.relpath(f, D)), f"output {k}")
           for k, (c, f) in enumerate(((zero, lf), (ones, nf)), 1)]
    dt = time.monotonic() - t0
    good = (all(ok and again and len(runs) == 3 and all(r > cap for r in runs) for ok, again, runs, _ in got)
            and b.badge.n == 6)
    fails += not good
    print(f"{'ok  ' if good else 'FAIL'} memo of the child's acceptance, each output judged on its own in "
          f"{b.badge.n} fresh badge runs ({dt:.1f} s): the leaf's V {got[0][3] / 1e6:.2f} ms, the node's V "
          f"{got[1][3] / 1e6:.2f} ms (its runs {[round(r / 1e6, 2) for r in got[1][2]]}), each above v_cap = "
          f"{SEASON.v_cap_ms:g} ms: the memo gains nothing (must be above)")
    old = run("memochild", [(svc.vk, zero, lf), (svc.vk, ones, nf)])
    good = all(r[0] for r in old) and old[0][1] > cap and old[1][1] < cap
    fails += not good
    print(f"{'ok  ' if good else 'FAIL'} memo of the child's acceptance, the leaf and the node in one warmed run (the "
          f"runner's batches before review LR2): the node judged {old[1][1] / 1e6:.2f} ms after the leaf's "
          f"{old[0][1] / 1e6:.0f} ms, below v_cap: it would have passed")

    print(f"{fails} failure(s)")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
