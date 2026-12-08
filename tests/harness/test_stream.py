#!/usr/bin/env python3
"""The stream's control flow (AGENTS.md §6), with stub requests, checks and service.

  python3 tests/harness/test_stream.py

1. Inputs: step 1 gets `leaf.json` (`{"n": n}`, no seed) and `leaf.bin` (its data, the SHAKE-256
   expansion of the step's fresh seed, `32 n` bytes), step i ≥ 2 also `prev.stmt` and `prev.bin` (the
   timed run's previous output); a timed request also `oracle.key` (the key the service's `key` line
   revealed, 64 hex and a newline); **no secure-run request ever gets `oracle.key`**; every secure
   request gets the timed run's `leaf.bin` and `leaf.json`, byte for byte. The runner's statements are
   `L_i = leafStmt (dataRoot xs_i) n`, `c_1 = L_1`, `c_i = nodeStmt c_{i-1} L_i`, computed from its own
   data files before the first request; every leaf has the season's `n`, `n_i = n`. The data files
   live in a runner-only directory beside the store, never under it or the request directories, and
   are gone after the stream; the result records the expansion (`leaf_data`).
2. The order: the key read (`key`), the timed run's M requests, `replay`, the secure run's M requests,
   and only then any badge run (no verifier reads an output before the secure run has reproduced
   it); the secure run's `prev.bin` is the timed run's output; `P_total` is the timed run's total, the
   secure run's times recorded, not scored; `S = P_total · |π_M|`, `S_every = P_total · max_i |π_i|`
   (seconds · bytes).
3. A secure output that differs from the timed run's is the entry's REJECT, naming the step and the
   first differing byte offset, before the next secure step starts.
4. The verifier check: every checked proof is judged in three separate badge runs of its own, each
   checking it once and nothing else (no proof twice in one run, and no other output of the stream
   beside it: output `i + 1` contains `π_i`), `V_i` the median of its three times (`V_runs_ns` in run
   order), so one slow run is not a breach and one fast run is no pass; a verifier that memoises its
   children's acceptance across the checks of one process gains nothing. The final
   output: rejected by acc (in its first run, or in a later one), V_M above
   v_cap, a statement canary accepted, any output above pi_cap, where an output `acc` did not accept
   (rejected in any run, or its check crashed in any run) is sized by its whole file: each the
   entry's REJECT. An intermediate output rejected by acc, or with V above v_cap, or an accepted
   canary of output 1 or 2: scored in `final` only, the reason recorded. Every judged run (`c = 1`),
   the final output's too, and the canary run of outputs 1 and 2, is bounded by `60 s + 2 (c + 1)
   v_cap`.
5. The stream's cap reached is the entry's REJECT (no truncation), also when it is reached during the
   checks: no badge run starts past it, and every badge run shares one absolute bound, 30 s past it.
6. Calibration samples: one before the timed run (none between its steps), before the secure run's step 1
   (and every `calib_every` steps) and a closing one.
7. Two evaluations have the same shape and fresh seeds.
8. The track `every` never fails the run: a crashed check of intermediate outputs (in any judged
   run) or of the canaries of outputs 1 and 2, or an intermediate rejected in a later judged run,
   costs only the track; the final output is checked on its own runs, and a crash there (or its
   rejection in a later run) is a REJECT; the canaries of outputs 1 and 2 are checked even once
   `every` is lost, and every judged run is made after a failed one: the same badge runs, in the
   same order, whatever the entry's verifier does (review LR5 L1).
9. The replay audit, from the service's counters after the secure run and before any badge run: a
   MISMATCH (its first logged refusal quoted), or `replays ≠ signatures` (one SIGN missing or extra), is
   the entry's REJECT. A step record without one timed time is `MalformedStream` (the organiser's
   ERROR).
10. Before every request nothing is re-read (the setup and the binary are the runner's tmpfs copies,
    `Run.publish`): a fresh copy before every request, timed and secure (review LR5 H1); every
    request stages the same five unnamed inodes (its inputs and a placeholder for each input it does
    not get, 65 bytes where the input has that fixed size); every request gets its own empty socket
    directory, named by 16 random hex characters (never its tag), into which the service's socket is
    linked only at `go`.
11.-12. The reject stage: every REJECT path above names where it was rejected (`Fail.stage`, the result's
    `reject_stage`): `request` (a timed-run request's failure or a cap of its output, the final
    output's `pi_cap` included), `check` (a check by the badge failed, rejected or broke `v_cap`, an output not accepted
    and sized by its file above `pi_cap`, a canary accepted), `secure-run` (a byte or replay mismatch,
    a failed secure request), `stream-cap`; a failure with no stage of its own takes its phase's; the
    real `Bench.verify` names a failed badge run `check`; the service failing at its stop never
    replaces a failure in flight (recorded as `stop_error`), and the calibration's service failing at
    its stop is a harness ERROR (no entry process ran), never a REJECT.
    `run-benchmark.py` records it as `reject_stage` (`prover` for the prover's build), and a stream
    record the score cannot be computed from (`MalformedStream`) as `benchmark: error`,
    `organiser_error: malformed`, with no reject stage; a machine whose memory caps fall back to
    prlimit is `benchmark: error`, `organiser_error: fingerprint`, before the prover's build, unless
    `RF_ALLOW_PRLIMIT=1` (recorded as `machine.memcap_override`), and so is `RF_TEST_BADGE_HOST_ROOT=1`
    unless `RF_TEST_OVERRIDES=1` (recorded as `machine.badge_host_root`). A kill by the OOM killer
    reads as the cap's only when the scope's memory events or its peak say so (`oom_label`).
13. The stream's clock counts the entry's time alone (review R3 L1): the runner's work (the scrub,
    with the random machine-wide batches it is given, the `drop` after every request, a badge run's
    copies) leaves `left()` unchanged, a request's start-up and timed part and a
    badge process's own time are charged; a connection left after `drop` is a harness error. The
    clock goes to the runner's checkpoint (`Bench.progress`, `tick`) at each prover's spawn and each
    badge process's release (`entry_running`, with its bound `entry_bound_s`), at its death or end
    (its time counted before the charge) and as it is charged, and at the stream's start and end,
    the last reading the stream's recorded `clock` (what `evaluate.py` judges a part killed at
    `PART_S` by); a checkpoint that cannot be written (ENOSPC) is logged, and a failure in flight
    keeps its stage (`run-benchmark.py`'s `progress`).
14. The boundary noise: before every secure request (the first one is the boundary between the runs)
    a fresh copy, an untimed random delay (recorded) and a scrub with random machine-wide batches
    (`scrub_batches`); before a timed request the per-CPU scrub alone; the final output's canary run
    bounded like any canary run; the clock recorded in the stream (`clock`).
"""
import importlib.util
import json
import os
import sys
import tempfile
from types import SimpleNamespace

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "harness"))
from rfh import bench as bench_mod, digest, draws, signed  # noqa: E402
from rfh.bench import Bench, Fail, MalformedStream, Params, score  # noqa: E402
from rfh.prover import Step  # noqa: E402

KEY = "ab" * 32


class FakeSvc:
    vk, sock_dir, info = b"k" * 32, "/nonexistent", {}
    proc = SimpleNamespace(poll=lambda: None)

    def __init__(self, calls=None, stats=None, mism=()):
        self.calls, self.st, self.mism, self.replays = [] if calls is None else calls, stats, list(mism), 0

    def refusals(self, n=8):
        return []

    def mismatches(self):
        """The logged MISMATCH refusals, once in replay mode."""
        return list(self.mism) if self.replays else []

    def key(self):
        self.calls.append("key")
        return KEY

    def replay(self):
        self.calls.append("replay")
        self.replays += 1

    def stats(self):
        self.calls.append("stats")
        return self.st


def proof(i, pi_bytes=100):
    """A signed-proof file of `pi_bytes` bytes of π naming step `i`."""
    return signed.Signed(f"step{i}".encode().ljust(pi_bytes, b".")).encode()


def make(times=None, M=4, reject=(), V=None, canary_ok=(), out_bytes=None, differ=None, cap_at=None, crash=(),
         reject_later=(), stats=None, mism=(), fail_at=None, memo=False):
    """A Bench over the smoke season with stubs: the timed run's request i takes times[i] s, a secure
    request 0.5 s; outputs `proof(i)` (or `out_bytes[i]`); `acc` rejects the steps in `reject` in every
    judged run and those in `reject_later` in judged runs 2 and 3 only; V_i in judged run r is
    V[i][r - 1] ns (V[i] three times, or one number for all three; default 1 ms); the canaries (step,
    name) in `canary_ok` accepted; the secure run's step `differ` differs at byte 7; the cap is reached
    at the request tagged `cap_at`; a badge run whose description contains a string of `crash` crashes;
    the service's stats are `stats` (default: the secure run replayed every signature) and its logged
    MISMATCH refusals `mism`; the request tagged `fail_at` fails with no reject stage of its own (the
    stream names it from its phase); with `memo`, a verifier that re-checks output `i - 1` inside
    output `i` (200 ms) unless the same badge process has checked output `i - 1` already (then 1 ms),
    as a memo of its children's acceptance would. `b.calls` lists the copies (`copy`), the service's
    control lines (`key`, `replay`, `stats`), the requests (their tags) and the badge runs (`badge`), in
    order."""
    p = Params.load(os.path.join(ROOT, "harness", "smoke.toml"))
    p.M = M
    p.calib_idle_s = 0.0
    p.v_cap_ms = Params.load(os.path.join(ROOT, "harness", "season.toml")).v_cap_ms     # the season's 64 ms
    times = times or {i: 0.01 for i in range(1, M + 1)}
    V = V or {}
    b = Bench.__new__(Bench)
    b.p, b.log, b.samples, b.deadline = p, (lambda m: None), [], None
    b.service_bin = None                     # the leaves are small: digest.py hashes them in Python
    b.work = tempfile.mkdtemp(prefix="rf-stream-", dir=os.environ.get("RF_TEST_TMP"))
    b.store = os.path.join(b.work, "store")
    b.leafdata = os.path.join(b.work, "leafdata")
    b.calls, b.reqs, b.verify_calls, b.data_seen, b.batches = [], {}, [], [], {}
    b.svc = FakeSvc(b.calls, stats or {"signatures": 7 * M, "replays": 7 * M, "mismatches": 0}, mism)
    b.timeouts = []
    b.service = lambda name: b.svc
    b.stop = lambda svc, rec: rec.update(service_stats=b.svc.st)
    b.sample = lambda before: b.samples.append({"before": before, "calib_ns": p.calib_ref_ns})

    def verify(items, what, timeout, warm=False):
        b.calls.append("badge")
        b.verify_calls.append((what, [os.path.basename(rel) for _, _, rel in items]))
        b.timeouts.append((what, timeout, warm))
        if any(c in what for c in crash):
            raise Fail(f"{what}: verify: exit -11, 0 of {len(items)} answers", kind="crash", stage="check")
        run = int(what.split("judged run ")[1].split()[0]) if "judged run " in what else None
        out, seen = [], set()
        for vk, c, rel in items:
            i = int(os.path.basename(rel).split(".")[0][4:])
            if what.endswith("canaries"):
                out.append((False, 1))
            elif memo:
                out.append((True, 10 ** 6 if i == 1 or i - 1 in seen else 200 * 10 ** 6))
                seen.add(i)
            else:
                v = V.get(i, 10 ** 6)
                out.append((i not in reject and not (i in reject_later and run > 1),
                            v[run - 1] if isinstance(v, list) else v))
        return out
    b.verify = verify

    def canary_check(vk, targets, what, bounded=False):
        res, n = Bench.canary_check(b, vk, targets, what, bounded)
        for k, name in canary_ok:
            if k in res:
                res[k].append(name)
        b.canary_targets = getattr(b, "canary_targets", []) + [k for k, _, _, _ in targets]
        return res, n
    b.canary_check = canary_check

    def one(svc, tag, kind, ins, batches=0):
        b.calls.append(tag)
        b.reqs[tag], b.batches[tag] = (kind, ins), batches
        b.data_seen.append(sorted(os.listdir(b.leafdata)) if os.path.isdir(b.leafdata) else None)
        if tag == cap_at:
            raise Fail(f"{tag}: {b.deadline[1]} (timeout)", stage="stream-cap")    # as Bench.one
        if tag == fail_at:
            raise Fail(f"{tag}: exit 1")
        secure = tag.startswith("secure")
        i = int(tag[6:] if secure else tag[5:])
        r = Step()
        r.seconds, r.startup_s, r.kill_s, r.ended = 0.5 if secure else times[i], 0.01, 0.001, "line"
        r.proof = (out_bytes or {}).get(i) or proof(i)
        if secure and differ == i:
            r.proof = r.proof[:7] + bytes([r.proof[7] ^ 1]) + r.proof[8:]
        return r
    b.one = one
    b.left = lambda: 100.0

    def publish():
        b.calls.append("copy")
        b.run.view = ("bin", "setup")
        b.run.copies.append((1000, 0.001))
        return b.run.copies[-1]
    b.run = SimpleNamespace(view=None, copies=[], publish=publish)
    return b


def main():
    fails = 0

    def check(cond, what):
        nonlocal fails
        print(("ok   " if cond else "FAIL ") + what)
        fails += not cond
    bench_mod.SECURE_DELAY_S = 0.01       # the untimed delay before each secure request, short here (14. checks it)

    times = {1: 0.011, 2: 0.019, 3: 0.005, 4: 0.045}
    b = make(times)
    rec = b.stream_run()
    st = rec["steps"]
    p = b.p
    k1, in1 = b.reqs["timed1"]
    k2, in2 = b.reqs["timed2"]
    leaf = ["leaf.bin", "leaf.json"]
    check(k1 == "first" and sorted(in1) == leaf + ["oracle.key"] and k2 == "step"
          and sorted(in2) == leaf + ["oracle.key", "prev.bin", "prev.stmt"] and in2["prev.bin"] == proof(1)
          and all(b.reqs[f"timed{i}"][1]["oracle.key"] == (KEY + "\n").encode() for i in range(1, 5)),
          "the timed run: step 1 gets its leaf; step 2 the previous output, its statement and its leaf; each the key "
          "the service's `key` line revealed, as oracle.key")
    sec = [b.reqs[f"secure{i}"] for i in range(1, 5)]
    check(all("oracle.key" not in ins for _, ins in sec) and sorted(sec[0][1]) == leaf and sec[0][0] == "first"
          and sorted(sec[1][1]) == leaf + ["prev.bin", "prev.stmt"] and sec[2][1]["prev.bin"] == proof(2)
          and not any(KEY.encode() in v for _, ins in sec for v in ins.values()),
          "the secure run: no request gets oracle.key (nor k in any input); each gets the timed run's previous output")
    seeds = [bytes.fromhex(s) for s in rec["seeds"]]
    xs = [draws.leaf_data(s, p.n) for s in seeds]
    L = [digest.leaf_stmt(digest.data_root(digest.blocks(x)), p.n) for x in xs]
    c = [L[0]]
    for x in L[1:]:
        c.append(digest.node_stmt(c[-1], x))
    check(rec["leaf_digests"] == [x.hex() for x in L] and rec["statements"] == [x.hex() for x in c]
          and in2["prev.stmt"] == (c[0].hex() + "\n").encode(),
          "the statements: L_i = leafStmt (dataRoot xs_i) n, c_1 = L_1, c_i = nodeStmt c_{i-1} L_i, xs_i the "
          "SHAKE-256 expansion of the step's seed")
    check(len(seeds) == 4 and all(json.loads(b.reqs[f"timed{i}"][1]["leaf.json"]) == {"n": p.n} for i in range(1, 5))
          and all(s["n"] == p.n for s in st) and rec["shape"] == {"M": 4, "n": p.n},
          f"M fresh seeds, one per step, every leaf of the season's n = {p.n}, n_i = n; leaf.json is {{\"n\": n}} only")
    check(all(b.reqs[f"timed{i}"][1]["leaf.bin"] == xs[i - 1] and len(xs[i - 1]) == 32 * p.n for i in range(1, 5))
          and len(set(xs)) == 4
          and all(b.reqs[f"secure{i}"][1][k] == b.reqs[f"timed{i}"][1][k]
                  for i in range(1, 5) for k in ("leaf.bin", "leaf.json")),
          "every step gets its own data as leaf.bin (32 n bytes, SHAKE-256(domain ‖ s_i)); every secure request gets "
          "the timed run's leaf.bin and leaf.json byte for byte")
    check(rec["leaf_data"] == {"xof": "shake256", "domain": "recursion.fast/leaf-data/v1"}
          and draws.leaf_data(seeds[0], 2) == __import__("hashlib").shake_256(b"recursion.fast/leaf-data/v1" + seeds[0]).digest(64),
          f"the result publishes the seeds and the expansion: {rec['leaf_data']}")
    ld = os.path.realpath(b.leafdata)
    check(b.data_seen == [[f"step{i}.bin" for i in range(1, 5)]] * 8 and not os.path.exists(b.leafdata)
          and os.path.dirname(ld) == os.path.realpath(b.work)
          and not ld.startswith(os.path.realpath(b.store) + os.sep) and ld != os.path.realpath(b.store),
          "the data of all M steps is written before the first request, to a runner-only directory beside the store "
          "(never under it), and removed after the stream")
    reqs = [x for x in b.calls if x.startswith(("key", "timed", "replay", "secure", "stats", "badge"))]
    first_badge = reqs.index("badge")
    check(reqs[:first_badge] == ["key"] + [f"timed{i}" for i in range(1, 5)] + ["replay"]
          + [f"secure{i}" for i in range(1, 5)] + ["stats"]
          and all(x == "badge" for x in reqs[first_badge:]) and len(reqs) - first_badge == len(b.verify_calls) == 14,
          f"the order: `key`, the timed run, `replay`, the secure run, the replay audit (`stats`), and only then the "
          f"badge runs: no verifier reads an output before the secure run has reproduced it: {reqs[:first_badge + 1]}")
    copies = [x for x in b.calls if x == "copy" or x.startswith(("timed", "secure"))]
    check(copies == [x for i in range(1, 5) for x in ("copy", f"timed{i}")] + [x for i in range(1, 5) for x in ("copy", f"secure{i}")]
          and [c["for"] for c in rec["copies"]] == [f"timed run, step {i}" for i in range(1, 5)]
          + [f"secure run, step {i}" for i in range(1, 5)],
          f"a fresh copy of the binary and the setup before every request, timed and secure (review LR5 H1): {copies}")
    b0 = make()
    b0.run.view, b0.run.copies = ("bin", "setup"), [(5, 0.5)]   # a copy made before the stream
    b0.stream_run()
    check(b0.calls[:2] == ["key", "copy"] and b0.calls.count("copy") == 8,
          "a copy made before the stream is never reused: the first timed request gets a fresh one")
    check(all(s["P_timed_s"] == times[s["index"]] and s["secure"]["seconds"] == 0.5 for s in st) and "P_s" not in st[0],
          "the timed run records each step's time (P_timed_s), the secure run its own (secure.seconds)")
    sc = score(p, rec)
    Ptot = 0.011 + 0.019 + 0.005 + 0.045
    check(abs(sc["P_total_s"] - Ptot) < 1e-12 and not any(k in sc for k in ("pass_totals_s", "median_pass"))
          and abs(sum(s["share_P"] for s in st) - 1) < 1e-12,
          f"P_total is the timed run's total, the secure run's 2 s not scored: {sc['P_total_s']}")
    check(sc["final_pi_bytes"] == 100 and not hasattr(p, "size_ref")
          and abs(sc["S"] - Ptot * 100) < 1e-10 and "P_bar" not in sc and "n_ref" not in sc
          and abs(sc["S_every"] - Ptot * 100) < 1e-10 and sc["max_pi_bytes"] == 100
          and sc["size_factor"] == sc["size_factor_every"] == 100
          and not any(k in sc for k in ("size_ref", "size_exponent", "size_unit"))
          and sc["tracks"] == {"final": "S", "every": "S_every"} and "tracks_reason" not in sc,
          f"S = P_total · |π_M|, S_every = P_total · max |π_i| (s·B, every |π| 100 B): {sc['S']:.6g}, "
          f"{sc['S_every']:.6g}, {sc['tracks']}")
    check([x["before"] for x in b.samples] == ["timed run", "secure run, step 1", "closing"],
          f"calibration samples: {[x['before'] for x in b.samples]}")
    check(sorted(b.canary_targets) == [1, 2, 4] and st[0]["canaries_accepted"] == [] and rec["canaries"] == 5,
          "statement canaries of outputs 1, 2 and M (stmt-bit each, first-child for outputs 2 and M: output 1 is a leaf)")

    def fails_with(what, want, stage, **kw):
        b = make(**kw)
        try:
            b.stream_run()
            check(False, f"{what}: passes")
        except Fail as e:
            check(want in str(e) and e.stage == stage, f"{what}: REJECT at {e.stage} (want {stage}): {e}")
        return b
    b = fails_with("a secure output one bit off", "secure run, step 3: the output differs from the timed run's output of "
                   "the step, first at byte offset 7", "secure-run", differ=3)
    check(b.calls[-1] == "secure3" and "badge" not in b.calls,
          f"a secure output one bit off: REJECT before the next secure step and before any badge run: {b.calls[-3:]}")
    fails_with("the final output rejected", "the final output (step 4) is rejected by acc", "check", reject={4})
    big = signed.Signed(b"x" * (p.pi_cap + 1)).encode()
    fails_with("|π_M| above pi_cap", f"timed run, step 4: the output's |π| is {p.pi_cap + 1} bytes, above pi_cap",
               "request", out_bytes={4: big})
    for size in ((512 << 10) + 1, p.pi_cap):      # above the old 512 KiB final cap; exactly pi_cap
        rec = make(out_bytes={4: signed.Signed(b"x" * size).encode()}).stream_run()
        check(rec["steps"][3]["pi_bytes"] == size and rec["steps"][3]["accepted"],
              f"a final |π| of {size} bytes (within pi_cap) passes: no separate final size cap: {rec['steps'][3]['pi_bytes']}")
    huge = b"z" * (p.pi_cap + 1)
    fails_with("an intermediate output above pi_cap (not a signed proof: its file size)",
               f"timed run, step 2: the output's file size is {p.pi_cap + 1} bytes, above pi_cap", "request", out_bytes={2: huge})
    stash = signed.Signed(b"", [(b"q" * (2 << 20), bytes(32))]).encode()     # |π| = 0, 2 MiB in the trace
    not_acc = f"step 2: the output, not accepted by acc (rejected, or its check failed), has {len(stash)} bytes"
    fails_with("a rejected intermediate that parses, its state in the trace (sized by its file)", not_acc, "check",
               out_bytes={2: stash}, reject={2})
    fails_with("an intermediate whose check crashed, its state in the trace (sized by its file)", not_acc, "check",
               out_bytes={2: stash}, crash=("intermediate output 2,",))
    fails_with("an intermediate rejected in a later judged run, its state in the trace (sized by its file)", not_acc, "check",
               out_bytes={2: stash}, reject_later={2})
    fails_with("an intermediate whose second judged run crashed, its state in the trace (sized by its file)", not_acc, "check",
               out_bytes={2: stash}, crash=("intermediate output 2, judged run 2",))
    fails_with("V_M above v_cap in all three judged runs", "above v_cap = 64 ms", "check", V={4: [200e6, 150e6, 190e6]})
    fails_with("V_M above v_cap in two of its three judged runs (the median counts, not the least)",
               "takes V = 200.000 ms (the median of its three judged runs, [200.0, 10.0, 300.0] ms), above v_cap = 64 ms", "check",
               V={4: [200e6, 10e6, 300e6]})
    fails_with("a canary of the final output accepted", "statement canaries accepted by acc", "check", canary_ok=[(4, "x")])
    fails_with("the stream's cap", "stream_s", "stream-cap", cap_at="secure2")
    fails_with("a timed request that fails (no stage of its own: the phase's)", "timed3: exit 1", "request",
               fail_at="timed3")
    fails_with("a secure request that fails (no stage of its own: the phase's)", "secure1: exit 1", "secure-run",
               fail_at="secure1")
    b = make()
    b.left = lambda: -1.0
    try:
        b.stream_run()
        check(False, "the stream's cap before the timed run's first step: passes")
    except Fail as e:
        check(e.stage == "stream-cap" and "timed run, step 1" in str(e),
              f"the stream's cap reached before a timed step: REJECT at {e.stage}: {e}")

    b = make(V={4: [200e6, 10e6, 20e6], 2: [5e6, 300e6, 6e6]})
    rec = b.stream_run()
    check(rec["steps"][3]["V_ns"] == 20e6 and rec["steps"][3]["V_runs_ns"] == [200e6, 10e6, 20e6]
          and rec["steps"][1]["V_ns"] == 6e6 and rec["steps"][1]["V_runs_ns"] == [5e6, 300e6, 6e6]
          and rec["every"]["eligible"],
          "V_i is the median of its three judged times, in run order in V_runs_ns (one slow run is not a breach)")

    for what, kw, why in (("an intermediate output rejected", {"reject": {2}}, "output 2 rejected by acc"),
                          ("an intermediate V above v_cap (the median of three)", {"V": {3: [200e6, 150e6, 140e6]}},
                           "output 3: V = 150.0 ms above v_cap"),
                          ("a canary of output 1 accepted", {"canary_ok": [(1, "stmt-bit")]},
                           "output 1: statement canaries accepted")):
        b = make(**kw)
        rec = b.stream_run()
        sc = score(b.p, rec)
        check(sc["tracks"] == {"final": "S"} and why in sc.get("tracks_reason", {}).get("every", "")
              and rec["every"]["eligible"] is False,
              f"{what}: scored in `final` only: {sc.get('tracks_reason')}")
    b = make(out_bytes={1: proof(1) + b"\x01", 2: proof(2) + b"\x02", 3: proof(3) + b"\x03"}, reject={1, 2, 3})
    rec = b.stream_run()
    check([s["signed_proof"] for s in rec["steps"]] == [False, False, False, True]
          and rec["steps"][0]["pi_bytes"] == len(proof(1)) + 1 and score(b.p, rec)["tracks"] == {"final": "S"},
          "intermediate outputs that are not signed proofs are sized by their file and keep the run in `final`")

    # 8. the track `every` never fails the run; the final output's checks do
    for what, kw, why in (("a crashed check of intermediate outputs", {"crash": ("intermediate",)}, "its check failed"),
                          ("a crashed check of the canaries of outputs 1 and 2", {"crash": ("outputs 1 and 2",)},
                           "output 1: its statement canaries' check failed"),
                          ("an intermediate crashed in its third judged run",
                           {"crash": ("intermediate output 1, judged run 3",)}, "output 1: its check failed"),
                          ("an intermediate rejected in a later judged run", {"reject_later": {2}},
                           "output 2: rejected by acc when checked again")):
        b = make(**kw)
        try:
            rec = b.stream_run()
            sc = score(b.p, rec)
            check(sc["tracks"] == {"final": "S"} and why in sc["tracks_reason"]["every"],
                  f"{what}: scored in `final` only: {sc['tracks_reason']['every'][:160]}")
        except Fail as e:
            check(False, f"{what}: REJECT ({e})")
    b = make()
    b.stream_run()
    finals = [(w, f) for w, f in b.verify_calls if w.startswith("the final output, judged run")]
    inter = [f for w, f in b.verify_calls if "intermediate" in w]
    check([f for _, f in finals] == [["step4.bin"]] * 3 and [w.endswith(f"judged run {r} of 3") for r, (w, _) in enumerate(finals, 1)] == [True] * 3
          and all("step4.bin" not in f for f in inter)
          and inter == [["step1.bin"]] * 3 + [["step2.bin"]] * 3 + [["step3.bin"]] * 3,
          f"every checked proof is judged in three separate badge runs of its own, each checking it once and nothing "
          f"else; the final output in three runs of its own, each intermediate in three of its own: "
          f"{[f for _, f in finals]}, {inter}")
    judged = [(w, t, warm) for w, t, warm in b.timeouts if "judged run" in w]
    cv = [t for w, t, _ in b.timeouts if w.endswith("outputs 1 and 2 canaries")]
    vc = b.p.v_cap_ms / 1e3
    check(len(judged) == 12 and all(warm for _, _, warm in judged)
          and [round(t, 9) for w, t, _ in judged if "intermediate" in w] == [round(60 + 2 * 2 * vc, 9)] * 9
          and [round(t, 9) for w, t, _ in judged if "final" in w] == [round(60 + 2 * 2 * vc, 9)] * 3
          and [round(t, 9) for t in cv] == [round(60 + 2 * 4 * vc, 9)],
          f"each judged run is a fresh warmed badge run; every judged run (c = 1), the final output's too (review R4b "
          f"MED 3), and the canary run of outputs 1 and 2 (c = 3 canaries), is bounded by 60 s + 2 (c + 1) v_cap: "
          f"{[(w[-24:], round(t, 3)) for w, t, _ in b.timeouts]}")
    fails_with("a crashed check of the final output", "the final output, judged run 1 of 3: verify: exit -11", "check",
               crash=("the final output",))
    fails_with("a crash in the final output's third judged run", "the final output, judged run 3 of 3: verify: exit -11", "check",
               crash=("the final output, judged run 3",))
    fails_with("the final output rejected in a later judged run", "is rejected when checked again", "check", reject_later={4})
    b = make(reject={2})
    rec = b.stream_run()
    whats = [w for w, _ in b.verify_calls]
    check(sum("outputs 1 and 2" in w for w in whats) == 1 and sum("intermediate" in w for w in whats) == 9
          and score(b.p, rec)["tracks"] == {"final": "S"},
          f"once `every` is lost (output 2 rejected), the canaries of outputs 1 and 2 are checked all the same (review "
          f"LR5 L1), and the run stays out of `every`: {whats}")
    # review LR5 L1: the number of badge runs (sandboxes) does not depend on the entry's verifier
    base = make()
    base.stream_run()
    n0 = [w for w, _ in base.verify_calls]
    counts = {}
    for what, kw in (("an intermediate crashed in its first judged run", {"crash": ("intermediate output 1, judged run 1",)}),
                     ("every judged run of an intermediate crashed", {"crash": ("intermediate output 2",)}),
                     ("an intermediate rejected", {"reject": {2}}), ("the canaries of outputs 1 and 2 crashed",
                                                                      {"crash": ("outputs 1 and 2",)})):
        b = make(**kw)
        b.stream_run()
        counts[what] = [w for w, _ in b.verify_calls] == n0
    check(len(n0) == 14 and all(counts.values()),
          f"the same {len(n0)} badge runs, in the same order, whatever the entry's verifier does with the "
          f"intermediate outputs and the canaries: {counts}")

    # a memo of the children's acceptance across the checks of one process (review LR2 M1): output i + 1
    # re-checks π_i inside it; a process that had just checked output i would answer that from the memo.
    # Each output is judged in runs of its own, so every check of outputs 2 … M pays its child's check.
    # First a control (the final output was judged alone before the fix too): REJECT for its own 200 ms
    b = make(memo=True)
    try:
        b.stream_run()
        check(False, "a memo of the children's acceptance: the final output passes at 200 ms")
    except Fail as e:
        check(e.stage == "check" and "V = 200.000 ms" in str(e), f"a memo of the children's acceptance: the final "
              f"output judged at its own 200 ms, REJECT: {e}")
    b = make(memo=True, V=None)
    seen = []
    b.verify, inner = (lambda items, what, timeout, warm=False:
                       (seen.append((what, [os.path.basename(r) for _, _, r in items])),
                        inner(items, what, timeout, warm))[1]), b.verify
    p_m = b.p
    p_m.v_cap_ms = 300.0
    rec = b.stream_run()
    check([s["V_ns"] for s in rec["steps"]] == [10 ** 6] + [200 * 10 ** 6] * 3
          and all(len(f) == 1 for w, f in seen if "judged run" in w) and len(seen) > 12,
          f"... with v_cap 300 ms: outputs 2 and 3 are judged at 200 ms in runs that check them alone, never at the "
          f"1 ms a run that had checked their child first would give: {[s['V_ns'] / 1e6 for s in rec['steps']]} ms")
    old = inner([(b.svc.vk, b"c" * 32, "stream/step1.bin"), (b.svc.vk, b"c" * 32, "stream/step2.bin")], "a batch", 1.0)
    check(old == [(True, 10 ** 6), (True, 10 ** 6)],
          f"... the same verifier with outputs 1 and 2 in one run (the runner before review LR2): output 2 at 1 ms: {old}")

    # the stream's cap during the checks (review LR2 L4): no badge run starts past the cap, and the runs
    # share one absolute bound 30 s past it, not 30 s each
    for at, what, nxt in ((3, "an intermediate output's judged runs", "intermediate output 2, judged run 1 of 3"),
                          (11, "the final output's judged runs", "the final output, judged run 3 of 3"),
                          (13, "the canaries", "outputs 1 and 2 canaries")):
        b = make()
        n_runs = [0]
        clock = {"t": 100.0}
        inner = b.verify

        def counting(items, w, timeout, warm=False, inner=inner, n_runs=n_runs, clock=clock, at=at):
            n_runs[0] += 1
            if n_runs[0] == at:
                clock["t"] = -5.0          # the cap passes during this run
            return inner(items, w, timeout, warm)
        b.verify, b.left = counting, (lambda clock=clock: clock["t"])
        try:
            b.stream_run()
            check(False, f"the stream's cap reached during {what}: passes")
        except Fail as e:
            check(e.stage == "stream-cap" and "stream_s" in str(e) and n_runs[0] == at and nxt in str(e),
                  f"the stream's cap reached during {what} (badge run {at}): REJECT at {e.stage}, no badge run started "
                  f"after it ({n_runs[0]} runs): {str(e)[:120]}")
    b = Bench.__new__(Bench)
    b.deadline = (bench_mod.time.monotonic() - 10, "the stream's cap")
    late = b.capped()
    b.deadline = (bench_mod.time.monotonic() - 40, "the stream's cap")
    check(19 < late <= 20 and b.capped() == 0.0,
          f"past the cap every badge run gets what is left of one bound 30 s past it (10 s past: {late:.2f} s; 40 s "
          f"past: {b.capped()} s), not 30 s each")

    # 9. the replay audit, after the secure run and before any badge run
    for what, kw, want in (
            ("a MISMATCH in the service's stats (its logged refusal quoted)",
             {"stats": {"signatures": 28, "replays": 28, "mismatches": 1},
              "mism": ["rf-oracle: refused (status 4): replay at one-time key index 5: the trace digest differs"]},
             "a SIGN in the secure run differed from the timed run's (1 MISMATCH refusals; the first: "
             "`rf-oracle: refused (status 4): replay at one-time key index 5"),
            ("40 MISMATCHes, none logged (the counter, not the log)", {"stats": {"signatures": 28, "replays": 28, "mismatches": 40}},
             "(40 MISMATCH refusals)"),
            ("a SIGN missing (replays = signatures - 1)", {"stats": {"signatures": 28, "replays": 27, "mismatches": 0}},
             "the secure run made 27 signatures, not the timed run's 28"),
            ("an extra SIGN (replays = signatures + 1)", {"stats": {"signatures": 28, "replays": 29, "mismatches": 0}},
             "the secure run made 29 signatures, not the timed run's 28")):
        b = fails_with(what, want, "secure-run", **kw)
        check("badge" not in b.calls, f"{what}: REJECT before any badge run")
    b = make()
    rec = b.stream_run()
    check(rec["service_stats"]["replays"] == rec["service_stats"]["signatures"],
          "the secure run replaying every signature once: replays = signatures passes the audit")
    rec["steps"][1]["P_timed_s"] = [0.01, 0.01]
    try:
        score(b.p, rec)
        check(False, "a step with a list of timed times is scored")
    except MalformedStream as e:
        check("step 2" in str(e), f"a step with a list of timed times is MalformedStream (the organiser's ERROR): {e}")
    fails_with("no replay statistics", "the service reported no replay statistics", "secure-run", stats={"signatures": 28})

    # 10. no warm-up before a request; the same number of inodes staged in every request
    d = tempfile.mkdtemp(prefix="rf-warm-", dir=os.environ.get("RF_TEST_TMP"))
    setup, bindir = os.path.join(d, "setup"), os.path.join(d, "bin")
    os.makedirs(os.path.join(setup, "sub"))
    os.makedirs(bindir)
    open(os.path.join(setup, "a.bin"), "wb").write(b"a" * 3_000_000)
    open(os.path.join(setup, "sub", "b.bin"), "wb").write(b"b" * 1000)
    os.symlink(os.path.join(setup, "a.bin"), os.path.join(setup, "link"))
    open(os.path.join(bindir, "prover"), "wb").write(b"p" * 5000)
    events, socks, staged = [], [], []
    w = Bench.__new__(Bench)
    w.p = Params.load(os.path.join(ROOT, "harness", "smoke.toml"))
    w.run = SimpleNamespace(bin_dir=bindir, setup_dir=setup, mem="1G")
    w.work, w.deadline, w.scrub_bin, w.phase = d, None, None, "request"
    w.scrub = lambda batches=0: (events.append("scrub"), None)[1]

    svc_w = FakeSvc()
    svc_w.sock_dir = os.path.join(d, "svc", "stream")
    svc_w.socket_path = os.path.join(svc_w.sock_dir, "oracle.sock")

    status = ["ok"]

    def fake_request(run, kind, work, sock, inputs, step_s, file_cap, **kw):
        events.append("request")
        staged.append((sorted(inputs), [len(x) for x in kw.get("pads", ())]))
        socks.append((os.path.dirname(sock) == os.path.join(d, "svc", "requests") and os.listdir(sock) == [],
                      kw.get("sock_at_go") == svc_w.socket_path, os.path.basename(sock)))
        r = Step()
        r.seconds, r.proof, r.status = 0.001, b"x", status[0]
        # as `request`: a wait cut at the stream's cap (on the entry's clock) says so
        r.at_deadline = kw.get("deadline") is not None and bench_mod.time.monotonic() >= kw["deadline"] - 1e-3
        return r
    real_request, bench_mod.request = bench_mod.request, fake_request
    try:
        full = {"leaf.json": b"{}", "leaf.bin": b"x" * 64, "prev.stmt": b"s" * 65, "prev.bin": b"p", "oracle.key": b"k" * 65}
        rs = [w.one(svc_w, f"timed{i}", "first", {k: v for k, v in full.items() if k in names})
              for i, names in ((1, ("leaf.json", "leaf.bin")), (2, ("leaf.json", "leaf.bin", "oracle.key")),
                               (3, ("leaf.json", "leaf.bin", "prev.stmt", "prev.bin", "oracle.key")))]
        stages = []
        for phase, st, dl in (("request", "exit 1", None), ("secure-run", "exit 1", None),
                              ("request", "timeout", (0.0, "the stream's cap stream_s = 1 s was reached")),
                              ("secure-run", "no ready line", (0.0, "the stream's cap stream_s = 1 s was reached"))):
            w.phase, w.deadline, status[0] = phase, dl, st
            try:
                w.one(svc_w, "secure5", "step", {})
                stages.append(None)
            except Fail as e:
                stages.append((e.stage, str(e).split(" (")[0]))
        w.phase, w.deadline, status[0] = "request", None, "ok"
    finally:
        bench_mod.request = real_request
    check(events == ["scrub", "request"] * 7 and all(not hasattr(r, "warm_s") for r in rs),
          f"before every request the scrub runs and nothing is re-read (the setup is the runner's tmpfs copy): {events}")
    check(staged[:3] == [(["leaf.bin", "leaf.json"], [65, 0, 65]), (["leaf.bin", "leaf.json", "oracle.key"], [65, 0]),
                         (["leaf.bin", "leaf.json", "oracle.key", "prev.bin", "prev.stmt"], [])],
          f"every request stages five inodes, a placeholder for each input it does not get (65 bytes for a statement or "
          f"the key, which have that size): {staged[:3]}")
    names = [x[2] for x in socks]
    check([x[:2] for x in socks] == [(True, True)] * 7 and not os.listdir(os.path.join(d, "svc", "requests"))
          and all(len(x) == 16 and all(c in "0123456789abcdef" for c in x) for x in names) and len(set(names)) == 7,
          f"every request gets its own empty socket directory beside the service's, named by 16 random hex characters "
          f"(never its tag: {names[:3]}), the service's socket linked in only at `go` (sock_at_go), and the directory "
          "removed after it")
    check(stages == [("request", "secure5: exit 1"), ("secure-run", "secure5: exit 1"),
                     ("stream-cap", "secure5: the stream's cap stream_s = 1 s was reached"),
                     ("stream-cap", "secure5: the stream's cap stream_s = 1 s was reached")],
          f"a failed request is REJECTed at `request` in the timed run and `secure-run` in the secure run, at "
          f"`stream-cap` when the stream's cap ended it; its Fail names its tag: {stages}")
    b = make()
    rec = b.stream_run()
    check(all("warm_s" not in s and "scrub_s" in s and "scrub_s" in s["secure"] for s in rec["steps"]),
          "no warm-up time is recorded (none is spent); the scrub's is, for every request")

    recs = [make().stream_run() for _ in range(2)]
    check(recs[0]["shape"] == recs[1]["shape"] and len(set(recs[0]["seeds"] + recs[1]["seeds"])) == 2 * 4,
          "two evaluations: the same shape, fresh seeds each")

    # 11. the real Bench.verify names a failed badge run `check`; a service failing at its stop while a
    # failure is in flight does not replace it (its stage stays), and is recorded
    from rfh.checks import BadgeError
    v = Bench.__new__(Bench)
    v.store = "/nonexistent"
    order = []
    v.scrub = lambda batches=0: order.append("scrub")
    v.badge = SimpleNamespace(verify=lambda *a, **kw: (order.append("badge"), (_ for _ in ()).throw(
        BadgeError("verify: exit -11", kind="crash")))[1])
    v.deadline = (bench_mod.time.monotonic() + 100, "the stream's cap stream_s = 300 s was reached")
    try:
        Bench.verify(v, [(b"k", b"c", "x")], "the final output, judged run 1 of 3", 10)
        check(False, "a crashed badge run passes")
    except Fail as e:
        check(e.stage == "check" and e.kind == "crash", f"Bench.verify: a crashed badge run is REJECTed at check: {e}")
    check(order == ["scrub", "badge"], f"Bench.verify scrubs the per-CPU inode counters before every badge run: {order}")
    del v.scrub
    v.badge = SimpleNamespace(verify=lambda *a, **kw: (_ for _ in ()).throw(BadgeError("verify: timeout", kind="timeout")))
    v.deadline = (bench_mod.time.monotonic() - 31, "the stream's cap stream_s = 300 s was reached")
    try:
        Bench.verify(v, [(b"k", b"c", "x")], "the final output, judged run 1 of 3", 0.0)
        check(False, "a badge run cut at the stream's cap passes")
    except Fail as e:
        check(e.stage == "check" and "cut 30 s past the stream's cap: the stream's cap stream_s" in str(e),
              f"Bench.verify: a badge run that failed once the stream's cap had passed is still REJECTed at check (a "
              f"hung badge may come from the record cache, worth re-running without it): {e}")
    b = make(reject={4})

    def stop_fails(svc, rec):
        raise Fail("the service failed during the run (exit 9); the run is aborted")
    b.stop = stop_fails
    try:
        b.stream_run()
        check(False, "the final output rejected, then the service failing at its stop: passes")
    except Fail as e:
        check(e.stage == "check" and "rejected by acc" in str(e) and "exit 9" in e.rec.get("stop_error", ""),
              f"a service failing at its stop does not replace the failure in flight: {e.stage}: {str(e)[:60]}; "
              f"stop_error {e.rec.get('stop_error')}")
    b = make()
    b.stop = stop_fails
    try:
        b.stream_run()
        check(False, "the service failing at its stop after a good stream: passes")
    except Fail as e:
        check(e.stage == "secure-run" and "exit 9" in str(e),
              f"the service failing at its stop after the secure run and the checks: REJECT at {e.stage}")

    # the calibration's service failing at its stop: a harness ERROR, not the entry's REJECT
    cb = Bench.__new__(Bench)
    cb.badge = SimpleNamespace(core=0)
    cb.p = SimpleNamespace(service_calib_s=0.01)
    cb.bench_bin = "/bin/true"
    cb.service = lambda name: SimpleNamespace(info={"keygen_ms": "1"}, sock_dir="/")
    cb.stop = stop_fails
    try:
        cb.calibrate()
        check(False, "the calibration's service failing at its stop passes")
    except Fail as e:
        check(False, f"the calibration's service failing at its stop is the entry's REJECT ({e.stage}: {e})")
    except RuntimeError as e:
        check("calibration" in str(e) and "exit 9" in str(e),
              f"the calibration's service failing at its stop is a harness ERROR, never the entry's: {e}")

    # 12. run-benchmark.py: the reject stage and a malformed stream record, with the prover's build, its
    # setup and the stream stubbed
    spec = importlib.util.spec_from_file_location("run_benchmark", os.path.join(ROOT, "harness", "run-benchmark.py"))
    rb = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rb)
    good = make().stream_run()
    bad_rec = json.loads(json.dumps(good))
    bad_rec["steps"][1]["P_timed_s"] = [0.01, 0.01]

    class FakeBench:
        outcome = None

        def __init__(self, *a, **kw):
            self.kw = kw

        def calibrate(self):
            return {"service": {}}

        def stream_run(self):
            if isinstance(FakeBench.outcome, tuple):    # ("enospc", failure): a checkpoint write fails first
                real_replace = os.replace

                def full(*a, **kw):
                    raise OSError(28, "No space left on device")
                os.replace = full
                try:
                    self.progress({"entry_s": 1.0, "wall_s": 2.0, "entry_running": True, "at": 0.0})
                finally:
                    os.replace = real_replace
                raise FakeBench.outcome[1]
            if isinstance(FakeBench.outcome, Exception):
                raise FakeBench.outcome
            return json.loads(json.dumps(FakeBench.outcome))

    class FakeRun:
        def __init__(self, bin_dir, setup_dir, mem):
            self.setup_dir = setup_dir

        def publish(self):
            return 0, 0.0

        def setup(self, timeout, size_cap=None):
            os.makedirs(self.setup_dir, exist_ok=True)
            return True, 0.0, ""
    tools = []
    rb.build_calib = lambda d: ("calib", {})
    rb.build_scrub = lambda d: (tools.append(d), ("scrub-bin", {"source_sha256": "s"}))[1]
    rb.Run, rb.Bench, rb.tree_sha256 = FakeRun, FakeBench, (lambda *a: "h")
    built = [(True, {"binary_sha256": "b", "binary_bytes": 1})]
    rb.build = lambda *a, **k: built[0]
    entry = tempfile.mkdtemp(prefix="rf-rb-entry-", dir=os.environ.get("RF_TEST_TMP"))

    def bench_result(outcome, build_ok=True):
        FakeBench.outcome = outcome
        built[0] = (True, {"binary_sha256": "b", "binary_bytes": 1}) if build_ok else (False, {"error": "gcc exited with 1"})
        work = tempfile.mkdtemp(prefix="rf-rb-", dir=os.environ.get("RF_TEST_TMP"))
        badge = os.path.join(work, "badge-source")
        os.mkdir(badge)
        verify = os.path.join(badge, "verify")
        with open(verify, "w") as f:
            f.write("#!/bin/sh\nexit 0\n")
        os.chmod(verify, 0o555)
        out = os.path.join(work, "result.json")
        argv = sys.argv
        sys.argv = ["run-benchmark.py", "--season", os.path.join(ROOT, "harness", "smoke.toml"), "--entry", entry,
                    "--badge", badge, "--service", "/nonexistent", "--bench", "/nonexistent",
                    "--work", os.path.join(work, "w"), "--out", out]
        try:
            code = rb.main()
        finally:
            sys.argv = argv
        return code, json.load(open(out))
    # the memory caps' prlimit fallback (as on a machine with no systemd user manager): an organiser ERROR
    # before the prover's build, unless the test-only override is set
    rb.memcap_method = lambda: "prlimit"
    allow = os.environ.pop("RF_ALLOW_PRLIMIT", None)
    code, r = bench_result(good)
    check(code == 2 and r["benchmark"] == "error" and r.get("organiser_error") == "fingerprint" and "prover" not in r
          and "score" not in r and any("prlimit" in x for x in r["reasons"]),
          f"run-benchmark.py: under the prlimit fallback a run is benchmark: error, organiser_error: fingerprint, "
          f"before the prover's build: {r['reasons']}")
    os.environ["RF_ALLOW_PRLIMIT"] = "1"
    code, r = bench_result(good)
    check(code == 0 and r["benchmark"] == "pass" and r["machine"].get("memcap_override") is True,
          "run-benchmark.py: with RF_ALLOW_PRLIMIT=1 (tests and local runs) it proceeds, the override recorded")
    rb.memcap_method = lambda: "systemd"
    if allow is None:
        os.environ.pop("RF_ALLOW_PRLIMIT")
    code, r = bench_result(good)
    check(code == 0 and "memcap_override" not in r["machine"], "run-benchmark.py: under systemd scopes no override")
    # the tests' stand-in badge with the host's /usr: refused unless RF_TEST_OVERRIDES=1, then recorded
    saved = {k: os.environ.pop(k, None) for k in ("RF_TEST_BADGE_HOST_ROOT", "RF_TEST_OVERRIDES")}
    os.environ["RF_TEST_BADGE_HOST_ROOT"] = "1"
    code, r = bench_result(good)
    check(code == 2 and r["benchmark"] == "error" and r.get("organiser_error") == "fingerprint" and "prover" not in r
          and any("RF_TEST_OVERRIDES" in x for x in r["reasons"]),
          f"run-benchmark.py: RF_TEST_BADGE_HOST_ROOT=1 alone is an organiser ERROR before the prover's build: {r['reasons']}")
    os.environ["RF_TEST_OVERRIDES"] = "1"
    code, r = bench_result(good)
    check(code == 0 and r["benchmark"] == "pass" and r["machine"].get("badge_host_root") is True,
          "run-benchmark.py: with RF_TEST_OVERRIDES=1 too it proceeds, the override recorded (machine.badge_host_root)")
    for k, v in saved.items():
        os.environ.pop(k, None)
        if v is not None:
            os.environ[k] = v
    code, r = bench_result(bad_rec)
    check(code == 2 and r["benchmark"] == "error" and r.get("organiser_error") == "malformed" and "score" not in r
          and "reject_stage" not in r and "traceback" not in r and any("malformed" in x for x in r["reasons"]),
          f"run-benchmark.py: a stream record with a step of two timed times is benchmark: error, organiser_error: "
          f"malformed (not a harness error, which would count against the author): {r['reasons']}")
    code, r = bench_result(good)
    check(code == 0 and r["benchmark"] == "pass" and "reject_stage" not in r and r["score"]["P_total_s"] > 0
          and r.get("scrub") == {"source_sha256": "s"} and tools,
          "run-benchmark.py: a good stream passes, with no reject stage; the scrub is built before the prover")
    for what, outcome, build_ok, want in (
            ("the prover's build fails", good, False, "prover"),
            ("a secure run's byte mismatch", Fail("secure run, step 2: the output differs", stage="secure-run"), True,
             "secure-run"),
            ("a check of the final output", Fail("the final output (step 4) is rejected", stage="check"), True,
             "check"),
            ("a Fail with no stage", Fail("the service died during the run"), True, "prover")):
        code, r = bench_result(outcome, build_ok)
        check(code == 1 and r["benchmark"] == "fail" and r.get("reject_stage") == want,
              f"run-benchmark.py: {what}: benchmark: fail, reject_stage {r.get('reject_stage')!r}")
    # a checkpoint of the stream's clock that cannot be written (ENOSPC) is logged, never the run's end:
    # the failure in flight keeps its stage (the last review's LOW-2)
    code, r = bench_result(("enospc", Fail("secure run, step 2: the output differs", stage="secure-run")))
    check(code == 1 and r["benchmark"] == "fail" and r.get("reject_stage") == "secure-run" and "traceback" not in r
          and r.get("stage") == "done",
          f"run-benchmark.py: a checkpoint write failing with ENOSPC does not mask the failure in flight: "
          f"benchmark {r['benchmark']}, reject_stage {r.get('reject_stage')!r}, {r['reasons'][-1:]}")
    # 13. the stream's clock counts the entry's time alone (review R3 L1)
    import time as _time
    c = Bench.__new__(Bench)
    c.p = make().p
    c.deadline = (_time.monotonic() + 10, "the cap")
    _time.sleep(0.2)                                           # the runner's own work: off the clock
    l0 = c.left()
    c.charge(3.0)                                              # the entry's: on it
    dl = c.deadline[0] - _time.monotonic()
    check(abs(l0 - 10) < 1e-3 and abs(c.left() - 7) < 1e-3 and abs(dl - 7) < 0.05,
          f"the stream's clock stops for the runner's work and counts the entry's: left {l0:.3f} s after 0.2 s of the "
          f"runner's, {c.left():.3f} after 3 s of the entry's, the cap's monotonic time {dl:.3f} s ahead")
    # Bench.one: the scrub (with the random batches it is given: a secure request's) and the drop are the runner's;
    # the request's start-up and timed part are charged; `drop` must report no connection left
    w2 = Bench.__new__(Bench)
    w2.p, w2.run, w2.work, w2.scrub_bin, w2.phase, w2.log = make().p, None, tempfile.mkdtemp(dir=os.environ.get("RF_TEST_TMP")), None, "request", (lambda m: None)
    w2.deadline = (_time.monotonic() + 100, "the cap")
    w2._t_stream, ticks = _time.monotonic(), []
    w2.progress = ticks.append
    scrubs, drops, dls = [], [], []

    def slow_scrub(batches=0):
        scrubs.append(batches)
        _time.sleep(0.1)
        return 0.1
    w2.scrub = slow_scrub
    svc2 = FakeSvc()
    svc2.sock_dir = os.path.join(w2.work, "svc", "stream")
    svc2.socket_path = os.path.join(svc2.sock_dir, "oracle.sock")
    live = [0]
    svc2.drop = lambda: (drops.append(1), live.pop(0) if len(live) > 1 else live[0])[1]

    def req2(run, kind, work, sock, inputs, step_s, file_cap, **kw):
        dls.append(kw["deadline"] - _time.monotonic())
        kw["clock"](True)                       # as `request`: at the prover's spawn,
        kw["clock"](False, 0.5)                 # at `ready` (the staging is the runner's),
        kw["clock"](True, 0.5)                  # before the timed part
        r = Step()
        r.seconds, r.startup_s, r.proof = 2.0, 0.5, b"x"
        kw["clock"](False, 2.5)                 # ... and at its death, before the output's read
        return r
    real_request, bench_mod.request = bench_mod.request, req2
    try:
        caps1 = w2.p.ready_s + w2.p.step_s      # the caps of the first request (step_s is changed below)
        w2.one(svc2, "timed1", "first", {"leaf.json": b"{}", "oracle.key": b"k" * 65})
        tick1 = list(ticks)
        live[:] = [2, 0]                    # a connection still computing: `drop` asked again until it ends
        w2.one(svc2, "secure1", "first", {"leaf.json": b"{}"}, batches=w2.p.scrub_batches)
        live[:] = [1]
        w2.p.step_s, bench_mod.DROP_WAIT_S = 0, 0.3
        try:
            w2.one(svc2, "secure2", "step", {}, batches=w2.p.scrub_batches)
            err = None
        except RuntimeError as e:
            err = str(e)
    finally:
        bench_mod.request = real_request
    check(scrubs == [0, w2.p.scrub_batches, w2.p.scrub_batches] and len(drops) >= 5
          and abs(w2.left() - (100 - 3 * 2.5)) < 1e-3 and all(abs(x - y) < 0.05 for x, y in zip(dls, (100, 97.5, 95)))
          and err and "still open after `drop`" in err,
          f"Bench.one: the scrub ({scrubs}; random batches when given) and `drop` after every request "
          f"(asked again while a connection is left: {len(drops)} calls) are "
          f"off the clock, the request's start-up and timed part on it (left {w2.left():.2f} s, the deadlines passed "
          f"{[round(x, 2) for x in dls]} s ahead); a connection left after `drop` is a harness error: {err}")
    g = bench_mod.REQUEST_GRACE_S
    check([t["entry_running"] for t in tick1] == [True, False, True, False, False]
          and [t["entry_s"] for t in tick1] == [0.0, 0.5, 0.5, 2.5, 2.5]
          and abs(tick1[0]["entry_bound_s"] - (min(caps1, 100) + g)) < 0.1
          and abs(tick1[2]["entry_bound_s"] - (min(caps1 - 0.5, 99.5) + g)) < 0.1
          and all(t["entry_bound_s"] is None for t in tick1[1::2]) and tick1[0]["wall_s"] >= 0.1
          and abs(tick1[4]["runner_overhead_s"] - (tick1[4]["wall_s"] - 2.5)) < 1e-9
          and tick1[4]["runner_budget_s"] == w2.p.runner_budget_s and tick1[4]["at"] >= tick1[0]["at"]
          and tick1[4]["at_monotonic"] >= tick1[0]["at_monotonic"],
          f"Bench.one checkpoints the clock at the prover's spawn (in flight, bound "
          f"{tick1[0]['entry_bound_s']} s, after the 0.1 s scrub: wall {tick1[0]['wall_s']:.2f} s), at `ready` and "
          f"before the timed part (the staging the runner's), at its death (its time counted before the charge, the "
          f"output's read the runner's) and as it is charged: {[(t['entry_running'], t['entry_s']) for t in tick1]}")
    # Bench.verify charges the badge process's own time (`Badge.run_s`), not its copies
    v2 = Bench.__new__(Bench)
    v2.p, v2.store, v2.scrub_bin = make().p, "/nonexistent", None
    v2.deadline = (_time.monotonic() + 100, "the cap")

    class SlowBadge:
        run_s = 0.0

        def verify(self, items, store, timeout, warm=False, clock=None):
            _time.sleep(0.2)                  # its view and set-up: the runner's
            clock(True)                       # as `Badge._verify`: at the process's release
            self.run_s = 4.0                  # its process, from release to the last answer: the entry's
            clock(False, self.run_s)          # ... and at its end, before its removal
            return [(True, 1)]
    v2.badge = SlowBadge()
    v2._t_stream, vt = _time.monotonic(), []
    v2.progress = vt.append
    v2.verify([(b"k", b"s", "x")], "a check", 50)
    check(abs(v2.left() - 96.0) < 1e-3 and [t["entry_running"] for t in vt] == [True, False, False]
          and [t["entry_s"] for t in vt] == [0.0, 4.0, 4.0] and vt[0]["wall_s"] >= 0.2
          and vt[0]["entry_bound_s"] == 50 + bench_mod.BADGE_GRACE_S,
          f"Bench.verify charges the badge run's own 4 s, not its copies: left {v2.left():.3f} s; it checkpoints the "
          f"clock at the process's release (after its copies, bound {vt[0]['entry_bound_s']} s), at its end and as it "
          f"is charged ({[(t['entry_running'], t['entry_s']) for t in vt]})")

    # 14. the boundary noise: before every secure request (the first is the boundary between the runs) a
    # fresh copy, an untimed random delay and a scrub with random machine-wide batches; a timed request
    # gets the per-CPU scrub alone; the final output's canaries bounded
    b = make()
    sticks = []
    b.progress = sticks.append
    real_sleep = bench_mod.time.sleep
    bench_mod.time.sleep = lambda x: (b.calls.append(("sleep", x)), real_sleep(x))[1]
    try:
        rec = b.stream_run()
    finally:
        bench_mod.time.sleep = real_sleep
    delays = [s["secure"]["delay_s"] for s in rec["steps"]]
    before = [b.calls[b.calls.index(f"secure{i}") - 1] for i in range(1, 5)]
    check(before == [("sleep", x) for x in delays] and not any(type(c) is tuple for c in b.calls[:b.calls.index("secure1") - 1]),
          f"the runner waits the recorded delay right before each secure request, and before no timed one: {before}")
    check(len(sticks) >= 2 and sticks[0]["entry_s"] == 0.0 and not sticks[-1]["entry_running"]
          and all(sticks[-1][k] == rec["clock"][k] for k in ("entry_s", "wall_s", "runner_overhead_s", "runner_budget_s"))
          and rec["clock"]["runner_budget_s"] == b.p.runner_budget_s,
          f"the stream checkpoints its clock at its start and its end, the last reading its recorded clock "
          f"({len(sticks)} readings, the last {sticks[-1] if sticks else None})")
    fin = [t for what, t, _ in b.timeouts if what == "the final output canaries"]
    check(len(delays) == 4 and all(0 <= x < 0.01 for x in delays) and fin and fin[0] <= bench_mod.INTERMEDIATE_SLACK_S + 2 * 3 * b.p.v_cap_ms / 1e3 + 1e-9
          and isinstance(rec.get("clock"), dict) and rec["clock"]["stream_s"] == b.p.stream_s and "pass_delays_s" not in rec,
          f"a random delay before each secure request ({delays}), the final output's canary run bounded ({fin} s), the "
          f"stream's clock recorded ({rec.get('clock')})")
    check([b.batches[f"timed{i}"] for i in range(1, 5)] == [0] * 4
          and [b.batches[f"secure{i}"] for i in range(1, 5)] == [b.p.scrub_batches] * 4,
          f"the machine-wide batch noise before every secure request (scrub_batches = {b.p.scrub_batches}), none before a "
          f"timed request (the per-CPU scrub alone): {b.batches}")

    # a kill by the OOM killer: the cap's or the machine's (review LR5 NIT)
    from rfh.prover import oom_label
    G = 1 << 30
    labels = {"cap (memory.events oom)": oom_label("8G", 8 * G, {"oom": 1, "oom_kill": 1}),
              "global (oom_kill alone)": oom_label("8G", 3 * G, {"oom": 0, "oom_kill": 1}),
              "cap (peak at the cap)": oom_label("8G", 8 * G - (1 << 20)),
              "unknown (peak below)": oom_label("8G", 3 * G), "unknown (nothing read)": oom_label("8G")}
    check(labels["cap (memory.events oom)"].startswith("killed: out of memory (cap 8G")
          and labels["cap (peak at the cap)"].startswith("killed: out of memory (cap 8G")
          and "global out-of-memory kill below its cap 8G" in labels["global (oom_kill alone)"]
          and all("possibly a global OOM" in labels[k] and not labels[k].startswith("killed: out of memory")
                  for k in ("unknown (peak below)", "unknown (nothing read)")),
          f"an OOM kill reads as the cap's only when the scope's memory events or its peak say so: {labels}")
    print(f"{fails} failure(s)")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
