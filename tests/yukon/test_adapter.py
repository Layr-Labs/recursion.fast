"""Yukon score boundary tests; synthetic records do not constitute a benchmark run."""
import contextlib
import copy
import hashlib
import importlib.util
import io
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("yukon_benchmark", ROOT / ".yukon/benchmark.py")
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
from rfh.remote import MORE, SAME, ids
from rfh.signed import FRAMING_BYTES, Signed

COMMIT = "a" * 40
SOLUTION_COMMIT = "b" * 40
BADGE_DIGEST = {"verify": "d" * 64}
EVALUATION_FIELDS = (
    {"scores": True, "validity": True},
    {"scores": True, "validity": False},
    {"scores": False, "validity": True},
)


def evaluation_input(fields):
    return {"policies": {"scoring": None, "validity": None}, "fields": fields}


# another machine of the runner's CPU and image, as `rfh.remote.Secure.machine` records it
SECURE = SimpleNamespace(machine=lambda here: (dict({k: here.get(k) for k in SAME + MORE}, cpu=ids()["cpu"],
                                                    boot_id="another boot", machine_id="another", linger="yes"), []))


def paired(machine):
    """`machine` with a secure machine of its own CPU and image (`SECURE`)."""
    machine["secure_machine"] = SECURE.machine(machine)[0]
    return machine


def fixture(smoke=False):
    season = adapter.season_path(smoke)
    season_sha = hashlib.sha256(season.read_bytes()).hexdigest()
    params, _ = adapter.aggregate.load_season(season)
    steps = [
        {"index": i, "n": params.n, "P_timed_s": 2.0,
         "V_runs_ns": [1e6, 1e6, 1e6], "V_ns": 1e6,
         "pi_bytes": 200 if i == 1 else 100, "file_bytes": (200 if i == 1 else 100) + FRAMING_BYTES,
         "signed_proof": True, "accepted": True, "canaries_accepted": [], "secure": {"seconds": 3.0}}
        for i in range(1, params.M + 1)
    ]
    raw = {
        "parts": ["calibrate", "stream"], "benchmark": "pass", "stage": "done", "reasons": [],
        "season_sha256": season_sha,
        "harness": {"commit": COMMIT, "badge_sha256": dict(BADGE_DIGEST)},
        "machine": {"fingerprint": None, "fingerprint_status": "missing",
                    "runner_labels": [adapter.RUNNER_LABEL], "available_cpus": 8,
                    "system": "Linux", "architecture": "x86_64",
                    "os_id": "ubuntu", "os_version": "24.04",
                    "cpu_model": "AMD EPYC 9R14", "nproc": 8, "physical_cores": 8,
                    "threads_per_core": 1, "mem_total_kb": 63 * 1024**2, "memcap": "systemd"},
        # Deliberately wrong: the adapter must recompute from the timed run.
        "score": {"S": 0, "S_every": 0},
        "stream": {"steps": steps, "truncated": False, "shape": params.shape(),
                   "statements": [f"{i:064x}" for i in range(1, params.M + 1)], "canaries": 5,
                   "service_stats": {"signatures": params.M, "replays": params.M, "mismatches": 0},
                   "calibration": {"c_P": 1.0, "c_P_ok": True,
                                   "c_P_provisional": params.calib_ref_provisional}},
    }
    paired(raw["machine"])
    cert = {"status": "ok", "kernels": ["lean"], "provisional_reasons": [],
            "kernel_runs": {"lean": {"outcome": "ok", "exit": 0}},
            "season_sha256": season_sha, "badge_sha256": dict(BADGE_DIGEST),
            "environment": {"core_commit": COMMIT}, "reasons": []}
    return raw, cert, season, params


class ScoreBoundaryTests(unittest.TestCase):
    def test_reason_fits_yukon_utf16_limit(self):
        for reason, expected in (
            ("a" * 4001, "a" * 4000),
            ("😀" * 2001, "😀" * 2000),
            ("a" * 3999 + "😀", "a" * 3999),
            (" \n ", "Entry rejected."),
        ):
            self.assertEqual(adapter.invalid_judgment(reason)["reason"], expected)

    def setUp(self):
        environment = patch.dict(adapter.os.environ, {"YUKON_EVALUATION": ""})
        environment.start()
        self.addCleanup(environment.stop)

    def test_recomputes_both_scores_from_the_timed_run(self):
        raw, cert, season, params = fixture()
        final, _ = adapter.make_score(copy.deepcopy(raw), cert, season, COMMIT, "final")
        every, _ = adapter.make_score(raw, cert, season, COMMIT, "every")
        self.assertEqual(final["score"], params.M * 2 * 100)
        self.assertEqual(every["score"], params.M * 2 * 200)
        for payload, size in ((final, 100), (every, 200)):
            self.assertIs(payload["valid"], True)
            self.assertEqual(payload["scores"], [params.M * 2 * size, params.M * 2, size])
            self.assertEqual(payload["metrics"]["prover_time_s"], params.M * 2)
            self.assertEqual(payload["metrics"]["proof_size_bytes"], size)
            self.assertEqual(payload["score"], payload["scores"][1] * payload["scores"][2])

    def test_objectives_use_the_timed_total_not_the_reported_fields(self):
        raw, cert, season, params = fixture()
        for step in raw["stream"]["steps"]:
            step["P_timed_s"] = 1.0
        raw["stream"]["steps"][0]["P_timed_s"] = 8.0
        # P_total = M + 7, whatever the reported fields say.
        raw["score"] = {
            "S": -1, "S_every": -1, "P_total_s": -1, "final_pi_bytes": -1,
            "max_pi_bytes": -1, "prover_time_s": -1, "proof_size_bytes": -1,
        }
        raw["metrics"] = {"prover_time_s": -1, "proof_size_bytes": -1}
        for track, size in (("final", 100), ("every", 200)):
            with self.subTest(track=track):
                payload, _ = adapter.make_score(copy.deepcopy(raw), cert, season, COMMIT, track)
                self.assertEqual(payload["scores"], [(params.M + 7) * size, params.M + 7, size])
                self.assertEqual(payload["metrics"]["P_total_s"], params.M + 7)
                self.assertEqual(payload["metrics"]["prover_time_s"], params.M + 7)
                self.assertEqual(payload["metrics"]["proof_size_bytes"], size)
                self.assertEqual(payload["score"], payload["scores"][0])

    def test_larger_faster_proof_can_be_valid_with_a_worse_product(self):
        raw, cert, season, _ = fixture()
        for track in ("final", "every"):
            with self.subTest(track=track):
                incumbent, _ = adapter.make_score(copy.deepcopy(raw), cert, season, COMMIT, track)
                candidate_raw = copy.deepcopy(raw)
                for step in candidate_raw["stream"]["steps"]:
                    step["P_timed_s"] /= 2
                    step["pi_bytes"] *= 3
                    step["file_bytes"] = step["pi_bytes"] + FRAMING_BYTES
                candidate, _ = adapter.make_score(candidate_raw, cert, season, COMMIT, track)
                self.assertIs(candidate["valid"], True)
                self.assertGreater(candidate["score"], incumbent["score"])
                self.assertLess(candidate["scores"][1], incumbent["scores"][1])
                self.assertGreater(candidate["scores"][2], incumbent["scores"][2])

    def test_manifest_objectives_match_each_tracks_artifact(self):
        track_keys = {"final-proof-size": "final", "max-proof-size": "every"}
        manifest = json.loads((ROOT / "benchmark.json").read_text())
        self.assertCountEqual([track["name"] for track in manifest["tracks"]], track_keys)
        for track in manifest["tracks"]:
            with self.subTest(track=track["name"]):
                key = track_keys[track["name"]]
                self.assertEqual(track["mode"], "pareto")
                self.assertNotIn("minScoreImprovementBips", track)
                self.assertEqual(track["objectives"], [
                    {"name": "score", "direction": "-"},
                    {"name": "prover_time_s", "direction": "-"},
                    {"name": "proof_size_bytes", "direction": "-"},
                ])
                raw, cert, season, _ = fixture()
                payload, _ = adapter.make_score(raw, cert, season, COMMIT, key)
                values = {"score": payload["score"], **payload["metrics"]}
                self.assertEqual(payload["scores"],
                                 [values[objective["name"]] for objective in track["objectives"]])
                self.assertEqual(ROOT / track["scorePath"], adapter.score_path(key, False))

    def test_final_accepts_intermediate_rejection_but_every_does_not(self):
        for outcome in ("rejected", "recheck_rejected", "check_error"):
            with self.subTest(outcome=outcome):
                raw, cert, season, _ = fixture()
                step = raw["stream"]["steps"][0]
                step.update(signed_proof=False, file_bytes=step["pi_bytes"])
                if outcome == "rejected":
                    step["accepted"] = False
                elif outcome == "recheck_rejected":
                    step["recheck_rejected"] = True
                else:
                    for key in ("accepted", "V_ns", "V_runs_ns"):
                        del step[key]
                    step["check_error"] = "verifier exited"
                payload, result = adapter.make_score(copy.deepcopy(raw), cert, season, COMMIT, "final")
                self.assertIs(payload["valid"], True)
                self.assertEqual(result["score"]["tracks"], {"final": "S"})
                judgment, result = adapter.make_score(raw, cert, season, COMMIT, "every")
                self.assertEqual(judgment, {"valid": False, "scores": None,
                                            "reason": result["score"]["tracks_reason"]["every"]})

    def test_rejects_unchecked_or_foreign_certificate(self):
        for change in ({"status": "provisional"}, {"status": "reject"}, {"kernels": []},
                       {"kernels": "lean"}, {"kernels": ["lean", "lean"]}, {"kernels": ["lean", "nanoda"]},
                       {"kernel_runs": {}}, {"kernel_runs": {"lean": "ok"}},
                       {"kernel_runs": {"lean": {"outcome": "timeout", "exit": 0}}},
                       {"kernel_runs": {"lean": {"outcome": "ok", "exit": False}}},
                       {"provisional_reasons": ["kernel timed out"]},
                       {"environment": {"core_commit": "b" * 40}}):
            with self.subTest(change=change):
                raw, cert, season, _ = fixture()
                cert.update(change)
                with self.assertRaises(ValueError):
                    adapter.make_score(raw, cert, season, COMMIT, "final")

    def test_refuses_conflicting_intermediate_verification_evidence(self):
        for edit in ({"check_error": "verifier exited"}, {"recheck_rejected": "yes"},
                     {"recheck_rejected": True, "accepted": False}):
            with self.subTest(edit=edit):
                raw, cert, season, _ = fixture()
                step = raw["stream"]["steps"][0]
                step.update(signed_proof=False, file_bytes=step["pi_bytes"], **edit)
                with self.assertRaisesRegex(ValueError, "ERROR:.*malformed"):
                    adapter.make_score(raw, cert, season, COMMIT, "final")

    def test_signed_trace_size_boundaries(self):
        for trace_bytes, valid in ((0, True), (1, False), (39, False), (40, True)):
            with self.subTest(trace_bytes=trace_bytes):
                raw, cert, season, _ = fixture()
                step = raw["stream"]["steps"][-1]
                step["file_bytes"] = len(Signed(bytes(step["pi_bytes"])).encode()) + trace_bytes
                if valid:
                    payload, _ = adapter.make_score(raw, cert, season, COMMIT, "final")
                    self.assertIs(payload["valid"], True)
                else:
                    with self.assertRaisesRegex(ValueError, "ERROR:.*malformed.*trace size"):
                        adapter.make_score(raw, cert, season, COMMIT, "final")

    def test_secure_machine_replay_counters(self):
        """With a secure machine the secure run's counters are its replay-only service's
        (`secure_service_stats`): it held and re-issued exactly the stream service's signatures,
        with no MISMATCH, and the stream service, which serves nothing after its `export`, replayed
        and refused nothing."""
        def remote(here=None, there=None):
            raw, cert, season, _ = fixture()
            stream, m = raw["stream"], raw["stream"]["service_stats"]["signatures"]
            stream["service_stats"].update({"replays": 0, **(here or {})})
            stream["secure_service_stats"] = dict(signatures=m, replays=m, mismatches=0)
            if there:
                there(stream["secure_service_stats"], m)
            return raw, cert, season
        adapter.make_score(*remote(), COMMIT, "final")
        for name, here, there in (
                ("replays short there", None, lambda s, m: s.update(replays=m - 1)),
                ("held fewer there", None, lambda s, m: s.update(signatures=m - 1)),
                ("mismatch there", None, lambda s, m: s.update(mismatches=1)),
                ("not counters there", None, lambda s, m: s.pop("replays")),
                ("replays here", {"replays": 1}, None), ("mismatch here", {"mismatches": 1}, None)):
            with self.subTest(name=name):
                with self.assertRaisesRegex(ValueError, "replay counters"):
                    adapter.make_score(*remote(here, there), COMMIT, "final")

    def test_rejects_invalid_or_untrusted_records(self):
        changes = {
            "wrong season": lambda r: r.update(season_sha256="f" * 64),
            "wrong commit": lambda r: r["harness"].update(commit="b" * 40),
            "incomplete": lambda r: r.update(stage="stream"),
            "failed": lambda r: r.update(benchmark="fail"),
            "missing part": lambda r: r.update(parts=["stream"]),
            "wrong runner": lambda r: r["machine"].update(runner_labels=["ubuntu-latest"]),
            "wrong CPU allocation": lambda r: r["machine"].update(available_cpus=16),
            "missing CPU allocation": lambda r: r["machine"].pop("available_cpus"),
            "invalid CPU allocation": lambda r: r["machine"].update(available_cpus=8.0),
            "wrong architecture": lambda r: r["machine"].update(architecture="aarch64"),
            "wrong CPU model": lambda r: r["machine"].update(cpu_model="AMD EPYC 9R14 extra"),
            "SMT": lambda r: r["machine"].update(physical_cores=4, threads_per_core=2),
            "missing topology": lambda r: r["machine"].pop("physical_cores"),
            "wrong total CPUs": lambda r: r["machine"].update(nproc=16),
            "wrong RAM": lambda r: r["machine"].update(mem_total_kb=32 * 1024**2),
            "missing RAM": lambda r: r["machine"].pop("mem_total_kb"),
            "wrong OS": lambda r: r["machine"].update(os_version="22.04"),
            "missing machine": lambda r: r.pop("machine"),
            "prlimit": lambda r: r["machine"].update(memcap="prlimit"),
            "sandbox override": lambda r: r["machine"].update(badge_host_root=True),
            "truncated": lambda r: r["stream"].update(truncated=True),
            "wrong shape": lambda r: r["stream"]["shape"].update(n=1),
            "wrong leaf": lambda r: r["stream"]["steps"][0].update(n=1),
            "proof cap": lambda r: r["stream"]["steps"][0].update(pi_bytes=2**21),
            "file smaller than proof": lambda r: r["stream"]["steps"][-1].update(file_bytes=1),
            "signed file too small": lambda r: r["stream"]["steps"][-1].update(file_bytes=100),
            "file cap": lambda r: r["stream"]["steps"][-1].update(file_bytes=(64 << 20) + 1),
            "missing replay counters": lambda r: r["stream"].pop("service_stats"),
            "short replay": lambda r: r["stream"]["service_stats"].update(replays=0),
            "replay mismatch": lambda r: r["stream"]["service_stats"].update(mismatches=1),
            "invalid replay counter": lambda r: r["stream"]["service_stats"].update(mismatches=False),
            "missing secure run": lambda r: r["stream"]["steps"][0].pop("secure"),
            "missing final canaries": lambda r: r["stream"]["steps"][-1].pop("canaries_accepted"),
            "missing canary count": lambda r: r["stream"].pop("canaries"),
            "accepted final canary": lambda r: r["stream"]["steps"][-1].update(canaries_accepted=["stmt-bit"]),
            "final rejected": lambda r: r["stream"]["steps"][-1].update(accepted=False),
            "missing timed time": lambda r: r["stream"]["steps"][0].pop("P_timed_s"),
            "timed times of passes": lambda r: r["stream"]["steps"][0].update(P_timed_s=[1.0, 1.0, 1.0]),
            "NaN": lambda r: r["stream"]["steps"][0].update(P_timed_s=float("nan")),
            "infinite": lambda r: r["stream"]["steps"][0].update(P_timed_s=float("inf")),
        }
        for name, change in changes.items():
            with self.subTest(name=name):
                raw, cert, season, _ = fixture()
                change(raw)
                with self.assertRaises(ValueError):
                    adapter.make_score(raw, cert, season, COMMIT, "final")

    def test_matches_both_receipts_to_selected_solution_and_badge(self):
        identity = {"repository": "owner/repo", "commit": SOLUTION_COMMIT,
                    "tree": "c" * 40, "path": "submissions/final"}
        cases = ("certificate solution", "benchmark solution", "certificate season", "certificate badge",
                 "benchmark badge", "missing badge")
        for case in cases:
            with self.subTest(case=case):
                raw, cert, season, _ = fixture()
                cert["solution"] = raw["solution"] = identity
                if case == "certificate solution":
                    cert["solution"] = dict(identity, commit="e" * 40)
                elif case == "benchmark solution":
                    raw["solution"] = dict(identity, tree="e" * 40)
                elif case == "certificate season":
                    cert["season_sha256"] = "e" * 64
                elif case == "certificate badge":
                    cert["badge_sha256"]["verify"] = "e" * 64
                elif case == "benchmark badge":
                    raw["harness"]["badge_sha256"]["verify"] = "e" * 64
                else:
                    raw["harness"].pop("badge_sha256")
                with self.assertRaisesRegex(ValueError, "Organiser ERROR"):
                    adapter.make_score(raw, cert, season, COMMIT, "final", solution=identity)

    def test_benchmark_refuses_invalid_staging_before_building_prover(self):
        for problem, reason in (("digest", "differs from the certificate digest"), ("mode", "not executable"),
                                ("overlap", "overlap")):
            with self.subTest(problem=problem), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                badge = root / "badge"
                badge.mkdir()
                verifier = badge / "verify"
                content = b"#!/bin/sh\nexit 0\n"
                verifier.write_bytes(content)
                verifier.chmod(0o444 if problem == "mode" else 0o555)
                work, out = root / "work", root / "result.json"
                if problem == "overlap":
                    (root / "alias").symlink_to(badge, target_is_directory=True)
                    work = root / "alias/work"
                digest = BADGE_DIGEST if problem == "digest" else {"verify": hashlib.sha256(content).hexdigest()}
                cert = root / "cert.json"
                adapter.write_json(cert, {"status": "ok", "badge_dir": str(badge), "badge_sha256": digest})
                run = subprocess.run(
                    [sys.executable, "-I", str(ROOT / "harness/evaluate.py"), "bench", "--entry", str(root),
                     "--cert", str(cert), "--work", str(work), "--out", str(out), "--season", str(adapter.season_path(True))],
                    capture_output=True, text=True, timeout=30)
                result = json.loads(out.read_text())
                self.assertNotEqual(run.returncode, 0, run.stdout)
                self.assertEqual(result["verdict"], "ERROR")
                self.assertEqual(result["organiser_error"], "malformed")
                self.assertIn(reason, result["reasons"][0])
                self.assertFalse((work / "prover").exists())
                if problem == "overlap":
                    self.assertFalse((work / "badge").exists())

    def test_actual_runner_guest_memory_accepts_both_tracks(self):
        # Measured on the validated 64 GiB r7a.2xlarge; MemTotal excludes reservations.
        for track in ("final", "every"):
            with self.subTest(track=track):
                raw, cert, season, _ = fixture()
                raw["machine"]["mem_total_kb"] = 64428160
                paired(raw["machine"])
                adapter.check_runner(raw["machine"])
                payload, result = adapter.make_score(raw, cert, season, COMMIT, track)
                self.assertGreater(payload["score"], 0)
                self.assertEqual(result["verdict"], "ACCEPT")

    def test_guest_memory_bounds_preserve_capacity_requirement(self):
        raw, _, _, _ = fixture()
        for memory in (60 * 1024**2, 64 * 1024**2):
            with self.subTest(accepted=memory):
                adapter.check_runner(paired(dict(raw["machine"], mem_total_kb=memory)))
        for memory in (32 * 1024**2, 60 * 1024**2 - 1, 64 * 1024**2 + 1):
            with self.subTest(rejected=memory):
                with self.assertRaises(ValueError):
                    adapter.check_runner(paired(dict(raw["machine"], mem_total_kb=memory)))

    def test_failed_machine_check_reports_measured_guard_fields(self):
        raw, _, _, _ = fixture()
        raw["machine"]["mem_total_kb"] = 32 * 1024**2
        output = io.StringIO()
        with patch.object(adapter.platform, "system", return_value="Linux"), \
             patch.object(adapter, "machine", return_value=raw["machine"]), \
             patch.object(adapter, "configured", return_value=SECURE), \
             contextlib.redirect_stdout(output):
            with self.assertRaises(ValueError):
                adapter.machine_check()
        self.assertTrue(output.getvalue().startswith("Runner: "))
        reported = json.loads(output.getvalue().splitlines()[0].removeprefix("Runner: "))
        for key in ("runner_labels", "available_cpus", "system", "architecture",
                    "os_id", "os_version", "cpu_model", "nproc", "physical_cores",
                    "threads_per_core", "mem_total_kb", "memcap"):
            self.assertEqual(reported[key], raw["machine"][key])

    def test_official_scoring_requires_a_matching_secure_machine(self):
        raw, cert, season, _ = fixture()
        def fails(error):
            return lambda *_: (_ for _ in ()).throw(RuntimeError(error))
        for secure, error in ((lambda: None, "secure machine configured in /etc/recursion/secure-machine"),
                              (lambda: SimpleNamespace(machine=fails("Host key verification failed")),
                               "Host key verification failed"),
                              (fails("destination is not one `user@host`"), "not one `user@host`")):
            with patch.object(adapter.platform, "system", return_value="Linux"), \
                 patch.object(adapter, "machine", return_value=copy.deepcopy(raw["machine"])), \
                 patch.object(adapter, "configured", side_effect=secure), \
                 contextlib.redirect_stdout(io.StringIO()):
                with self.assertRaisesRegex((ValueError, RuntimeError), error):
                    adapter.machine_check()
                if error.startswith("secure machine"):      # a smoke run without one keeps its work here
                    self.assertIsNone(adapter.machine_check(smoke=True))
        with patch.object(adapter.platform, "system", return_value="Linux"), \
             patch.object(adapter, "machine", return_value=copy.deepcopy(raw["machine"])), \
             patch.object(adapter, "configured", return_value=SECURE), contextlib.redirect_stdout(io.StringIO()):
            self.assertIs(adapter.machine_check(), SECURE)
            self.assertIs(adapter.machine_check(smoke=True), SECURE)
        paired_with = raw["machine"]["secure_machine"]
        for secure in (None, dict(paired_with, cpu_model="AMD EPYC 9R15"), dict(paired_with, cpu="another CPU"),
                       dict(paired_with, available_cpus=7), dict(paired_with, boot_id=ids()["boot_id"]),
                       dict(paired_with, machine_id=ids()["machine_id"]), dict(paired_with, linger="no")):
            with self.subTest(secure=secure):
                record = dict(raw["machine"], secure_machine=secure)
                with self.assertRaisesRegex(ValueError, "second machine of the same CPU"):
                    adapter.check_runner(record)
                with self.assertRaisesRegex(ValueError, "second machine of the same CPU"):
                    adapter.make_score(dict(raw, machine=record), cert, season, COMMIT, "final")
        bigger = dict(paired_with, nproc=32, available_cpus=32, physical_cores=32, mem_total_kb=256 << 20)
        adapter.check_runner(dict(raw["machine"], secure_machine=bigger))
        smoke, smoke_cert, smoke_season, _ = fixture(smoke=True)
        smoke["machine"]["secure_machine"] = None
        adapter.make_score(smoke, smoke_cert, smoke_season, COMMIT, "final", smoke=True)

    def test_smoke_is_separate_and_cannot_be_used_for_official_scoring(self):
        raw, cert, season, _ = fixture(smoke=True)
        payload, _ = adapter.make_score(copy.deepcopy(raw), cert, season, COMMIT, "final", smoke=True)
        self.assertTrue(payload["smoke"])
        with self.assertRaises(ValueError):
            adapter.make_score(raw, cert, season, COMMIT, "final")

    def test_preflight_checks_runner_type_and_actual_cpu_allocation(self):
        raw, _, _, _ = fixture()
        with patch.object(adapter.platform, "system", return_value="Linux"), \
             patch.object(adapter, "machine", return_value=raw["machine"]), \
             patch.object(adapter, "configured", return_value=SECURE), \
             contextlib.redirect_stdout(io.StringIO()):
            adapter.machine_check()
            raw["machine"]["available_cpus"] = 16
            with self.assertRaisesRegex(ValueError, "8 physical EPYC"):
                adapter.machine_check()
        with patch.object(adapter.platform, "system", return_value="Darwin"):
            with self.assertRaisesRegex(ValueError, "Linux runner"):
                adapter.machine_check()
            adapter.machine_check(smoke=True)

    def test_full_scores_do_not_require_a_machine_pin_or_old_reference_timing(self):
        for fingerprint in (None, "f" * 64):
            raw, cert, season, params = fixture()
            raw["machine"].update(fingerprint=fingerprint,
                                  fingerprint_status="ok" if fingerprint else "missing")
            paired(raw["machine"])
            raw["stream"]["calibration"].update(c_P=3.0, c_P_provisional=True)
            for track in ("final", "every"):
                payload, result = adapter.make_score(copy.deepcopy(raw), cert, season, COMMIT, track)
                self.assertFalse(payload["smoke"])
                self.assertEqual(result["verdict"], "ACCEPT")
                self.assertEqual(payload["score"], params.M * 2 * (100 if track == "final" else 200))

    def test_harness_treats_reference_calibration_as_diagnostic_only(self):
        # Exercise the producer's decision too, not just acceptance of a synthetic result.
        from rfh.bench import Bench
        _, _, _, params = fixture()
        bench = object.__new__(Bench)
        bench.p = params
        bench.samples = [{"calib_ns": params.calib_ref_ns * 3,
                          "calib_runs_ns": [params.calib_ref_ns * 3] * 3}]
        cal = bench.calibration()
        self.assertEqual(cal["c_P"], 3.0)
        self.assertTrue(cal["c_P_ok"])  # The old machine's timing cannot reject this run.
        self.assertTrue(cal["c_P_provisional"])  # Diagnostic reference, not a provisional certificate.

    def test_no_stale_score_survives_a_runtime_failure(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(adapter, "ROOT", Path(tmp)):
            for smoke in (False, True):
                adapter.write_json(adapter.score_path("final", smoke), {"score": 1})
            with patch.object(adapter, "runtime_check", side_effect=ValueError("unsupported host")):
                with self.assertRaisesRegex(ValueError, "unsupported host"):
                    adapter.run("final", False)
            self.assertFalse(adapter.score_path("final", False).exists())
            self.assertFalse(adapter.score_path("final", True).exists())

    def test_evaluation_accepts_default_policies_for_each_requested_scope(self):
        with patch.dict(adapter.os.environ, clear=True):
            adapter.check_evaluation()
        for fields in EVALUATION_FIELDS:
            with self.subTest(fields=fields), patch.dict(adapter.os.environ, {
                "YUKON_EVALUATION": json.dumps(evaluation_input(fields)),
            }):
                adapter.check_evaluation()
        with patch.dict(adapter.os.environ, {"YUKON_EVALUATION": ""}):
            adapter.check_evaluation()

    def test_bad_evaluation_input_fails_before_runtime_and_removes_stale_scores(self):
        default = evaluation_input(EVALUATION_FIELDS[0])
        invalid = [
            "{", "null", "[]", "true", "{}",
            json.dumps({"fields": default["fields"]}),
            json.dumps({"policies": default["policies"]}),
            json.dumps({**default, "policies": None}),
            json.dumps({**default, "policies": {"scoring": None}}),
            json.dumps({**default, "policies": {**default["policies"], "other": None}}),
            json.dumps({**default, "policies": {**default["policies"], "scoring": {"version": "unknown"}}}),
            json.dumps({**default, "policies": {**default["policies"], "validity": {"version": "unknown"}}}),
            json.dumps({**default, "fields": None}),
            json.dumps({**default, "fields": []}),
            json.dumps({**default, "fields": {"scores": True}}),
            json.dumps({**default, "fields": {"scores": False, "validity": False}}),
            json.dumps({**default, "fields": {"scores": 1, "validity": True}}),
            json.dumps({**default, "fields": {"scores": True, "validity": "false"}}),
            json.dumps({**default, "fields": {**default["fields"], "other": True}}),
            json.dumps({**default, "admission": {}}),
        ]
        for encoded in invalid:
            with self.subTest(evaluation=encoded), tempfile.TemporaryDirectory() as tmp, \
                 patch.object(adapter, "ROOT", Path(tmp)), \
                 patch.dict(adapter.os.environ, {"YUKON_EVALUATION": encoded}), \
                 patch.object(adapter, "runtime_check") as runtime:
                for smoke in (False, True):
                    adapter.write_json(adapter.score_path("final", smoke), {"score": 1})
                with self.assertRaises(ValueError):
                    adapter.run("final", False)
                runtime.assert_not_called()
                self.assertFalse(adapter.score_path("final", False).exists())
                self.assertFalse(adapter.score_path("final", True).exists())

    def test_run_certifies_before_benchmark_and_delivers_only_validated_score(self):
        rejection_reason = "Proof rejected\nCompiler diagnostic on a second line"
        cases = [
            (None, {}), ("cert", {}), ("bench", {}),
            ("cert", {"status": "reject", "reasons": [rejection_reason]}),
            ("cert", {"status": "reject", "environment": {"core_commit": SOLUTION_COMMIT}}),
            ("rejected-bench", {}), ("rejected-intermediate", {}),
            (None, {"status": "provisional"}), (None, {"status": "reject"}),
            (None, {"kernels": []}), (None, {"provisional_reasons": ["kernel timed out"]}),
            (None, {"environment": {"core_commit": "b" * 40}}),
        ]
        for track in ("final", "every"):
            for smoke in (False, True):
                for (failed_stage, cert_change), fields, remote in itertools.product(cases, (*EVALUATION_FIELDS, None),
                                                                                     (False, True)):
                    with self.subTest(track=track, smoke=smoke, failed_stage=failed_stage,
                                      cert_change=cert_change, fields=fields, remote=remote):
                        raw, cert, original_season, _ = fixture(smoke)
                        identity = {"repository": "owner/repo", "commit": SOLUTION_COMMIT,
                                    "tree": "c" * 40, "path": f"submissions/{track}"}
                        raw["solution"] = cert["solution"] = identity
                        cert.update(cert_change)
                        if failed_stage == "rejected-bench":
                            raw.update(benchmark="fail", verdict="REJECT", reasons=[rejection_reason])
                        if failed_stage == "rejected-intermediate":
                            raw["stream"]["steps"][0].update(accepted=False, signed_proof=False, file_bytes=200)
                        rejected = ((failed_stage == "cert" and cert_change.get("status") == "reject"
                                     and cert["environment"]["core_commit"] == COMMIT)
                                    or failed_stage == "rejected-bench"
                                    or (track == "every" and failed_stage == "rejected-intermediate"))
                        execution_failure = ((failed_stage in ("cert", "bench") or bool(cert_change)) and not rejected
                                             or (rejected and fields is None))
                        rejected = rejected and fields is not None
                        with tempfile.TemporaryDirectory() as tmp, patch.object(adapter, "ROOT", Path(tmp)):
                            root = Path(tmp)
                            (root / "submissions" / track).mkdir(parents=True)
                            (root / "harness").mkdir()
                            adapter.season_path(smoke).write_bytes(original_season.read_bytes())
                            adapter.write_json(adapter.score_path(track, False), {"score": -100})
                            stages = []

                            def fake_evaluator(cmd, **kwargs):
                                self.assertEqual(cmd[:3], [sys.executable, "-I", str(root / "harness/evaluate.py")])
                                self.assertEqual(cmd[cmd.index("--entry") + 1], str(root / "submissions" / track))
                                self.assertEqual(cmd[cmd.index("--season") + 1], str(adapter.season_path(smoke)))
                                self.assertEqual(cmd[cmd.index("--solution-repository") + 1], identity["repository"])
                                self.assertFalse(Path(cmd[cmd.index("--work") + 1]).exists())
                                stage = cmd[3]
                                stages.append(stage)
                                out = Path(cmd[cmd.index("--out") + 1])
                                if stage == "cert":
                                    self.assertEqual(stages, ["cert"])
                                    adapter.write_json(out, cert)
                                else:
                                    self.assertEqual(stages, ["cert", "bench"])
                                    self.assertEqual(json.loads(Path(cmd[cmd.index("--cert") + 1]).read_text()), cert)
                                    adapter.write_json(out, raw)
                                self.assertFalse(remote and stage == "cert")
                                return subprocess.CompletedProcess(cmd, 1 if stage == failed_stage or (stage == "bench" and failed_stage == "rejected-bench") else 0)

                            def remote_cert(org, top, entry, season, repository, work, out):
                                # the certificate job on the secure machine: its result, as a local one's
                                self.assertEqual((org, top, entry, season, repository),
                                                 (root, root / "solution", root / "submissions" / track,
                                                  adapter.season_path(smoke), identity["repository"]))
                                self.assertFalse(Path(work).exists())
                                stages.append("cert")
                                adapter.write_json(Path(out), cert)
                                return 1 if failed_stage == "cert" else 0

                            secure = SimpleNamespace(cert=remote_cert) if remote else None
                            with patch.object(adapter, "runtime_check"), \
                                 patch.object(adapter, "machine_check", return_value=secure), \
                                 patch.dict(adapter.os.environ, {"GITHUB_ACTIONS": "true", "GITHUB_SHA": SOLUTION_COMMIT,
                                                                "RF_HARNESS_COMMIT": COMMIT,
                                                                "YUKON_EVALUATION": json.dumps(evaluation_input(fields)) if fields else ""}), \
                                 patch.object(adapter, "solution_entry", return_value=(root / "submissions" / track,
                                                                                       identity)), \
                                 patch.object(adapter.subprocess, "check_output",
                                              side_effect=[COMMIT, "COMPARATOR_HOME=/tmp/checker\n"]), \
                                 patch.object(adapter.subprocess, "run", side_effect=fake_evaluator), \
                                 contextlib.redirect_stdout(io.StringIO()) as output:
                                if rejected:
                                    adapter.run(track, smoke, root / "solution", SOLUTION_COMMIT, "owner/repo")
                                    payload = json.loads(adapter.score_path(track, smoke).read_text())
                                    self.assertEqual(set(payload), {"valid", "scores", "reason"})
                                    self.assertIs(payload["valid"], False)
                                    self.assertIsNone(payload["scores"])
                                    self.assertTrue(payload["reason"])
                                    self.assertNotIn(payload["reason"], output.getvalue())
                                    if failed_stage in ("cert", "rejected-bench"):
                                        self.assertIn(rejection_reason, payload["reason"])
                                        self.assertNotIn("Compiler diagnostic", output.getvalue())
                                elif execution_failure:
                                    with self.assertRaises(ValueError):
                                        adapter.run(track, smoke, root / "solution", SOLUTION_COMMIT, "owner/repo")
                                    self.assertFalse(adapter.score_path(track, smoke).exists())
                                else:
                                    adapter.run(track, smoke, root / "solution", SOLUTION_COMMIT, "owner/repo")
                                    payload = json.loads(adapter.score_path(track, smoke).read_text())
                                    self.assertGreater(payload["score"], 0)
                                    self.assertEqual(payload["track"], track)
                                    self.assertEqual(payload["commit"], SOLUTION_COMMIT)
                                    self.assertEqual(payload["harness_commit"], COMMIT)
                                    self.assertEqual(payload["solution"]["commit"], SOLUTION_COMMIT)
                                    self.assertEqual(payload["solution"]["tree"], "c" * 40)
                                    self.assertIs(payload["valid"], True)
                                    self.assertEqual(payload["score"], payload["scores"][0])
                                    self.assertEqual(payload["score"], payload["scores"][1] * payload["scores"][2])
                            stopped_at_certificate = failed_stage == "cert" or bool(cert_change)
                            self.assertEqual(stages, ["cert"] if stopped_at_certificate else ["cert", "bench"])
                            if smoke or execution_failure:
                                self.assertFalse(adapter.score_path(track, False).exists())


    def test_machine_records_physical_topology(self):
        from rfh import bench
        for cores, expected in ((8, 8), (4, 4), (None, None)):
            def sysfs(path):
                if path.endswith('/physical_package_id'):
                    return '0'
                if path.endswith('/core_id'):
                    cpu = int(path.split('/cpu')[-1].split('/')[0])
                    return str(cpu % cores) if cores else None
                return '0'
            with patch.object(bench.os, 'sched_getaffinity', return_value=set(range(8))), \
                 patch.object(bench, '_sysfs', side_effect=sysfs):
                record = bench.machine()
            self.assertEqual(record['physical_cores'], expected)
            self.assertEqual(record['threads_per_core'], 8 // cores if cores else None)

    def test_preinstalled_tools_fail_closed(self):
        versions = ["Lean version 4.36.0", "Lake version 5.0.0-src+1234567 (Lean version 4.36.0)",
                    "rustc 1.99.0 hash", "cargo 1.99.0 hash", "13.3.0", "GNU as 2.42",
                    "GNU ld 2.42", "ldd (Ubuntu GLIBC 2.39) 2.39"]
        with patch.object(adapter.shutil, 'which', return_value='/usr/bin/true'), \
             patch.object(adapter.os, 'access', return_value=False), \
             patch.object(adapter.subprocess, 'check_output', side_effect=versions), \
             contextlib.redirect_stdout(io.StringIO()):
            adapter.preinstalled_check()
        with patch.object(adapter.shutil, 'which', return_value=None):
            with self.assertRaisesRegex(ValueError, 'Missing preinstalled'):
                adapter.preinstalled_check()
        with patch.object(adapter.shutil, 'which', return_value='/usr/bin/true'), \
             patch.object(adapter.os, 'access', return_value=True):
            with self.assertRaisesRegex(ValueError, 'Runner-writable'):
                adapter.preinstalled_check()
        for version in ("4.34.1", "4.36.0-rc1", "4.36.00"):
            with self.subTest(version=version), \
                 patch.object(adapter.shutil, "which", return_value="/usr/bin/true"), \
                 patch.object(adapter.os, "access", return_value=False), \
                 patch.object(adapter.subprocess, "check_output", return_value=f"Lean version {version}"):
                with self.assertRaisesRegex(ValueError, "Wrong preinstalled"):
                    adapter.preinstalled_check()

    def test_actions_requires_independent_trusted_pin_and_solution(self):
        with patch.object(adapter, "runtime_check"), patch.object(adapter, "machine_check"), \
             patch.object(adapter.subprocess, "check_output", return_value=COMMIT), \
             patch.dict(os.environ, {"GITHUB_ACTIONS": "true", "GITHUB_SHA": COMMIT,
                                     "RF_HARNESS_COMMIT": SOLUTION_COMMIT}):
            with self.assertRaisesRegex(ValueError, "pinned trusted harness"):
                adapter.run("final", False)

    def test_solution_checkout_identity_and_tree_boundary(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entry = root / "submissions/final"
            (entry / "lean").mkdir(parents=True)
            (entry / "claim.json").write_text('{}')
            (entry / "lean/Solution.lean").write_text('-- data only')
            def revision(commit):
                return f'submissions/final/\n{commit}\n{"c" * 40}\n'

            def read_git(cmd, **kwargs):
                if 'status' in cmd:
                    return ''
                return revision(SOLUTION_COMMIT)
            with patch.object(adapter.subprocess, "check_output", side_effect=read_git), \
                 patch.dict(os.environ, {"GITHUB_ACTIONS": "true", "GITHUB_SHA": SOLUTION_COMMIT,
                                         "GITHUB_REPOSITORY": "owner/repo"}):
                got, identity = adapter.solution_entry(root, "final", SOLUTION_COMMIT, "owner/repo")
                self.assertEqual(got, entry)
                self.assertEqual(identity['commit'], SOLUTION_COMMIT)
                for sha, repo in ((COMMIT, 'owner/repo'), (SOLUTION_COMMIT, 'other/repo'),
                                  ('master', 'owner/repo'), (SOLUTION_COMMIT, '../repo')):
                    with self.assertRaises(ValueError):
                        adapter.solution_entry(root, "final", sha, repo)
                for name, target in (("link", entry / "claim.json"), ("directory", entry / "lean")):
                    link = entry / name
                    link.symlink_to(target)
                    with self.assertRaisesRegex(ValueError, 'Non-regular'):
                        adapter.solution_entry(root, "final", SOLUTION_COMMIT, "owner/repo")
                    link.unlink()
                os.mkfifo(entry / 'fifo')
                with self.assertRaisesRegex(ValueError, 'Non-regular'):
                    adapter.solution_entry(root, "final", SOLUTION_COMMIT, "owner/repo")
                (entry / 'fifo').unlink()
                with patch.object(adapter, 'tree_entries', side_effect=PermissionError('unreadable')):
                    with self.assertRaises(PermissionError):
                        adapter.solution_entry(root, "final", SOLUTION_COMMIT, "owner/repo")
                with patch.object(adapter.subprocess, 'check_output', side_effect=[revision(COMMIT), '']):
                    with self.assertRaisesRegex(ValueError, 'immutable SHA'):
                        adapter.solution_entry(root, "final", SOLUTION_COMMIT, "owner/repo")
                with patch.object(adapter.subprocess, 'check_output', side_effect=[revision(SOLUTION_COMMIT), ' M claim.json']):
                    with self.assertRaisesRegex(ValueError, 'differs from its commit'):
                        adapter.solution_entry(root, "final", SOLUTION_COMMIT, "owner/repo")
                outer = root / 'linked'
                outer.symlink_to(root, target_is_directory=True)
                with self.assertRaisesRegex(ValueError, 'contained directory'):
                    adapter.solution_entry(outer, "final", SOLUTION_COMMIT, "owner/repo")


if __name__ == "__main__":
    unittest.main()
