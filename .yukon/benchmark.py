#!/usr/bin/env python3
"""Yukon entry point. All certificate checks and scoring remain in the core harness."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import stat
import tomllib
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "harness"))
import aggregate
from rfh.bench import machine
from rfh.evidence import badge_digest, solution_identity
from rfh.remote import CONFIG, configured, differs
from rfh.sandbox import tree_entries
from evaluate import Reject, entry_caps

RUNNER_LABEL = "recursion-amd-zen4-r7a"


def season_path(smoke):
    return ROOT / "harness" / ("smoke.toml" if smoke else "season.toml")


def score_path(track, smoke):
    suffix = "-smoke" if smoke else ""
    return ROOT / ".yukon" / f"{track}{suffix}-score.json"


def write_json(path, data):
    """Replace a result atomically, rejecting JSON's non-finite number extensions."""
    text = json.dumps(data, indent=2, allow_nan=False) + "\n"
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as f:
        temporary = Path(f.name)
        f.write(text)
    try:
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def check_runner(record):
    """Check the measured allocation as well as the executor's routing label."""
    # Match the host guard: 64 GiB installed yields 60–64 GiB MemTotal after reservations.
    if (not isinstance(record, dict) or record.get("runner_labels") != [RUNNER_LABEL]
            or type(record.get("available_cpus")) is not int or record["available_cpus"] != 8
            or record.get("system") != "Linux" or record.get("architecture") not in ("x86_64", "amd64")
            or record.get("os_id") != "ubuntu" or record.get("os_version") != "24.04"
            or record.get("cpu_model") != "AMD EPYC 9R14"
            or record.get("nproc") != 8 or record.get("physical_cores") != 8
            or record.get("threads_per_core") != 1
            or type(record.get("mem_total_kb")) is not int
            or not 60 * 1024**2 <= record["mem_total_kb"] <= 64 * 1024**2
            or record.get("memcap") != "systemd"):
        raise ValueError(f"Official scoring requires {RUNNER_LABEL} with 8 physical EPYC 9R14 cores, one thread per core, 64 GiB and systemd memory scopes.")
    secure = record.get("secure_machine")
    if not isinstance(secure, dict) or differs(record, secure):
        raise ValueError(f"Official scoring requires the untimed work on a second machine of the same CPU and image, "
                         f"configured in {CONFIG} (README.md): {secure}")


def machine_check(smoke=False):
    """The secure machine the evaluation uses (AGENTS.md §6), or None: required and checked unless
    `smoke`, where one is used if provisioned."""
    if smoke:
        return configured()
    if platform.system() != "Linux":
        raise ValueError(f"Official scoring requires the Linux runner {RUNNER_LABEL}.")
    record = machine()
    print("Runner: " + json.dumps({key: record.get(key) for key in (
        "runner_labels", "available_cpus", "physical_cores", "threads_per_core",
        "cpu_model", "mem_total_kb", "kernel", "os_id", "os_version",
        "system", "architecture", "nproc", "memcap",
    )}), flush=True)
    secure = configured()
    if secure is None:
        raise ValueError(f"Official scoring requires the secure machine configured in {CONFIG} (README.md).")
    record["secure_machine"], _ = secure.machine(record)
    print("Secure machine: " + json.dumps(record["secure_machine"]), flush=True)
    check_runner(record)
    return secure


def preinstalled_check():
    """Persistent jobs may use only administrator-owned, pinned tools."""
    for tool in ('lean', 'lake', 'cargo', 'rustc', 'gcc', 'as', 'ld', 'bwrap', 'systemd-run'):
        found = shutil.which(tool)
        if found is None:
            raise ValueError(f'Missing preinstalled tool: {tool}')
        path = Path(found).resolve()
        if any(os.access(p, os.W_OK) for p in (path, *path.parents)):
            raise ValueError(f'Runner-writable tool or ancestor: {path}')
    checks = [(['lean', '--version'], 'version 4.36.0'),
              (['lake', '--version'], '4.36.0'),
              (['rustc', '--version'], 'rustc 1.99.0 '),
              (['cargo', '--version'], 'cargo 1.99.0 '),
              (['gcc', '-dumpfullversion'], '13.3.0'),
              (['as', '--version'], '2.42'), (['ld', '--version'], '2.42'),
              (['ldd', '--version'], '2.39')]
    for command, expected in checks:
        version = subprocess.check_output(command, text=True, timeout=15).splitlines()[0]
        if not re.search(r"(?<![\w.])" + re.escape(expected.strip()) + r"(?![\w.-])", version):
            raise ValueError(f'Wrong preinstalled tool: {version}; expected {expected}')
        print(version)


def runtime_check(prepared=False):
    if platform.system() != "Linux" or platform.machine() not in ("x86_64", "amd64"):
        raise ValueError("The evaluator requires x86-64 Linux with bubblewrap and systemd user scopes; "
                          "it cannot run natively on this host. See README.md.")
    required = ("bash", "git", "timeout", "gcc", "as", "ld", "bwrap", "systemd-run", "lake", "lean", "cargo")
    missing = [name for name in required if shutil.which(name) is None]
    if missing:
        raise ValueError("Missing runner tools: " + ", ".join(missing) + ". See README.md.")
    for name in ("RF_ALLOW_PRLIMIT", "RF_TEST_BADGE_HOST_ROOT", "RF_TEST_OVERRIDES"):
        if os.environ.get(name) not in (None, "", "0"):
            raise ValueError(f"Unset {name}; Yukon runs require the core sandbox, including smoke runs.")
    subprocess.run(
        ["bwrap", "--unshare-user", "--unshare-pid", "--unshare-net", "--ro-bind", "/", "/", "--", "true"],
        check=True, timeout=15,
    )
    subprocess.run(
        ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=64M", "true"],
        check=True, timeout=15,
    )
    if prepared:
        for name in (
            ".lake/rf/allowlist.txt", ".lake/rf/manifest.sha256", ".lake/rf/objects.sha256",
            "service/target/release/rf-oracle", "service/target/release/rf-bench",
        ):
            if not (ROOT / name).is_file():
                raise ValueError(f"Missing {name}; run bash .yukon/setup.sh first.")


def check_certificate(certificate, commit):
    """Only a fully checked certificate for this checkout can enter the benchmark."""
    environment = certificate.get("environment")
    if not isinstance(environment, dict) or environment.get("core_commit") != commit:
        raise ValueError("Certificate does not match this checkout's commit.")
    kernels, runs = certificate.get("kernels"), certificate.get("kernel_runs")
    if (certificate.get("status") != "ok" or kernels not in (["lean"], ["lean", "nanoda"])
            or not isinstance(runs, dict) or certificate.get("provisional_reasons") != []):
        raise ValueError("A fully checked Lean certificate is required; provisional results cannot score.")
    for kernel in kernels:
        run = runs.get(kernel)
        if not isinstance(run, dict) or run.get("outcome") != "ok" or type(run.get("exit")) is not int or run["exit"] != 0:
            raise ValueError(f"Organiser ERROR: certificate lacks a successful {kernel} kernel replay.")


def check_evaluation():
    """Accept Yukon's field scopes only for this evaluator's fixed scoring and validity rules."""
    request = os.environ.get("YUKON_EVALUATION")
    if not request:
        return
    try:
        evaluation = json.loads(request)
    except (ValueError, TypeError) as error:
        raise ValueError("YUKON_EVALUATION must be valid JSON.") from error
    if not isinstance(evaluation, dict):
        raise ValueError("YUKON_EVALUATION must be an object.")
    if evaluation.get("policies") != {"scoring": None, "validity": None}:
        raise ValueError("Unsupported Pareto policies; this evaluator uses the fixed harness rules.")
    fields = evaluation.get("fields")
    if (not isinstance(fields, dict) or set(fields) != {"scores", "validity"}
            or any(type(value) is not bool for value in fields.values()) or not any(fields.values())):
        raise ValueError("YUKON_EVALUATION fields must request scores, validity, or both.")
    if evaluation.get("admission") is not None:
        raise ValueError("This evaluator does not support a submission admission policy.")


def invalid_judgment(reason):
    # Yukon measures the reason in UTF-16 code units. Drop a partial trailing pair.
    encoded = reason.strip()[:4000].encode("utf-16-le", errors="replace")
    bounded = encoded[:8000].decode("utf-16-le", errors="ignore")
    return {"valid": False, "scores": None, "reason": bounded or "Entry rejected."}


def check_selection(receipt, season_sha, solution):
    if receipt.get("season_sha256") != season_sha or receipt.get("solution") != solution:
        raise ValueError("Organiser ERROR: receipt does not match the selected season and solution.")


def make_score(raw, certificate, season, commit, track, smoke=False, solution=None):
    """Recompute the score from complete harness records, never from the reported scalar."""
    params, defect = aggregate.load_season(season)
    season_sha = hashlib.sha256(season.read_bytes()).hexdigest()
    if season_sha != hashlib.sha256(season_path(smoke).read_bytes()).hexdigest():
        raise ValueError("The score must use the configured full season, or the separate smoke season.")
    check_selection(certificate, season_sha, solution)
    check_selection(raw, season_sha, solution)
    if (raw.get("harness") or {}).get("commit") != commit:
        raise ValueError("Result does not match this checkout's commit.")
    check_certificate(certificate, commit)
    certified_badge = badge_digest(certificate.get("badge_sha256"))
    if not certified_badge or badge_digest(raw["harness"].get("badge_sha256")) != certified_badge:
        raise ValueError("Organiser ERROR: measured verifier digest differs from the certificate.")
    if not smoke:
        check_runner(raw.get("machine"))
    result = aggregate.combine(params, "single", season_sha, None, certificate, [raw], shape_defect=defect)
    if result["verdict"] == "REJECT" and raw.get("verdict") == "REJECT":
        return invalid_judgment("; ".join(result["reasons"]) or "Benchmark rejected the entry."), result
    if result["verdict"] != "ACCEPT" or result["comparable"] is not True:
        raise ValueError(f"{result['verdict']}: " + "; ".join(result["reasons"]))
    value = aggregate.track_score(result, track)
    track_reason = result["score"].get("tracks_reason", {}).get(track)
    if value is None and track_reason:
        return invalid_judgment(track_reason), result
    if value is None or not math.isfinite(value) or value < 0:
        why = result["score"].get("tracks_reason", {}).get(track, "missing or non-finite score")
        raise ValueError(f"Entry cannot score in {track}: {why}")
    metrics = result["score"]
    prover_time_s = metrics["P_total_s"]
    proof_size_bytes = metrics["final_pi_bytes" if track == "final" else "max_pi_bytes"]
    # Keep the product first for the headline score. It is redundant for dominance:
    # minimizing both non-negative factors also minimizes their product.
    return {
        "valid": True,
        "scores": [value, prover_time_s, proof_size_bytes],
        "score": value,
        "track": track,
        "smoke": smoke,
        "units": "seconds * bytes",
        "commit": commit,
        "season_sha256": season_sha,
        "metrics": {**metrics, "score": value,
                    "prover_time_s": prover_time_s, "proof_size_bytes": proof_size_bytes},
    }, result


def solution_entry(checkout, track, sha, repository):
    """Only the caller's immutable entry is data; never run its setup or workflow files."""
    if (not re.fullmatch(r"[0-9a-f]{40}", sha or "")
            or not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository or "")):
        raise ValueError("Solution requires a repository and full commit SHA.")
    if os.environ.get("GITHUB_ACTIONS") == "true" and (
            sha != os.environ.get("GITHUB_SHA") or repository != os.environ.get("GITHUB_REPOSITORY")):
        raise ValueError("Solution identity must match the caller repository and github.sha.")
    checkout = Path(checkout).absolute()
    entry = checkout / "submissions" / track
    if entry.resolve() != entry or not entry.is_dir():
        raise ValueError("Solution entry must be a contained directory without symbolic links.")
    identity = solution_identity(entry, repository)
    if identity["commit"] != sha or identity["path"] != f"submissions/{track}":
        raise ValueError("Solution checkout does not match its immutable SHA.")
    # The harness cap walk does not reject directory symlinks; close that boundary first.
    for relative, st in tree_entries(entry, max_entries=65536):
        if not (stat.S_ISREG(st.st_mode) or stat.S_ISDIR(st.st_mode)):
            raise ValueError(f"Non-regular solution entry: {relative!r}")
    caps = tomllib.loads(season_path(False).read_text())["entry"]
    entry_caps(str(entry), caps)
    return entry, identity


def run(track, smoke, solution=None, solution_sha=None, solution_repository=None):
    # Clear both outputs so a failed or smoke-only attempt cannot leave an official score behind.
    for is_smoke in (False, True):
        score_path(track, is_smoke).unlink(missing_ok=True)
    check_evaluation()
    runtime_check(prepared=True)
    secure = machine_check(smoke)
    entry = ROOT / "submissions" / track
    if solution is None and not entry.is_dir():
        raise ValueError(f"Missing entry directory: {entry}")
    commit = subprocess.check_output(
        ["git", "-C", str(ROOT), "rev-parse", "HEAD"], text=True, timeout=15,
    ).strip()
    identity = None
    if os.environ.get("GITHUB_ACTIONS") == "true":
        if commit != os.environ.get("RF_HARNESS_COMMIT") or solution is None:
            raise ValueError("Actions requires the pinned trusted harness and a separate solution checkout.")
    if solution is not None:
        entry, identity = solution_entry(solution, track, solution_sha, solution_repository)
    elif solution_sha is not None or solution_repository is not None:
        raise ValueError("Solution identity requires a separate solution checkout.")
    # These paths are organiser-owned. Nothing in the entry chooses a command, season or output path.
    kernel_lines = subprocess.check_output(
        ["bash", str(ROOT / "harness/ci/build-kernels.sh"), "--env-only", str(ROOT / ".yukon/kernels")],
        text=True, timeout=30,
    )
    env = dict(os.environ)
    for line in kernel_lines.splitlines():
        key, value = line.split("=", 1)
        if key not in ("COMPARATOR_HOME", "COMPARATOR_LEAN4EXPORT", "COMPARATOR_NANODA"):
            raise ValueError("Unexpected proof checker environment key.")
        env[key] = value
    reports = ROOT / ".yukon/results" / (track + ("-smoke" if smoke else ""))
    reports.mkdir(parents=True, exist_ok=True)
    raw_path = reports / "evaluation.json"
    cert_path = Path(str(raw_path) + ".cert.json")
    for path in (raw_path, cert_path, reports / "result.json"):
        path.unlink(missing_ok=True)
    season = season_path(smoke)
    season_sha = hashlib.sha256(season.read_bytes()).hexdigest()
    # Work must be fresh and outside the organiser tree. It can contain many GiB of proof data.
    with tempfile.TemporaryDirectory(prefix="recursion-yukon-", dir=os.environ.get("RUNNER_TEMP")) as scratch:
        evaluator = [sys.executable, "-I", str(ROOT / "harness/evaluate.py")]
        options = [
            "--org", str(ROOT), "--entry", str(entry), "--season", str(season),
        ]
        if identity is not None:
            options += ["--solution-repository", identity["repository"]]
        # The core's `all` mode also benchmarks provisional certificates. Yukon requires a
        # complete certificate first, so use the same cert and bench commands with a gate.
        print("Verify submission: entry caps, source rules, Lean kernel and verifier build", flush=True)
        if secure is None:
            returncode = subprocess.run(
                evaluator + ["cert", *options, "--work", str(Path(scratch) / "cert"), "--out", str(cert_path)],
                cwd=ROOT, env=env, timeout=3000,
            ).returncode
        else:
            returncode = secure.cert(ROOT, solution or entry, entry, season, identity and identity["repository"],
                                     Path(scratch) / "cert", cert_path)
        if returncode == 1 and cert_path.is_file():
            certificate = json.loads(cert_path.read_text())
            check_selection(certificate, season_sha, identity)
            observed_commit = (certificate.get("environment") or {}).get("core_commit")
            if observed_commit is not None and observed_commit != commit:
                raise ValueError("Rejected certificate does not match this checkout's commit.")
            if certificate.get("status") == "reject" and os.environ.get("YUKON_EVALUATION"):
                reason = "; ".join(certificate["reasons"]) or "Certificate rejected."
                write_json(score_path(track, smoke), invalid_judgment(reason))
                print("Certificate rejected. See the score artifact for details.")
                return
        if returncode:
            raise ValueError(f"Certificate validation failed (exit {returncode}); see {cert_path}.")
        certificate = json.loads(cert_path.read_text())
        check_selection(certificate, season_sha, identity)
        check_certificate(certificate, commit)
        print(f"Benchmark {track}: verify proofs and measure the full selected workload", flush=True)
        completed = subprocess.run(
            evaluator + ["bench", *options, "--cert", str(cert_path),
                         "--work", str(Path(scratch) / "bench"), "--out", str(raw_path)],
            cwd=ROOT, env=env, timeout=4200,
        )
        raw = json.loads(raw_path.read_text())
        if completed.returncode and not (completed.returncode == 1 and raw.get("verdict") == "REJECT"
                                         and raw.get("benchmark") == "fail"):
            raise ValueError(f"Evaluation failed (exit {completed.returncode}); see {raw_path}.")
        # Scoped Pareto evaluations still certify and verify the measured work.
        # Yukon selects only the requested fields from this complete result.
        payload, result = make_score(raw, certificate, season, commit, track, smoke, solution=identity)
        if identity is not None and payload["valid"]:
            payload["commit"] = identity["commit"]
            payload["harness_commit"] = commit
            payload["solution"] = identity
            result["solution"] = identity
        write_json(reports / "result.json", result)
        if not payload["valid"]:
            if not os.environ.get("YUKON_EVALUATION"):
                raise ValueError(f"Benchmark rejected the entry. See {reports / 'result.json'}.")
            write_json(score_path(track, smoke), payload)
            print("Benchmark rejected the entry. See the score artifact for details.")
            return
        write_json(score_path(track, smoke), payload)
    print(f"{'SMOKE ONLY' if smoke else 'ACCEPT'}: {payload['score']} seconds * bytes ({track})")
    print(f"Prover wall-time: {payload['metrics']['prover_time_s']} seconds; "
          f"{'final' if track == 'final' else 'maximum'} proof size: "
          f"{payload['metrics']['proof_size_bytes']} bytes")
    print(f"Score: {score_path(track, smoke)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("check", "machine", "run"))
    parser.add_argument("track", nargs="?", default="final", choices=("final", "every"))
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--prepared", action="store_true")
    parser.add_argument("--preinstalled", action="store_true")
    parser.add_argument("--solution", type=Path)
    parser.add_argument("--solution-sha")
    parser.add_argument("--solution-repository")
    args = parser.parse_args()
    try:
        if args.command == "check":
            if args.preinstalled:
                preinstalled_check()
            runtime_check(args.prepared)
        elif args.command == "machine":
            machine_check(args.smoke)
        else:
            run(args.track, args.smoke, args.solution, args.solution_sha, args.solution_repository)
    except (ValueError, RuntimeError, Reject, OSError, subprocess.SubprocessError) as error:
        print(f"Yukon: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
