"""Local full streams with fresh keys, timed-first signing and byte-checked secure replay.

Pin the whole command to the intended CPUs with taskset. This is a development
benchmark. It checks logged statements against the harness after each stream.
It has no sandbox or cgroup.
"""
import argparse
import json
import os
from pathlib import Path
import resource
import subprocess
import tempfile
import time
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "harness"))
from rfh import digest, draws


class MeasuredProcess(subprocess.Popen):
    """Report Linux peak RSS for this child, including all its threads.

    Keep Popen's normal timeout and pipe handling. The development benchmark
    runs on Linux, where CPython delegates child collection to _try_wait.
    """

    def _try_wait(self, wait_flags):
        pid, status, usage = os.wait4(self.pid, wait_flags)
        if pid:
            self.peak_rss_kib = usage.ru_maxrss
        return pid, status


def check_statements(root, seeds, oracle):
    # The prover can truncate its own input. Regenerate from the saved seeds.
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        paths = []
        for i, seed in enumerate(seeds):
            path = Path(tmp) / str(i)
            path.write_bytes(draws.leaf_data(seed, 1 << 17))
            paths.append(path)
        leaves = digest.leaf_digests(paths, oracle=oracle, threads=2)
    statements, _ = digest.stream_statements(leaves)
    for i, expected in enumerate(statements, 1):
        for mode in ("timed", "secure"):
            work = root / f"{mode}{i}"
            if logged_statement(work) != expected.hex():
                raise RuntimeError(f"wrong statement in {work}")


def logged_statement(work):
    return (work / "log").read_text().splitlines()[-1].split(" c ")[1].split()[0]


def control(service, command, end):
    if command:
        print(command, file=service.stdin, flush=True)
    lines = []
    for line in service.stdout:
        lines.append(line.strip())
        if line.startswith(end):
            return lines
    raise RuntimeError(f"oracle exited during {command!r}")


def request(prover, work, env, inputs, vk, step):
    work.mkdir()
    (work / "vk.hex").write_text(vk + "\n")
    mode = "first" if step == 1 else "step"
    with (work / "log").open("wb") as log:
        start = time.monotonic()
        with MeasuredProcess([prover, mode, work], cwd=work, env=env, stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=log) as proc:
            try:
                if proc.stdout.readline() != b"ready\n":
                    raise RuntimeError(f"startup failed in {work}")
                ready = time.monotonic() - start
                for name, data in inputs.items():
                    (work / name).write_bytes(data)
                start = time.monotonic()
                out, _ = proc.communicate(b"go\n", timeout=120)
                elapsed = time.monotonic() - start
                if out.strip() != b"done" or proc.returncode:
                    raise RuntimeError(f"request failed in {work}")
            finally:
                if proc.poll() is None:
                    proc.kill()
                (work / "oracle.key").unlink(missing_ok=True)
    statement = logged_statement(work)
    proof = (work / "proof.bin").read_bytes()
    size = int.from_bytes(proof[:8], "little")
    queries = int.from_bytes(proof[8 + size:16 + size], "little")
    return proof, statement, dict(step=step, ready_s=ready, seconds=elapsed,
                                  pi_bytes=size, file_bytes=len(proof), queries=queries,
                                  peak_rss_kib=proc.peak_rss_kib,
                                  work_bytes=sum(p.stat().st_size for p in work.rglob("*") if p.is_file()))


def stream(args, root):
    seeds = [os.urandom(32) for _ in range(16)]
    (root / "seeds.json").write_text(json.dumps([seed.hex() for seed in seeds]))
    sock = root / "oracle.sock"
    env = dict(RF_SETUP=str(args.setup), RF_ORACLE=str(sock),
               LVM_THREADS=str(len(os.sched_getaffinity(0))))
    with MeasuredProcess([args.oracle, "--socket", sock], text=True, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as svc:
        info = control(svc, "", "ready")
        vk = next(line.split()[1] for line in info if line.startswith("vk "))
        key = control(svc, "key", "key ")[0].split()[1]
        result = {"vk": vk, "cpus": sorted(os.sched_getaffinity(0))}
        for tag in ("timed", "secure"):
            if tag == "secure":
                control(svc, "replay", "replay ready")
            result[tag] = []
            for i, seed in enumerate(seeds, 1):
                inputs = {"leaf.json": b'{"n":131072}',
                          "leaf.bin": draws.leaf_data(seed, 1 << 17)}
                if i > 1:
                    inputs.update({"prev.stmt": (stmt + "\n").encode(), "prev.bin": proof})
                if tag == "timed":
                    inputs["oracle.key"] = (key + "\n").encode()
                work = root / f"{tag}{i}"
                proof, stmt, rec = request(args.prover, work, env, inputs, vk, i)
                control(svc, "drop", "dropped")
                if tag == "secure" and proof != (root / f"timed{i}/proof.bin").read_bytes():
                    raise RuntimeError(f"replay differs at step {i}")
                result[tag].append(rec)
                print(root.name, tag, i, round(rec["seconds"], 3), flush=True)
        stats = control(svc, "stats", "stats")[0].split()[1:]
        counts = {k: int(v) for k, v in (s.split("=") for s in stats)}
        if counts["replays"] != counts["signatures"] or counts["mismatches"] or counts["refusals"]:
            raise RuntimeError(counts)
        result["service"] = counts
    result["oracle_peak_rss_kib"] = svc.peak_rss_kib
    result["max_child_rss_kib_so_far"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    check_statements(root, seeds, args.oracle)
    (root / "result.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("prover", "oracle", "setup", "out"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    parser.add_argument("--streams", type=int, default=5)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for _ in range(args.streams):
        stream(args, Path(tempfile.mkdtemp(prefix="run-", dir=args.out)))
