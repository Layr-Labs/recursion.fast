"""Diagnose Linux verifier latency with one saved bench-secure.py stream.

Use a local badge and trusted inputs. This runs outside the competition sandbox.
Only the first proof after the warm-up is representative of a judged request.
"""
import argparse
import ctypes
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "harness"))
from rfh import checks

PR_SET_THP_DISABLE = 41
LIBC = ctypes.CDLL(None, use_errno=True)
TICK_MS = 1000 / os.sysconf("SC_CLK_TCK")


def disable_thp():
    # Runs only in the child, before exec. Never changes the host setting.
    if LIBC.prctl(PR_SET_THP_DISABLE, 1, 0, 0, 0):
        raise OSError(ctypes.get_errno(), "PR_SET_THP_DISABLE")


def counters(pid):
    root = Path("/proc") / str(pid)
    stat = (root / "stat").read_text().rsplit(") ", 1)[1].split()
    threads = [list(map(int, f.read_text().split())) for f in (root / "task").glob("*/schedstat")]
    vm = dict(line.split() for line in Path("/proc/vmstat").read_text().splitlines())
    pressure = Path("/proc/pressure/memory").read_text().splitlines()[0]
    return {
        "host_memory_pressure_ms": int(pressure.split("total=")[1]) / 1000,
        "cpu_ms": sum(t[0] for t in threads) / 1e6,
        "runqueue_ms": sum(t[1] for t in threads) / 1e6,
        "system_ms": int(stat[12]) * TICK_MS,
        "minor_faults": int(stat[7]),
        "major_faults": int(stat[9]),
        **{f"host_{k}": int(vm[k]) for k in (
            "compact_stall", "compact_fail", "thp_fault_alloc", "thp_fault_fallback",
        )},
    }


def request(proc, line, expected):
    start = time.monotonic_ns()
    proc.stdin.write((line + "\n").encode())
    proc.stdin.flush()
    reply = proc.stdout.readline().split()
    elapsed = time.monotonic_ns() - start
    if len(reply) != 2 or reply[0] != expected:
        raise RuntimeError(f"unexpected badge reply {reply!r}")
    return elapsed / 1e6, int(reply[1]) / 1e6


def run(args, tmp):
    work = args.stream / "secure16"
    proof = (work / "proof.bin").read_bytes()
    vk = (work / "vk.hex").read_text().strip()
    stmt = (work / "log").read_text().splitlines()[-1].split(" c ")[1].split()[0]
    warm, staged, target = (tmp / name for name in ("warm", "next", "proof"))
    warm.write_bytes(checks.warm_file())
    os.sched_setaffinity(0, {args.core})
    if args.compare:
        # Alternate order within pairs. Each binary gets three fresh processes.
        pairs = [(args.verify, "baseline"), (args.compare, "candidate")]
        schedule = [(exe, label, False) for order in (pairs, pairs[::-1], pairs) for exe, label in order]
    else:
        schedule = [(args.verify, "diagnostic", i % 4 in (1, 2)) for i in range(args.blocks * 4)]
    for i, (exe, label, off) in enumerate(schedule):
        staged.write_bytes(proof)
        with subprocess.Popen([exe, "--serve"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              env=dict(os.environ, LEAN_NUM_THREADS="1"),
                              preexec_fn=disable_thp if off else None) as proc:
            try:
                startup, _ = request(proc, f"{os.urandom(32).hex()} {os.urandom(32).hex()} {warm}", b"reject")
                root = Path("/proc") / str(proc.pid)
                status = (root / "status").read_text()
                if int(status.split("THP_enabled:")[1].split()[0]) != int(not off):
                    raise RuntimeError("unexpected process THP setting")
                smaps = (root / "smaps_rollup").read_text()
                huge = int(smaps.split("AnonHugePages:")[1].split()[0])
                staged.rename(target)
                for j in range(args.checks):
                    before = counters(proc.pid)
                    ext, badge = request(proc, f"{vk} {stmt} {target}", b"accept")
                    after = counters(proc.pid)
                    print(json.dumps(dict(binary=label, stream=args.stream.name, process=i, check=j, thp_disabled=off, core=args.core,
                                          startup_ms=startup, anon_huge_kib=huge, external_ms=ext,
                                          badge_ms=badge, judged_ms=max(ext, badge),
                                          **{k: round(after[k] - v, 3) for k, v in before.items()})),
                          flush=True)
                target.unlink()
                proc.stdin.close()
                if proc.wait(timeout=10):
                    raise RuntimeError("badge exited with an error")
            finally:
                if proc.poll() is None:
                    proc.kill()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verify", type=Path)
    parser.add_argument("stream", type=Path, help="directory containing secure16/")
    parser.add_argument("--core", type=int, required=True)
    parser.add_argument("--compare", type=Path, help="compare another badge under default THP, three pairs, ignoring --blocks")
    parser.add_argument("--checks", type=int, default=3, help="checks per process including the first valid proof")
    parser.add_argument("--blocks", type=int, default=6, help="four fresh processes per block")
    parser.add_argument("--tmpfs", type=Path, default=Path("/dev/shm"))
    args = parser.parse_args()
    if args.checks < 1:
        parser.error("--checks must be positive")
    with tempfile.TemporaryDirectory(dir=args.tmpfs) as tmp:
        run(args, Path(tmp))
