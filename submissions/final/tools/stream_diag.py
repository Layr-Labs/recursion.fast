#!/usr/bin/env python3
"""Full-shape local stream diagnostic. No Lean, badge, canaries, calibration or official score.

python3 -IB stream_diag.py --repo /path/to/checkout --prover /path/to/prover --oracle /path/to/rf-oracle
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import sys
import tempfile

COUNT, BLOCKS = 16, 1 << 17
FILE_CAP, PI_CAP = 64 << 20, 1 << 20
# The prover may emit any of the nine shorter lengths. Only the verifier
# accepts the full-capacity 73,793-byte representation.
H19 = {72902, 73017, 73102, 73215, 73302, 73358, 73443, 73557, 73643, 73757}


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def emit(**fields):
    print(json.dumps(fields, sort_keys=True), flush=True)


def sandbox_step(args, run, directory, service, kind, inputs):
    from rfh.prover import request
    run.publish()
    pads = [bytes(65) for name in ("prev.stmt", "oracle.key") if name not in inputs]
    if "prev.bin" not in inputs:
        pads.append(b"")
    with tempfile.TemporaryDirectory(dir=directory) as sock:
        step = request(run, kind, None, sock, inputs, args.step_s, FILE_CAP, ready_s=args.ready_s,
                       work_cap=4 << 30, sock_at_go=service.socket_path,
                       preset={"vk.hex": (service.vk.hex() + "\n").encode()}, pads=pads)
        require(step.status == "ok", f"prover request failed {step.status}, {step.log[-500:]}")
        return step.proof, step.startup_s, step.seconds


def diagnostic(args, root):
    from rfh import digest, draws, signed
    from rfh.service import Service
    setup = root / "setup"
    emit(stage="setup", official=False, badge=False, sandbox="bubblewrap",
         prover_sha256=hashlib.file_digest(open(args.prover, "rb"), "sha256").hexdigest())
    from rfh.prover import Run
    from rfh.sandbox import memcap, memcap_method
    require(memcap_method() == "systemd", "requires a delegated systemd user scope")
    bindir = root / "bin"
    bindir.mkdir()
    shutil.copyfile(args.prover, bindir / "prover")
    (bindir / "prover").chmod(0o755)
    run = Run(str(bindir), str(setup), "8G")
    ok, _, log = run.setup(240, size_cap=4 << 30)
    require(ok, f"sandbox setup failed {log[-500:]}")
    wrap = memcap("2G", f"rf-diag-{os.getpid()}")

    paths = []
    for i, seed in enumerate(draws.starts(COUNT)):
        path = root / f"step{i+1}.bin"
        path.write_bytes(draws.leaf_data(seed, BLOCKS))
        paths.append(str(path))
    emit(stage="statements", leaves=COUNT, fresh_bytes_per_step=BLOCKS*32,
         keccak_outputs=COUNT*digest.permutations(BLOCKS))
    statements, _ = digest.stream_statements(digest.leaf_digests(paths, args.oracle))
    service = Service(args.oracle, str(root / "svc"), wrap=wrap, io_timeout=args.step_s)
    outputs, durations = [], {}
    emit(stage="oracle_start")
    try:
        service.start()
        for phase in ("timed", "replay"):
            if phase == "timed":
                key = service.key()
            else:
                service.replay()
            elapsed = []
            for i, path in enumerate(paths):
                emit(stage="request", phase=phase, step=i+1)
                kind = "step" if i else "first"
                inputs = {"leaf.bin": Path(path).read_bytes(), "leaf.json": json.dumps({"n":BLOCKS}).encode()}
                if i:
                    inputs.update({"prev.stmt": (statements[i-1].hex() + "\n").encode(), "prev.bin": outputs[i-1]})
                if phase == "timed":
                    inputs["oracle.key"] = (key + "\n").encode()
                data, startup, seconds = sandbox_step(args, run, root, service, kind, inputs)
                del inputs
                require(service.drop() == 0, "oracle connections still open")
                require(len(data) <= FILE_CAP, "file exceeds 64 MiB")
                decoded = signed.parse(data)
                require(decoded is not None, "expected one signed H19 proof")
                n = len(decoded.pi)
                require(0 < n <= PI_CAP, "proof exceeds 1 MiB or is empty")
                require(n in H19 if i == COUNT-1 else n == 246040, "unexpected H19 proof length")
                require(len(decoded.trace) <= 16384 and all(len(q) <= PI_CAP for q, _ in decoded.trace),
                        "trace exceeds H19 bounds")
                if phase == "timed":
                    outputs.append(data)
                else:
                    require(data == outputs[i], f"replay mismatch at step {i+1}")
                elapsed.append(seconds)
                emit(stage="output", phase=phase, step=i+1, seconds=seconds, startup_s=startup,
                     pi_bytes=n, file_bytes=len(data), queries=len(decoded.trace), sig_index=decoded.idx,
                     sha256=hashlib.sha256(data).hexdigest(), matched=(phase=="replay") or None)
            if phase == "timed":
                del key
            durations[phase] = sum(elapsed)
            emit(stage="stats", phase=phase, elapsed_s=sum(elapsed), worst_s=max(elapsed), counts=service.stats())
        counters = service.stats()
        require(counters["signatures"] == counters["replays"] > 0, "signature count mismatch")
        require(counters["mismatches"] == 0 and not service.mismatches(), "oracle replay mismatch")
        end = service.stop()
        require(all(end.get(k) == counters[k] for k in ("signatures", "replays", "mismatches")),
                "final counters changed")
    finally:
        service.kill()
    if args.save:
        args.save.mkdir(exist_ok=False)
        (args.save / "final.signed").write_bytes(outputs[-1])
        (args.save / "vk.hex").write_text(service.vk.hex() + "\n")
        (args.save / "statement.hex").write_text(statements[-1].hex() + "\n")
    emit(stage="complete", official=False, badge=False, lean_checked=False, matched_steps=COUNT,
         pi_final_bytes=n, timings_s=durations, counts=counters)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--prover", required=True)
    parser.add_argument("--oracle", required=True)
    parser.add_argument("--save", type=Path, help="new directory for the final signed proof and its public inputs")
    parser.add_argument("--step-s", type=int, default=20)
    parser.add_argument("--ready-s", type=int, default=10)
    args = parser.parse_args()
    require(sys.platform == "linux" and platform.machine() == "x86_64", "requires x86-64 Linux")
    require(sys.version_info >= (3, 11), "requires Python 3.11+")
    require(min(args.step_s, args.ready_s) > 0, "invalid timeout")
    require(os.geteuid() != 0, "run as a non-root user")
    os.umask(0o077)
    sys.path.insert(0, str((args.repo / "harness").resolve(strict=True)))
    args.prover = str(Path(args.prover).resolve(strict=True))
    args.oracle = str(Path(args.oracle).resolve(strict=True))
    with tempfile.TemporaryDirectory(prefix="rf-diag-") as wd:
        diagnostic(args, Path(wd).resolve())


if __name__ == "__main__":
    main()
