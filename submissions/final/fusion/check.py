"""Local Lean and Rust checks. The Yukon evaluator runs separately on Linux."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import subprocess as sp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
os.chdir(ROOT)
WORK = Path(".lake/fusion")
WORK.mkdir(exist_ok=True, parents=True)
BUILD = Path(".lake/build/lib/lean")
SOURCES = [Path("submissions/final/lean"), Path("."), Path(".lake/packages/CompPoly")]
PACKAGES = sorted(Path(".lake/packages").glob("*/.lake/build/lib/lean"))
os.environ["LEAN_PATH"] = os.pathsep.join(str(p.resolve()) for p in [BUILD, *PACKAGES])
IMPORT = re.compile(r"^(?:public |meta |private )?import (?:all )?([A-Za-z0-9._]+)", re.M)
modules = {}
deps = {}


def visit(name):
    if name in modules:
        return
    rel = Path(*name.split(".")).with_suffix(".lean")
    base = next((p for p in SOURCES if (p / rel).is_file()), None)
    if base is None:
        if name.split(".")[0] in {"CompPoly", "RecursionFast"}:
            raise RuntimeError(f"Missing dependency {name}. Install pinned Lake dependencies.")
        return
    src = base / rel
    modules[name] = base, src, BUILD / rel.with_suffix(".olean")
    deps[name] = set()
    for other in IMPORT.findall(src.read_text()):
        visit(other)
        if other in modules and other != name:
            deps[name].add(other)


def compile_lean(name):
    base, src, out = modules[name]
    inputs = [src] + [modules[d][2] for d in deps[name]]
    if out.exists() and all(p.stat().st_mtime < out.stat().st_mtime for p in inputs):
        return
    out.parent.mkdir(exist_ok=True, parents=True)
    log = WORK / (name + ".log")
    cmd = ["lean", "-j2", "-R", base, "-o", out, src]
    with log.open("w") as dest:
        result = sp.run(cmd, stdout=dest, stderr=sp.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{name} failed. See {log}\n{log.read_text()[:2500]}")


def build(jobs):
    visit("Solution")
    for source in SOURCES[0].glob("Shared*.lean"):
        visit(source.stem)
    print(f"Checking {len(modules)} modules with their dependencies", flush=True)
    done, pending, running = set(), set(modules), {}
    with ThreadPoolExecutor(jobs) as pool:
        while pending or running:
            for name in sorted(pending):
                if deps[name] <= done:
                    running[pool.submit(compile_lean, name)] = name
                    pending.remove(name)
                if len(running) == jobs:
                    break
            if not running:
                raise RuntimeError(f"Cannot order {pending}")
            for future in wait(running, return_when=FIRST_COMPLETED)[0]:
                future.result()
                done.add(running.pop(future))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=5)
    parser.add_argument("--lean-only", action="store_true")
    parser.add_argument("--live", action="store_true", help="Export and replay the actual terminal matrix")
    args = parser.parse_args()
    build(args.jobs)
    sp.run(["python3", "-I", "scripts/source-rule.py", SOURCES[0]], check=True)
    audit = sp.check_output(["lean", HERE / "Audit.lean"], text=True)
    print(audit, end="")
    for line in audit.splitlines():
        if "depends on axioms:" in line:
            axioms = set(line.split("[")[-1].strip("]").split(", "))
            if axioms - {"Classical.choice", "propext", "Quot.sound"}:
                raise RuntimeError(line)
    sp.run(["lean","--run",HERE / "Spans.lean"],check=True)
    if args.lean_only:
        return
    if args.live:
        sp.run(["lean", "--run", HERE / "Export.lean"], check=True)
    tests = ["--include-ignored"] if args.live else []
    sp.run(["bash", HERE / "test.sh", "--test-threads=1", "--nocapture", *tests], check=True)
    sp.run(["lean", "--run", HERE / "Replay.lean", *(["live"] if args.live else [])], check=True)


if __name__ == "__main__":
    main()
