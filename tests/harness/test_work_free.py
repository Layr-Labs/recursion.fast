#!/usr/bin/env python3
"""A request's timed part includes the freeing of its private /work (`prover.request`).

  python3 tests/harness/test_work_free.py

The pages of files on a request's /work tmpfs are freed when the tmpfs goes, with the runner's last
descriptor on it, after the output is read. A prover that fills a /work file (here 1 GiB, with
`fallocate`) in its untimed start-up and does nothing after `go` must be charged that freeing: its
`seconds` exceed an empty prover's by at least the time the runner measures for the same freeing
outside any sandbox (a tmpfs file of the same size, removed), within a margin for noise.
"""
import os
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "harness"))
from rfh.prover import Run, request  # noqa: E402
from rfh.sandbox import runner_dir  # noqa: E402

GIB = 1 << 30
PROG = r'''
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
int main(int argc, char **argv) {
    if (access("/setup/big", F_OK) == 0) {
        int fd = open("/work/big", O_CREAT | O_RDWR, 0644);
        if (fd < 0 || fallocate(fd, 0, 0, 1L << 30)) return 7;
    }
    puts("ready"); fflush(stdout);
    char b[8];
    if (!fgets(b, 8, stdin)) return 9;
    FILE *o = fopen("proof.bin", "w");
    fputs("x", o);
    fclose(o);
    puts("done"); fflush(stdout);
    return 0;
}
'''


def main():
    tmp = tempfile.mkdtemp(prefix="rf-workfree-", dir=os.environ.get("RF_TEST_TMP"))
    os.makedirs(os.path.join(tmp, "bin"))
    open(os.path.join(tmp, "p.c"), "w").write(PROG)
    subprocess.run(["gcc", "-static", "-O1", "-w", "-o", os.path.join(tmp, "bin", "prover"), os.path.join(tmp, "p.c")],
                   check=True)
    secs = {}
    for big in (False, True, False, True):
        setup = os.path.join(tmp, f"setup-{big}")
        os.makedirs(setup, exist_ok=True)
        if big:
            open(os.path.join(setup, "big"), "w").close()
        run = Run(os.path.join(tmp, "bin"), setup, "3G")
        run.publish()
        r = request(run, "step", None, None, {}, 30, 1 << 20, ready_s=30)
        if r.status != "ok":
            print(f"FAIL request ({big}): {r.status} {r.log[-200:]}")
            return 1
        secs.setdefault(big, []).append(r.seconds)
    # the same freeing, measured by the runner: a 1 GiB tmpfs file, allocated, then removed
    p = os.path.join(runner_dir(), f"rf-workfree-{os.getpid()}")
    fd = os.open(p, os.O_CREAT | os.O_RDWR, 0o600)
    os.posix_fallocate(fd, 0, GIB)
    os.unlink(p)
    t = time.monotonic()
    os.close(fd)
    free_s = time.monotonic() - t
    gap = min(secs[True]) - max(secs[False])
    ok = gap >= 0.5 * free_s
    print(("ok   " if ok else "FAIL ") + f"a prover that leaves 1 GiB in /work is charged its freeing: seconds "
          f"{[round(x, 4) for x in secs[True]]} against {[round(x, 4) for x in secs[False]]} (gap {gap:.4f} s; "
          f"freeing 1 GiB of tmpfs outside a sandbox: {free_s:.4f} s)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
