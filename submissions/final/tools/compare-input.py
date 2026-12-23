#!/usr/bin/env python3
"""Local differential check only. Uses the development runner, NOT the official harness.
Usage: compare-input.py RF_ORACLE SETUP_DIR BASELINE CANDIDATE
Run BASELINE setup SETUP_DIR first and use absolute paths.
"""
import importlib.util
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


spec = importlib.util.spec_from_file_location('dev', Path(__file__).parent.parent / 'prover/tools/run-local.py')
dev = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dev)


def compare(service, setup, base, candidate, tmp):
    sock = tmp + '/socket'
    svc = subprocess.Popen([service, '--socket', sock], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

    def command(cmd, prefix):
        if cmd:
            print(cmd, file=svc.stdin, flush=True)
        lines = []
        while line := svc.stdout.readline():
            lines.append(line.strip())
            if line.startswith(prefix):
                return lines
        raise RuntimeError('service stopped')

    try:
        vk = next(line.split()[1] for line in command(None, 'ready') if line.startswith('vk '))
        key = command('key', 'key ')[0].split()[1]
        ref = []
        for k, prog in enumerate([base, candidate, candidate]):
            if k:
                command('replay', 'replay ready')
            prev = stmt = None
            for i in range(1, 17):
                d = f'{tmp}/{k}-{i}'
                inputs = dev.stage_inputs(d, 131072, i, stmt, prev, vk, key if k < 2 else None)
                env = {'LVM_THREADS': '8', 'RF_SETUP': setup, 'HOME': tmp, 'PATH': '/nonexistent', 'RF_ORACLE': sock}
                prev, ready, elapsed, log = dev.request(prog, 'first' if i == 1 else 'step', d, inputs, env)
                stmt = log[0].split(' c ')[1].split()[0]
                command('drop', 'dropped')
                size, = struct.unpack_from('<Q', prev)
                if size > 1 << 20:
                    raise RuntimeError('oversize proof')
                if not k:
                    ref.append(prev)
                elif prev != ref[i-1]:
                    raise RuntimeError(f'pass {k}, step {i}: differing signed proof')
                print(k, i, size, round(ready, 4), round(elapsed, 4), flush=True)
            print(command('stats', 'stats')[-1], flush=True)
    finally:
        svc.stdin.close()
        svc.wait(timeout=60)


if __name__ == '__main__':
    if len(sys.argv) != 5 or not all(os.path.isabs(p) for p in sys.argv[1:]):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory(dir='/dev/shm') as tmp:
        compare(*sys.argv[1:], tmp)
