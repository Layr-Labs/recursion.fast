"""The secure machine (TRUSTED RUNTIME; AGENTS.md §4, §5, §6, §12): a second machine, of the
runner's CPU and image with at least its cores and memory, on which the untimed work runs: the
certificate job, and the secure run's requests and their service, so that no state the timed run
leaves on the runner's machine (whose requests hold `k`) reaches a secure request, and the Lean
build has the larger machine. The runner's machine keeps everything else: the stream's service and
its signing seed, the timed run, the byte comparison, the checks and the calibration. It drives the
secure machine over SSH:

* `configured`: the secure machine if the organiser provisioned the directory `CONFIG` on the
  runner's machine (`destination`, one line `user@host`; `key`, an SSH private key the runner's
  user can read; `known_hosts`, the secure machine's host key: README.md), else None (the work
  stays on this machine). A provisioned but unusable one is the runner's failure (a
  RuntimeError or OSError), never a fall-back; official runs require one (`.yukon/benchmark.py`).
* `Secure.machine`: its `rfh.bench.machine` record with its CPU, its boot and machine ids and
  whether its user lingers, after its sandbox is tried there, and the keys in which it does not
  pair with this machine (`differs`).
* `Secure.cert`: the certificate job there, from this checkout (`.yukon/benchmark.py`).
* `Secure.ship`: once per evaluation, after the setup's hash and before the stream (no service, so
  no `k`, exists yet): this package's sources, the service's binary, the prover binary and the
  setup to a fresh directory on the secure machine's tmpfs; removed when the runner exits.
* `Secure.replay`: after the timed run, the secure run's service there: a replay-only `rf-oracle
  --replay` (PROTOCOL.md §5, §6) loaded on its stdin with the stream service's `export` (`k`, `vk`
  and the timed run's signatures; never its signing seed, which stays in that service here), with
  its control pipe (`drop`, `stats`) the stdin and stdout of one SSH session.
* `Secure.request`: one secure request, with `prover.request`'s signature: there, a fresh copy of
  the binary and the setup (`Run.publish`), then `prover.request` with the same sandbox, memory
  cap and number of CPUs as here, private tmpfs `/work` and the replay service's socket linked only
  at `go`, in one SSH session per request, which ends with the request. Its inputs never include
  `oracle.key`; its `Step` comes back with the copy's (bytes, seconds) as `copy`.
"""
import atexit
import base64
import hashlib
import json
import os
import re
import shlex
import subprocess
import sys
import tarfile
import threading
import time

CONFIG = "/etc/recursion/secure-machine"
SAME = ("system", "architecture", "cpu_model", "threads_per_core", "os_id", "os_version", "kernel", "memcap",
        "ksm_run", "thp_shmem_enabled")
MORE = ("nproc", "available_cpus", "physical_cores", "mem_total_kb")
STEP = ("status", "seconds", "startup_s", "kill_s", "mem_peak", "log", "ended", "t_stop_ns", "work_bytes",
        "at_deadline")
XDG = 'export XDG_RUNTIME_DIR="${XDG_RUNTIME_DIR:-/run/user/$(id -u)}"; '      # systemd-run --user's bus
# the secure machine's directories, one per evaluation and one per certificate job, and its user's
# units `rf-*` (a certificate job's scope, the replay service's and every sandbox's): whatever an
# earlier session left (a runner or session killed before its end: the command it ran there runs on,
# as no pty ends it) is stopped, its processes killed, and removed first, as it serves one runner,
# one job at a time
CLEAN = (XDG + 'systemctl --user stop "rf-*" && '
         '{ chmod -R u+rwX /dev/shm/rf-secure.* ~/rf-cert.* 2>/dev/null; rm -rf /dev/shm/rf-secure.* ~/rf-cert.*; }')


def ids():
    """This machine's CPU as a prover detects it (`/proc/cpuinfo`'s vendor, family, model and
    flags) and its identity (`boot_id`, `machine_id`, as sha256 digests: another machine has
    others; the ids themselves are not published)."""
    with open("/proc/cpuinfo") as f:
        cpu = dict(map(str.strip, l.split(":", 1)) for l in f.read().split("\n\n")[0].splitlines() if ":" in l)
    read = lambda p: hashlib.sha256(open(p, "rb").read().strip()).hexdigest()  # noqa: E731
    return {"cpu": " / ".join(cpu.get(k, "") for k in ("vendor_id", "cpu family", "model", "flags")),
            "boot_id": read("/proc/sys/kernel/random/boot_id"), "machine_id": read("/etc/machine-id")}


def differs(a, b):
    """The keys in which the secure machine's record `b` does not pair with this machine's, `a`
    (AGENTS.md §6): those of `SAME` that differ, those of `MORE` below this machine's (memory by
    more than 1/64: one model's machines differ by their kernel's reservations), `cpu` unless this
    machine's, `boot_id` and `machine_id` if missing or this machine's (`b` is another machine,
    never this one under another name), and `linger` unless its user lingers (README.md: else
    logind removes its files when its last session ends)."""
    mine = ids()
    out = [k for k in SAME if a.get(k) != b.get(k)]
    out += [k for k in MORE if not (type(a.get(k)) is int and type(b.get(k)) is int
                                    and b[k] >= a[k] - (a[k] // 64 if k == "mem_total_kb" else 0))]
    out += [] if b.get("cpu") == mine["cpu"] else ["cpu"]
    out += [k for k in ("boot_id", "machine_id") if not b.get(k) or b[k] == mine[k]]
    return out + ([] if b.get("linger") == "yes" else ["linger"])


def configured():
    """The secure machine `CONFIG` provisions, or None if it does not exist."""
    return Secure(CONFIG) if os.path.lexists(CONFIG) else None


class Secure:
    def __init__(self, conf, ssh=None):
        """`ssh`: the command prefix (the tests' local transport); by default OpenSSH with `conf`'s
        key and host key alone, no configuration file, agent or prompt."""
        self.dest = open(os.path.join(conf, "destination")).read().strip()
        if not re.fullmatch(r"[A-Za-z0-9._-]+@[A-Za-z0-9.:-]+", self.dest):
            raise RuntimeError(f"{conf}/destination is not one `user@host`")
        hosts = os.path.join(conf, "known_hosts")
        self.ssh = ssh or ["ssh", "-F", "none", "-i", os.path.join(conf, "key"), "-o", "IdentitiesOnly=yes",
                           "-o", "IdentityAgent=none", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=yes",
                           "-o", f"UserKnownHostsFile={hosts}", "-o", f"GlobalKnownHostsFile={hosts}",
                           "-o", "ConnectTimeout=30", "-o", "ServerAliveInterval=5", "-o", "ServerAliveCountMax=2"]
        self.dir = None

    def call(self, command, stdin=b"", timeout=120, write=None):
        """Run `command` (a shell command line, every variable part quoted) on the secure machine,
        writing `stdin` or calling `write(pipe)`; its stdout, its stderr (at most its last MiB)
        copied to this process's. A failure, an exit other than 0, `timeout` seconds passed or a
        link silent for about 10 s (ssh's keep-alive) is the runner's (a RuntimeError); this
        machine's ssh is killed then, and on any error writing (what it ran there runs on until the
        next `CLEAN`)."""
        p = subprocess.Popen(self.ssh + ["--", self.dest, command], stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        late = []                           # the writing included: a stalled link is bounded too
        timer = threading.Timer(timeout, lambda: (late.append(1), p.kill()))
        timer.start()
        try:
            try:
                if write:
                    write(p.stdin)
                else:
                    p.stdin.write(stdin)
            except BrokenPipeError:         # it ended early or was killed: its exit status says why
                pass
            finally:
                try:
                    p.stdin.close()
                except OSError:
                    pass
                p.stdin = None
            out, err = p.communicate()
        finally:
            timer.cancel()
            if p.poll() is None:
                p.kill()
                p.communicate()
        sys.stderr.buffer.write(err[-(1 << 20):])
        sys.stderr.flush()
        if late:
            raise RuntimeError(f"the secure machine: `{command[:80]}` took more than {timeout} s")
        if p.returncode != 0:
            raise RuntimeError(f"the secure machine: `{command[:80]}` failed (exit {p.returncode}): "
                               f"{err.decode(errors='replace')[-600:]}")
        return out

    def ship(self, run=None, service=None):
        """A fresh directory there (`/dev/shm/rf-secure.*`, the earlier one removed) holding this
        package and, with `run`, its binary and setup directories (`bin`, `setup`) and the service's
        binary `service` (`rf-oracle`); removed when the runner exits."""
        def write(pipe):
            with tarfile.open(fileobj=pipe, mode="w|") as t:
                t.add(os.path.dirname(os.path.abspath(__file__)), "rfh",
                      filter=lambda m: None if "__pycache__" in m.name else m)
                if run is not None:
                    t.add(run.bin_dir, "bin")
                    t.add(run.setup_dir, "setup")
                    t.add(service, "rf-oracle")
        out = self.call(CLEAN + ' && umask 077 && d=$(mktemp -d /dev/shm/rf-secure.XXXXXXXXXX) && '
                        'tar -x --no-same-owner --warning=no-timestamp -C "$d" -f - && echo "$d"', write=write,
                        timeout=1800)
        d = out.decode(errors="replace").strip()
        if not re.fullmatch(r"/dev/shm/rf-secure\.[A-Za-z0-9]{10}", d):
            raise RuntimeError(f"the secure machine named no directory: {d[:100]!r}")
        if self.dir is None:
            atexit.register(self.call, CLEAN)
        self.dir = d

    def machine(self, here):
        """(its machine record's keys `SAME`, `MORE`, `cpu`, `boot_id`, `machine_id` and `linger`,
        those that do not pair with `here`)."""
        if self.dir is None:
            self.ship()
        rec = json.loads(self.call(f"python3 -I {self.dir}/rfh/remote.py machine {self.dir}"))
        rec = {k: rec.get(k) for k in SAME + MORE + ("cpu", "boot_id", "machine_id", "linger")}
        return rec, differs(here, rec)

    def cert(self, org, top, entry, season, repository, work, out):
        """The certificate job there (`harness/evaluate.py cert`, AGENTS.md §4), never here: after
        `machine` pairs it with this one and `CLEAN`, `org`'s tracked files as checked out and its
        git directory (a worktree's `.git` file names no commit there) and the entry (with `top`'s
        git directory: its checkout, for `repository`'s identity) go to a fresh directory in its
        home, where, in one scope `rf-job-*`, `.yukon/ci-setup.sh` checks its toolchains and gives
        their environment, `.yukon/setup.sh` and the kernels prepare the organiser as on this
        machine (its own package tree), and the job runs on `season`, within the season's caps.
        Its exit code; the certificate, if one was written there, is written to `out` with the
        machine's record in its `environment`, and with exit 0 or 1 the badge's `verify` to
        `work/badge` (its `badge_dir`, whose digest `run-benchmark.py` checks against the
        certificate's). Anything else is the runner's failure (a RuntimeError), within the steps'
        timeouts summed and 600 s for the shipment."""
        from .bench import machine
        rec, diff = self.machine(machine())
        if diff:
            raise RuntimeError(f"the secure machine differs from this one in {diff}")
        rel = os.path.normpath(os.path.join("sol", os.path.relpath(entry, top)))
        tracked = subprocess.run(["git", "-C", str(org), "ls-files", "-z"], capture_output=True, check=True,
                                 timeout=60).stdout

        def write(pipe):
            with tarfile.open(fileobj=pipe, mode="w|") as t:
                for f in [".git"] + os.fsdecode(tracked).split("\0")[:-1]:
                    t.add(os.path.join(org, f), "org/" + f, recursive=f == ".git")
                for path, name in ((os.path.join(top, ".git"), "sol/.git"), (entry, rel)):
                    if os.path.lexists(path):
                        t.add(path, name)
        q = shlex.quote
        args = (f'--entry "$c"/{q(rel)} --season {q(os.path.relpath(season, org))} --work "$c/cert" '
                f'--out "$c/cert.json"' + (f" --solution-repository {q(repository)}" if repository else ""))
        job = ('umask 077 && c=$(mktemp -d ~/rf-cert.XXXXXXXXXX) && tar -x --no-same-owner --warning=no-timestamp '
               '-C "$c" -f - && cd "$c/org" && GITHUB_ACTIONS=true RUNNER_TEMP="$c" GITHUB_ENV="$c/env" '
               'timeout 180 bash .yukon/ci-setup.sh >&2 && set -a && . "$c/env" && set +a '
               '&& timeout 2400 bash .yukon/setup.sh >&2 '
               '&& export $(bash harness/ci/build-kernels.sh --env-only "$PWD/.yukon/kernels") '
               f'&& {{ timeout 3000 python3 -I harness/evaluate.py cert --org "$PWD" {args} >&2; '
               'echo "$c $?"; }')
        got = self.call(CLEAN + ' && exec systemd-run --user --scope --quiet --unit=rf-job-$$ -- sh -c ' + q(job),
                        write=write, timeout=6180)
        m = re.fullmatch(r"(/[A-Za-z0-9/._-]+/rf-cert\.[A-Za-z0-9]{10}) ([0-9]+)", got.decode(errors="replace").strip())
        if not m:
            raise RuntimeError(f"the secure machine's certificate job ended without its exit code: {got[-100:]!r}")
        got = self.call(f"test ! -e {m[1]}/cert.json || cat {m[1]}/cert.json")
        if got.strip():
            cert = json.loads(got)
            if int(m[2]) in (0, 1) and isinstance(cert.get("badge_dir"), str):
                cert["badge_dir"] = os.path.join(work, "badge")
                os.makedirs(cert["badge_dir"])
                with open(os.path.join(cert["badge_dir"], "verify"), "wb") as f:
                    f.write(self.call(f"cat {m[1]}/cert/badge/verify", timeout=600))
                os.chmod(os.path.join(cert["badge_dir"], "verify"), 0o755)
            cert.setdefault("environment", {})["machine"] = rec
            with open(out, "w") as f:
                json.dump(cert, f, indent=1)
        return int(m[2])

    def replay(self, timed, mem, io_timeout, log):
        """The secure run's service there (AGENTS.md §5, §6), from `timed`, the stream's service
        here after the timed run: its `export` (it is in replay mode from then on, so it signs
        nothing more) gives `k`, `vk` and the N signatures it made, written on stdin, and nowhere
        else, to `rf-oracle --replay` there: the binary `ship` copied, under the memory cap `mem` as
        `memcap` gives it here, with `io_timeout`, its socket in `svc` of the evaluation's directory
        there; it checks every signature against `vk` and serves in replay mode, with no seed. A
        `Service` of it (`remote`, this `Secure`: `Bench.one`, `Bench.alive`) whose control pipe is
        that SSH session's stdin and stdout and whose log (its stderr) is `log` here, holding
        `timed`'s `vk` and exactly its N signatures (`signatures` of both), else the runner's
        failure (a RuntimeError, as is any of it); `timed`'s own failure is its `ServiceError`."""
        from .sandbox import memcap
        from .service import Service, ServiceError
        n, lines = timed.export()
        made = timed.stats().get("signatures")
        if made != n:
            raise RuntimeError(f"the service exported {n} signatures, not the {made} it made")
        svc = Service(None, f"{self.dir}/svc", stderr_path=log)
        svc.remote, svc._err = self, open(log, "ab")
        cmd = memcap(mem, f"rf-svc-replay-{os.getpid()}") + [f"{self.dir}/rf-oracle", "--socket", "oracle.sock",
                                                             "--io-timeout", str(int(io_timeout)), "--replay"]
        svc.proc = subprocess.Popen(self.ssh + ["--", self.dest, f"{XDG}mkdir {svc.sock_dir} && cd {svc.sock_dir} && "
                                                f"exec {shlex.join(cmd)}"],
                                    stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=svc._err)
        timer = threading.Timer(600, svc.proc.kill)       # the writing included: a stalled link is bounded too
        timer.start()
        try:
            svc.proc.stdin.write(lines)
            svc.proc.stdin.flush()
            info = dict(l.split(" ", 1) for l in svc._lines_until("ready", time.monotonic() + 600) if " " in l)
            svc.vk, svc.info, held = bytes.fromhex(info.get("vk", "")), info, svc.stats().get("signatures")
        except (OSError, ValueError, ServiceError) as e:
            svc.kill()
            raise RuntimeError(f"the secure machine's replay service did not start: {e}") from None
        finally:
            timer.cancel()
        if svc.vk != timed.vk or held != n:
            svc.kill()
            raise RuntimeError(f"the secure machine's replay service holds {held} signatures, not {n}, or another vk")
        return svc

    def request(self, run, kind, work, sock_dir, inputs, step_s, file_cap, deadline=None, ready_s=None,
                work_cap=None, sock_at_go=None, preset=None, pads=(), clock=None):
        """`prover.request` there (the module's docstring): `work` is None; `sock_dir`'s name (16
        random hex characters, `Bench.one`) names the request's socket directory there; `sock_at_go`
        is the replay service's socket there (`replay`); `deadline` is sent as the seconds left. `clock` is not
        told of the request in flight: the call is the runner's time until it returns (a part
        killed during it is never the entry's, `evaluate.part_timeout`), and `Bench.one` charges
        the request's start-up and timed part as they were measured there."""
        tok = os.path.basename(sock_dir)
        if "oracle.key" in inputs or not re.fullmatch(r"[0-9a-f]{16}", tok) or work is not None:
            raise RuntimeError("a secure request on the secure machine: never `oracle.key`, a private /work")
        from .sandbox import memcap_method
        b64 = lambda m: {k: base64.b64encode(v).decode() for k, v in m.items()}  # noqa: E731
        q = {"memcap": memcap_method(), "cpus": len(os.sched_getaffinity(0)), "kind": kind, "inputs": b64(inputs),
             "preset": b64(preset or {}), "pads": [len(x) for x in pads], "step_s": step_s, "file_cap": file_cap,
             "ready_s": ready_s, "work_cap": work_cap, "mem": run.mem,
             "sock": tok, "left_s": None if deadline is None else deadline - time.monotonic()}
        out = json.loads(self.call(f"python3 -I {self.dir}/rfh/remote.py request {self.dir}", json.dumps(q).encode(),
                                   timeout=(ready_s or step_s) + step_s + 600))
        from .prover import Step
        r = Step()
        num = lambda x: type(x) in (int, float) and 0 <= x < float("inf")  # noqa: E731
        for k in STEP:
            v = out[k]
            if not (v is None or (type(v) is str if k in ("status", "log", "ended") else
                                  type(v) is bool if k == "at_deadline" else num(v))):
                raise RuntimeError(f"the secure machine returned {k} = {str(v)[:40]}")
            setattr(r, k, v)
        if len(out["copy"]) != 2 or not all(map(num, out["copy"])):
            raise RuntimeError(f"the secure machine returned copy = {str(out['copy'])[:80]}")
        r.proof = None if out["proof"] is None else base64.b64decode(out["proof"])
        if r.proof is not None and len(r.proof) > file_cap:
            raise RuntimeError(f"the secure machine returned {len(r.proof)} bytes, above file_cap")
        r.copy = tuple(out["copy"])
        return r


def serve(cmd, d):
    """The secure machine's side, `python3 -I DIR/rfh/remote.py COMMAND DIR`. `machine`: this
    machine's record (`rfh.bench.machine`, `ids`, whether its user lingers), after a bubblewrap
    sandbox is tried under a memory cap and `choom` as a request's is. `request`: the request on
    stdin (`Secure.request`) in DIR, against the replay service's socket `DIR/svc/oracle.sock`, with
    the runner's kind of memory cap and the runner's number of CPUs (its affinity, which the request
    inherits) or none, its record and output on stdout."""
    from rfh.bench import machine
    from rfh.prover import Run, fresh_dir, remove_tree, request
    from rfh.sandbox import memcap, memcap_method, tmpfs_problem
    os.environ.setdefault("XDG_RUNTIME_DIR", f"/run/user/{os.getuid()}")      # systemd-run --user's bus
    if cmd == "machine":
        subprocess.run(memcap("256M", f"rf-probe-{os.getpid()}") + ["choom", "-n", "1000", "--", "bwrap",
                        "--unshare-user", "--unshare-pid", "--unshare-net", "--ro-bind", "/", "/", "--", "true"],
                       check=True, timeout=30)
        linger = subprocess.run(["loginctl", "show-user", str(os.getuid()), "-p", "Linger", "--value"],
                                capture_output=True, text=True, timeout=30).stdout.strip()
        sys.stdout.write(json.dumps(dict(machine(), **ids(), linger=linger)))
        return
    q = json.load(sys.stdin)
    if tmpfs_problem(d) or not re.fullmatch(r"[0-9a-f]{16}", q["sock"]):
        raise RuntimeError(f"{d}: {tmpfs_problem(d)}, or a malformed request")
    if memcap_method() != q["memcap"]:      # never a weaker sandbox than the runner's (`run-benchmark.py`)
        raise RuntimeError(f"memory caps by {memcap_method()} here, by {q['memcap']} on the runner")
    cpus = sorted(os.sched_getaffinity(0))[:q["cpus"]]
    if len(cpus) != q["cpus"]:
        raise RuntimeError(f"{len(cpus)} CPUs here, {q['cpus']} on the runner")
    os.sched_setaffinity(0, cpus)
    run = Run(os.path.join(d, "bin"), os.path.join(d, "setup"), q["mem"])
    copy = run.publish()
    sock = fresh_dir(os.path.join(d, q["sock"]))
    un = lambda m: {k: base64.b64decode(v) for k, v in m.items()}  # noqa: E731
    try:
        r = request(run, q["kind"], None, sock, un(q["inputs"]), q["step_s"], q["file_cap"],
                    deadline=None if q["left_s"] is None else time.monotonic() + q["left_s"],
                    ready_s=q["ready_s"], work_cap=q["work_cap"], sock_at_go=os.path.join(d, "svc", "oracle.sock"),
                    preset=un(q["preset"]), pads=[bytes(n) for n in q["pads"]])
    finally:
        remove_tree(sock)
    out = {k: getattr(r, k) for k in STEP}
    out.update(proof=None if r.proof is None else base64.b64encode(r.proof).decode(), copy=list(copy))
    sys.stdout.write(json.dumps(out))


if __name__ == "__main__":
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    serve(*sys.argv[1:3])
