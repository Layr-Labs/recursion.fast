#!/usr/bin/env python3
"""The secure run on a second machine (`rfh.remote`, AGENTS.md §6), through a local transport: this
file, run as `--stub`, stands in for OpenSSH (it runs the command with `sh -c` here, passing its
stdin on as it arrives, and keeps a copy of that stdin). The services are the release `rf-oracle`
(built here if missing). End-to-end over real SSH is not run here.

  python3 tests/harness/test_remote.py

1. `configured` is None without its directory; a destination that is not one `user@host` is the
   runner's failure; `differs` accepts a larger machine of this CPU and names a differing model
   key or CPU (flags), fewer CPUs (one fewer of 64 too), memory below this machine's by more than
   1/64, this machine's or no boot or machine id (digests, never the ids), and a user that does not
   linger; a session that outlives its `timeout` while its input is still being written is killed
   and the runner's failure.
2. `Secure.machine`: the secure machine's record (its sandbox tried), equal to this machine's on
   `SAME` and its CPU, and refused for its boot and machine ids (this machine is no secure machine
   of its own); `Secure.ship` makes one directory there, with the service's binary.
3. `Bench.secure` with the secure machine, after a timed run's two signatures by this machine's
   service: that service's `export` loads a replay-only service there (one session, its control
   pipe), and every secure request runs there, one session each, in the real sandbox with its own
   copy made there and no scrub here; the request sees no socket before `go`, gets from that
   service, after it, the timed run's signature byte for byte, has no `oracle.key`, and runs on as
   many CPUs as this machine's job has (one, here; the secure machine's side is given more); `k`
   reaches the secure machine only on the replay service's stdin, never in a request's or any
   command line; this machine's service signs nothing after its `export`, and the record keeps the
   replay service's counters (`replays` = the 2 `signatures` made here); a secure run that
   re-issues fewer signatures than the timed run made is the entry's REJECT at `secure-run`, as is
   an output that differs from the timed run's, whose MISMATCH there the record keeps; a secure
   request that fails there (memory caps other than the runner's), a replay service that cannot
   start there or that ends during the run, an export of other than the signatures made here, and
   a replay service holding another `vk` or count is the runner's failure (a RuntimeError, never a
   `Fail`).
4. `Secure.request` refuses inputs holding `oracle.key` before any transport, and a record with a
   field of the wrong kind (`seconds` NaN) from the secure machine.
5. `Secure.cert`, with a stand-in checkout (its `ci-setup.sh`, `setup.sh`, kernels and
   `evaluate.py cert`): refused before any shipment on this machine itself; else the committed
   checkout and the solution's entry with its git directory go there, the job runs there on the
   season with the solution's repository, and its exit code, its certificate (`badge_dir` here,
   the machine's record in `environment`) and the badge's `verify` come back; the job runs in a
   scope `rf-job-*`, and a process it left there is killed by the next `CLEAN`; a job ending with
   status `error` (exit 2) still brings its certificate back, without the badge; a preparation that
   fails there is the runner's failure, with no certificate written. `CLEAN` stops only `rf-job-*`
   and `rf-svc-replay-*` units here (the secure machine's user runs nothing else; this one may).
The secure machine here is this machine and its user: `CLEAN` removes every `/dev/shm/rf-secure.*`
and `~/rf-cert.*` and stops those units of the user, so two copies of this test take turns (a lock
on `/dev/shm/rf-test-remote.lock`), and it never runs on a secure machine in use.
Exit 1 on any failure.
"""
import atexit
import fcntl
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import threading

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "harness"))

FAILS = []
RELEASE = os.path.join(ROOT, "service", "target", "release", "rf-oracle")

PROVER = r"""
#define _GNU_SOURCE
#include <errno.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/socket.h>
#include <sys/un.h>
static int conn(void){struct sockaddr_un a={.sun_family=AF_UNIX};strcpy(a.sun_path,getenv("RF_ORACLE"));
  int s=socket(AF_UNIX,SOCK_STREAM,0);
  if(connect(s,(struct sockaddr*)&a,sizeof a)){int e=errno;close(s);return -e;}return s;}
static int full(int s,char*b,size_t n,int wr){for(size_t d=0;d<n;){ssize_t r=wr?write(s,b+d,n-d):read(s,b+d,n-d);
  if(r<=0)return -1;d+=r;}return 0;}
static char resp[16+32+4772+4096];
/* `SIGN` of the one query `x` (step 1) or `y` (a later step): the service's whole response in the output */
int main(void){int pre=conn();if(pre>=0)close(pre);puts("ready");fflush(stdout);char b[8];if(!fgets(b,8,stdin))return 9;
  int prev=!access("/work/prev.bin",F_OK);uint64_t n=0;
  char req[21]={2,0,0,0,1,0,0,0,5,0,0,0,0,0,0,0,1,0,0,0,prev?'y':'x'};int s=conn();
  if(s>=0&&!full(s,req,21,1)&&!full(s,resp,16,0)){memcpy(&n,resp+8,8);if(n>sizeof resp-16)n=sizeof resp-16;
    full(s,resp+16,n,0);close(s);}
  FILE*f=fopen("/work/proof.bin","w");
  cpu_set_t c;sched_getaffinity(0,sizeof c,&c);
  fprintf(f,"pre=%d key=%d vk=%d leaf=%d prev=%d cpus=%d|",-pre,!access("/work/oracle.key",F_OK),
          !access("/work/vk.hex",F_OK),!access("/work/leaf.bin",F_OK),prev,CPU_COUNT(&c));
  fwrite(resp,1,16+n,f);fclose(f);puts("done");fflush(stdout);return 0;}
"""

ORG = {     # a checkout's stand-ins for what the certificate job runs there (`rfh.remote.Secure.cert`)
    ".yukon/ci-setup.sh": '[ "$GITHUB_ACTIONS" = true ] && mkdir "$RUNNER_TEMP/home" && '
                          '{ echo "PATH=$PATH"; echo "HOME=$RUNNER_TEMP/home"; } >> "$GITHUB_ENV"\n',
    ".yukon/setup.sh": '[ -z "$RF_TEST_SETUP_FAIL" ] || exit 3\ntouch "$HOME/prepared"\n',
    "harness/ci/build-kernels.sh": 'echo COMPARATOR_HOME=/kernels\n',
    "harness/season.toml": "",
    "harness/evaluate.py": """import json, os, subprocess, sys
a = dict(zip(sys.argv[2::2], sys.argv[3::2]))
if os.environ.get("RF_TEST_LEFT"):     # a process the job leaves behind
    p = subprocess.Popen(["sleep", "300"], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                         stderr=subprocess.DEVNULL, start_new_session=True)
    open(os.environ["RF_TEST_LEFT"], "w").write(str(p.pid))
os.makedirs(a["--work"] + "/badge")
open(a["--work"] + "/badge/verify", "wb").write(b"VERIFY")
head = lambda d: subprocess.run(["git", "-C", d, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
ran = {"entry": a["--entry"], "season": a["--season"], "repository": a["--solution-repository"],
       "solution": head(a["--entry"]), "kernels": os.environ.get("COMPARATOR_HOME") == "/kernels",
       "ci": os.path.exists(os.environ["HOME"] + "/prepared"), "home": os.environ["HOME"],
       "untracked": os.path.exists("untracked"), "scope": "/rf-job-" in open("/proc/self/cgroup").read()}
json.dump({"status": "ok", "badge_dir": a["--work"] + "/badge", "environment": {"core_commit": head(".")},
           "ran": ran}, open(a["--out"], "w"))
sys.exit(int(os.environ.get("RF_TEST_CERT_EXIT", "0")))
""",
}


def stub(argv):
    """OpenSSH's stand-in: `-- DEST COMMAND`, logged to RF_TEST_STUB_LOG with the file that keeps a
    copy of its stdin; the command runs on every CPU of the test (RF_TEST_STUB_CPUS), as on a larger
    machine, its stdin passed on as it arrives (a session may be a service's control pipe)."""
    assert argv[0] == "--" and len(argv) == 3, argv
    copy = f"{os.environ['RF_TEST_STUB_LOG']}.{os.getpid()}"
    with open(os.environ["RF_TEST_STUB_LOG"], "a") as f:
        f.write(json.dumps({"command": argv[2], "stdin": copy}) + "\n")
    os.sched_setaffinity(0, map(int, os.environ["RF_TEST_STUB_CPUS"].split(",")))
    p = subprocess.Popen(["sh", "-c", argv[2]], stdin=subprocess.PIPE)

    def feed():
        with open(copy, "wb") as f:
            while chunk := os.read(0, 1 << 16):
                f.write(chunk)
                f.flush()
                try:
                    p.stdin.write(chunk)
                    p.stdin.flush()
                except BrokenPipeError:
                    return
        try:
            p.stdin.close()
        except BrokenPipeError:
            pass
    threading.Thread(target=feed, daemon=True).start()
    os._exit(p.wait())          # as ssh, it ends when the command does, its stdin open or not


def check(cond, what):
    print(("ok   " if cond else "FAIL ") + what, flush=True)
    if not cond:
        FAILS.append(what)


def raised(f):
    """The RuntimeError `f()` raises (the runner's failure), or None."""
    try:
        f()
    except RuntimeError as e:
        return e


def main():
    from rfh import bench as bench_mod, draws, remote, sandbox
    from rfh.bench import Bench, Fail, Params, machine
    from rfh.prover import Run
    from rfh.service import OP_SIGN, Client
    lock = open("/dev/shm/rf-test-remote.lock", "a")     # another copy's `CLEAN` would remove this one's work
    fcntl.flock(lock, fcntl.LOCK_EX)
    bench_mod.SECURE_DELAY_S = 0.01
    bench_mod.request = lambda *a, **k: (_ for _ in ()).throw(AssertionError("a request here"))
    tmp = tempfile.mkdtemp(prefix="rf-remote-")
    atexit.register(shutil.rmtree, tmp, True)       # after the secure machine's clean-up (registered later)
    log = os.environ["RF_TEST_STUB_LOG"] = os.path.join(tmp, "stub.log")
    os.environ["HOME"] = os.path.join(tmp, "home")  # the secure machine's home: its certificate jobs
    os.makedirs(os.environ["HOME"])
    cpus = os.sched_getaffinity(0)
    os.environ["RF_TEST_STUB_CPUS"] = ",".join(map(str, cpus))
    calls = lambda: [json.loads(x) for x in open(log)] if os.path.exists(log) else []  # noqa: E731
    n = remote.CLEAN.count('"rf-*"')
    remote.CLEAN = remote.CLEAN.replace('"rf-*"', '"rf-job-*" "rf-svc-replay-*"')
    check(n == 1, "`CLEAN` stops the secure machine's units `rf-*` (here `rf-job-*` and `rf-svc-replay-*` alone)")
    if not os.path.exists(RELEASE):
        subprocess.run([shutil.which("cargo") or os.path.expanduser("~/.cargo/bin/cargo"), "build", "--release",
                        "--quiet"], cwd=os.path.join(ROOT, "service"), check=True, timeout=900)

    # 1. the configuration
    remote.CONFIG = os.path.join(tmp, "absent")
    check(remote.configured() is None, "no secure-machine directory: None (the secure run stays on this machine)")
    conf = os.path.join(tmp, "conf")
    os.makedirs(conf)
    open(os.path.join(conf, "destination"), "w").write("host; rm -rf /\n")
    e = raised(lambda: remote.Secure(conf))
    check(e is not None and "user@host" in str(e), f"a malformed destination is the runner's failure: {e}")
    mine = remote.ids()
    check(len(mine["machine_id"]) == 64 and mine["machine_id"] != open("/etc/machine-id").read().strip(),
          "the machine id is reported as its digest")
    a = {"cpu_model": "X", "nproc": 8, "available_cpus": 8, "physical_cores": 8, "mem_total_kb": 64 << 20}
    b = dict(a, cpu=mine["cpu"], boot_id="another boot", machine_id="another", linger="yes")
    big = dict(b, nproc=32, available_cpus=32, physical_cores=32, mem_total_kb=256 << 20)
    check(remote.differs(a, big) == [] and remote.differs(a, dict(b, mem_total_kb=(64 << 20) - (1 << 20))) == []
          and remote.differs(a, dict(big, cpu_model="Y", cpu=mine["cpu"] + " avx512f")) == ["cpu_model", "cpu"]
          and remote.differs(a, dict(big, available_cpus=7, mem_total_kb=60 << 20)) == ["available_cpus",
                                                                                         "mem_total_kb"]
          and remote.differs(a, dict(big, boot_id=mine["boot_id"], linger="no")) == ["boot_id", "linger"]
          and remote.differs(a, dict(big, machine_id=mine["machine_id"])) == ["machine_id"]
          and remote.differs(dict(a, nproc=64), dict(big, nproc=63)) == ["nproc"]
          and remote.differs(a, a) == ["cpu", "boot_id", "machine_id", "linger"],
          "differs: a larger machine of this CPU, or 1 GiB less memory, pairs; a differing CPU model or flags, fewer "
          "CPUs (63 of 64 too), 4 GiB less memory, this machine's or no boot or machine id and a user not "
          "lingering named")
    open(os.path.join(conf, "destination"), "w").write("rf@secure.example\n")
    secure = remote.Secure(conf, ssh=[sys.executable, "-I", os.path.abspath(__file__), "--stub"])
    e = raised(lambda: remote.Secure(conf, ssh=["sh", "-c", "sleep 30", "x"]).call(
        "true", write=lambda p: p.write(bytes(1 << 22)), timeout=1))
    check(e is not None and "more than 1 s" in str(e), f"a session stalled while its input is written is killed: {e}")

    # 2. the machine check and the shipment
    here = machine()
    rec, diff = secure.machine(here)
    probe = calls()[-1]
    lingers = subprocess.run(["loginctl", "show-user", str(os.getuid()), "-p", "Linger", "--value"],
                             capture_output=True, text=True).stdout.strip() == "yes"
    check(diff == ["boot_id", "machine_id"] + ([] if lingers else ["linger"]) and rec["boot_id"] == mine["boot_id"]
          and rec["cpu_model"] == here["cpu_model"] and rec["cpu"] == mine["cpu"] and " machine " in probe["command"],
          f"the secure machine's record matches this one on the model and CPU and is refused as this machine ({diff})")
    d = os.path.join(tmp, "prover")
    os.makedirs(os.path.join(d, "bin"))
    os.makedirs(os.path.join(d, "setup"))
    open(os.path.join(d, "p.c"), "w").write(PROVER)
    subprocess.run(["gcc", "-static", "-O1", "-w", "-o", os.path.join(d, "bin", "prover"), os.path.join(d, "p.c")],
                   check=True)
    run = Run(os.path.join(d, "bin"), os.path.join(d, "setup"), "256M")
    first = secure.dir
    secure.ship(run, RELEASE)
    check(secure.dir != first and not os.path.exists(first)
          and all(os.path.isfile(os.path.join(secure.dir, *f)) for f in (("bin", "prover"), ("rfh", "remote.py"),
                                                                         ("rf-oracle",))),
          f"the shipment: a fresh directory there ({secure.dir}) with the package, the binaries and the setup, the "
          "earlier one removed")

    # 3. the secure run through the transport
    def bench(timed, M=None, before=lambda svc: None):
        """`Bench.secure` after a timed run whose `SIGN`s were of the queries `timed` (one each) by a
        fresh stream service here, `before(that service)`, then `Bench.stop`: (the record, that
        service's last counters, its `k`, the replay services there, the sessions, the error)."""
        b = Bench.__new__(Bench)
        b.p = Params.load(os.path.join(ROOT, "harness", "smoke.toml"))
        b.p.M = M or len(timed)
        b.work = tempfile.mkdtemp(dir=tmp)
        b.store, b.leafdata = os.path.join(b.work, "store"), os.path.join(b.work, "leafdata")
        b.service_bin, b.deadline, b.log, b.scrub_bin, b.phase = RELEASE, None, (lambda m: None), None, "secure-run"
        b.run, b.remote, b.samples = run, secure, []
        b.sample, b.left = (lambda before: None), (lambda: 100.0)
        b.scrub = lambda batches=0: (_ for _ in ()).throw(AssertionError("a scrub here"))
        secure.ship(run, RELEASE)               # a fresh directory there, as for every evaluation
        svc = b.service("stream")
        c, refs = Client(svc.socket_path), []
        for i, q in enumerate(timed, 1):
            st, count, body = c.call(OP_SIGN, [q])
            refs.append(f"pre=2 key=0 vk=1 leaf=1 prev={int(i > 1)} cpus=1|".encode()
                        + struct.pack("<B3xIQ", st, count, len(body)) + body)
        c.close()
        key = svc.key()
        rec = {"steps": [{"index": i, "file": b.keep(f"stream/step{i}.bin", x)} for i, x in enumerate(refs[:b.p.M], 1)]}
        data = b.write_leaf_data(draws.starts(b.p.M))
        made, replay = [], secure.replay
        secure.replay = lambda *a: made.append(replay(*a)) or made[-1]
        n0 = len(calls())
        before(svc)
        try:
            b.secure(svc, rec, data, [os.urandom(32)] * b.p.M)
            err = None
        except (Fail, RuntimeError) as e:
            err = e
        del secure.replay
        for r in made:
            r.kill()                            # one a failed run left (the runner's exit would end it)
        b.stop(svc, rec)
        return rec, rec["service_stats"], key, made, calls()[n0:], err
    os.sched_setaffinity(0, {min(cpus)})        # this machine's job: one CPU; the secure machine's side: all
    rec, stats, key, made, sent, err = bench([b"x", b"y"])
    reqs = [c for c in sent if " request " in c["command"]]
    svcs = [c for c in sent if " --replay" in c["command"]]
    check(err is None and len(svcs) == 1 and len(reqs) == 2 and sent.index(svcs[0]) < sent.index(reqs[0]),
          f"the replay service starts there in one session, then every secure request runs there, one session each "
          f"({err})")
    check(err is None and [s["secure"]["scrub_s"] for s in rec["steps"]] == [None, None]
          and [c["for"] for c in rec["copies"]] == ["secure run, step 1", "secure run, step 2"]
          and all(c["bytes"] > 0 for c in rec["copies"]),
          f"each request's fresh copy made there and recorded ({rec.get('copies')}), no scrub here")
    check(err is None and len(cpus) > 1,
          f"the outputs (no socket before `go`, after it the timed run's signature from the replay service byte for "
          f"byte, no oracle.key in /work, 1 CPU of the {len(cpus)} there) equal the expected bytes")
    stdin = lambda c: open(c["stdin"], "rb").read()  # noqa: E731
    check(key.encode() in stdin(svcs[0]) and not any(key in c["command"] for c in sent)
          and not any(key.encode() in stdin(c) or b"oracle.key" in stdin(c) for c in sent if c is not svcs[0]),
          "`k` reaches the secure machine on the replay service's stdin alone: never in a request's input, never "
          "on a command line")
    st = rec.get("secure_service_stats") or {}
    check((stats["signatures"], stats["replays"], st.get("signatures"), st.get("replays"), st.get("mismatches"))
          == (2, 0, 2, 2, 0) and made and made[0].proc is None,
          f"this machine's service signed the timed run's 2 and nothing after its export; the replay service there "
          f"held those 2 and re-issued them (`replays` = 2, recorded) and was stopped: {stats}, {st}")
    e = made and raised(lambda: Bench.alive(None, made[0]))
    check(type(e) is RuntimeError, f"the replay service there ended: the runner's failure, never the entry's: {e!r}")
    rec, stats, key, made, sent, err = bench([b"x", b"y"], M=1)
    check(isinstance(err, Fail) and err.stage == "secure-run" and "made 1 signatures, not the timed run's 2" in str(err),
          f"a secure run that re-issues fewer signatures than the timed run made is the entry's REJECT: {err}")
    rec, stats, key, made, sent, err = bench([b"z"])
    check(isinstance(err, Fail) and err.stage == "secure-run" and "first at byte offset 38 " in str(err)
          and len(rec.get("secure_service_mismatches", [])) == 1 == len(rec.get("secure_service_refusals", [])),
          f"a SIGN of another trace than the timed run's: MISMATCH there, the output differs, the entry's REJECT at "
          f"secure-run, the MISMATCH there recorded: {err}")
    caps = sandbox.memcap_method()

    def flip(_):
        sandbox._MEMCAP = "prlimit" if caps == "systemd" else "systemd"
    rec, stats, key, made, sent, err = bench([b"x", b"y"], before=flip)
    sandbox._MEMCAP = caps
    check(type(err) is RuntimeError and "on the runner" in str(err) and len([c for c in sent if " request " in c["command"]]) == 1,
          f"a secure request failing there is the runner's failure, none run here: {err!r}")
    rec, stats, key, made, sent, err = bench([b"x"], before=lambda _: os.remove(os.path.join(secure.dir, "rf-oracle")))
    check(type(err) is RuntimeError and "did not start" in str(err) and not made,
          f"a replay service that cannot start there is the runner's failure: {err!r}")
    rec, stats, key, made, sent, err = bench([b"x"], before=lambda a: setattr(a, "stats", lambda: {"signatures": 2}))
    check(type(err) is RuntimeError and "exported 1 signatures, not the 2 it made" in str(err) and not made,
          f"an export of other than the signatures made here is the runner's failure: {err!r}")
    rec, stats, key, made, sent, err = bench([b"x"], before=lambda a: setattr(a, "vk", bytes(32)))
    check(type(err) is RuntimeError and "or another vk" in str(err) and not made,
          f"a replay service there holding another vk is the runner's failure: {err!r}")

    def more(a):
        export = a.export
        a.export, a.stats = (lambda: (2, export()[1])), (lambda: {"signatures": 2})
    rec, stats, key, made, sent, err = bench([b"x"], before=more)
    check(type(err) is RuntimeError and "holds 1 signatures, not 2" in str(err) and not made,
          f"a replay service there holding other than the signatures exported is the runner's failure: {err!r}")
    os.sched_setaffinity(0, cpus)

    # 4. never oracle.key
    n0 = len(calls())
    e = raised(lambda: secure.request(run, "first", None, "/x/0123456789abcdef", {"oracle.key": b"ab" * 32 + b"\n"},
                                      20, 1 << 20))
    check(e is not None and len(calls()) == n0, "a request holding oracle.key is refused before any transport")
    reply = dict({k: None for k in remote.STEP}, status="ok", seconds=float("nan"), proof=None, copy=[1, 0.1])
    forged = remote.Secure(conf, ssh=["sh", "-c", 'cat >/dev/null; printf %s "$0"', json.dumps(reply)])
    forged.dir = secure.dir
    e = raised(lambda: forged.request(run, "first", None, "/x/0123456789abcdef", {}, 20, 1 << 20,
                                      sock_at_go="/x/oracle.sock"))
    check(e is not None and "seconds = nan" in str(e), f"a record with a field of the wrong kind is refused: {e}")

    # 5. the certificate job there
    git = lambda d, *a: subprocess.run(["git", "-C", d, "-c", "user.name=t", "-c", "user.email=t@t", *a],  # noqa: E731
                                       check=True, capture_output=True, text=True).stdout.strip()
    org, sol = os.path.join(tmp, "org"), os.path.join(tmp, "sol")
    for d, files in ((org, ORG), (sol, {"submissions/final/claim.json": "{}"})):
        for name, text in files.items():
            os.makedirs(os.path.dirname(os.path.join(d, name)), exist_ok=True)
            open(os.path.join(d, name), "w").write(text)
        git(d, "init", "-q")
        git(d, "add", "-A")
        git(d, "commit", "-qm", "x")
    open(os.path.join(org, "untracked"), "w").write("not shipped")
    entry, work, out = os.path.join(sol, "submissions", "final"), os.path.join(tmp, "cert"), os.path.join(tmp, "c.json")
    args = (org, sol, entry, os.path.join(org, "harness", "season.toml"), "owner/repo", work, out)
    n0 = len(calls())
    e = raised(lambda: secure.cert(*args))
    check(e is not None and "boot_id" in str(e) and [" machine " in c["command"] for c in calls()[n0:]] == [True],
          f"the certificate job is refused on this machine itself, before any shipment: {e}")
    secure.machine = lambda here: ({"boot_id": "another boot"}, [])         # another machine, as far as this one sees
    left = os.environ["RF_TEST_LEFT"] = os.path.join(tmp, "left.pid")
    rc = secure.cert(*args)
    del os.environ["RF_TEST_LEFT"]
    pid = int(open(left).read())
    atexit.register(lambda: os.path.exists(f"/proc/{pid}") and subprocess.run(["kill", "-9", str(pid)]))
    cert = json.load(open(out))
    ran = cert["ran"]
    verify = os.path.join(work, "badge", "verify")
    check(rc == 0 and cert["badge_dir"] == os.path.join(work, "badge") and open(verify, "rb").read() == b"VERIFY"
          and os.access(verify, os.X_OK) and cert["environment"] == {"core_commit": git(org, "rev-parse", "HEAD"),
                                                                    "machine": {"boot_id": "another boot"}}
          and ran["entry"].endswith("/sol/submissions/final") and ran["solution"] == git(sol, "rev-parse", "HEAD")
          and ran["season"] == "harness/season.toml" and ran["repository"] == "owner/repo" and ran["kernels"]
          and ran["ci"] and not ran["untracked"] and ran["home"] != os.environ["HOME"] and ran["scope"],
          f"the certificate job ran there on the committed checkout, the entry and its git directory, its "
          f"preparation and its kernels; its exit code, certificate and badge came back: {rc}, {cert}")
    cg = open(f"/proc/{pid}/cgroup").read()
    secure.call(remote.CLEAN)
    gone = lambda: not os.path.exists(f"/proc/{pid}") or open(f"/proc/{pid}/stat").read().split(") ")[1][0] == "Z"  # noqa: E731
    check("/rf-job-" in cg and gone(), f"a process the job left in its scope is killed by the next CLEAN: {cg.strip()}")
    os.environ["RF_TEST_CERT_EXIT"] = "2"
    os.remove(out)
    shutil.rmtree(work)
    rc = secure.cert(*args)
    del os.environ["RF_TEST_CERT_EXIT"]
    check(rc == 2 and json.load(open(out))["environment"]["machine"] == {"boot_id": "another boot"}
          and not os.path.exists(work), f"a job ending in `error` brings its certificate back, not the badge: {rc}")
    os.environ["RF_TEST_SETUP_FAIL"] = "1"
    os.remove(out)
    e = raised(lambda: secure.cert(*args))
    check(e is not None and "exit 3" in str(e) and not os.path.exists(out),
          f"a preparation that fails there is the runner's failure, no certificate written: {str(e)[:80]}")
    print(f"{len(FAILS)} failure(s)")
    return 1 if FAILS else 0


if __name__ == "__main__":
    if sys.argv[1:2] == ["--stub"]:
        stub(sys.argv[2:])
    sys.exit(main())
