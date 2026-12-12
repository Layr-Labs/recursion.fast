"""Run the new slice code with scalar GFNI emulation and compare the retained v3 implementation."""

from pathlib import Path
import tempfile, os, subprocess as sp

d = Path(__file__).resolve().parent
src = d.parents[1] / "prover"
t = (src / "crates/keccak_gkr/src/tree.rs").read_text()
kernel = t[
    t.index("fn instance_slices_scaled(") : t.index(
        "/// For each top bit `t`, live slot"
    )
]
kernel = "\n".join(l for l in kernel.splitlines() if not l.startswith("    use "))
old = t[
    t.index("fn instance_slices(") : t.index(
        "// ------------------------------------------------------------------ leanVM"
    )
]
le = t[t.index("fn as_le_bytes(") : t.index("/// lvm6 `zero-map`: the chunk")]
code = "\n".join(
    [(d / "mock.rs").read_text(), le, old, kernel, (d / "trial.rs").read_text()]
)
with tempfile.TemporaryDirectory() as tmp:
    out = Path(tmp)
    (out / "test.rs").write_text(code)
    env = dict(
        os.environ,
        CARGO_TARGET_DIR=tmp,
        CARGO_PROFILE_RELEASE_LTO="off",
        RUSTFLAGS="-C target-cpu=x86-64-v3 -C target-feature=+pclmulqdq",
    )
    sp.run(
        [
            "cargo",
            "+1.99.0",
            "build",
            "--release",
            "--locked",
            "--offline",
            "-p",
            "experimental_primitives",
        ],
        env=env,
        cwd=src,
        check=True,
    )
    deps = out / "release/deps"
    args = [
        "rustc",
        "+1.99.0",
        "--edition=2024",
        "-C",
        "opt-level=3",
        "-C",
        "panic=abort",
        "-C",
        "target-cpu=x86-64-v3",
        "-C",
        "target-feature=+pclmulqdq",
        "-L",
        f"dependency={deps}",
    ]
    for name in ["primitives", "parallel"]:
        (lib,) = deps.glob("libexperimental_" + name + "-*.rlib")
        args += ["--extern", f"{name}={lib}"]
    sp.run([*args, out / "test.rs", "-o", out / "test"], check=True, cwd=src)
    sp.run([out / "test"], check=True)
