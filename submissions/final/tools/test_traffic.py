"""Run python3 -IB test_traffic.py /path/to/the/aligned/submissions/final.

Negative controls operate on in-memory assembly snippets only.
"""
import hashlib
from pathlib import Path
import re
import runpy
import sys


def main():
    t = runpy.run_path(str(Path(__file__).with_name("check_traffic.py")))
    asm = t["assembly"](Path(sys.argv[1]))
    check, profile = t["check"], t["profile"]
    check(hashlib.sha256(asm).hexdigest() in (t["BASE"],t["ALIGNED"]), "use one of the two pinned assemblies")
    aligned = hashlib.sha256(asm).hexdigest() == t["ALIGNED"]
    text = asm.decode()
    for kind, mutants in {
        "gamma": [("10240(%rax,%rcx)", "10304(%rax,%rcx)"),
                  ("cmpq\t$2560,", "cmpq\t$2496,"),
                  ("vpclmulqdq", "vpxorq")],
        "dense": [("128(%rdi,%r11)", "64(%rdi,%r11)") if aligned else ("128(%rdi,%rsi)", "64(%rdi,%rsi)"),
                  ("-256256(%r11)", "-256192(%r11)") if aligned else ("51008(%rdx,%rsi)", "51072(%rdx,%rsi)"),
                  ("cmpq\t$40,", "cmpq\t$39,"),
                  ("vgf2p8affineqb", "vpxorq")],
    }.items():
        match = re.search(r"(?m)^([\w.]*experimental_keccak_gkr" + t["SYMS"][kind] + r"[.\w]*):\s*$", text)
        snippet = text[match.start():text.index("\n\t.cfi_endproc", match.end())]
        before = profile(snippet, kind)
        renamed = re.sub(r"\.LBB\d+_", ".LBB12345_", snippet)
        check(profile(renamed,kind) == before, "changed by compiler label renumbering")
        for old, new in mutants:
            check(old in snippet, f"missing mutation input {old}")
            try:
                profile(snippet.replace(old,new,1),kind)
            except ValueError as err:
                print("Rejected",kind, old, str(err)[:64])
            else:
                raise AssertionError(f"missed {kind} mutation {old}")


if __name__ == "__main__":
    main()
