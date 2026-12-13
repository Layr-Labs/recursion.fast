"""Compare the emitted rf-l69 and rf-l70 v4 mixed-group loops with LLVM MCA.
Usage: python3 -I tools/mca70.py /path/to/rf-l69/submissions/final/prover/prover-v4.s [llvm-mca]
The labels identify these two emitted files only. Expand the pack loop, take
one dispatch path at a time and stop after the 65th accumulator store.
"""
from pathlib import Path
import re
import subprocess
import sys


def region(file, pivot=False, parent=False):
    text = Path(file).read_text()
    start = re.search(r"^_R.*drain_into_slots.*10SkipBlock4.*:$", text, re.M).start()
    worker = text[start:text.index(".Lfunc_end", start)]

    def span(a,b):
        lo = worker.index(f".LBB604_{a}:")
        return worker[worker.index("\n",lo):worker.index(f".LBB604_{b}:",lo)]

    def repeat(a,b,n):
        t = span(a,b)
        k = t.index("\n", t.index(f"jne\t.LBB604_{a}"))+1
        return t[:k]*n+t[k:]

    head = span(73,75)
    if parent:
        path = (head + repeat(75,77,16)).split("#NO_APP")[0]
    else:
        if pivot:
            path = head[:head.index("jne\t.LBB604_76")]+"jne\t.LBB604_76\n"
            path += span(76,78) + repeat(78,79,16)
        else:
            path = head + repeat(75,76,4)
        path += span(79,80)

    assert path.count("vgf2p8affineqb") == path.count("vpbroadcastq") == 160
    assert path.count("vgf2p8mulb") == (162 if parent or pivot else 130)
    assert not re.search(r"vgf2p8affineqb.*\(",path)
    assert path.split("#APP")[-1].count("vpxorq") == (324 if parent else 276)
    return path


def measure(path, tool):
    args = [tool, "-mtriple=x86_64-linux", "-mcpu=znver4", "-iterations=50",
            "-instruction-info=false", "-resource-pressure=false"]
    data = subprocess.run(args, input=path, text=True, check=True, stdout=subprocess.PIPE).stdout
    for field in ("Instructions", "Total Cycles", "Total uOps"):
        print(field, int(re.search(field + r":\s+(\d+)", data)[1])/50, end="  ")
    print()


if __name__ == "__main__":
    entry = Path(__file__).resolve().parents[1]/"prover/prover-v4.s"
    tool = sys.argv[2] if len(sys.argv) >= 3 else "llvm-mca"
    for name, body in [("rf-l69", region(sys.argv[1], parent=True)),
                       ("rf-l70 cycle", region(entry)), ("rf-l70 pivot", region(entry, pivot=True))]:
        print(name, end="  ")
        measure(body, tool)
