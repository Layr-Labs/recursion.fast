"""Expected score for the two-permutation terminal commitment.
Run with python3 -B expect77.py alongside the unchanged rf-l75 model.
"""
import expect75
from contextlib import redirect_stdout
from io import StringIO
import re

def main():
    report = StringIO()
    with redirect_stdout(report):
        expect75.model()
    baseline = next(line for line in report.getvalue().splitlines() if line.startswith("rf-l75 "))
    print(baseline)
    p, size, score = map(float, re.findall(r"E\[\w+\] ([.\d]+)", baseline))
    # Keep the original size distribution and time/size covariance. Price
    # exactly one permutation per leaf. Ignore bottom-subtree savings,
    # omitted sponge work and the cost of the new lane projection.
    delta = 2**23 / (expect75.trials_per_ms * 1e9)
    print("one less permutation per row, %.3f ms, %.1f points" % (delta*1000, delta*size))
    print("rf-l77 E[P] %.6f E[bytes] %.3f E[score] %.1f" %
          (p-delta, size, score-delta*size))

if __name__ == "__main__":
    main()
