# Transposed GFNI for the 3L-766 prover

This entry targets total prover time on final-proof-size. See NOTES.md for the bit identity and the schedule. The verifier and proof format are unchanged from PR 516 (cb3b0ea0) and dadon's Wave 1F (ac6d818c). Earlier documentation is preserved in historical files.

## Rebuild and check

Let PARENT be a path to PR 516's original `submissions/final/prover/prover-v4.s`. From this directory run the following with Python 3.10 or later.

```sh
python3 -B tools/rotate.py "$PARENT" rebuilt.s
cmp rebuilt.s prover/prover-v4.s
python3 -B tools/symbolic.py "$PARENT" rebuilt.s
```

Alternatively use Wave 1F's v4 assembly and generate the PR 516 input using `python3 -B tools/direct.py "$WAVE" parent-516.s`. Both stages pin their respective input hashes. The test instructions in README-516.md concern that earlier step and should be run on PR 516. The evaluator uses only the shipped assembly and the ordinary Lean and claim layout.
