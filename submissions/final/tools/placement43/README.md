# Regenerating the C43 placement

These scripts are eylonyogev's `tools/placement` from e87a109a, renamed for rf-l68's circuit (`l68`) and run with
four narrow lanes (29, 31, 33 and 34). A fifth narrow lane (35) does not fit this circuit: its other result pages
need about 2,400 more words than lanes 36-40, lane 28's spare ranges and the trace-lane tails hold.

With `E` the absolute path of `submissions/final`, `D` an empty scratch directory and `P` a development copy of
`prover/`:

```sh
cp "$E"/tools/placement43/*.py "$D"/
python3 "$E/tools/unqblob.py" "$E/prover/qblob.s" "$D/l68.bin"
cp "$E/tools/placement43/support.rs" "$P/crates/r3typed/tests/placement_support.rs"
cd "$P" && WORK_DATA="$D" cargo test --release --locked -p r3typed --features fs6/p17 --test placement_support
LVM6_AUDIT_QBIN="$D/l68.bin" cargo test --release --locked -p r3typed --features fs6/p17 --test pages_audit
cd "$D"
python3 pack.py        # l68-232.json: 4,105 runs, 1,184 spare words
python3 residue.py     # two-blocks.bin: the 2 x 1,073 public deltas of column 34
python3 verify.py      # second implementation of the map, both copies at word granularity
python3 audit.py "$E"  # the runs in Lean and Rust and both delta tables match
```

Expected: 1,569,890 live cells, 128 aligned lookup ranges, 1,184 unused words, and the audit line
"Both forward maps, all 64-word lookup covers and both 2,146-word correction tables agree."
