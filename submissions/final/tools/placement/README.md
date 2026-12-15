# Regenerating the placement

Use the development prover with the p17 feature. Keep the output in a scratch directory. Starting in submissions/final, set E to its absolute path and D to an empty absolute directory. Copy tools/placement into D and place its support.rs in the development prover's crates/r3typed/tests/placement_support.rs. With P set to the root of the development prover, run

```sh
python3 "$E/tools/unqblob.py" "$E/prover/qblob.s" "$D/c35.bin"
cd "$P"
WORK_DATA="$D" cargo test --release --locked -p r3typed --features fs6/p17 --test placement_support -- --nocapture
LVM6_AUDIT_QBIN="$D/c35.bin" cargo test --release --locked -p r3typed --features fs6/p17 --test pages_audit -- --nocapture
cd "$D"
python3 pack.py
python3 residue.py
python3 check-framing.py
python3 audit.py "$E"
```

The first test determines the referenced cells and which producers write bits. The second checks the actual Rust map. The scripts regenerate the placement and the two public correction tables and compare them with the literals in Lean and Rust. Run the generated Framing.lean with lake env lean -s 65520 from the Lean build directory after building Lvm6XP18. It checks that all residual pairs belong to the fixed schedule, assuming the stated child framing. The main security certificate is independent of these supplementary checks.
