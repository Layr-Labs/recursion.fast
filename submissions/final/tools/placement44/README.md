# Regenerating the C44 placement

These scripts are eylonyogev's `tools/placement` from e87a109a, as adapted in C43 (`tools/placement43`), here run on
rf-l72's circuit (`l72`) with five narrow lanes (29, 31, 33, 34 and 35). Lane 35 takes the 16-word pages whose
referenced words are all bits. Two changes from C43: `pack.py` defaults to five narrow lanes (pass `4` for the C43
layout), and the stream checks in `pack.py` and `verify.py` allow references below word 70,400. rf-l72's circuit
reads the zero padding of the last query group (418 words between 69,632 and 70,305); the view reads zero there and
the prover asserts that each child's stream is zero from word 69,632 on.

With `E` the absolute path of `submissions/final`, `D` an empty scratch directory and `P` a development copy of
`prover/`:

```sh
cp "$E"/tools/placement44/*.py "$D"/
python3 "$E/tools/unqblob.py" "$E/prover/qblob.s" "$D/l72.bin"
cp "$E/tools/placement44/support.rs" "$P/crates/r3typed/tests/placement_support.rs"
cd "$P" && WORK_DATA="$D" cargo test --release --locked -p r3typed --features fs6/p17 --test placement_support
LVM6_AUDIT_QBIN="$D/l72.bin" cargo test --release --locked -p r3typed --features fs6/p17 --test pages_audit
cd "$D"
python3 pack.py        # l72-228.json: 3,768 runs; spare 11,328 general and 6,208 binary words
python3 residue.py     # two-blocks.bin: the 2 x 1,073 public deltas of column 34
python3 verify.py      # second implementation of the map, both copies at word granularity
python3 audit.py "$E"  # the runs in Lean and Rust and both delta tables match
```

Expected: `verify.py` reports 1,562,172 live cells (this count includes the 836 masked padding references, 418 per
copy), 96 aligned lookup ranges and 17,536 unused words; `pages_audit` places 1,561,336 referenced cells injectively
below lane 41 and checks that the 418 masked words per copy have no place; `audit.py` prints "Both forward maps, all
64-word lookup covers and both 2,146-word correction tables agree."

Lane 35's unreferenced words: in the 3,902 lane-35 pages per copy, 61,459 words are referenced bits and 973 are
unreferenced. 964 of those are the bits above a PoW nonce range's width (48 to 63 bits written from its first word)
and 9 follow a 55-bit output group. No row writes them and the witness zero-fills `com` regions
(`r3typed::witness`, `Src::Com`), so they are zero for every input.
