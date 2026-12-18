# Rebuilding the relation circuit

`relq.py` rebuilds the inlined relation circuit from what the package ships and compares it with the one
`prover setup` rebuilds from `prover/qblob.s`:

```sh
python3 -I tools/inline/relq.py prover/qblob.s lean
```

It prints three lines, each ending in `ok`. `qc.py` is the compact circuit codec of
`prover/crates/r3typed/src/qbin.rs` (`LVM6QC2S`): entries sorted by row, matrix and word, a table of distinct
coefficients, the `OUT` pairs, and the auxiliary sections kept as bytes. `inl.py` is the plan and the substitution
of `lean/Lvm6Inline.lean` (`plan`, `inlineEnts`) and the codec of the inline set (`tools/inlpack.py` in scaraven's
`2f1c07d8-e9bb-49d8-b946-0345de296a26`): an item `(x, w, k)` says that row `x` defines word `w` on limb `k`.

The id field of the two circuit files (bytes 8 to 39, by convention the Keccak-256 of the exporter's text blob) is
the Keccak-256 of the file's payload here: the base circuit was not exported from a text blob but obtained from the
donor's by re-applying the 124 entry changes of this lineage's circuit (see `NOTES.md`).
