import PackedBundle0134
-- New for lvm (HAR-BT): phase 3 of Q_arith (`tabPh`: ξ, the table sumcheck, the evaluations, the
-- constraints and bus forms over them, the final check) as one gadget `tabG` from the tables' static
-- shapes and phase 2's output cells, its replay theorem, and the committed columns' claims as cells.
-- Reuses QA2's `scRunP4_eq`, `tableW_eq`, `tableFinal_check`, `eqTab_eq`; the rest is this family's.
import LvmQAsmArith2Bus
import PackedBundle0138Part1
import LvmBits

-- ===== merged from `LvmQTable` (GOLF module merge: `LvmQTable.lean` is now a stub importing `LvmQAsmArith2Tab`) =====
section
-- New for lvm (WP-11b-QA2, H2): the table sumcheck's weights and final check as straight-line
-- gadgets. Searched leanerVM `Protocol/TableSumcheck.lean` (`tableWeights` over `Fin τmax`, a
-- per-coordinate pair, no product closed form we could reuse) and `ClaimWeights.lean`; the closed
-- form `tableWeights_eq` below is new.

/-!
# The table sumcheck: weights and the final check (`F`'s `tableSumcheck`)

`F` (`LvmDecideSumcheck.tableSumcheck`): the rounds (plain, count 4: `LvmQBusRound.scRunP4`), the
point = the challenges reversed, the weights `tableWeights heights equalityPoint point` (per table
`Π_{c<R} (c < h ? 1 + e_c + r_c : r_c)`), the per-table terms (`tableTerms`, from the M3 tables'
constraints and bus forms: WP-9/WP-10, **inputs here**), and `require (final == claim)`.

* `tableWeights_eq`: the closed form `Π_{c < min h R} (1 + e_c + r_c) · Π_{j < R − min h R} ch_j`
  with `r_c = ch_{R−1−c}` (`ch` the challenges in round order: the suffix products of the point are
  prefix products of the challenges).
* `prefG`: a running product (one `E·E+E` row per factor, after the factor's own rows);
  `tableW`: the prefix products `A_m` (a `lin` and a product row per coordinate), the challenges'
  prefix products `B_m` (one row per round) and one row per table, `A_{min h R} · B_{R − min h R}`.
  Rows: `3R + T` (`R` `lin` 12 words, `2R + T` `E·E+E` 16 words).
* `tableFinal`: `Σ_t w_t · τ_t` (one row per table) and `assertEq` with the claim.

Theorems: **`tableW_spec`** (= `F`'s `tableWeights`), `tableTerms_final` (`F`'s final is
`finalOf weights terms`), **`tableFinal_check`** (gate on: assertion ↔ `F`'s `final == claim`).
-/

set_option autoImplicit false

namespace Lvm.QB

open Lvm DM

end Lvm.QB

namespace Lvm.Loop.Build.QB

open Lvm.Loop Lvm.QB

section
variable {c : Ctx} {M : Mem}

end

end Lvm.Loop.Build.QB
end
-- ===== end of `LvmQTable` =====

-- ===== merged from `LvmQAsmArith2TabF` (GOLF module merge: `LvmQAsmArith2TabF.lean` is now a stub importing `LvmQAsmArith2Tab`) =====
section
-- New for lvm (HAR-BT): `F`'s table phase (`tabPh`) in the form the phase-3 gadget computes: the bus
-- forms' values as sums over a static stacking (`stackBlocks` of the shapes' blocks), the push and
-- pull sides merged (same stacking), block weights as `eqW` (split into a low table and a high
-- part), `BITS` output polynomials through suffix sums. Reuses WP-9b's `LvmM3FidNative`
-- (`bucketR_getD`, `sidesR`, `busFinalR_*_def`), QA2's `eqW_append`, core's `List.map_mergeSort`;
-- the rest is new (searched leanerVM `Protocol/{Bus,TableSumcheck}`, WP-9b's `LvmM3FidBus`: those
-- state the same objects over `E`, not as gadget-shaped sums).

/-!
# Phase 3, `F` side

* **Forms** (`value_leafForm`, `value_bucketN`): a leaf form's value is
  `β + α₀·sep + α₁·addr + α₂·cnt + Σ_l α_{3+l}·val_l` at the evaluations; a side's form of table `j`
  is `Σ_b w_b · value_b` over the side's stacked blocks of table `j`.
* **Static stacking** (`stackG`, `stackBlocks_map`): `stackBlocks` of blocks that are a map of static
  blocks (`SBlk`: table, height, key, read or seed) is `stackG` of the static ones; the push and pull
  sides are maps of the same static list (`sideBlocks_eq`), so they have the same weights.
* **Weights** (`blockWeight_eqW`): `blockWeight ζ κ off = eqW (ζ.drop κ) (off >>> κ)`.
* **Geometric forms** (`geoPoly`, `evalE_geo`): `Σ_{a≤z<e} x^{z−a+d} β_z = x^d (S a + x^{e−a} S e)`
  with the suffix sums `S k = β_k + x · S (k+1)`.
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.M3 DM

end Lvm.Har
end
-- ===== end of `LvmQAsmArith2TabF` =====

-- ===== merged from `LvmQAsmArith2TabG` (GOLF module merge: `LvmQAsmArith2TabG.lean` is now a stub importing `LvmQAsmArith2Tab`) =====
section
-- New for lvm (HAR-BT): `CPoly` evaluation gadgets over a table's evaluation cells (QL's builder):
-- monomials scaled or not, geometric (`BITS` output) suffixes by suffix sums, a fresh evaluation
-- with a one-row `a·b + c` start (the `BITS` bit constraints), Horner over a table's constraints.
-- Searched QA2's `LvmQBusGkr` (`hornerG`, `prodG`: lists of cells, reused in spirit), QA1's `LvmQKeccakTB`
-- (template builder): no `CPoly` evaluator to adapt.

/-!
# Evaluating `CPoly`s on cells

`ev i` is the cell of column `i` (value `col i`), `sc k` the suffix-sum cell `S k` (`Sv col k`, `k ≤ 64`).

* `prodAccG t vs acc`: `acc + t·Π_{v∈vs} col v`; `monAccS A acc m`: `acc + A·m(col)`;
  `monAccU acc m`: `acc + m(col)` (one row for `c·x_i`, `x_i x_j`, a constant).
* `geoMatch P`: `P = pre ++ geoPoly a e d` (checked); `geoAccU`/`geoAccS`: the suffix by `S`
  (`x^d (S a + x^{e−a} S e)`: two rows, three when scaled).
* `polyAccU`, `polyAccS`: `acc + P(col)`, `acc + A·P(col)`; `polyFresh`: `P(col)` (a first
  `x_i x_j` and `x_k` in one row: `β_z² + β_z`); `hornerC`: `Σ_c ξ^c C_c(col)`.
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.M3 Lvm.Loop Lvm.Loop.Build

section
variable {c : Ctx} {M : Mem} {z : Cell} {ev : Nat → Cell} {col : Nat → FE}

end

section
variable {c : Ctx} {M : Mem} {z : Cell} {sc : Nat → Cell} {col : Nat → FE}

end

section
variable {c : Ctx} {M : Mem} {z : Cell} {ev sc : Nat → Cell} {col : Nat → FE}

end

end Lvm.Har
end
-- ===== end of `LvmQAsmArith2TabG` =====

-- ===== merged from `LvmQAsmArith2TabW` (GOLF module merge: `LvmQAsmArith2TabW.lean` is now a stub importing `LvmQAsmArith2Tab`) =====
section
-- New for lvm (HAR-BT): phase 3's block weights (`eqW` of the GKR point above each stacked block:
-- per level a low `eq` table, QA2's `eqTab`, times a high part computed once per prefix), the
-- leaf-form constants, one static block's merged push/pull value (`dG`), the per-table folds and term.
-- Searched QA2 (`LvmQWhirBatch.eqTab`, reused), WP-9b (`LvmM3FidBus`: the same weights over `E`).

/-!
# Weights, constants, blocks

* `eqWG fs x`: `eqW` of the factor cells (`(1 + ζ_i, ζ_i)`) at `x`, one row per coordinate.
* `bwG … κ q`: `eqW (ζ.drop κ) q` = (table entry of the low `s` bits) · (high part, from the list
  `hi` or computed); correct for any static choice of tables and high parts (`bwG_sound`).
* `tkG`: `F = fp₀ + fp₁`, `F·β`, `F·eqα_i`, `γ_r = eqα₂(fp₀ x + fp₁)`, `eqα₂ fp₀`, `eqα₂ fp₁`, and per
  separator `F(β + eqα₀ sep)` (read) / `+ eqα₂ fp₀` (seed).
* `dG b`: `fp₀ · push_b + fp₁ · pull_b` at the evaluations (`dG_sound`, = `dval_eq`'s right side).
* `ppFoldG`, `cFoldG`, `termG`: a table's term `ξ^{cur}·H + Σ_pp w·D + fp₂ Σ_c w·x_c`.
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.M3 Lvm.Loop Lvm.Loop.Build

section
variable {c : Ctx} {M : Mem} {z o : Cell}

end

section
variable {c : Ctx} {M : Mem} {z o : Cell}

end

section
variable {c : Ctx} {M : Mem} {z o : Cell}

end

/-! ## Leaf constants -/

/-- The leaf-form constants of the table phase. -/
structure TK where
  /-- `fp₀ + fp₁`. -/
  F : Cell
  /-- `F·β`. -/
  fb : Cell
  /-- `F·eqα_i`. -/
  fa : List Cell
  /-- `eqα₂ (fp₀ x + fp₁)`. -/
  gr : Cell
  /-- `eqα₂ fp₀`. -/
  gs0 : Cell
  /-- `eqα₂ fp₁`. -/
  gs1 : Cell
  /-- Per separator: `F(β + eqα₀ sep)` and that `+ eqα₂ fp₀`. -/
  cs : List (FK × Cell × Cell)

section
variable {c : Ctx} {M : Mem} {z : Cell}

end

section
variable {c : Ctx} {M : Mem} {z : Cell} {ev sc : Nat → Cell} {col : Nat → FE}
  {K : TK} {fp0 fp1 β : FE} {eqα : List FE}

end

section
variable {c : Ctx} {M : Mem} {z : Cell} {ev sc : Nat → Cell} {col : Nat → FE}
  {K : TK} {fp0 fp1 β : FE} {eqα : List FE}

end

end Lvm.Har
end
-- ===== end of `LvmQAsmArith2TabW` =====

/-!
# Phase 3: the table sumcheck (`tabPh`)

`tabG S R P z o g bc` for the shapes `S` of the sumcheck tables, `R` rounds, start position `P`,
phase 2's cells `bc`: ξ (a load), `ξ^k` for the largest constraint count, `ξ^{cur_j}` per table and
`fp = ξ^{nC..nC+2}`, `eqα` (QA2's `eqTab`), the leaf constants, the block weights of both stackings,
the totals and the target, the rounds (`scRunP4`), the table weights (`tableW`), the evaluations
(loads), each table's term (`termG`), the final check (`tableFinal`). Output per table: its point cells
(`point.take τ`) and its evaluation cells.

**`tabG_replays`**: with `m.tables pub` the executable tables of `st` and `bus = busFinalR st ⟨…⟩` on
phase 2's values, wherever `tabG (st.map Tab.shape) …` holds and asserts (gate on), `F`'s table phase
keeps `ok`, ends at `tabEnd`, and its evaluations are the output cells' values. **`tabClaims`**: the
committed columns' claims as `CClaim`s, `= tableClaimsR st evals` (`tabClaims_val`).
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.M3 Lvm.Loop Lvm.Loop.Build

section
variable {c : Ctx} {M : Mem} {z o : Cell}

end

section
variable {c : Ctx} {M : Mem} {z : Cell}

end

section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}

end

section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}

end

section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}

end

section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}

end

end Lvm.Har
