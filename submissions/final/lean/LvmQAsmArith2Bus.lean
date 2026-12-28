-- New for lvm (HAR-BT): phase 2 of Q_arith (`busPh`: the bus challenges, the grand-product GKR, the
-- count root, the leaf-decomposition scalar) replayed from any reader position. Reuses QA2's H2
-- gadgets (`LvmQBusRound.scRunQ3/Q5_eq`, `LvmQBusGkr.gkrFinals_check`, `LvmQBusCount.countNZ_spec`)
-- and QA1's reading lemmas (`LvmQSumcheck`, `LvmQLinkArithRead`). Searched leanerVM
-- `Protocol/Bus.lean`, FR `FRSumcheck`: no circuit-level GKR replay to adapt.
import PackedBundle0135
import LvmSelfEval

-- (GOLF2: 10 declarations that `certified` does not use moved verbatim to `LvmQAsmArith2BusOff`, outside its import closure.)

-- ===== merged from `LvmQBusRound` (GOLF module merge: `LvmQBusRound.lean` is now a stub importing `LvmQAsmArith2Bus`) =====
section
-- New for lvm (WP-11b-QA2, H2): sumcheck rounds as LoopIR loops (QL's builder). Searched FR
-- `FRSumcheck` (R1CS, one constraint set per round) and leanerVM `Protocol/Bus.lean` (no circuit):
-- nothing to adapt beyond the pattern of `LvmQWhirFold` (loop rows → `F`'s function).

/-!
# Sumcheck rounds as loops (`F`'s `sumcheck`)

A run of `n` rounds of `F`'s `sumcheck claim count eqs` is one loop per binary chunk of `n`
(`runLoops`), with one iteration per round. Every chunk uses the same all-`E` template of width
`L`, so the chunks' cells are contiguous and the claim is carried by `Opd.prev` of the template's
last row across iterations *and* chunks (no prologue: the run starts with one copy of the claim).
An iteration loads its `m = count − 1` scalars and its challenge from stream lanes (`loadE`, the
round's FS entry: lanes `a + 3k + S·i`, the challenge at `a + 3m + S·i`) and computes the next
claim `polyEval (roundPoly claim eq msg) challenge` in a few rows:

* `tplP3` (plain, count 3, `m = 2`): `u = c₂ + claim`, `v = c₂ r + u`, `out = v r + c₀`;
* `tplP4` (plain, count 4, `m = 3`): `ρ = r + 1`, `α = c₃ ρ + c₂`, `β = α ρ + claim`,
  `out = β r + c₀` (characteristic 2: `c₂(1 + r) + c₃(1 + r²) = ρ(c₂ + ρ c₃)`);
* `tplQ3` (equality mode, count 3, `m = 2`): `σ = t₁ + t₂`, `A = e σ + claim`, `H = t₂ r + t₁`,
  `out = H r + A`;
* `tplQ5` (equality mode, count 5, `m = 4`): `σ = t₁ + … + t₄`, `A = e σ + claim`, Horner `H`,
  `out = H r + A`.

The equality factor `e` of round `i` is the `E` cell `eb + es·i` (the GKR point's coordinates).

Theorems: `lawP3`, `lawP4`, `lawQ3`, `lawQ5` (one iteration), `scRun_cells` (the run: claims and
challenges by round), and **`scRun_eq`** (= `F`'s `sumcheck` final claim and challenges, when the
`K` cells hold the stream's lanes from an entry boundary).
-/

set_option autoImplicit false

namespace Lvm.Loop.Build.QB

open Lvm.Loop

section
variable {c : Ctx} {M : Mem}

end

section
variable {c : Ctx} {M : Mem}

end

end Lvm.Loop.Build.QB
end
-- ===== end of `LvmQBusRound` =====

-- ===== merged from `LvmQBusCount` (GOLF module merge: `LvmQBusCount.lean` is now a stub importing `LvmQAsmArith2Bus`) =====
section
-- New for lvm (WP-11b-QA2, H2): `countRoot ≠ 0` without an inverse operation. Searched leanerVM
-- `Protocol/Bus.lean` (`prod_countLeaves_ne_zero_iff`: the leaves' side, not the root check) and
-- FR (no nonzero gadget); the norm argument `x^(|E|−1) = 1` is Mathlib's
-- `FiniteField.pow_card_sub_one_eq_one` with `Lvm.FE.card_FE`.

/-!
# The count root is not zero (`F`: `require (countRoot != 0)`)

LoopIR has no inverse. In `E = GF(2^192)`, `x^(2^192 − 1)` is `1` for `x ≠ 0` and `0` for `x = 0`,
so `x ≠ 0` iff `x^(2^193 − 2) = (x^(2^192−1))² = 1`. The gadget `countNZ`:

* two copies (`s₋₁ = x`, `P₋₁ = 1`), the cells the first iteration's `prev` reads;
* `192 = 128 + 64` iterations of the template `s = prev(s)·prev(s) + z`, `P = prev(P)·s + z`
  (two loops of one template, contiguous: `runLoops … [7, 6]`), so `s_i = x^(2^(i+1))` and
  `P_i = x^(2^(i+2) − 2)`;
* `t = P₁₉₁ + 1` and `assert0 t gate`.

388 rows: 384 `E·E+E` (16 words), 3 `E` `lin` (12), one `assert0` (6): 6,186 words.

Theorems: `countNZ_P` (the last product cell is `x^(2^193 − 2)`), `pow_norm_eq_one_iff`, and
**`countNZ_spec`**: with the gate on, the assertion holds iff `F`'s `countRoot != 0` passes.
-/

set_option autoImplicit false

namespace Lvm.Loop.Build.QB

open Lvm.Loop

section
variable {c : Ctx} {M : Mem}

end

end Lvm.Loop.Build.QB
end
-- ===== end of `LvmQBusCount` =====

/-!
# Phase 2: the bus GKR (`busPh`)

* **`F` from a position** (`busPh_run`): `gkrLayers d` is the step list `gkrSteps d` (`1` first when
  `d` is odd, then steps of `2`; `gkrLayers_eq`); one step from position `Q` (`gkrStep_run`): the
  combiner at `Q + 40`, an equality-mode sumcheck from the entry boundary `Q + 72`, the children,
  the check, the next challenges.
* **The gadget** `busG`: the challenges `α`, `β` (loads), the two root scalars, `countNZ` on the
  count root, one step gadget `stepG` per GKR step (combiner load, `hornerG` claim, QA2's
  equality-mode rounds `scRunQ3`/`scRunQ5` with the point as two affine pieces `PD`: the step's
  new challenges (consecutive loads) and the previous sumcheck's challenge cells, the children's
  loads, `gkrFinals`), then the leaf-decomposition scalar, asserted zero.
* **`busG_replays`**: `Replays … (busPh p) (busG …)`: wherever the gadget's rows hold and assert
  (gate on), `F` keeps `ok`, ends at `busEnd`, and its outputs are the output cells' values, with
  `leafdec = [0]` and three tree values (so `busFinalR`'s flag holds).
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build DM

section
variable {c : Ctx} {M : Mem}

end

section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}

end

/-! ## The GKR point as cells -/

/-- **A GKR point as cells**: `ny` consecutive cells from `yb` (a step's new challenges), then `nx`
cells at stride `L` from `xb` (the step's sumcheck challenge cells). -/
structure PD where
  /-- The first new challenge's cell. -/
  yb : Nat
  /-- The new challenges. -/
  ny : Nat
  /-- The first sumcheck challenge's cell. -/
  xb : Nat
  /-- The sumcheck challenges' stride. -/
  L : Nat
  /-- The sumcheck challenges. -/
  nx : Nat

namespace PD

variable (d : PD)

end PD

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

section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}

end

section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}

end

end Lvm.Har
