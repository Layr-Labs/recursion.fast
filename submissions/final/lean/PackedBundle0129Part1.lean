import PackedBundle0105Part1
import LvmQSigDefs
import PackedBundle0128
import PackedBundle0090Part2
import PackedBundle0113
import PackedBundle0121

section ScopeLvmQAsmBorrow
-- New for lvm2 (T-Q, S2 assembly): the borrow chain for `m = n' − 1`'s bits (HAR-RC's `borrow`, moved
-- unchanged from `LvmQAsmArith2Claim` so that phases 4–5 (`LvmQAsmArith2P47`) can use it for the wire).



-- (GOLF2: 3 declarations that `certified` does not use moved verbatim to `LvmQAsmArith2Off`, outside its import closure.)

/-!
# The bits of `n' − 1` (`borrow`)

`borrow nb o n`: the bits `0 … n − 1` of `N − 1` from the bits of `N` at `K` cells `nb + j` (`d_j = b_j + c_j`,
`c_{j+1} = c_j·b_j + c_j`, `c_0 = 1`); **`borrow_vs`**: `vs M cells = (range n).map (bitE (N − 1))`.
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Loop.QRing Lvm.Q1 Lvm.QSig Lvm.Bits

variable {c : Ctx} {M : Mem}

/-! ## The bits of `n − 1` -/

theorem mod_two_pow_succ_eq_zero (n j : Nat) :
    n % 2 ^ (j + 1) = 0 ↔ (n % 2 ^ j = 0 ∧ n.testBit j = false) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have hP : 0 < 2 ^ j := Nat.two_pow_pos j
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with h | h <;> rw [h] <;> simp

theorem testBit_pred (n j : Nat) (hn : 1 ≤ n) :
    (n - 1).testBit j = (n.testBit j ^^ decide (n % 2 ^ j = 0)) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hP : 0 < 2 ^ j := Nat.two_pow_pos j
  have hdm := Nat.div_add_mod n (2 ^ j)
  have hr := Nat.mod_lt n hP
  generalize n / 2 ^ j = q at hdm
  generalize n % 2 ^ j = r at hdm hr ⊢
  subst hdm
  by_cases h0 : r = 0
  · subst h0
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; simp at hn
      · (clear * - h; omega)⟩
    have e : 2 ^ j * (q' + 1) + 0 - 1 = 2 ^ j * q' + (2 ^ j - 1) := by
      rw [Nat.mul_succ]; (clear * - hP; omega)
    rw [e, Nat.mul_add_div hP, Nat.div_eq_of_lt (by (clear * - hP; omega)), Nat.add_zero]
    rcases Nat.mod_two_eq_zero_or_one q' with h | h <;> simp [h, Nat.add_mod]
  · have e : 2 ^ j * q + r - 1 = 2 ^ j * q + (r - 1) := by (clear * - hn h0; omega)
    rw [e, Nat.mul_add_div hP, Nat.div_eq_of_lt (by (clear * - hr; omega)), Nat.add_zero]
    simp [h0]

/-- The value of bit `j` of `N` (`0`/`1`). -/
def bitE (N j : Nat) : FE := if N.testBit j then 1 else 0

/-- The borrow of `N − 1` into bit `j`: `1` iff bits `0 … j − 1` of `N` are zero. -/
def carryE (N j : Nat) : FE := if N % 2 ^ j = 0 then 1 else 0

theorem fe_two : (1 : FE) + 1 = 0 := CharTwo.add_self_eq_zero 1

theorem carry_succ (N j : Nat) : carryE N (j + 1) = carryE N j * bitE N j + carryE N j := by
  simp only [carryE, bitE]
  by_cases h1 : N % 2 ^ j = 0 <;> by_cases h2 : N.testBit j = true <;>
    simp [h1, h2, mod_two_pow_succ_eq_zero, fe_two]

theorem pred_bit (N j : Nat) (hN : 1 ≤ N) : bitE (N - 1) j = bitE N j + carryE N j := by
  simp only [bitE, carryE, testBit_pred N j hN]
  by_cases h1 : N % 2 ^ j = 0 <;> by_cases h2 : N.testBit j = true <;> simp [h1, h2, fe_two]

/-- The bits `j, j + 1, …` (`k` of them) of `N − 1` from the bits of `N` at `K` cells `nb + j` and the
borrow `cy` into bit `j`. -/
def borrowGo (nb : Nat) : Nat → Nat → Cell → BM (List Cell)
  | _, 0, _ => pure []
  | j, k + 1, cy => do
    let d ← add (kc (nb + j)) cy
    let cy' ← mad cy (kc (nb + j)) cy
    let ds ← borrowGo nb (j + 1) k cy'
    pure (d :: ds)

/-- **The bits `0 … n − 1` of `N − 1`** (`K` cells) from the bits of `N` at `K` cells `nb + j`. -/
def borrow (nb o n : Nat) : BM (List Cell) :=
  match n with
  | 0 => pure []
  | k + 1 => do
    let d0 ← add (kc nb) (ec o)
    let ds ← borrowGo nb 1 k d0
    pure (d0 :: ds)

theorem mad_out (a b d : Cell) (p : Ptr) :
    (mad a b d p).1 = ⟨jn (jn a.ty b.ty) d.ty, p.at (jn (jn a.ty b.ty) d.ty)⟩ := rfl

theorem add_val {a b : Cell} {p : Ptr} (h : SegsHold c M p (add a b p).2) :
    (add a b p).1.val M = a.val M + b.val M := by
  have := lin_spec h
  rw [ofK_one, one_mul, ofK_zero, add_zero] at this
  exact this

theorem addK_val {a : Cell} {k' : FK} {p : Ptr} (h : SegsHold c M p (addK a k' p).2) :
    (addK a k' p).1.val M = a.val M + FE.ofK k' := by
  have := lin_spec h
  rw [ofK_zero, zero_mul, add_zero] at this
  exact this

theorem mad_val {a b d : Cell} {p : Ptr} (h : SegsHold c M p (mad a b d p).2) :
    (mad a b d p).1.val M = a.val M * b.val M + d.val M := mulAdd_spec h

/-- `selectorPoint` is the list of bits. -/
theorem selectorPoint_bits (N n : Nat) : selectorPoint N n = (List.range n).map (bitE N) := by
  simp only [selectorPoint]
  refine List.map_congr_left fun b _ => ?_
  unfold bitE
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (N >>> b) with h | h <;> simp [h] <;> rfl

end Lvm.Har

end ScopeLvmQAsmBorrow

section ScopeLvmQAcc
-- New for lvm (AC-Q): the gadget Q_acc (BLUEPRINT §12.5, A23) and what its rows and assertions give.





-- (GOLF2: 9 declarations that `certified` does not use moved verbatim to `LvmQAccSoundOff`, outside its import closure.)

-- ===== merged from `LvmQAccHdr` (GOLF module merge: `LvmQAccHdr.lean` is now a stub importing `LvmQAcc`) =====
section
-- New for lvm (AC-Q): the child's `PUB` lanes (`Pub.hdrLanes` of `pubOf`, A23) as stream lanes, and
-- phase 3b (`accFold`, AC-V) as a function of the reader position. Searched: LvmNodeSoundIn's
-- `hdrLanes`/`pub_cells` (the parent's header from bytes, not `pubOf`), HAR's `*_run` lemmas (other phases).

/-!
# The child's header and phase 3b

* **`pubOf_hdrLanes`**: `(pubOf vk c Σ).hdrLanes` lane `i < 747` is `Σ`'s lane `11 + i` (the header
  from byte 8 is in the seed query), except the key lanes `1 … 4`, which are `digestLanes vk`.
* **`pubEval_child`**: hence `pubEval` of the child's `PUB` lanes is `qpub`'s sum on streamed cells.
* **`accFold_run`**: phase 3b from position `P`: `κ` at `P + 40 + 72 i`, `h` at `P + 72 dk + 40 + 24 j`,
  `t` after them, the zero scalar in the next entry; the four checks; the position after.
-/

set_option autoImplicit false

namespace Lvm.QAcc

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1 DM

/-! ## The child's `PUB` lanes -/

/-- The child's `PUB` lane `i` from its stream and `V`'s key argument. -/
def hdrLaneS (vk : Vector UInt8 32) (sig : ByteArray) (i : Nat) : FK :=
  if 1 ≤ i ∧ i < 5 then (digestLanes vk).getD (i - 1) 0 else kAt sig (8 * (11 + i))

theorem list_eq_range_getD (l : List FK) : l = (List.range l.length).map fun i => l.getD i 0 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, h1]

theorem map_range_add (f : Nat → FK) (a b : Nat) :
    (List.range (a + b)).map f = (List.range a).map f ++ (List.range b).map fun i => f (a + i) := by
  rw [List.range_add, List.map_append, List.map_map]; rfl

/-! ## Phase 3b as a function of the position -/

end Lvm.QAcc
end
-- ===== end of `LvmQAccHdr` =====

/-!
# Q_acc

Inputs (`AccIn`): the lane `L` of phase 3b's start position in the child's stream (`P = 8 L`: the
evaluations item is still pending there), the table gadget's cells (the table point `rc`, `PUB`'s
point `ppt` and value-column evaluation `pv`, the `fixCols` evaluations `fx`, all of the child),
the current proof's `PUB` cells from `pb` (lane 0 = the node flag `b`, the gate; lanes `1 … 4` = `vk`;
lanes `615 …` = `acc_in`). The child's `κ'`, `h'`, `t'`, zero scalar and header lanes are stream loads.

**`qacc A`**: (4) `pv = Σ_i eq(ppt, i)·L'_i` over the child's `PUB` lanes; (1) `y' = Σ_k eq(κ', k)·fx_k`;
(2) `h'₀ = acc_in'.y`, `Σ_j h'_j = y'`; `h'(t')` by Horner; the line point `acc_in'.pt_i + t'(acc_in'.pt_i
+ b_i)` with `b = rc ++ κ'`; (3) both equal to the current `acc_in` (`PUB`), the zero scalar is `0`.
Every assertion is gated by `b`. Nothing evaluates a fixed column.

**`qacc_facts`**: with the gate on and the stream bound, the six equations (`AccFacts`).
-/

set_option autoImplicit false

namespace Lvm.QAcc

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1

/-- Q_acc's inputs. -/
structure AccIn where
  /-- The lane of phase 3b's start position (`P = 8 L`). -/
  L : Nat
  /-- The batching challenges `κ'` (`Params.accLog`). -/
  dk : Nat
  /-- The low coordinates of `κ'`'s split `eq` table (`la ≤ dk`). -/
  la : Nat
  /-- `PUB`'s log-height (its point's coordinates). -/
  τp : Nat
  /-- The current proof's `PUB` cell `0`. -/
  pb : Nat
  /-- The child's table point (`tablePoint`'s cells). -/
  rc : List Cell
  /-- The child's `PUB` table point. -/
  ppt : List Cell
  /-- The child's `PUB` value-column evaluation. -/
  pv : Cell
  /-- The child's `fixCols` evaluations, in `fixSent`'s order. -/
  fx : List Cell

namespace AccIn

variable (A : AccIn)

/-- `κ'_i`'s lane (answer of entry `i` from `P`). -/
def kap (i : Nat) : Nat := A.L + 5 + 9 * i
/-- The lane of `h'`'s position. -/
def h0 : Nat := A.L + 9 * A.dk
/-- `h'_j`'s lane. -/
def hL (j : Nat) : Nat := A.h0 + 5 + 3 * j
/-- `t'`'s lane. -/
def tL : Nat := A.h0 + 3 * (accVars + 1) + 5
/-- The lane of the zero scalar's position (phase 4's start is `8 z0 + 24`). -/
def z0 : Nat := A.h0 + 3 * (accVars + 1) + 9
/-- The zero scalar's lane. -/
def zL : Nat := A.z0 + 5
/-- The line's coordinate `b_i` (`rc`, then `κ'` from `kb`). -/
def bC (kb i : Nat) : Cell := (A.rc ++ (List.range A.dk).map fun j => ec (kb + j)).getD i (ec 0)
/-- `PUB`'s point as a function. -/
def pp (i : Nat) : Cell := A.ppt.getD i (ec 0)

end AccIn

/-- The child's `acc_in'` scalar `j` (stream lanes from `11 + 615`). -/
def accLane (j : Nat) : Nat := 626 + 3 * j

/-- **Q_acc** (BLUEPRINT §12.5). -/
def qacc (A : AccIn) : BM Unit := do
  let g := kc A.pb
  let zo ← consts A.pb
  let kb ← ldEsB ((List.range A.dk).map A.kap)
  let sP ← qpub A.pp zo.1 zo.2 A.τp 11 (A.pb + 1) pubLanes
  assertEqE A.pv sP g
  let y ← qyown kb A.la A.dk zo.1 zo.2 A.fx
  let hb ← ldEsB ((List.range (accVars + 1)).map A.hL)
  let ab ← ldEsB ((List.range (accVars + 1)).map accLane)
  assertEqE (ec hb) (ec (ab + accVars)) g
  let sh ← macChain ((List.range (accVars + 1)).map fun j => (zo.2, ec (hb + j))) zo.1
  assertEqE sh y g
  let t ← ldE A.tL
  let hv ← horner ((List.range (accVars + 1)).map fun j => ec (hb + j)) t zo.1
  let pts ← linePts ((List.range accVars).map fun i => (ec (ab + i), A.bC kb i)) t
  let pc ← ldEsB ((List.range (accVars + 1)).map fun j => A.pb + 615 + 3 * j)
  let _ ← assertEqs ((List.range accVars).map fun i => (pts.getD i default, ec (pc + i))) g
  assertEqE hv (ec (pc + accVars)) g
  let zz ← ldE A.zL
  assert0 zz g

end Lvm.QAcc

end ScopeLvmQAcc
