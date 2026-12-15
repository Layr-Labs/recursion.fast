-- Unpacked multi-segment (D = 4, S = 6, slotBits = 8, packBits = 0) Keccak reduction head (`kHead6Multi`)
-- in the doom calculus. Start group `G(4) D(8)` (3 segment + 3 x + 3 y coords = 9), unified middle+output
-- scalar `c_tot` (`J_0: 8 -> 7`), 4 unpacked 9-round `(z, y)` layers (Layer 0 Gruen + Layers 1–3 `080`).
import Lvm6KMultiLayerB
import Lvm6KHead

set_option autoImplicit false

namespace Lvm6.KBB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Multi-segment start mismatch table (`6 × 5 × 5` active in a `2^9` cube, 7/8 rows) -/

section StartB

variable {F : Type} [Field F] [Algebra K F] [CharP F 2] (h : ℕ)

/-- Segment 5's 4-round output matches the claimed output lanes at `inst` over the 7/8 active rows. -/
def outClaimsTrueMidB (I : ℕ → ℕ → KeccakState) (inst output : List F) : Prop :=
  ∀ l < 25, stepMleK7 h inst (fun x ↦ laneWord (segStateB I 5 4 x) l) = output.getD l 0

/-- Each segment `m < 5`'s 4-round output agrees with segment `m + 1`'s committed input at `inst` (7/8 rows). -/
def midAgreeB (I : ℕ → ℕ → KeccakState) (inst : List F) : Prop :=
  ∀ m < 5, ∀ l < 25, stepMleK7 h inst (fun x ↦ laneWord (segStateB I m 4 x) l) =
    stepMleK7 h inst (fun x ↦ laneWord (I (m + 1) x) l)

/-- `committed` equals the unified segment-and-`(r_x, r_y)`-weighted sum of committed middle states
`I 1 .. I 5` and the segment-5 output lanes `output` (`(v, c_st) -> c_tot`, 7/8 active rows). -/
def OpenTrueB (I : ℕ → ℕ → KeccakState) (inst segment rx ry output : List F) (committed : F) : Prop :=
  committed = (∑ m ∈ range 5, eqAtF segment m *
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        stepMleK7 h inst (fun x ↦ laneWord (I (m + 1) x) l)) +
    eqAtF segment 5 * ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) * output.getD l 0

/-- The 150 segment-output mismatches, indexed by `u = m + 8 * (x + 8 * y)` (`m < 6, x < 5, y < 5`)
in `2^9 = 512` (lane `l = x + 5 * y`, 7/8 active rows). -/
def startDeltaB (I : ℕ → ℕ → KeccakState) (inst output : List F) (u : ℕ) : F :=
  if u % 8 < 6 ∧ (u / 8) % 8 < 5 ∧ u / 64 < 5 then
    stepMleK7 h inst (fun w ↦ laneWord (segStateB I (u % 8) 4 w) ((u / 8) % 8 + 5 * (u / 64))) +
      (if u % 8 = 5 then output.getD ((u / 8) % 8 + 5 * (u / 64)) 0
        else stepMleK7 h inst (fun w ↦ laneWord (I (u % 8 + 1) w) ((u / 8) % 8 + 5 * (u / 64))))
  else 0

theorem claims_of_zeroOnB (I : ℕ → ℕ → KeccakState) (inst output : List F)
    (hz : ZeroOnF (startDeltaB h I inst output) [] 9) :
    outClaimsTrueMidB h I inst output ∧ midAgreeB h I inst := by
  rw [zeroOnF_nil] at hz
  refine ⟨fun l hl ↦ ?_, fun m hm l hl ↦ ?_⟩
  · have := hz (5 + 8 * (l % 5 + 8 * (l / 5))) (by omega)
    have e1 : (5 + 8 * (l % 5 + 8 * (l / 5))) % 8 = 5 := by omega
    have e2 : ((5 + 8 * (l % 5 + 8 * (l / 5))) / 8) % 8 = l % 5 := by omega
    have e3 : (5 + 8 * (l % 5 + 8 * (l / 5))) / 64 = l / 5 := by omega
    have el : l % 5 + 5 * (l / 5) = l := by omega
    rw [startDeltaB, e1, e2, e3, el, ite_eq_left (by omega), ite_eq_left rfl] at this
    exact addF_eq_zero_iff.1 this
  · have := hz (m + 8 * (l % 5 + 8 * (l / 5))) (by omega)
    have e1 : (m + 8 * (l % 5 + 8 * (l / 5))) % 8 = m := by omega
    have e2 : ((m + 8 * (l % 5 + 8 * (l / 5))) / 8) % 8 = l % 5 := by omega
    have e3 : (m + 8 * (l % 5 + 8 * (l / 5))) / 64 = l / 5 := by omega
    have el : l % 5 + 5 * (l / 5) = l := by omega
    rw [startDeltaB, e1, e2, e3, el, ite_eq_left (by omega), ite_eq_right (by omega)] at this
    exact addF_eq_zero_iff.1 this

theorem zeroOn_of_firstB (hh : 3 ≤ h) (I : ℕ → ℕ → KeccakState) {inst segment rx ry output : List F}
    (hi : inst.length = h) (hs : segment.length = 3) (hrx : rx.length = 3) (hry : ry.length = 3)
    (committed : F) (hopen : OpenTrueB h I inst segment rx ry output committed)
    (htrue : ClaimTrueB (statesOfB I 0) h (firstClaimB inst segment rx ry committed)) :
    ZeroOnF (startDeltaB h I inst output) (segment ++ rx ++ ry) 9 := by
  rw [zeroOnF_full _ (by simp [hs, hrx, hry])]
  rw [ClaimTrueB, firstClaimB_sum h hh I hi committed] at htrue
  change committed = _ at htrue
  rw [OpenTrueB] at hopen
  have hsplit : ∑ w ∈ range (2 ^ 9), eqAtF (segment ++ rx ++ ry) w *
        startDeltaB h I inst output w =
      ∑ m ∈ range 8, eqAtF segment m *
        ∑ y ∈ range 8, eqAtF ry y *
          ∑ x ∈ range 8, eqAtF rx x *
            startDeltaB h I inst output (m + 8 * (x + 8 * y)) := by
    rw [show 2 ^ 9 = 8 * 64 from rfl, sum_range_mulK 8 64]
    have h64 : ∀ y ∈ range 8, ∑ v ∈ range 64,
        eqAtF (segment ++ rx ++ ry) (64 * y + v) * startDeltaB h I inst output (64 * y + v) =
        eqAtF ry y * ∑ x ∈ range 8, eqAtF rx x * ∑ m ∈ range 8,
          eqAtF segment m * startDeltaB h I inst output (m + 8 * (x + 8 * y)) := by
      intro y hy
      have hy' := Finset.mem_range.1 hy
      rw [show (64 : ℕ) = 8 * 8 from rfl, sum_range_mulK 8 8, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := Finset.mem_range.1 hx
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.1 hm
      have hw : 64 * y + (8 * x + m) = m + 8 * (x + 8 * y) := by omega
      rw [hw, List.append_assoc, eqAtF_append, hs, eqAtF_mod segment, hs,
          show (2 : ℕ) ^ 3 = 8 from rfl,
          show (m + 8 * (x + 8 * y)) % 8 = m by omega,
          show (m + 8 * (x + 8 * y)) / 8 = x + 8 * y by omega,
          eqAtF_append, hrx, eqAtF_mod rx, hrx,
          show (2 : ℕ) ^ 3 = 8 from rfl,
          show (x + 8 * y) % 8 = x by omega, show (x + 8 * y) / 8 = y by omega]
      ring
    rw [Finset.sum_congr rfl h64]
    have hcomm1 : (∑ y ∈ range 8, eqAtF ry y * ∑ x ∈ range 8, eqAtF rx x *
        ∑ m ∈ range 8, eqAtF segment m * startDeltaB h I inst output (m + 8 * (x + 8 * y))) =
        ∑ y ∈ range 8, ∑ x ∈ range 8, ∑ m ∈ range 8,
          eqAtF segment m * (eqAtF ry y * (eqAtF rx x * startDeltaB h I inst output (m + 8 * (x + 8 * y)))) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcomm1]
    trans (∑ y ∈ range 8, ∑ m ∈ range 8, ∑ x ∈ range 8,
        eqAtF segment m * (eqAtF ry y * (eqAtF rx x * startDeltaB h I inst output (m + 8 * (x + 8 * y)))))
    · refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hzeroM : ∑ m ∈ range 2, eqAtF segment (6 + m) *
      ∑ y ∈ range 8, eqAtF ry y * ∑ x ∈ range 8, eqAtF rx x *
        startDeltaB h I inst output ((6 + m) + 8 * (x + 8 * y)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm' := Finset.mem_range.1 hm
    have hinner : ∑ y ∈ range 8, eqAtF ry y * ∑ x ∈ range 8, eqAtF rx x *
        startDeltaB h I inst output ((6 + m) + 8 * (x + 8 * y)) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by
        rw [Finset.sum_eq_zero (fun x _ ↦ by
          rw [startDeltaB, ite_eq_right (by omega), mul_zero]), mul_zero]
    rw [hinner, mul_zero]
  have hxy : ∀ m < 6,
      ∑ y ∈ range 8, eqAtF ry y * ∑ x ∈ range 8, eqAtF rx x *
        startDeltaB h I inst output (m + 8 * (x + 8 * y)) =
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        startDeltaB h I inst output (m + 8 * (l % 5 + 8 * (l / 5))) := by
    intro m hm
    rw [show (8 : ℕ) = 5 + 3 from rfl, Finset.sum_range_add]
    have hy0 : ∑ y ∈ range 3, eqAtF ry (5 + y) * ∑ x ∈ range (5 + 3), eqAtF rx x *
        startDeltaB h I inst output (m + 8 * (x + 8 * (5 + y))) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hx0 : ∑ x ∈ range (5 + 3), eqAtF rx x *
          startDeltaB h I inst output (m + 8 * (x + 8 * (5 + y))) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx' := Finset.mem_range.1 hx
          rw [startDeltaB, ite_eq_right (by omega), mul_zero]
      rw [hx0, mul_zero]
    rw [hy0, add_zero, show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' := Finset.mem_range.1 hy
    rw [Finset.sum_range_add]
    have hx0 : ∑ x ∈ range 3, eqAtF rx (5 + x) *
        startDeltaB h I inst output (m + 8 * (5 + x + 8 * y)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx' := Finset.mem_range.1 hx
        rw [startDeltaB, ite_eq_right (by omega), mul_zero]
    rw [hx0, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [show (5 * y + x) % 5 = x by omega, show (5 * y + x) / 5 = y by omega]
    ring
  have hm_lt : ∀ m < 5,
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        startDeltaB h I inst output (m + 8 * (l % 5 + 8 * (l / 5))) =
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        stepMleK7 h inst (fun w ↦ laneWord (segStateB I m 4 w) l) +
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        stepMleK7 h inst (fun w ↦ laneWord (I (m + 1) w) l) := by
    intro m hm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDeltaB,
        show (m + 8 * (l % 5 + 8 * (l / 5))) % 8 = m by omega,
        show ((m + 8 * (l % 5 + 8 * (l / 5))) / 8) % 8 = l % 5 by omega,
        show (m + 8 * (l % 5 + 8 * (l / 5))) / 64 = l / 5 by omega,
        show l % 5 + 5 * (l / 5) = l by omega,
        ite_eq_left (by omega), ite_eq_right (by omega), mul_add]
  have hm5 :
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        startDeltaB h I inst output (5 + 8 * (l % 5 + 8 * (l / 5))) =
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        stepMleK7 h inst (fun w ↦ laneWord (segStateB I 5 4 w) l) +
      ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) * output.getD l 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDeltaB,
        show (5 + 8 * (l % 5 + 8 * (l / 5))) % 8 = 5 by omega,
        show ((5 + 8 * (l % 5 + 8 * (l / 5))) / 8) % 8 = l % 5 by omega,
        show (5 + 8 * (l % 5 + 8 * (l / 5))) / 64 = l / 5 by omega,
        show l % 5 + 5 * (l / 5) = l by omega,
        ite_eq_left (by omega), ite_eq_left rfl, mul_add]
  have hsum6 : ∑ m ∈ range 6, eqAtF segment m *
        ∑ y ∈ range 8, eqAtF ry y * ∑ x ∈ range 8, eqAtF rx x *
          startDeltaB h I inst output (m + 8 * (x + 8 * y)) =
      ∑ m ∈ range 6, eqAtF segment m *
        ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          startDeltaB h I inst output (m + 8 * (l % 5 + 8 * (l / 5))) :=
    Finset.sum_congr rfl fun m hm ↦ congrArg (eqAtF segment m * ·) (hxy m (Finset.mem_range.1 hm))
  have hsum5 : ∑ m ∈ range 5, eqAtF segment m *
        ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          startDeltaB h I inst output (m + 8 * (l % 5 + 8 * (l / 5))) =
      (∑ m ∈ range 5, eqAtF segment m *
        ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          stepMleK7 h inst (fun w ↦ laneWord (segStateB I m 4 w) l)) +
      (∑ m ∈ range 5, eqAtF segment m *
        ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
          stepMleK7 h inst (fun w ↦ laneWord (I (m + 1) w) l)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hm_lt m (Finset.mem_range.1 hm), mul_add]
  rw [hsplit, show (8 : ℕ) = 6 + 2 by rfl, Finset.sum_range_add, hzeroM, add_zero,
    hsum6, Finset.sum_range_succ (n := 5), hsum5, hm5]
  rw [Finset.sum_range_succ (n := 5)] at htrue
  linear_combination (-1 : F) * htrue + (-1 : F) * hopen +
    (CharTwo.two_eq_zero (R := F)) * committed

end StartB

/-! ## The 8-slot-bit unified middle+output opening (`25 ≤ o < 175`) -/

/-- Closed-form unified middle+output weight at slot point `ϱ` for `rxy = r_x ‖ r_y` (length 6):
`Σ_{m < 6} eq(rseg, m) · Σ_{l < 25} eq(ϱ, 25*(m+1) + l) · eq(r_x, l%5) · eq(r_y, l/5)`. -/
def midWtB (rseg rxy ϱ : List E2) : E2 :=
  ∑ m ∈ range 6, eqAtF rseg m *
    ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * (eqAtF (rxy.take 3) (l % 5) * eqAtF (rxy.drop 3) (l / 5))

/-! ## The unified middle+output claim (`c_tot`, no `v` read, 7/8 rows) -/

/-- The unified committed middle states + output `Y` weighted sum at `inst` (7/8 active rows, what `c_tot` claims). -/
def MidSumB (h : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K) (inst rseg rx ry : List E2) : E2 :=
  (∑ m ∈ range 5, eqAtF rseg m * ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
    stepMleK7 h inst (fun x ↦ col (x + 2 ^ h * (25 * (m + 1) + l)))) +
    eqAtF rseg 5 * ∑ l ∈ range 25, (eqAtF rx (l % 5) * eqAtF ry (l / 5)) * stepMleK7 h inst (Y l)

/-! ## The unpacked multi-segment head program and doom-calculus spec -/

/-- Unpacked multi-segment (`D = 4, S = 6`) reduction head: `c_tot` (`E(1)`), 4 unpacked 9-round layers
(Layer 0 Gruen + Layers 1–3 `080`), with `sl = r_seg (3) ‖ r_x (3) ‖ r_y (3)`. -/
def kHead6Multi (h : ℕ) (inst sl : List E2) : VerifierProgram HeadOut :=
  let rx := (sl.drop 3).take 3
  let ry := sl.drop 6
  e2Read >>= fun ctot ↦
  layers6Multi h rx ry (firstClaimB inst (sl.take 3) rx ry ctot) >>= fun claim ↦
  pure ⟨sl, ctot, claim, [], ctot⟩

def kHead6MultiFlat (h : ℕ) (inst sl : List E2) : VerifierProgram HeadOut :=
  let rx := (sl.drop 3).take 3
  let ry := sl.drop 6
  VerifierProgram.readScalar >>= fun c ↦
  layers6Multi h rx ry (firstClaimB inst (sl.take 3) rx ry (e2OfE c)) >>= fun claim ↦
  pure ⟨sl, e2OfE c, claim, [], e2OfE c⟩

theorem kHead6Multi_flat (h : ℕ) (inst sl : List E2) :
    kHead6Multi h inst sl = kHead6MultiFlat h inst sl := rfl

variable {β : Type} {C : List Ev → Set β} [Finite β]

abbrev HeadPostB (h : ℕ) (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop)
    (inst : List E2) (out : HeadOut) (hist : List Ev) : Prop :=
  out.sl.length = 9 ∧ ClaimShapeB h out.claim ∧
    Doomed C (fun q ↦ ClaimTrueB (statesOfB (I q) 4) h out.claim ∧
      MidSumB h (col q) (Y q) inst (out.sl.take 3) ((out.sl.drop 3).take 3) (out.sl.drop 6) =
        out.cout ∧ R q) hist

/-- The segment and `(r_x, r_y)` point is supplied by the caller (`sl.length = 9`). -/
def HeadStartB (h : ℕ) (I : ℕ → ℕ → KeccakState) (inst sl output : List E2) : Prop :=
  ∃ c, ClaimTrueB (statesOfB I 0) h (firstClaimB inst (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) c) ∧
    OpenTrueB h I inst (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) output c

open Classical in
/-- Unpacked multi-segment head spec (`kHead6Multi`, `D = 4, S = 6`, unified `c_tot`, 9-round Layer-0 Gruen + `080`). -/
noncomputable def headSpecMulti (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) (ys : β → List E2)
    (h : ℕ) (hh : 3 ≤ h)
    (hI : ∀ q m, m < 5 → ∀ x, ∀ l < 25,
      laneWord (I q (m + 1) x) l = col q (x + 2 ^ h * (25 * (m + 1) + l)))
    {inst sl : List E2} (hY : ∀ q l, l < 25 → (ys q).getD l 0 = stepMleK7 h inst (Y q l))
    (hi : inst.length = h) (hsl : sl.length = 9) :
    Spec (kHead6Multi h inst sl)
      (Doomed C (fun q ↦ HeadStartB h (I q) inst sl (ys q) ∧ R q))
      (HeadPostB (C := C) h I col Y R inst) εS 0 0 :=
  Spec.congr (kHead6Multi_flat h inst sl).symm <|
    have hs : (sl.take 3).length = 3 := by simp [hsl]
    have hry : (sl.drop 6).length = 3 := by simp [hsl]
    ((doomRead (T := 0) hst (fun q ↦ HeadStartB h (I q) inst sl (ys q) ∧ R q) zero_le).mono
      (fun _ hd ↦ hd) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun c ↦
    ((layersSpecMulti (T := 0) hst hcard
        (fun q ↦ OpenTrueB h (I q) inst (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) (ys q) (e2OfE c) ∧ R q)
        I h hh ((sl.drop 3).take 3) (sl.drop 6) hry errG_c4B'
        (firstClaimB inst (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) (e2OfE c))
        (firstClaimB_shape (e2OfE c) hi hs) (by simp only [firstClaimB])).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hct, hop, hR⟩ ↦
        ⟨⟨e2OfE c, hct, hop⟩, hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun claim ↦
    if hc : ClaimShapeB h claim then
      (Spec.ret (Post := HeadPostB (C := C) h I col Y R inst)
          (⟨sl, e2OfE c, claim, [], e2OfE c⟩ : HeadOut)).mono
        (fun _ (hd : ClaimShapeB h claim ∧ Doomed C _ _) ↦ ⟨hsl, hc, Doomed.mono hd.2 fun q ⟨hct, hmid, hR⟩ ↦
          ⟨hct, by
            have hsum : ∀ m ∈ range 5, ∑ l ∈ range 25,
                (eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                  stepMleK7 h inst (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                ∑ l ∈ range 25, (eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                  stepMleK7 h inst (fun x ↦ laneWord (I q (m + 1) x) l) :=
              fun m hm ↦ Finset.sum_congr rfl fun l hl' ↦ by
                rw [show (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                  (fun x ↦ laneWord (I q (m + 1) x) l) from
                    funext fun x ↦ (hI q m (Finset.mem_range.1 hm) x l (Finset.mem_range.1 hl')).symm]
            have hsumY : ∑ l ∈ range 25,
                (eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) * stepMleK7 h inst (Y q l) =
                ∑ l ∈ range 25, (eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                  (ys q).getD l 0 :=
              Finset.sum_congr rfl fun l hl' ↦ by rw [hY q l (Finset.mem_range.1 hl')]
            dsimp only at hmid
            rw [OpenTrueB, ← hmid, MidSumB, hsumY]
            have hsum5 : (∑ m ∈ range 5, eqAtF (sl.take 3) m *
                ∑ l ∈ range 25, (eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                  stepMleK7 h inst (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l)))) =
                ∑ m ∈ range 5, eqAtF (sl.take 3) m *
                  ∑ l ∈ range 25, (eqAtF ((sl.drop 3).take 3) (l % 5) * eqAtF (sl.drop 6) (l / 5)) *
                    stepMleK7 h inst (fun x ↦ laneWord (I q (m + 1) x) l) :=
              Finset.sum_congr rfl fun m hm ↦ congrArg (eqAtF (sl.take 3) m * ·) (hsum m hm)
            rw [hsum5], hR⟩⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

end Lvm6.KBB
