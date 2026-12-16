-- Shape B typed claims on the B stack (`M = 22`, 43L `W = h42` `Subfield32` bit-plane superposition):
-- non-`W` region total (`regionTotalB`) + `W = h42` lifted slice claim (`sWOf`) sound for arbitrary stack `q`.
import Lvm6PhBTySpec
import Lvm6NodeBReloc
import Lvm6MultiaffPhases
import Lvm6KBridge

/-!
# Shape B's typed claims on the stack (`M = 22`, `43L` `W = h42`)

* `pW Ti s y`: the P17 stack word of region word `y` of source `s` (`com`/`ks`: `C_main`; `sflat`/`σ′`:
  the `C_rec` window at `recOff = 45·2^16`, `2^16` words).
* `wtB t n X`: copy `t`'s B-stack weight of P17 word `n` (via `vB`).
* **`regClaimB Ti s ry2 v`**, **`regionTotalB`**, **`claimsOnStackB Ti out := [regionTotalB Ti out.ry2 (sumF out.rv)]`**.
* **`liftWSlices`**, **`sWOf`**: lifts the 16 `Subfield32` bit-plane claims of `W = h42` into a 64-slice `SliceClaim`
  at `(r_y[0..16] ‖ bitsF 42 6)` with zero change to `Lvm6Ring`.
* **`ComRegOk`**, **`sW_holds_implies_plane`**, **`holds_regionTotalB_and_sW`**, **`isMA_regClaimB`**.
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open Lvm6.Ty (TInst6 regSumT regSumW zwE L6 toPair
  boolPt_eq_bitsF colOf regSumW_congr regSumW_mul sum_regSumW src?_mem kG_ofBF64)
open Lvm6.NodeB (vB viewB wViewB viewB_eq_vB_add_wViewB viewB_eq_vB_of_lt)
open Finset

/-! ## Words and weights -/

/-- The P17 stack word of region word `y` of source `s`. -/
def pW (Ti : TInst6) (s : YSrc) (y : ℕ) : ℕ :=
  match s with
  | .com => Ti.comW y
  | .ks => Ti.ksW y
  | .sflat => if Ti.sflatW y < 2 ^ 16 then Ty.recOff + Ti.sflatW y else 0
  | .sigma => if Ti.sigmaW y < 2 ^ 16 then Ty.recOff + Ti.sigmaW y else 0
  | _ => 0

/-- Copy `t`'s B-stack weight of P17 word `n` (direct `vB` relocation without `W = h42`). -/
def wtB (t n : ℕ) (X : List E2) : E2 := (vB t n).elim 0 fun i ↦ eqAtF X i

/-- **A region claim of shape B**: both copies, split by `t_y = ry2[21]`, at `r_y = ry2[0..21]`. -/
def regClaimB (Ti : TInst6) (s : YSrc) (ry2 : List E2) (v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦ ∑ t ∈ range 2, cB (ry2.getD yVars 0) t * regSumT Ti (· == s) (fun y ↦ wtB t (pW Ti s y) X)
    (ry2.take yVars), v)

/-- The single combined committed non-`W` region claim (`com + sflat + sigma + ks`). -/
def regionTotalB (Ti : TInst6) (ry2 : List E2) (v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦ (regClaimB Ti .com ry2 0).1 X + (regClaimB Ti .sflat ry2 0).1 X +
    (regClaimB Ti .sigma ry2 0).1 X + (regClaimB Ti .ks ry2 0).1 X, v)

def claimsOnStackB (Ti : TInst6) (out : OutB) : List Lvm6.StackClaim6 :=
  [regionTotalB Ti out.ry2 (sumF out.rv)]

/-! ## `W = h42` `Subfield32` slice lifting -/

/-- Lift 16 `Subfield32` bit-plane claims of `W = h42` into 64 standard-basis bit-slice claims. -/
def liftWSlices (ws : List E2) (k : Fin 64) : E2 :=
  ∑ i ∈ range 16, if (Lvm6.Subfield32.coordinates[i]!).testBit k.1 then ws.getD i 0 else 0

/-- **The `W = h42` 64-slice claim** at point `r_y[0..16] ‖ bitsF 42 6` (unconditionally length 22). -/
def sWOf (out : OutB) : Lvm6.SliceClaim :=
  ⟨List.ofFn (fun i : Fin 16 ↦ out.ry2.getD i.1 0) ++ bitsF 42 6, liftWSlices out.wSlices⟩

theorem sWOf_pt_length (out : OutB) : (sWOf out).pt.length = 22 := by
  simp [sWOf]

/-- Static `com` and `ks` region properties needed to decompose `viewB` into `vB + wViewB`. -/
structure ComRegOk (Ti : TInst6) : Prop where
  comFilter : Ti.lay.yregs.filter (fun r ↦ r.src == .com) = [⟨0, 20, .com⟩]
  comW_eq : ∀ y < 2 ^ 20, Ti.comW y = 3 * 2 ^ 20 + y
  ksW_lt : ∀ y, Ti.ksW y < 3 * 2 ^ 20
  /-- No `KS` word of the layout is a `Y` cell of a virtual row (`NodeB.yVirtW`): there the view is not one cell. -/
  ksW_nv : ∀ y, ¬ NodeB.yVirtW (Ti.ksW y)

/-! ## Linear algebra over `GF(2)` for `Subfield32.decode` -/

private def boolE (b : Bool) : E2 := if b then 1 else 0

private theorem boolE_xor (a b : Bool) : boolE (xor a b) = boolE a + boolE b := by
  cases a <;> cases b <;> simp [boolE, CharTwo.add_self_eq_zero]

private def lowBits (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => lowBits v n ^^^ (if v.testBit n then 2 ^ n else 0)

private theorem lowBits_testBit (v : ℕ) : ∀ (n i : ℕ), (lowBits v n).testBit i = (decide (i < n) && v.testBit i)
  | 0, i => by simp [lowBits]
  | n + 1, i => by
    simp only [lowBits, Nat.testBit_xor, lowBits_testBit v n i]
    by_cases h : v.testBit n = true
    · rw [if_pos h, Nat.testBit_two_pow]
      by_cases hi : i < n
      · have hne : n ≠ i := by omega
        have hlt : i < n + 1 := by omega
        simp [hi, hne, hlt]
      · by_cases heq : n = i
        · subst heq; simp [h]
        · have hlt : ¬ (i < n + 1) := by omega
          simp [hi, heq, hlt]
    · rw [if_neg h, Nat.zero_testBit, Bool.xor_false]
      by_cases hi : i < n
      · have hlt : i < n + 1 := by omega
        simp [hi, hlt]
      · by_cases heq : i = n
        · subst heq; simp [Bool.eq_false_iff.mpr h]
        · have hlt : ¬ (i < n + 1) := by omega
          simp [hi, hlt]

private theorem lowBits_eq {v n : ℕ} (hv : v < 2 ^ n) : lowBits v n = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lowBits_testBit]
  by_cases hi : i < n
  · simp [hi]
  · simp only [decide_eq_false hi, Bool.false_and]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))

private theorem decode_zero : Lvm6.Subfield32.decode 0 = 0 := by
  have h := Lvm6.Subfield32.change_xor Lvm6.Subfield32.gates.reverse 0 0
  rw [Nat.xor_self, Nat.xor_self] at h
  exact h

private theorem decode_lowBits_testBit (v j : ℕ) : ∀ n,
    boolE ((Lvm6.Subfield32.decode (lowBits v n)).testBit j) =
      ∑ k ∈ range n, boolE ((Lvm6.Subfield32.decode (2 ^ k)).testBit j) * boolE (v.testBit k)
  | 0 => by simp [lowBits, decode_zero, boolE]
  | n + 1 => by
    rw [lowBits, Lvm6.Subfield32.decode, Lvm6.Subfield32.change_xor, Nat.testBit_xor, boolE_xor,
      ← Lvm6.Subfield32.decode, ← Lvm6.Subfield32.decode, decode_lowBits_testBit v j n, Finset.sum_range_succ]
    congr 1
    cases h : v.testBit n <;> simp [boolE, decode_zero]

private theorem decode_testBit_eq_sum_E2 {v : ℕ} (hv : v < 2 ^ 64) (j : ℕ) :
    boolE ((Lvm6.Subfield32.decode v).testBit j) =
      ∑ k : Fin 64, boolE ((Lvm6.Subfield32.decode (2 ^ k.1)).testBit j) * boolE (v.testBit k.1) := by
  conv_lhs => rw [← lowBits_eq hv, decode_lowBits_testBit]
  exact (Fin.sum_univ_eq_sum_range (fun k => boolE ((Lvm6.Subfield32.decode (2 ^ k)).testBit j) * boolE (v.testBit k)) 64).symm

private theorem decode_coord_orthog {i j : ℕ} (hi : i < 16) :
    ∑ k : Fin 64, boolE ((Lvm6.Subfield32.decode (2 ^ k.1)).testBit j) *
        boolE ((Lvm6.Subfield32.coordinates[i]!).testBit k.1) =
      if i = j then 1 else 0 := by
  have hc : Lvm6.Subfield32.coordinates[i]! = Lvm6.Subfield32.encode (2 ^ i) :=
    (Lvm6.Subfield32.coordinates_exact ⟨i, by omega⟩).symm
  have hlt : Lvm6.Subfield32.encode (2 ^ i) < 2 ^ 64 :=
    Lvm6.Subfield32.encode_bounded (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [hc, ← decode_testBit_eq_sum_E2 hlt j, Lvm6.Subfield32.decode_encode, Nat.testBit_two_pow]
  simp [boolE]

private theorem sum_range_mul (a b : ℕ) (g : ℕ → E2) :
    ∑ y ∈ range (a * b), g y = ∑ h ∈ range a, ∑ u ∈ range b, g (h * b + u) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem list_sum_map_range (n : ℕ) (f : ℕ → E2) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ]

/-- **Soundness of `sWOf` for arbitrary stack `q`**: if the 64 lifted slice claims at `W = h42` hold, then each
decoded `Subfield32` bit plane `j < 16` evaluates to `out.wSlices[j]` at `r_y[0..16]`. -/
theorem sW_holds_implies_plane (out : OutB) (hry : 16 ≤ out.ry2.length) (q : Lvm6.Stack)
    (hsW : (sWOf out).Holds 22 q) {j : ℕ} (hj : j < 16) :
    ∑ u ∈ range (2 ^ 16), eqAtF (out.ry2.take 16) u * algebraMap K E2 (NodeB.wBit q j u) =
      out.wSlices.getD j 0 := by
  have hlen : (sWOf out).pt.length = 22 := sWOf_pt_length out
  have hpt16 : List.ofFn (fun i : Fin 16 ↦ out.ry2.getD i.1 0) = out.ry2.take 16 := by
    apply List.ext_getElem (by simp [hry])
    intro i hi _
    simp only [List.getElem_ofFn, List.getElem_take]
    exact List.getD_eq_getElem _ _ (by simp at hi; omega)
  have hslice : ∀ k : Fin 64,
      ∑ u ∈ range (2 ^ 16), eqAtF (out.ry2.take 16) u * Lvm6.bitE (q (42 * 2 ^ 16 + u)) k.1 =
        liftWSlices out.wSlices k := fun k ↦ by
    have hk := hsW k
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ Lvm6.eqPt (sWOf out).pt (Lvm6.boolPt 22 x) * Lvm6.bitE (q x) k.1)] at hk
    change ∑ x ∈ range (2 ^ 22), Lvm6.eqPt (sWOf out).pt (Lvm6.boolPt 22 x) * Lvm6.bitE (q x) k.1 =
      liftWSlices out.wSlices k at hk
    rw [← hk, show 2 ^ 22 = 2 ^ 6 * 2 ^ 16 by norm_num, sum_range_mul (2 ^ 6) (2 ^ 16)]
    symm
    rw [Finset.sum_eq_single 42]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu' : u < 2 ^ 16 := Finset.mem_range.mp hu
      have heq : Lvm6.eqPt (sWOf out).pt (Lvm6.boolPt 22 (42 * 2 ^ 16 + u)) = eqAtF (out.ry2.take 16) u := by
        rw [show (22 : ℕ) = (sWOf out).pt.length from hlen.symm, Lvm6.K.eqPt_boolPt]
        dsimp only [sWOf]
        rw [hpt16, eqAtF_append, eqAtF_mod (out.ry2.take 16), List.length_take, Nat.min_eq_left hry,
          show (42 * 2 ^ 16 + u) % 2 ^ 16 = u by omega,
          show (42 * 2 ^ 16 + u) / 2 ^ 16 = 42 by omega,
          eqAtF_bitsF_lt (by norm_num : 42 < 2 ^ 6) (by norm_num : 42 < 2 ^ 6)]
        simp only [↓reduceIte, mul_one]
      rw [heq]
    · intro h hh hne
      have hh' : h < 2 ^ 6 := Finset.mem_range.mp hh
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hu' : u < 2 ^ 16 := Finset.mem_range.mp hu
      have heq : Lvm6.eqPt (sWOf out).pt (Lvm6.boolPt 22 (h * 2 ^ 16 + u)) = 0 := by
        rw [show (22 : ℕ) = (sWOf out).pt.length from hlen.symm, Lvm6.K.eqPt_boolPt]
        dsimp only [sWOf]
        rw [hpt16, eqAtF_append, List.length_take, Nat.min_eq_left hry,
          show (h * 2 ^ 16 + u) / 2 ^ 16 = h by omega,
          eqAtF_bitsF_lt (by norm_num : 42 < 2 ^ 6) hh']
        have hne' : 42 ≠ h := Ne.symm hne
        simp only [hne, hne', ↓reduceIte, mul_zero]
      rw [heq, zero_mul]
    · intro h42; exact absurd (Finset.mem_range.mpr (by norm_num : 42 < 2 ^ 6)) h42
  have hwbit : ∀ u ∈ range (2 ^ 16),
      eqAtF (out.ry2.take 16) u * algebraMap K E2 (NodeB.wBit q j u) =
        ∑ k : Fin 64, boolE ((Lvm6.Subfield32.decode (2 ^ k.1)).testBit j) *
          (eqAtF (out.ry2.take 16) u * Lvm6.bitE (q (42 * 2 ^ 16 + u)) k.1) := fun u _ ↦ by
    have hmap : algebraMap K E2 (NodeB.wBit q j u) =
        boolE ((Lvm6.Subfield32.decode (K.lane (q (42 * 2 ^ 16 + u))).toNat).testBit j) := by
      unfold NodeB.wBit boolE
      split_ifs <;> simp
    have hlt : (K.lane (q (42 * 2 ^ 16 + u))).toNat < 2 ^ 64 := (K.lane (q (42 * 2 ^ 16 + u))).toBitVec.isLt
    rw [hmap, decode_testBit_eq_sum_E2 hlt j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold Lvm6.bitE boolE
    ring
  rw [Finset.sum_congr rfl hwbit, Finset.sum_comm]
  have h1 : ∑ k : Fin 64, ∑ u ∈ range (2 ^ 16),
        boolE ((Lvm6.Subfield32.decode (2 ^ k.1)).testBit j) *
          (eqAtF (out.ry2.take 16) u * Lvm6.bitE (q (42 * 2 ^ 16 + u)) k.1) =
      ∑ k : Fin 64, boolE ((Lvm6.Subfield32.decode (2 ^ k.1)).testBit j) * liftWSlices out.wSlices k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, hslice k]
  rw [h1]
  have h2 : ∀ k : Fin 64,
      boolE ((Lvm6.Subfield32.decode (2 ^ k.1)).testBit j) * liftWSlices out.wSlices k =
        ∑ i ∈ range 16, (boolE ((Lvm6.Subfield32.decode (2 ^ k.1)).testBit j) *
          boolE ((Lvm6.Subfield32.coordinates[i]!).testBit k.1)) * out.wSlices.getD i 0 := fun k ↦ by
    unfold liftWSlices
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold boolE
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun k _ ↦ h2 k, Finset.sum_comm]
  have h3 : ∀ i ∈ range 16,
      ∑ k : Fin 64, (boolE ((Lvm6.Subfield32.decode (2 ^ k.1)).testBit j) *
          boolE ((Lvm6.Subfield32.coordinates[i]!).testBit k.1)) * out.wSlices.getD i 0 =
        (if i = j then 1 else 0) * out.wSlices.getD i 0 := fun i hi ↦ by
    rw [← Finset.sum_mul, decode_coord_orthog (Finset.mem_range.mp hi)]
  rw [Finset.sum_congr rfl h3, Finset.sum_eq_single j]
  · simp
  · intro i _ hne; simp [hne]
  · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'

/-! ## The index map stays in the B stack (`< 2^22`) -/

theorem vB_lt {t w i : ℕ} (ht : t < 2) (h : vB t w = some i) : i < 2 ^ 22 :=
  NodeB.vB_lt ht h

theorem viewB_ge (t : ℕ) (q : Lvm6.Stack) {n : ℕ} (hn : 2 ^ 22 ≤ n) : viewB t q n = 0 := by
  unfold viewB
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem viewB_zero (t : ℕ) (q : Lvm6.Stack) : viewB t q 0 = 0 := by
  unfold viewB
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **The cube sum of one weight**: copy `t`'s weight of `n` against the stack reads `(vB t n).elim 0 q`. -/
theorem sum_wtB_vB {μ : ℕ} (hμ : 22 ≤ μ) {t : ℕ} (ht : t < 2) (n : ℕ) (q : Lvm6.Stack) :
    ∑ x ∈ range (2 ^ μ), wtB t n (bitsF x μ) * algebraMap K E2 (q x) =
      algebraMap K E2 ((vB t n).elim 0 q) := by
  unfold wtB
  cases hv : vB t n with
  | none => simp
  | some i =>
    have hi : i < 2 ^ μ := lt_of_lt_of_le (vB_lt ht hv) (Nat.pow_le_pow_right (by norm_num) hμ)
    simp only [Option.elim]
    rw [Finset.sum_eq_single i]
    · rw [eqAtF_bitsF_lt hi hi, if_pos rfl, one_mul]
    · intro x hx hne
      rw [eqAtF_bitsF_lt (Finset.mem_range.mp hx) hi, if_neg (Ne.symm hne), zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h

/-! ## Region claims -/

/-- **A region claim of shape B holds iff the copy-split region sum of `(vB t _).elim 0 q` is its value.** -/
theorem holds_regClaimBG_vB {μ : ℕ} (hμ : 22 ≤ μ) (Ti : TInst6) (s : YSrc) (ry2 : List E2) (v : E2)
    (q : Lvm6.Stack) :
    Lvm6.StackClaim6.Holds μ (regClaimB Ti s ry2 v) q ↔
      ∑ t ∈ range 2, cB (ry2.getD yVars 0) t * regSumT Ti (· == s)
        (fun y ↦ algebraMap K E2 ((vB t (pW Ti s y)).elim 0 q)) (ry2.take yVars) = v := by
  unfold Lvm6.StackClaim6.Holds regClaimB
  refine Eq.congr_left ?_
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ (∑ t ∈ range 2, cB (ry2.getD yVars 0) t * regSumT Ti (· == s)
    (fun y ↦ wtB t (pW Ti s y) (Lvm6.boolPt μ x)) (ry2.take yVars)) * algebraMap K E2 (q x)) (2 ^ μ)]
  simp only [boolPt_eq_bitsF, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht2 : t < 2 := Finset.mem_range.mp ht
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [regSumT, regSumW_mul]
  rw [sum_regSumW]
  refine regSumW_congr Ti _ fun reg _ _ i _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_wtB_vB hμ ht2]

theorem holds_regClaimB_vB (Ti : TInst6) (s : YSrc) (ry2 : List E2) (v : E2) (q : Lvm6.Stack) :
    Lvm6.StackClaim6.Holds 22 (regClaimB Ti s ry2 v) q ↔
      ∑ t ∈ range 2, cB (ry2.getD yVars 0) t * regSumT Ti (· == s)
        (fun y ↦ algebraMap K E2 ((vB t (pW Ti s y)).elim 0 q)) (ry2.take yVars) = v :=
  holds_regClaimBG_vB le_rfl Ti s ry2 v q

private theorem regSumW_filter_eq {α : Type} [AddCommMonoid α] (Ti : TInst6) (S : YSrc → Bool) (f : ℕ → α) :
    regSumW Ti S f = ((Ti.lay.yregs.filter fun r ↦ S r.src).map fun r ↦
      ((List.range (2 ^ r.log)).map fun i ↦ f (r.base + i)).sum).sum := by
  unfold regSumW
  induction Ti.lay.yregs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases S r.src <;> simp [ih]

private theorem regSumW_add (Ti : TInst6) (S : YSrc → Bool) (f g : ℕ → E2) :
    regSumW Ti S (fun y ↦ f y + g y) = regSumW Ti S f + regSumW Ti S g := by
  have hmap : ∀ {α : Type} (l : List α) (a b : α → E2),
      (l.map fun x ↦ a x + b x).sum = (l.map a).sum + (l.map b).sum := by
    intro α l a b
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  unfold regSumW
  rw [← hmap]
  refine congrArg List.sum (List.map_congr_left fun reg _ ↦ ?_)
  split_ifs
  · exact hmap _ _ _
  · simp

/-- The `W = h42` contribution to copy `t`'s `.com` region sum matches the `wBitEval` inner sum. -/
private theorem regSumT_com_wViewB (Ti : TInst6) (hC : ComRegOk Ti) (out : OutB) (hry : out.ry2.length = yVars + 1)
    (q : Lvm6.Stack) (hsW : (sWOf out).Holds 22 q) {t : ℕ} (ht : t < 2) :
    regSumT Ti (· == .com) (fun y ↦ algebraMap K E2 (wViewB t q (pW Ti .com y))) (out.ry2.take yVars) =
      ∑ idx ∈ range 8, eqAtF ((out.ry2.take yVars).drop 16) (NodeB.wHalfs.getD idx 0) *
        out.wSlices.getD (8 * t + idx) 0 := by
  set ry := out.ry2.take yVars with hry_def
  have hryl : ry.length = yVars := by rw [hry_def, List.length_take, hry]; omega
  have hry16 : 16 ≤ out.ry2.length := by rw [hry]; simp [yVars]
  have htake16 : ry.take 16 = out.ry2.take 16 := by rw [hry_def, List.take_take]; simp [yVars]
  have hr_split : ∀ h < 16, ∀ u < 2 ^ 16,
      eqAtF ry (h * 2 ^ 16 + u) = eqAtF (out.ry2.take 16) u * eqAtF (ry.drop 16) h := fun h _ u hu ↦ by
    conv_lhs => rw [← List.take_append_drop 16 ry]
    rw [eqAtF_append, eqAtF_mod (ry.take 16), htake16, List.length_take, Nat.min_eq_left hry16,
      show (h * 2 ^ 16 + u) % 2 ^ 16 = u by omega, show (h * 2 ^ 16 + u) / 2 ^ 16 = h by omega]
  unfold regSumT
  rw [regSumW_filter_eq, hC.comFilter]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.zero_add]
  rw [list_sum_map_range, show 2 ^ 20 = 16 * 2 ^ 16 by norm_num, sum_range_mul 16 (2 ^ 16)]
  have hslot : ∀ h ∈ range 16,
      ∑ u ∈ range (2 ^ 16), eqAtF ry (h * 2 ^ 16 + u) *
          algebraMap K E2 (wViewB t q (pW Ti .com (h * 2 ^ 16 + u))) =
        (NodeB.wSlot h).elim 0 fun idx ↦
          eqAtF (ry.drop 16) h * out.wSlices.getD (8 * t + idx) 0 := fun h hh ↦ by
    have hh' : h < 16 := Finset.mem_range.mp hh
    have hinner : ∀ u ∈ range (2 ^ 16),
        eqAtF ry (h * 2 ^ 16 + u) * algebraMap K E2 (wViewB t q (pW Ti .com (h * 2 ^ 16 + u))) =
          (NodeB.wSlot h).elim 0 fun idx ↦
            eqAtF (ry.drop 16) h * (eqAtF (out.ry2.take 16) u * algebraMap K E2 (NodeB.wBit q (8 * t + idx) u)) := by
      intro u hu
      have hu' : u < 2 ^ 16 := Finset.mem_range.mp hu
      have hy : h * 2 ^ 16 + u < 2 ^ 20 := by omega
      rw [pW, hC.comW_eq _ hy, hr_split h hh' u hu']
      unfold wViewB NodeB.wPlaneOpt
      by_cases h13 : h < 14
      · have hbound : 3 * 2 ^ 20 ≤ 3 * 2 ^ 20 + (h * 2 ^ 16 + u) ∧
            3 * 2 ^ 20 + (h * 2 ^ 16 + u) < 3 * 2 ^ 20 + 14 * 2 ^ 16 := by omega
        simp only [hbound, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [show (h * 2 ^ 16 + u) / 2 ^ 16 = h by omega, show (h * 2 ^ 16 + u) % 2 ^ 16 = u by omega]
        cases hs : NodeB.wSlot h with
        | none => simp
        | some idx => simp only [Option.map_some, Option.elim_some]; ring
      · have hnb : ¬(3 * 2 ^ 20 ≤ 3 * 2 ^ 20 + (h * 2 ^ 16 + u) ∧
            3 * 2 ^ 20 + (h * 2 ^ 16 + u) < 3 * 2 ^ 20 + 14 * 2 ^ 16) := by omega
        simp only [hnb, ↓reduceIte, map_zero, mul_zero]
        have hnone : NodeB.wSlot h = none := by
          rcases (show h = 14 ∨ h = 15 by omega) with rfl | rfl <;> rfl
        rw [hnone]; rfl
    rw [Finset.sum_congr rfl hinner]
    cases hs : NodeB.wSlot h with
    | none => simp
    | some idx =>
      have hidx : idx < 8 := by
        unfold NodeB.wSlot at hs
        split at hs <;> simp at hs <;> omega
      simp only [Option.elim_some, ← Finset.mul_sum]
      rw [sW_holds_implies_plane out hry16 q hsW (by omega)]
  rw [Finset.sum_congr rfl hslot]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, NodeB.wSlot, NodeB.wHalfs,
    Option.elim_none, Option.elim_some, List.getD_cons_zero, List.getD_cons_succ]
  ring

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK)

/-- Copy `t`'s word at a region word of source `s ∈ {com, ks, sflat, σ′}` is the view's at `pW s`. -/
theorem zwE_view (pB : List E2) (q : Column 22 × Column 16) (t : ℕ) (s : YSrc)
    (hs : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma) {y : ℕ} (hy : Ti.src? y = some s) :
    Ty.zwE (zzB Ti pwA pwB pB q t) y = algebraMap K E2 (viewB t (sOfB q) (pW Ti s y)) := by
  unfold zzB pOfB toPair Ty.zwE TInst6.zOf
  rcases hs with rfl | rfl | rfl | rfl
  · simp only [hy, pW]
    rw [kG_ofBF64]
    congr 1
    unfold TInst6.comCell
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp [colOf]
    · rw [viewB_ge t _ (by simpa using h)]
  · simp only [hy, pW]
    rw [kG_ofBF64]
    congr 1
    unfold TInst6.comCell
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp [colOf]
    · rw [viewB_ge t _ (by simpa using h)]
  · simp only [hy, pW]
    rw [kG_ofBF64]
    congr 1
    unfold TInst6.comCell
    by_cases h : Ti.sflatW y < 2 ^ 16
    · have h' : Ti.sflatW y < 2 ^ L6.nuRec := h
      rw [dif_pos h', if_pos h]
      simp [colOf]
    · have h' : ¬ Ti.sflatW y < 2 ^ L6.nuRec := h
      rw [dif_neg h', if_neg h, viewB_zero]
      rfl
  · simp only [hy, pW]
    rw [kG_ofBF64]
    congr 1
    unfold TInst6.comCell
    by_cases h : Ti.sigmaW y < 2 ^ 16
    · have h' : Ti.sigmaW y < 2 ^ L6.nuRec := h
      rw [dif_pos h', if_pos h]
      simp [colOf]
    · have h' : ¬ Ti.sigmaW y < 2 ^ L6.nuRec := h
      rw [dif_neg h', if_neg h, viewB_zero]
      rfl

/-- **The region values of `OutTrueB` are the views' region sums.** -/
theorem regB_eq (hTi : Ti.Ok) (pB : List E2) (q : Column 22 × Column 16) (s : YSrc)
    (hs : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma) (ry : List E2) (ty : E2) :
    regB Ti pwA pwB pB s ry ty q = ∑ t ∈ range 2, cB ty t * regSumT Ti (· == s)
      (fun y ↦ algebraMap K E2 (viewB t (sOfB q) (pW Ti s y))) ry := by
  have hc : ∀ t, regSumT Ti (· == s) (Ty.zwE (zzB Ti pwA pwB pB q t)) ry = regSumT Ti (· == s)
      (fun y ↦ algebraMap K E2 (viewB t (sOfB q) (pW Ti s y))) ry := fun t ↦ by
    unfold regSumT
    refine regSumW_congr Ti _ fun reg hreg hS i hi ↦ ?_
    have hS' : reg.src = s := by simpa using hS
    rw [zwE_view Ti pwA pwB pB q t s hs (by rw [src?_mem Ti hTi hreg hi, hS'])]
  unfold regB
  rw [Finset.sum_range_succ, Finset.sum_range_one, hc 0, hc 1]

/-! ## All the typed claims -/

/-- **Non-`W` region claim + `W = h42` slice claim imply `RegsB`** (sound for arbitrary stack `q`). -/
theorem holds_regionTotalB_and_sW (hTi : Ti.Ok) (hC : ComRegOk Ti) (pB : List E2) (out : OutB)
    (hry : out.ry2.length = yVars + 1) (q : Column 22 × Column 16)
    (hreg : Lvm6.StackClaim6.Holds 22 (regionTotalB Ti out.ry2 (sumF out.rv)) (sOfB q))
    (hsW : (sWOf out).Holds 22 (sOfB q)) :
    RegsB Ti pwA pwB pB (out.ry2.take yVars) (out.ry2.getD yVars 0) out.rv out.wSlices q := by
  have part_vB (s : YSrc) :
      ∑ x : Fin (2 ^ 22), (regClaimB Ti s out.ry2 0).1 (Lvm6.boolPt 22 x) *
          algebraMap K E2 (sOfB q x) =
        ∑ t ∈ range 2, cB (out.ry2.getD yVars 0) t * regSumT Ti (· == s)
          (fun y ↦ algebraMap K E2 ((vB t (pW Ti s y)).elim 0 (sOfB q))) (out.ry2.take yVars) :=
    (holds_regClaimB_vB Ti s out.ry2 _ (sOfB q)).mpr rfl
  have part_lt (s : YSrc) (hs : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma)
      (hlt : ∀ y, pW Ti s y < 3 * 2 ^ 20) (hnv : ∀ y, ¬ NodeB.yVirtW (pW Ti s y)) :
      ∑ t ∈ range 2, cB (out.ry2.getD yVars 0) t * regSumT Ti (· == s)
          (fun y ↦ algebraMap K E2 ((vB t (pW Ti s y)).elim 0 (sOfB q))) (out.ry2.take yVars) =
        regB Ti pwA pwB pB s (out.ry2.take yVars) (out.ry2.getD yVars 0) q := by
    rw [regB_eq Ti pwA pwB hTi pB q s hs]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    refine congrArg (cB (out.ry2.getD yVars 0) t * ·) ?_
    unfold regSumT
    refine regSumW_congr Ti _ fun reg _ _ i _ ↦ ?_
    dsimp only
    rw [viewB_eq_vB_of_lt t (sOfB q) (hlt _) (hnv _)]
  have hcom :
      regB Ti pwA pwB pB .com (out.ry2.take yVars) (out.ry2.getD yVars 0) q =
        (∑ t ∈ range 2, cB (out.ry2.getD yVars 0) t * regSumT Ti (· == .com)
          (fun y ↦ algebraMap K E2 ((vB t (pW Ti .com y)).elim 0 (sOfB q))) (out.ry2.take yVars)) +
        wBitEval (out.ry2.take yVars) (out.ry2.getD yVars 0) out.wSlices := by
    rw [regB_eq Ti pwA pwB hTi pB q .com (by simp)]
    unfold wBitEval
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht2 : t < 2 := Finset.mem_range.mp ht
    rw [← mul_add, ← regSumT_com_wViewB Ti hC out hry (sOfB q) hsW ht2]
    refine congrArg (cB (out.ry2.getD yVars 0) t * ·) ?_
    unfold regSumT
    rw [← regSumW_add]
    refine regSumW_congr Ti _ fun reg hreg hS i hi ↦ ?_
    dsimp only
    have hmem : reg ∈ Ti.lay.yregs.filter (fun r ↦ r.src == .com) := List.mem_filter.mpr ⟨hreg, hS⟩
    rw [hC.comFilter, List.mem_singleton] at hmem
    have hb : reg.base = 0 := by rw [hmem]
    have hl : reg.log = 20 := by rw [hmem]
    have hi' : reg.base + i < 2 ^ 20 := by rw [hb, zero_add]; rw [hl] at hi; exact hi
    have hnv : ¬ NodeB.yVirtW (pW Ti .com (reg.base + i)) := by
      show ¬ NodeB.yVirtW (Ti.comW (reg.base + i))
      rw [hC.comW_eq _ hi']
      exact NodeB.not_yVirtW_of_ge (by omega)
    rw [viewB_eq_vB_add_wViewB _ _ hnv, map_add, mul_add]
  have hsflat_lt : ∀ y, pW Ti .sflat y < 3 * 2 ^ 20 := fun y ↦ by
    dsimp only [pW, Ty.recOff]; split_ifs <;> omega
  have hsigma_lt : ∀ y, pW Ti .sigma y < 3 * 2 ^ 20 := fun y ↦ by
    dsimp only [pW, Ty.recOff]; split_ifs <;> omega
  have hks_lt : ∀ y, pW Ti .ks y < 3 * 2 ^ 20 := fun y ↦ hC.ksW_lt y
  have hsflat_nv : ∀ y, ¬ NodeB.yVirtW (pW Ti .sflat y) := fun y ↦
    NodeB.not_yVirtW_of_lt (by dsimp only [pW, Ty.recOff]; split_ifs <;> omega)
  have hsigma_nv : ∀ y, ¬ NodeB.yVirtW (pW Ti .sigma y) := fun y ↦
    NodeB.not_yVirtW_of_lt (by dsimp only [pW, Ty.recOff]; split_ifs <;> omega)
  have hks_nv : ∀ y, ¬ NodeB.yVirtW (pW Ti .ks y) := fun y ↦ hC.ksW_nv y
  simp only [Lvm6.StackClaim6.Holds, regionTotalB, add_mul, Finset.sum_add_distrib] at hreg
  rw [part_vB .com, part_vB .sflat, part_vB .sigma, part_vB .ks,
    part_lt .sflat (by simp) hsflat_lt hsflat_nv,
    part_lt .sigma (by simp) hsigma_lt hsigma_nv,
    part_lt .ks (by simp) hks_lt hks_nv] at hreg
  unfold RegsB
  rw [← hreg, hcom]
  ring

/-! ## Multiaffinity -/

theorem isMA_wtB (ν t n : ℕ) : IsMA ν (wtB t n) := by
  unfold wtB
  cases vB t n with
  | none => exact isMA_const 0 ν
  | some i => exact isMA_eqAtF ν i

theorem isMA_regSumB (s : YSrc) (r : List E2) (ν t : ℕ) :
    IsMA ν (fun X ↦ regSumT Ti (· == s) (fun y ↦ wtB t (pW Ti s y) X) r) := by
  refine (isMA_listSum (fun reg X ↦ if (reg.src == s) = true then ((List.range (2 ^ reg.log)).map
    fun i ↦ eqAtF r (reg.base + i) * wtB t (pW Ti s (reg.base + i)) X).sum else 0) Ti.lay.yregs
      fun reg _ ↦ ?_).congr fun X _ ↦ by simp only [regSumT, regSumW]
  by_cases hS : (reg.src == s) = true
  · exact (isMA_listSum (fun i X ↦ eqAtF r (reg.base + i) * wtB t (pW Ti s (reg.base + i)) X)
      (List.range (2 ^ reg.log)) fun i _ ↦ (isMA_wtB ν t _).smul _).congr fun X _ ↦ by simp [hS]
  · exact (isMA_const 0 ν).congr fun X _ ↦ by simp [hS]

theorem isMA_regClaimB (s : YSrc) (ry2 : List E2) (v : E2) (ν : ℕ) : IsMA ν (regClaimB Ti s ry2 v).1 := by
  have h0 := IsMA.smul (cB (ry2.getD yVars 0) 0) (isMA_regSumB Ti s (ry2.take yVars) ν 0)
  have h1 := IsMA.smul (cB (ry2.getD yVars 0) 1) (isMA_regSumB Ti s (ry2.take yVars) ν 1)
  refine (IsMA.add h0 h1).congr ?_
  intro X _
  unfold regClaimB
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_one]

end Lvm6.PhB
