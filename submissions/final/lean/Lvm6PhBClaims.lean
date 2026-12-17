-- Shape B typed claims on the Step-16 `1-SP` stack (`M_K = 20` `K`-words / `M_32 = 21` `GF(2^32)`-words):
-- Copy 0 = `Pure4` (`Ti0`) + Copy 1 = `Leaf4` (`Ti1`), `liftTower` tower bridge on `20 -> 21` vars,
-- `W` (`23` bit planes directly in `q32[127*2^14..]`) via Direct-Frobenius `wFrobWtB` on `21` vars!
import Lvm6PhBTySpec
import Lvm6NodeBReloc
import Lvm6MultiaffPhases
import Lvm6KBridge

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open Lvm6.Ty (TInst6 regSumT regSumW
  boolPt_eq_bitsF colOf colOf_getD regSumW_congr regSumW_mul sum_regSumW src?_mem kG_ofBF64 kG_zero)
open Lvm6.Inner4Ary.Ty2 (zViewOf4)
open Lvm6.Inner4Ary.Asm (regBase6)
open Lvm6.NodeB (vB viewB wViewB ksConstB viewB_eq_vB_add wViewB_eq_zero_of_not_com ksConstB_eq_zero_of_not_Y)
open Lvm6.Tower32 (unpackStack32 liftTower liftTower_holds_iff liftTower_multiaffine
  tau32E2 frobE2 invFrobE2 invFrobE2_mul invFrobE2_zero invFrobE2_eqAtF sum_bitOf32_eq_frob32)
open Finset

attribute [local irreducible] Lvm6.NodeB.vB Lvm6.NodeB.comPage Lvm6.NodeB.comBOpt

/-! ## Words and weights (`M_K = 20` `K`-words, two-circuit `Pure4` / `Leaf4`) -/

/-- The `Pure4` virtual stack word of region word `y` of source `s` (`none` on inactive upper half of `.sflat`). -/
def pW (Ti : TInst6) (s : YSrc) (y : ℕ) : Option ℕ :=
  match s with
  | .com   => some (Ti.comW y)
  | .ks    => some (Ti.ksW y)
  | .sflat => if y - regBase6 Ti.lay .sflat < 2 ^ 15 then some (Ti.sflatW y) else none
  | .sigma => some (Ti.sigmaW y)
  | _      => none

/-- `M_K = 20` `K`-stack weight of optional `Pure4` virtual word `o` via `vB` relocation. -/
def wtB (o : Option ℕ) (X : List E2) : E2 := (o.bind vB).elim 0 fun i ↦ eqAtF X i

/-- **A region claim of shape B (`20` `K`-vars)**: Copy 0 (`Ti0`) + Copy 1 (`Ti1`), weighted by `(c0, c1)`. -/
def regClaimB (Ti0 Ti1 : TInst6) (s : YSrc) (ry : List E2) (c0 c1 v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦
    c0 * regSumT Ti0 (· == s) (fun y ↦ wtB (pW Ti0 s y) X) ry +
    c1 * regSumT Ti1 (· == s) (fun y ↦ wtB (pW Ti1 s y) X) ry, v)

/-- The single combined committed non-`W`/non-const region claim on `20` `K`-vars (`com + sflat + sigma + ks`). -/
def regionTotalB (Ti0 Ti1 : TInst6) (ry : List E2) (c0 c1 v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦ (regClaimB Ti0 Ti1 .com ry c0 c1 0).1 X + (regClaimB Ti0 Ti1 .sflat ry c0 c1 0).1 X +
    (regClaimB Ti0 Ti1 .sigma ry c0 c1 0).1 X + (regClaimB Ti0 Ti1 .ks ry c0 c1 0).1 X, v)

/-- **The shape-B typed stack claim on `M_32 = 21` `GF(2^32)`-vars**: `liftTower` of `regionTotalB`. -/
noncomputable def claimsOnStackB (Ti0 Ti1 : TInst6) (out : OutB) : List Lvm6.StackClaim6 :=
  [liftTower (regionTotalB Ti0 Ti1 out.ry out.c0 out.c1 (sumF out.rv))]

/-! ## Merged `W` (`23` bit planes at `q32[127*2^14..]`) Direct-Frobenius weight on `M_32 = 21` -/

/-- Per-plane weight of `W` (`0..10` Copy 0 `wChunks0`, `11..22` Copy 1 `wChunks1`, `23..31` zero). -/
def wPlaneWt {F : Type} [Field F] (ry : List F) (c0 c1 : F) (b : ℕ) : F :=
  if b < 11 then c0 * eqAtF (ry.drop 14) (NodeB.wChunks0.getD b 0)
  else if b < 23 then c1 * eqAtF (ry.drop 14) (NodeB.wChunks1.getD (b - 11) 0)
  else 0

/-- True merged `W` contribution directly on `q32` (`127 * 2^14 + u`, `u < 2^14`) at `(ry, c0, c1)`. -/
def wBitTrue (q32 : Lvm6.Stack) (ry : List E2) (c0 c1 : E2) : E2 :=
  c0 * (∑ idx ∈ range 11, eqAtF (ry.drop 14) (NodeB.wChunks0.getD idx 0) *
    ∑ u ∈ range (2 ^ 14), eqAtF (ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 idx u)) +
  c1 * (∑ idx ∈ range 12, eqAtF (ry.drop 14) (NodeB.wChunks1.getD idx 0) *
    ∑ u ∈ range (2 ^ 14), eqAtF (ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 (11 + idx) u))

/-- Direct-Frobenius conjugate `k : Fin 32` stack weight of merged `W` (`21` vars, `127 * 2^14 + u`). -/
noncomputable def wFrobWtB (out : OutB) (k : Fin 32) (X : List E2) : E2 :=
  (∑ b : Fin 32, tau32E2 b * invFrobE2 k.1 (wPlaneWt out.ry out.c0 out.c1 b.1)) *
    Lvm6.eqPt (List.ofFn (fun i : Fin 14 ↦ invFrobE2 k.1 (out.ry.getD i.1 0)) ++ bitsF 127 7) X

theorem isMA_wFrobWtB (out : OutB) (k : Fin 32) : IsMA 21 (wFrobWtB out k) :=
  (isMA_eqPt _ 21).smul _

/-- Static region disjointness & bounds needed to decompose `viewB` into `vB + wViewB + ksConstB`. -/
structure RegBoundsOkB (copy : ℕ) (Ti : TInst6) : Prop where
  comFilter : Ti.lay.yregs.filter (fun r ↦ r.src == .com) = [⟨0, 19, .com⟩]
  comW_eq : ∀ y < 2 ^ 19, Ti.comW y = (if copy = 0 then 1 else 2) * 2 ^ 19 + y
  sflatW_ok : ∀ reg ∈ Ti.lay.yregs, (reg.src == .sflat) = true → ∀ i < 2 ^ reg.log,
    reg.base + i - regBase6 Ti.lay .sflat < 2 ^ 15 →
    75 * 2 ^ 12 ≤ Ti.sflatW (reg.base + i) ∧
    ¬ (1 * 2 ^ 19 ≤ Ti.sflatW (reg.base + i) ∧ Ti.sflatW (reg.base + i) < 3 * 2 ^ 19) ∧
    ¬ (96 * 2 ^ 12 ≤ Ti.sflatW (reg.base + i) ∧ Ti.sflatW (reg.base + i) < 121 * 2 ^ 12)
  sigmaW_ok : ∀ reg ∈ Ti.lay.yregs, (reg.src == .sigma) = true → ∀ i < 2 ^ reg.log,
    75 * 2 ^ 12 ≤ Ti.sigmaW (reg.base + i) ∧
    ¬ (1 * 2 ^ 19 ≤ Ti.sigmaW (reg.base + i) ∧ Ti.sigmaW (reg.base + i) < 3 * 2 ^ 19) ∧
    ¬ (96 * 2 ^ 12 ≤ Ti.sigmaW (reg.base + i) ∧ Ti.sigmaW (reg.base + i) < 121 * 2 ^ 12)
  ksW_ok : ∀ reg ∈ Ti.lay.yregs, (reg.src == .ks) = true → ∀ i < 2 ^ reg.log,
    75 * 2 ^ 12 ≤ Ti.ksW (reg.base + i) ∧
    ¬ (1 * 2 ^ 19 ≤ Ti.ksW (reg.base + i) ∧ Ti.ksW (reg.base + i) < 3 * 2 ^ 19)

/-! ## Direct `W` soundness on `Subfield32.low`-valued `q32` (`21` vars) -/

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

/-- Direct identity: `algebraMap K E2 (wBit32 q32 j u) = bitOf32 (q32 (127 * 2^14 + u)) ⟨j, hj⟩`. -/
theorem wBit32_eq_bitOf32 (q32 : Lvm6.Stack) {j u : ℕ} (hj : j < 32) :
    algebraMap K E2 (NodeB.wBit32 q32 j u) =
      Lvm6.Ring32.bitOf32 (q32 (127 * 2 ^ 14 + u)) ⟨j, hj⟩ := by
  unfold NodeB.wBit32 Lvm6.Ring32.bitOf32
  have hlane : (K.lane (q32 (127 * 2 ^ 14 + u))).toNat = (q32 (127 * 2 ^ 14 + u)).toBitVec.toNat := rfl
  rw [hlane]
  split_ifs <;> simp

/-- **Exact Direct-Frobenius soundness of merged `W`** (`24` bit planes) on any `Subfield32.low`-valued `q32`:
the Frobenius trace of the 32 conjugate `wFrobWtB` evaluations equals `wBitTrue`. -/
theorem wFrobWtB_sum (out : OutB) (hry : 14 ≤ out.ry.length) (q32 : Lvm6.Stack)
    (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), wFrobWtB out k (Lvm6.boolPt 21 idx) * Lvm6.Ring.ofK2 (q32 idx)) =
    wBitTrue q32 out.ry out.c0 out.c1 := by
  let pt0 : List E2 := out.ry.take 14 ++ bitsF 127 7
  have hpt14 : List.ofFn (fun i : Fin 14 ↦ out.ry.getD i.1 0) = out.ry.take 14 := by
    apply List.ext_getElem (by simp [hry])
    intro i hi _
    simp only [List.getElem_ofFn, List.getElem_take]
    exact List.getD_eq_getElem _ _ (by simp at hi; omega)
  have hptLen : pt0.length = 21 := by simp [pt0, hry]
  let W : Fin 32 → ℕ → E2 := fun b idx ↦ wPlaneWt out.ry out.c0 out.c1 b.1 * Lvm6.eqPt pt0 (Lvm6.boolPt 21 idx)
  have heqK : ∀ (k : Fin 32) (idx : ℕ),
      Lvm6.eqPt (List.ofFn (fun i : Fin 14 ↦ invFrobE2 k.1 (out.ry.getD i.1 0)) ++ bitsF 127 7)
          (Lvm6.boolPt 21 idx) =
        invFrobE2 k.1 (Lvm6.eqPt pt0 (Lvm6.boolPt 21 idx)) := by
    intro k idx
    have hptK : List.ofFn (fun i : Fin 14 ↦ invFrobE2 k.1 (out.ry.getD i.1 0)) ++ bitsF 127 7 =
        pt0.map (invFrobE2 k.1) := by
      simp only [pt0, List.map_append, ← hpt14, List.map_ofFn]
      congr 1
      have hbf : ∀ n m, (bitsF n m : List E2).map (invFrobE2 k.1) = bitsF n m := by
        intro n m
        induction m generalizing n with
        | zero => rfl
        | succ m ih =>
          simp only [bitsF, List.map_cons, ih]
          congr 1
          split_ifs <;> simp [Lvm6.Tower32.invFrobE2_one, invFrobE2_zero]
      exact (hbf 127 7).symm
    have hptKLen : (pt0.map (invFrobE2 k.1)).length = 21 := by simp [hptLen]
    rw [hptK, show (21 : ℕ) = (pt0.map (invFrobE2 k.1)).length from hptKLen.symm, Lvm6.K.eqPt_boolPt,
      show (pt0.map (invFrobE2 k.1)).length = pt0.length by simp, Lvm6.K.eqPt_boolPt, invFrobE2_eqAtF]
  have hwt : ∀ (k : Fin 32) (idx : Fin (2 ^ 21)),
      wFrobWtB out k (Lvm6.boolPt 21 idx) = ∑ b : Fin 32, tau32E2 b * invFrobE2 k.1 (W b idx.1) := by
    intro k idx
    unfold wFrobWtB
    rw [heqK k idx.1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [W]
    rw [invFrobE2_mul]; ring
  have hL : ∑ k : Fin 32, frobE2 k.1
        (∑ idx : Fin (2 ^ 21), wFrobWtB out k (Lvm6.boolPt 21 idx) * Lvm6.Ring.ofK2 (q32 idx)) =
      ∑ idx : Fin (2 ^ 21), ∑ b : Fin 32, W b idx.1 * Lvm6.Ring32.bitOf32 (q32 idx.1) b := by
    rw [sum_bitOf32_eq_frob32 21 q32 (fun x ↦ hlow x.1 x.2) W]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (frobE2 k.1) (Finset.sum_congr rfl fun idx _ ↦ ?_)
    rw [hwt k idx]
  rw [hL, Finset.sum_comm]
  have hplane : ∀ b : Fin 32,
      ∑ idx : Fin (2 ^ 21), Lvm6.eqPt pt0 (Lvm6.boolPt 21 idx) * Lvm6.Ring32.bitOf32 (q32 idx) b =
        ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 b.1 u) := by
    intro b
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ Lvm6.eqPt pt0 (Lvm6.boolPt 21 x) * Lvm6.Ring32.bitOf32 (q32 x) b),
      show (2 : ℕ) ^ 21 = 128 * 2 ^ 14 by norm_num, sum_range_mul 128 (2 ^ 14)]
    rw [Finset.sum_eq_single 127]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu' : u < 2 ^ 14 := Finset.mem_range.mp hu
      have heq : Lvm6.eqPt pt0 (Lvm6.boolPt 21 (127 * 2 ^ 14 + u)) = eqAtF (out.ry.take 14) u := by
        rw [show (21 : ℕ) = pt0.length from hptLen.symm, Lvm6.K.eqPt_boolPt]
        dsimp only [pt0]
        rw [eqAtF_append, eqAtF_mod (out.ry.take 14), List.length_take, Nat.min_eq_left hry,
          show (127 * 2 ^ 14 + u) % 2 ^ 14 = u by omega,
          show (127 * 2 ^ 14 + u) / 2 ^ 14 = 127 by omega,
          eqAtF_bitsF_lt (by norm_num : 127 < 2 ^ 7) (by norm_num : 127 < 2 ^ 7)]
        simp
      rw [heq, wBit32_eq_bitOf32 q32 b.2]
    · intro h hh hne
      have hh' : h < 128 := Finset.mem_range.mp hh
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hu' : u < 2 ^ 14 := Finset.mem_range.mp hu
      have heq : Lvm6.eqPt pt0 (Lvm6.boolPt 21 (h * 2 ^ 14 + u)) = 0 := by
        rw [show (21 : ℕ) = pt0.length from hptLen.symm, Lvm6.K.eqPt_boolPt]
        dsimp only [pt0]
        rw [eqAtF_append, List.length_take, Nat.min_eq_left hry,
          show (h * 2 ^ 14 + u) / 2 ^ 14 = h by omega,
          eqAtF_bitsF_lt (by norm_num : 127 < 2 ^ 7) (by omega : h < 2 ^ 7),
          ite_eq_right hne, mul_zero]
      rw [heq, zero_mul]
    · intro h127; exact absurd (Finset.mem_range.mpr (by norm_num : 127 < 128)) h127
  have hsumB : ∑ b : Fin 32, ∑ idx : Fin (2 ^ 21), W b idx.1 * Lvm6.Ring32.bitOf32 (q32 idx.1) b =
      ∑ b ∈ range 32, wPlaneWt out.ry out.c0 out.c1 b *
        ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 b u) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [W]
    simp_rw [mul_assoc, ← Finset.mul_sum, hplane b]
  rw [hsumB, show (32 : ℕ) = (11 + 12) + 9 from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have hz9 : ∑ j ∈ range 9, wPlaneWt out.ry out.c0 out.c1 (11 + 12 + j) *
      ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u *
        algebraMap K E2 (NodeB.wBit32 q32 (11 + 12 + j) u) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [wPlaneWt, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  rw [hz9, add_zero]
  unfold wBitTrue
  rw [Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) (Finset.sum_congr rfl fun j hj ↦ ?_)
  · have hj' := Finset.mem_range.mp hj
    rw [wPlaneWt, ite_eq_left hj']; ring
  · have hj' := Finset.mem_range.mp hj
    rw [wPlaneWt, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]; ring

/-! ## The cube sum of `wtB` on the `M_K = 20` unpacked `K`-stack -/

/-- **The cube sum of one weight**: `wtB o` against the `M_K = 20` `K`-stack reads `(o.bind vB).elim 0 q`. -/
theorem sum_wtB_vB {μ : ℕ} (hμ : 20 ≤ μ) (o : Option ℕ) (q : Lvm6.Stack) :
    ∑ x ∈ range (2 ^ μ), wtB o (bitsF x μ) * algebraMap K E2 (q x) =
      algebraMap K E2 ((o.bind vB).elim 0 q) := by
  unfold wtB
  cases ho : o with
  | none => simp
  | some n =>
    simp only [Option.bind_some]
    cases hv : vB n with
    | none => simp
    | some i =>
      have hi : i < 2 ^ μ := lt_of_lt_of_le (NodeB.vB_lt hv) (Nat.pow_le_pow_right (by norm_num) hμ)
      simp only [Option.elim]
      rw [Finset.sum_eq_single i]
      · rw [eqAtF_bitsF_lt hi hi, ite_eq_left rfl, one_mul]
      · intro x hx hne
        rw [eqAtF_bitsF_lt (Finset.mem_range.mp hx) hi, ite_eq_right (Ne.symm hne), zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr hi) h

/-! ## Region claims on `20` `K`-vars -/

theorem holds_regClaimB_vB (Ti0 Ti1 : TInst6) (s : YSrc) (ry : List E2) (c0 c1 v : E2) (q : Lvm6.Stack) :
    Lvm6.StackClaim6.Holds 20 (regClaimB Ti0 Ti1 s ry c0 c1 v) q ↔
      c0 * regSumT Ti0 (· == s) (fun y ↦ algebraMap K E2 (((pW Ti0 s y).bind vB).elim 0 q)) ry +
      c1 * regSumT Ti1 (· == s) (fun y ↦ algebraMap K E2 (((pW Ti1 s y).bind vB).elim 0 q)) ry = v := by
  unfold Lvm6.StackClaim6.Holds regClaimB
  refine Eq.congr_left ?_
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun x ↦
    (c0 * regSumT Ti0 (· == s) (fun y ↦ wtB (pW Ti0 s y) (Lvm6.boolPt 20 x)) ry +
     c1 * regSumT Ti1 (· == s) (fun y ↦ wtB (pW Ti1 s y) (Lvm6.boolPt 20 x)) ry) *
    algebraMap K E2 (q x)) (2 ^ 20)]
  simp only [boolPt_eq_bitsF, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg (c0 * ·) ?_
    simp only [regSumT, regSumW_mul]
    rw [sum_regSumW]
    refine regSumW_congr Ti0 _ fun reg _ _ i _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_wtB_vB le_rfl]
  · refine congrArg (c1 * ·) ?_
    simp only [regSumT, regSumW_mul]
    rw [sum_regSumW]
    refine regSumW_congr Ti1 _ fun reg _ _ i _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_wtB_vB le_rfl]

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

/-- Copy 0's `W` contribution (`wChunks0`, 11 planes `0..10`) in terms of `NodeB.wBit32`. -/
private theorem regSumT_com_wViewB_0 (Ti0 : TInst6) (hB0 : RegBoundsOkB 0 Ti0) (out : OutB)
    (hry : out.ry.length = yVars) (q32 : Lvm6.Stack) :
    regSumT Ti0 (· == .com) (fun y ↦ algebraMap K E2 (wViewB q32 (Ti0.comW y))) out.ry =
      ∑ idx ∈ range 11, eqAtF (out.ry.drop 14) (NodeB.wChunks0.getD idx 0) *
        ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 idx u) := by
  have hry14 : 14 ≤ out.ry.length := by rw [hry]; simp [yVars]
  have hr_split : ∀ c < 32, ∀ u < 2 ^ 14,
      eqAtF out.ry (c * 2 ^ 14 + u) = eqAtF (out.ry.take 14) u * eqAtF (out.ry.drop 14) c := fun c _ u hu ↦ by
    conv_lhs => rw [← List.take_append_drop 14 out.ry]
    rw [eqAtF_append, eqAtF_mod (out.ry.take 14), List.length_take, Nat.min_eq_left hry14,
      show (c * 2 ^ 14 + u) % 2 ^ 14 = u by omega, show (c * 2 ^ 14 + u) / 2 ^ 14 = c by omega]
  unfold regSumT
  rw [regSumW_filter_eq, hB0.comFilter]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.zero_add]
  rw [list_sum_map_range, show 2 ^ 19 = 32 * 2 ^ 14 by norm_num, sum_range_mul 32 (2 ^ 14)]
  have hslot : ∀ c ∈ range 32,
      ∑ u ∈ range (2 ^ 14), eqAtF out.ry (c * 2 ^ 14 + u) *
          algebraMap K E2 (wViewB q32 (Ti0.comW (c * 2 ^ 14 + u))) =
        (NodeB.wSlot0 c).elim 0 fun idx ↦ eqAtF (out.ry.drop 14) c *
          ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 idx u) :=
    fun c hc ↦ by
      have hc' : c < 32 := Finset.mem_range.mp hc
      have hinner : ∀ u ∈ range (2 ^ 14),
          eqAtF out.ry (c * 2 ^ 14 + u) * algebraMap K E2 (wViewB q32 (Ti0.comW (c * 2 ^ 14 + u))) =
          (NodeB.wSlot0 c).elim 0 fun idx ↦
            eqAtF (out.ry.drop 14) c *
              (eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 idx u)) := by
        intro u hu
        have hu' : u < 2 ^ 14 := Finset.mem_range.mp hu
        have hy : c * 2 ^ 14 + u < 2 ^ 19 := by omega
        rw [hB0.comW_eq _ hy, hr_split c hc' u hu']
        simp only [↓reduceIte]
        unfold wViewB
        have hbd : 1 * 2 ^ 19 ≤ 1 * 2 ^ 19 + (c * 2 ^ 14 + u) ∧
            1 * 2 ^ 19 + (c * 2 ^ 14 + u) < 2 * 2 ^ 19 := by omega
        simp only [hbd, and_self, ↓reduceIte, Nat.add_sub_cancel_left,
          show (c * 2 ^ 14 + u) / 2 ^ 14 = c by omega, show (c * 2 ^ 14 + u) % 2 ^ 14 = u by omega]
        cases hs : NodeB.wSlot0 c with
        | none => simp
        | some idx => simp only [Option.elim_some]; ring
      rw [Finset.sum_congr rfl hinner]
      cases hs : NodeB.wSlot0 c with
      | none => simp
      | some idx => simp only [Option.elim_some, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hslot]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, NodeB.wSlot0, NodeB.wChunks0,
    Option.elim_none, Option.elim_some, List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- Copy 1's `W` contribution (`wChunks1`, 12 planes `11..22`) in terms of `NodeB.wBit32`. -/
private theorem regSumT_com_wViewB_1 (Ti1 : TInst6) (hB1 : RegBoundsOkB 1 Ti1) (out : OutB)
    (hry : out.ry.length = yVars) (q32 : Lvm6.Stack) :
    regSumT Ti1 (· == .com) (fun y ↦ algebraMap K E2 (wViewB q32 (Ti1.comW y))) out.ry =
      ∑ idx ∈ range 12, eqAtF (out.ry.drop 14) (NodeB.wChunks1.getD idx 0) *
        ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 (11 + idx) u) := by
  have hry14 : 14 ≤ out.ry.length := by rw [hry]; simp [yVars]
  have hr_split : ∀ c < 32, ∀ u < 2 ^ 14,
      eqAtF out.ry (c * 2 ^ 14 + u) = eqAtF (out.ry.take 14) u * eqAtF (out.ry.drop 14) c := fun c _ u hu ↦ by
    conv_lhs => rw [← List.take_append_drop 14 out.ry]
    rw [eqAtF_append, eqAtF_mod (out.ry.take 14), List.length_take, Nat.min_eq_left hry14,
      show (c * 2 ^ 14 + u) % 2 ^ 14 = u by omega, show (c * 2 ^ 14 + u) / 2 ^ 14 = c by omega]
  unfold regSumT
  rw [regSumW_filter_eq, hB1.comFilter]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.zero_add]
  rw [list_sum_map_range, show 2 ^ 19 = 32 * 2 ^ 14 by norm_num, sum_range_mul 32 (2 ^ 14)]
  have hslot : ∀ c ∈ range 32,
      ∑ u ∈ range (2 ^ 14), eqAtF out.ry (c * 2 ^ 14 + u) *
          algebraMap K E2 (wViewB q32 (Ti1.comW (c * 2 ^ 14 + u))) =
        (NodeB.wSlot1 c).elim 0 fun idx ↦ eqAtF (out.ry.drop 14) c *
          ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 (11 + idx) u) :=
    fun c hc ↦ by
      have hc' : c < 32 := Finset.mem_range.mp hc
      have hinner : ∀ u ∈ range (2 ^ 14),
          eqAtF out.ry (c * 2 ^ 14 + u) * algebraMap K E2 (wViewB q32 (Ti1.comW (c * 2 ^ 14 + u))) =
          (NodeB.wSlot1 c).elim 0 fun idx ↦
            eqAtF (out.ry.drop 14) c *
              (eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 (11 + idx) u)) := by
        intro u hu
        have hu' : u < 2 ^ 14 := Finset.mem_range.mp hu
        have hy : c * 2 ^ 14 + u < 2 ^ 19 := by omega
        rw [hB1.comW_eq _ hy, hr_split c hc' u hu']
        simp only [Nat.one_ne_zero, ↓reduceIte]
        unfold wViewB
        have hnb0 : ¬ (1 * 2 ^ 19 ≤ 2 * 2 ^ 19 + (c * 2 ^ 14 + u) ∧
            2 * 2 ^ 19 + (c * 2 ^ 14 + u) < 2 * 2 ^ 19) := by omega
        have hbd1 : 2 * 2 ^ 19 ≤ 2 * 2 ^ 19 + (c * 2 ^ 14 + u) ∧
            2 * 2 ^ 19 + (c * 2 ^ 14 + u) < 3 * 2 ^ 19 := by omega
        simp only [hnb0, hbd1, and_self, ↓reduceIte, Nat.add_sub_cancel_left,
          show (c * 2 ^ 14 + u) / 2 ^ 14 = c by omega, show (c * 2 ^ 14 + u) % 2 ^ 14 = u by omega]
        cases hs : NodeB.wSlot1 c with
        | none => simp
        | some idx => simp only [Option.elim_some]; ring
      rw [Finset.sum_congr rfl hinner]
      cases hs : NodeB.wSlot1 c with
      | none => simp
      | some idx => simp only [Option.elim_some, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hslot]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, NodeB.wSlot1, NodeB.wChunks1,
    Option.elim_none, Option.elim_some, List.getD_cons_zero, List.getD_cons_succ]
  ring

/-! ## `viewB` agreement on `colOf 21 q32` -/

theorem qOfCol_colOf_lt (q32 : Lvm6.Stack) {x : ℕ} (hx : x < 2 ^ 21) :
    qOfCol (colOf 21 q32) x = q32 x :=
  colOf_getD q32 hx

private theorem unpackStack32_congr {s₁ s₂ : Lvm6.Stack} (h : ∀ i < 2 ^ 21, s₁ i = s₂ i)
    {w : ℕ} (hw : w < 2 ^ 20) : unpackStack32 s₁ w = unpackStack32 s₂ w := by
  unfold unpackStack32
  rw [h (2 * w) (by omega), h (2 * w + 1) (by omega)]

private theorem elim_congr {o : Option ℕ} {f g : ℕ → K} (h : ∀ i, o = some i → f i = g i) :
    o.elim 0 f = o.elim 0 g := by
  cases o with
  | none => rfl
  | some i => exact h i rfl

theorem viewB_qOfCol_nonSP (q32 : Lvm6.Stack) {w : ℕ} (hsp : 75 * 2 ^ 12 ≤ w) :
    viewB (qOfCol (colOf 21 q32)) w = viewB q32 w := by
  rw [viewB_eq_vB_add _ hsp, viewB_eq_vB_add _ hsp]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · exact elim_congr fun i hv ↦ unpackStack32_congr (fun j hj ↦ qOfCol_colOf_lt q32 hj) (NodeB.vB_lt hv)
  · unfold wViewB
    split_ifs with h1 h2
    · refine elim_congr fun idx _ ↦ ?_
      unfold NodeB.wBit32
      have hlt : 127 * 2 ^ 14 + (w - 1 * 2 ^ 19) % 2 ^ 14 < 2 ^ 21 := by
        have := Nat.mod_lt (w - 1 * 2 ^ 19) (show 0 < 2 ^ 14 by norm_num); omega
      rw [qOfCol_colOf_lt q32 hlt]
    · refine elim_congr fun idx _ ↦ ?_
      unfold NodeB.wBit32
      have hlt : 127 * 2 ^ 14 + (w - 2 * 2 ^ 19) % 2 ^ 14 < 2 ^ 21 := by
        have := Nat.mod_lt (w - 2 * 2 ^ 19) (show 0 < 2 ^ 14 by norm_num); omega
      rw [qOfCol_colOf_lt q32 hlt]
    · rfl

/-! ## All the typed claims (`M_32 = 21` via `liftTower`) -/

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK)

/-- Copy `t`'s `zwE` at a region word of source `s ∈ {com, ks, sflat, sigma}` equals `viewB` at `pW`. -/
theorem zwE_viewB_eq (q32 : Lvm6.Stack) (Ti : TInst6) (pw : ℕ → FK) (s : YSrc)
    (hs : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma) {y : ℕ} (hy : Ti.src? y = some s) :
    Ty.zwE (zViewOf4 Ti pw (viewB (qOfCol (colOf 21 q32)))) y =
      (pW Ti s y).elim 0 fun w ↦ algebraMap K E2 (viewB (qOfCol (colOf 21 q32)) w) := by
  unfold Ty.zwE zViewOf4 pW
  rcases hs with rfl | rfl | rfl | rfl <;> simp only [hy]
  · exact kG_ofBF64 _
  · exact kG_ofBF64 _
  · split_ifs
    · exact kG_ofBF64 _
    · exact kG_zero
  · exact kG_ofBF64 _

/-- **Non-`W` lifted region claim + merged `W` scalar equality imply `RegsB`** on `q32`. -/
theorem holds_regionTotalB_and_wBit (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok)
    (hB0 : RegBoundsOkB 0 Ti0) (hB1 : RegBoundsOkB 1 Ti1)
    (out : OutB) (hry : out.ry.length = yVars) (q32 : Lvm6.Stack)
    (hreg : Lvm6.StackClaim6.Holds 21 (liftTower (regionTotalB Ti0 Ti1 out.ry out.c0 out.c1 (sumF out.rv))) q32)
    (hw : wBitTrue q32 out.ry out.c0 out.c1 = out.wEval) :
    RegsB Ti0 Ti1 pwA pwB out.ry out.c0 out.c1 out.rv out.wEval (colOf 21 q32) := by
  set q := unpackStack32 q32
  have hreg20 : Lvm6.StackClaim6.Holds 20 (regionTotalB Ti0 Ti1 out.ry out.c0 out.c1 (sumF out.rv)) q :=
    (liftTower_holds_iff 20 _ q32).mp hreg
  have part_vB (s : YSrc) :
      ∑ x : Fin (2 ^ 20), (regClaimB Ti0 Ti1 s out.ry out.c0 out.c1 0).1 (Lvm6.boolPt 20 x) * algebraMap K E2 (q x) =
        out.c0 * regSumT Ti0 (· == s) (fun y ↦ algebraMap K E2 (((pW Ti0 s y).bind vB).elim 0 q)) out.ry +
        out.c1 * regSumT Ti1 (· == s) (fun y ↦ algebraMap K E2 (((pW Ti1 s y).bind vB).elim 0 q)) out.ry :=
    (holds_regClaimB_vB Ti0 Ti1 s out.ry out.c0 out.c1 _ q).mpr rfl
  have hreg_copy : ∀ (Ti : TInst6) (pw : ℕ → FK) (hTi : Ti.Ok) (s : YSrc)
      (_ : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma),
      regSumT Ti (· == s) (Ty.zwE (zViewOf4 Ti pw (viewB (qOfCol (colOf 21 q32))))) out.ry =
        regSumT Ti (· == s) (fun y ↦ (pW Ti s y).elim 0 fun w ↦ algebraMap K E2 (viewB (qOfCol (colOf 21 q32)) w)) out.ry :=
    fun Ti pw hTi s hs ↦ by
      unfold regSumT
      refine regSumW_congr Ti _ fun reg hreg hS i hi ↦ ?_
      have hS' : reg.src = s := by simpa using hS
      exact congrArg (eqAtF out.ry (reg.base + i) * ·)
        (zwE_viewB_eq q32 Ti pw s hs (by rw [src?_mem Ti hTi hreg hi, hS']))
  have hsflat : regB Ti0 Ti1 pwA pwB .sflat out.ry out.c0 out.c1 (colOf 21 q32) =
      out.c0 * regSumT Ti0 (· == .sflat) (fun y ↦ algebraMap K E2 (((pW Ti0 .sflat y).bind vB).elim 0 q)) out.ry +
      out.c1 * regSumT Ti1 (· == .sflat) (fun y ↦ algebraMap K E2 (((pW Ti1 .sflat y).bind vB).elim 0 q)) out.ry := by
    unfold regB zzB
    simp only [↓reduceIte, Nat.one_ne_zero]
    rw [hreg_copy Ti0 pwA hTi0 .sflat (by simp), hreg_copy Ti1 pwB hTi1 .sflat (by simp)]
    refine congrArg₂ (· + ·) (congrArg (out.c0 * ·) ?_) (congrArg (out.c1 * ·) ?_)
    · unfold regSumT
      refine regSumW_congr Ti0 _ fun reg hr hS i hi ↦ ?_
      dsimp only [pW]
      split_ifs with hlt
      · obtain ⟨hsp, hnc, hny⟩ := hB0.sflatW_ok reg hr hS i hi hlt
        simp only [Option.elim_some, Option.bind_some]
        rw [viewB_qOfCol_nonSP q32 hsp, viewB_eq_vB_add q32 hsp,
          wViewB_eq_zero_of_not_com q32 hnc, ksConstB_eq_zero_of_not_Y hny, add_zero, add_zero]
      · simp
    · unfold regSumT
      refine regSumW_congr Ti1 _ fun reg hr hS i hi ↦ ?_
      dsimp only [pW]
      split_ifs with hlt
      · obtain ⟨hsp, hnc, hny⟩ := hB1.sflatW_ok reg hr hS i hi hlt
        simp only [Option.elim_some, Option.bind_some]
        rw [viewB_qOfCol_nonSP q32 hsp, viewB_eq_vB_add q32 hsp,
          wViewB_eq_zero_of_not_com q32 hnc, ksConstB_eq_zero_of_not_Y hny, add_zero, add_zero]
      · simp
  have hsigma : regB Ti0 Ti1 pwA pwB .sigma out.ry out.c0 out.c1 (colOf 21 q32) =
      out.c0 * regSumT Ti0 (· == .sigma) (fun y ↦ algebraMap K E2 (((pW Ti0 .sigma y).bind vB).elim 0 q)) out.ry +
      out.c1 * regSumT Ti1 (· == .sigma) (fun y ↦ algebraMap K E2 (((pW Ti1 .sigma y).bind vB).elim 0 q)) out.ry := by
    unfold regB zzB
    simp only [↓reduceIte, Nat.one_ne_zero]
    rw [hreg_copy Ti0 pwA hTi0 .sigma (by simp), hreg_copy Ti1 pwB hTi1 .sigma (by simp)]
    refine congrArg₂ (· + ·) (congrArg (out.c0 * ·) ?_) (congrArg (out.c1 * ·) ?_)
    · unfold regSumT
      refine regSumW_congr Ti0 _ fun reg hr hS i hi ↦ ?_
      obtain ⟨hsp, hnc, hny⟩ := hB0.sigmaW_ok reg hr hS i hi
      simp only [pW, Option.elim_some, Option.bind_some]
      rw [viewB_qOfCol_nonSP q32 hsp, viewB_eq_vB_add q32 hsp,
        wViewB_eq_zero_of_not_com q32 hnc, ksConstB_eq_zero_of_not_Y hny, add_zero, add_zero]
    · unfold regSumT
      refine regSumW_congr Ti1 _ fun reg hr hS i hi ↦ ?_
      obtain ⟨hsp, hnc, hny⟩ := hB1.sigmaW_ok reg hr hS i hi
      simp only [pW, Option.elim_some, Option.bind_some]
      rw [viewB_qOfCol_nonSP q32 hsp, viewB_eq_vB_add q32 hsp,
        wViewB_eq_zero_of_not_com q32 hnc, ksConstB_eq_zero_of_not_Y hny, add_zero, add_zero]
  have hks : regB Ti0 Ti1 pwA pwB .ks out.ry out.c0 out.c1 (colOf 21 q32) =
      (out.c0 * regSumT Ti0 (· == .ks) (fun y ↦ algebraMap K E2 (((pW Ti0 .ks y).bind vB).elim 0 q)) out.ry +
       out.c1 * regSumT Ti1 (· == .ks) (fun y ↦ algebraMap K E2 (((pW Ti1 .ks y).bind vB).elim 0 q)) out.ry) +
      (out.c0 * ksConstSumE Ti0 out.ry + out.c1 * ksConstSumE Ti1 out.ry) := by
    unfold regB zzB ksConstSumE
    simp only [↓reduceIte, Nat.one_ne_zero]
    rw [hreg_copy Ti0 pwA hTi0 .ks (by simp), hreg_copy Ti1 pwB hTi1 .ks (by simp)]
    have h0 : regSumT Ti0 (· == .ks) (fun y ↦ (pW Ti0 .ks y).elim 0 fun w ↦ algebraMap K E2 (viewB (qOfCol (colOf 21 q32)) w)) out.ry =
        regSumT Ti0 (· == .ks) (fun y ↦ algebraMap K E2 (((pW Ti0 .ks y).bind vB).elim 0 q)) out.ry +
        regSumT Ti0 (· == .ks) (fun y ↦ algebraMap K E2 (ksConstB (Ti0.ksW y))) out.ry := by
      unfold regSumT; rw [← regSumW_add]
      refine regSumW_congr Ti0 _ fun reg hr hS i hi ↦ ?_
      obtain ⟨hsp, hnc⟩ := hB0.ksW_ok reg hr hS i hi
      simp only [pW, Option.elim_some, Option.bind_some]
      rw [viewB_qOfCol_nonSP q32 hsp, viewB_eq_vB_add q32 hsp, wViewB_eq_zero_of_not_com q32 hnc, add_zero,
        map_add, mul_add]
    have h1 : regSumT Ti1 (· == .ks) (fun y ↦ (pW Ti1 .ks y).elim 0 fun w ↦ algebraMap K E2 (viewB (qOfCol (colOf 21 q32)) w)) out.ry =
        regSumT Ti1 (· == .ks) (fun y ↦ algebraMap K E2 (((pW Ti1 .ks y).bind vB).elim 0 q)) out.ry +
        regSumT Ti1 (· == .ks) (fun y ↦ algebraMap K E2 (ksConstB (Ti1.ksW y))) out.ry := by
      unfold regSumT; rw [← regSumW_add]
      refine regSumW_congr Ti1 _ fun reg hr hS i hi ↦ ?_
      obtain ⟨hsp, hnc⟩ := hB1.ksW_ok reg hr hS i hi
      simp only [pW, Option.elim_some, Option.bind_some]
      rw [viewB_qOfCol_nonSP q32 hsp, viewB_eq_vB_add q32 hsp, wViewB_eq_zero_of_not_com q32 hnc, add_zero,
        map_add, mul_add]
    rw [h0, h1]; ring
  have hcomBounds : ∀ (copy : ℕ) (Ti : TInst6) (hB : RegBoundsOkB copy Ti) (reg : YReg),
      reg ∈ Ti.lay.yregs → (reg.src == .com) = true → ∀ i < 2 ^ reg.log,
      75 * 2 ^ 12 ≤ Ti.comW (reg.base + i) ∧
      ¬ (96 * 2 ^ 12 ≤ Ti.comW (reg.base + i) ∧ Ti.comW (reg.base + i) < 121 * 2 ^ 12) := by
    intro copy Ti hB reg hreg hS i hi
    have hmem : reg ∈ Ti.lay.yregs.filter (fun r ↦ r.src == .com) := List.mem_filter.mpr ⟨hreg, hS⟩
    rw [hB.comFilter, List.mem_singleton] at hmem
    subst hmem
    dsimp only at hi ⊢
    rw [hB.comW_eq _ (by omega)]
    split_ifs <;> omega
  have hcom : regB Ti0 Ti1 pwA pwB .com out.ry out.c0 out.c1 (colOf 21 q32) =
      (out.c0 * regSumT Ti0 (· == .com) (fun y ↦ algebraMap K E2 (((pW Ti0 .com y).bind vB).elim 0 q)) out.ry +
       out.c1 * regSumT Ti1 (· == .com) (fun y ↦ algebraMap K E2 (((pW Ti1 .com y).bind vB).elim 0 q)) out.ry) +
      out.wEval := by
    unfold regB zzB
    simp only [↓reduceIte, Nat.one_ne_zero]
    rw [hreg_copy Ti0 pwA hTi0 .com (by simp), hreg_copy Ti1 pwB hTi1 .com (by simp), ← hw]
    unfold wBitTrue
    have h0 : regSumT Ti0 (· == .com) (fun y ↦ (pW Ti0 .com y).elim 0 fun w ↦ algebraMap K E2 (viewB (qOfCol (colOf 21 q32)) w)) out.ry =
        regSumT Ti0 (· == .com) (fun y ↦ algebraMap K E2 (((pW Ti0 .com y).bind vB).elim 0 q)) out.ry +
        ∑ idx ∈ range 11, eqAtF (out.ry.drop 14) (NodeB.wChunks0.getD idx 0) *
          ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 idx u) := by
      rw [← regSumT_com_wViewB_0 Ti0 hB0 out hry q32]
      unfold regSumT; rw [← regSumW_add]
      refine regSumW_congr Ti0 _ fun reg hr hS i hi ↦ ?_
      obtain ⟨hsp, hny⟩ := hcomBounds 0 Ti0 hB0 reg hr hS i hi
      simp only [pW, Option.elim_some, Option.bind_some]
      rw [viewB_qOfCol_nonSP q32 hsp, viewB_eq_vB_add q32 hsp, ksConstB_eq_zero_of_not_Y hny, add_zero,
        map_add, mul_add]
    have h1 : regSumT Ti1 (· == .com) (fun y ↦ (pW Ti1 .com y).elim 0 fun w ↦ algebraMap K E2 (viewB (qOfCol (colOf 21 q32)) w)) out.ry =
        regSumT Ti1 (· == .com) (fun y ↦ algebraMap K E2 (((pW Ti1 .com y).bind vB).elim 0 q)) out.ry +
        ∑ idx ∈ range 12, eqAtF (out.ry.drop 14) (NodeB.wChunks1.getD idx 0) *
          ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 (11 + idx) u) := by
      rw [← regSumT_com_wViewB_1 Ti1 hB1 out hry q32]
      unfold regSumT; rw [← regSumW_add]
      refine regSumW_congr Ti1 _ fun reg hr hS i hi ↦ ?_
      obtain ⟨hsp, hny⟩ := hcomBounds 1 Ti1 hB1 reg hr hS i hi
      simp only [pW, Option.elim_some, Option.bind_some]
      rw [viewB_qOfCol_nonSP q32 hsp, viewB_eq_vB_add q32 hsp, ksConstB_eq_zero_of_not_Y hny, add_zero,
        map_add, mul_add]
    rw [h0, h1]; ring
  simp only [Lvm6.StackClaim6.Holds, regionTotalB, add_mul, Finset.sum_add_distrib] at hreg20
  rw [part_vB .com, part_vB .sflat, part_vB .sigma, part_vB .ks] at hreg20
  unfold RegsB
  rw [hsflat, hsigma, hks, hcom, ← hreg20]
  ring

/-! ## Multiaffinity -/

theorem isMA_wtB (ν : ℕ) (o : Option ℕ) : IsMA ν (wtB o) := by
  unfold wtB
  cases o.bind vB with
  | none => exact isMA_const 0 ν
  | some i => exact isMA_eqAtF ν i

theorem isMA_regSumB (Ti : TInst6) (s : YSrc) (r : List E2) (ν : ℕ) :
    IsMA ν (fun X ↦ regSumT Ti (· == s) (fun y ↦ wtB (pW Ti s y) X) r) := by
  refine (isMA_listSum (fun reg X ↦ if (reg.src == s) = true then ((List.range (2 ^ reg.log)).map
    fun i ↦ eqAtF r (reg.base + i) * wtB (pW Ti s (reg.base + i)) X).sum else 0) Ti.lay.yregs
      fun reg _ ↦ ?_).congr fun X _ ↦ by simp only [regSumT, regSumW]
  by_cases hS : (reg.src == s) = true
  · exact (isMA_listSum (fun i X ↦ eqAtF r (reg.base + i) * wtB (pW Ti s (reg.base + i)) X)
      (List.range (2 ^ reg.log)) fun i _ ↦ (isMA_wtB ν _).smul _).congr fun X _ ↦ by simp [hS]
  · exact (isMA_const 0 ν).congr fun X _ ↦ by simp [hS]

theorem isMA_regClaimB (Ti0 Ti1 : TInst6) (s : YSrc) (ry : List E2) (c0 c1 v : E2) (ν : ℕ) :
    IsMA ν (regClaimB Ti0 Ti1 s ry c0 c1 v).1 :=
  IsMA.add (IsMA.smul c0 (isMA_regSumB Ti0 s ry ν))
    (IsMA.smul c1 (isMA_regSumB Ti1 s ry ν))

end Lvm6.PhB
