-- Shape B typed claims on the B stack (`A3b`: `M = 21` `K`-words / `M_32 = 22` `GF(2^32)`-words,
-- two-circuit `Phi_two` (`Ti0` Copy 0 `P17` + `Ti1` Copy 1 `Pure-Leaf_16`), `liftTower` tower bridge,
-- `W = h31` `13` bit planes in `lo32(h31)` via direct `SliceClaim32` without `liftWSlices`).
import Lvm6PhBTySpec
import Lvm6NodeBReloc
import Lvm6MultiaffPhases
import Lvm6KBridge

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open Lvm6.Ty (TInst6 regSumT regSumW zwE L6 toPair
  boolPt_eq_bitsF colOf colOf_getD regSumW_congr regSumW_mul sum_regSumW src?_mem kG_ofBF64)
open Lvm6.NodeB (vB viewB wViewB viewB_eq_vB_add_wViewB viewB_eq_vB_of_range)
open Lvm6.Tower32 (unpackStack32 liftTower liftTower_holds_iff liftTower_multiaffine
  tau32E2 frobE2 invFrobE2 invFrobE2_mul invFrobE2_zero invFrobE2_eqAtF sum_bitOf32_eq_frob32)
open Finset

attribute [local irreducible] Lvm6.NodeB.vB Lvm6.NodeB.comPages0 Lvm6.NodeB.comPages1

/-! ## Words and weights (`M = 21` `K`-words, two-circuit `Ti0` / `Ti1`) -/

/-- The P17/Leaf stack word of region word `y` of source `s`. -/
def pW (Ti : TInst6) (s : YSrc) (y : ℕ) : ℕ :=
  match s with
  | .com => Ti.comW y
  | .ks => Ti.ksW y
  | .sflat => if Ti.sflatW y < 2 ^ 16 then Ty.recOff + Ti.sflatW y else 0
  | .sigma => if Ti.sigmaW y < 2 ^ 16 then Ty.recOff + Ti.sigmaW y else 0
  | _ => 0

/-- Copy `t`'s `M = 21` `K`-stack weight of P17/Leaf word `n` (direct `vB` relocation without `W = h31`). -/
def wtB (t n : ℕ) (X : List E2) : E2 := (vB t n).elim 0 fun i ↦ eqAtF X i

/-- **A region claim of shape B (`21` `K`-vars)**: Copy 0 (`Ti0`) + Copy 1 (`Ti1`), weighted by `(c0, c1)`. -/
def regClaimB (Ti0 Ti1 : TInst6) (s : YSrc) (ry : List E2) (c0 c1 v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦
    c0 * regSumT Ti0 (· == s) (fun y ↦ wtB 0 (pW Ti0 s y) X) ry +
    c1 * regSumT Ti1 (· == s) (fun y ↦ wtB 1 (pW Ti1 s y) X) ry, v)

/-- The single combined committed non-`W` region claim on `21` `K`-vars (`com + sflat + sigma + ks`). -/
def regionTotalB (Ti0 Ti1 : TInst6) (ry : List E2) (c0 c1 v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦ (regClaimB Ti0 Ti1 .com ry c0 c1 0).1 X + (regClaimB Ti0 Ti1 .sflat ry c0 c1 0).1 X +
    (regClaimB Ti0 Ti1 .sigma ry c0 c1 0).1 X + (regClaimB Ti0 Ti1 .ks ry c0 c1 0).1 X, v)

/-- **The shape-B typed stack claim on `M_32 = 22` `GF(2^32)`-vars**: `liftTower` of `regionTotalB`. -/
noncomputable def claimsOnStackB (Ti0 Ti1 : TInst6) (out : OutB) : List Lvm6.StackClaim6 :=
  [liftTower (regionTotalB Ti0 Ti1 out.ry out.c0 out.c1 (sumF out.rv))]

/-! ## Merged `W = h31` Direct-Frobenius weight on `M_32 = 22` `GF(2^32)`-vars -/

/-- Per-plane weight of `W = h31` (`0..7` Copy 0 `wHalfs0`, `8..12` Copy 1 `wHalfs1`, `13..31` zero). -/
def wPlaneWt {F : Type} [Field F] (ry : List F) (c0 c1 : F) (b : ℕ) : F :=
  if b < 8 then c0 * eqAtF (ry.drop 16) (NodeB.wHalfs0.getD b 0)
  else if b < 13 then c1 * eqAtF (ry.drop 16) (NodeB.wHalfs1.getD (b - 8) 0)
  else 0

/-- True merged `W = h31` contribution on `q32` (`q = unpackStack32 q32`) at `(ry, c0, c1)`. -/
def wBitTrue (q32 : Lvm6.Stack) (ry : List E2) (c0 c1 : E2) : E2 :=
  c0 * (∑ idx ∈ range 8, eqAtF (ry.drop 16) (NodeB.wHalfs0.getD idx 0) *
    ∑ u ∈ range (2 ^ 16), eqAtF (ry.take 16) u * algebraMap K E2 (NodeB.wBit (unpackStack32 q32) idx u)) +
  c1 * (∑ idx ∈ range 5, eqAtF (ry.drop 16) (NodeB.wHalfs1.getD idx 0) *
    ∑ u ∈ range (2 ^ 16), eqAtF (ry.take 16) u * algebraMap K E2 (NodeB.wBit (unpackStack32 q32) (8 + idx) u))

/-- Direct-Frobenius conjugate `k : Fin 32` stack weight of merged `W = h31` (`22` vars). -/
noncomputable def wFrobWtB (out : OutB) (k : Fin 32) (X : List E2) : E2 :=
  (∑ b : Fin 32, tau32E2 b * invFrobE2 k.1 (wPlaneWt out.ry out.c0 out.c1 b.1)) *
    Lvm6.eqPt ((0 : E2) :: (List.ofFn (fun i : Fin 16 ↦ invFrobE2 k.1 (out.ry.getD i.1 0)) ++ bitsF 31 5)) X

theorem isMA_wFrobWtB (out : OutB) (k : Fin 32) : IsMA 22 (wFrobWtB out k) :=
  (isMA_eqPt _ 22).smul _

/-- Static `com` and `ks` region properties needed to decompose `viewB` into `vB + wViewB`. -/
structure ComRegOk (Ti : TInst6) : Prop where
  comFilter : Ti.lay.yregs.filter (fun r ↦ r.src == .com) = [⟨0, 20, .com⟩]
  comW_eq : ∀ y < 2 ^ 20, Ti.comW y = 3 * 2 ^ 20 + y
  ksW_lt : ∀ y, Ti.ksW y < 3 * 2 ^ 20
  ksW_nonSP : ∀ y, ¬ (2 ^ 21 ≤ Ti.ksW y ∧ Ti.ksW y < 2 ^ 21 + 200 * 2 ^ 12)

/-! ## Direct `W = h31` soundness on `Subfield32.low`-valued `q32` -/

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

/-- For `j < 32` and `a0, a1 ∈ Subfield32.low`, bit `j` of `decode(a0 + g * a1)` equals `bitOf32 a0 j`. -/
theorem wBit_unpack32 (q32 : Lvm6.Stack) (hlow : ∀ idx < 2 ^ 22, q32 idx ∈ Lvm6.Subfield32.low)
    {j u : ℕ} (hj : j < 32) (hu : u < 2 ^ 16) :
    algebraMap K E2 (NodeB.wBit (unpackStack32 q32) j u) =
      Lvm6.Ring32.bitOf32 (q32 (2 * (31 * 2 ^ 16 + u))) ⟨j, hj⟩ := by
  set w := 31 * 2 ^ 16 + u
  have h0 : q32 (2 * w) ∈ Lvm6.Subfield32.low := hlow (2 * w) (by omega)
  have h1 : q32 (2 * w + 1) ∈ Lvm6.Subfield32.low := hlow (2 * w + 1) (by omega)
  obtain ⟨h0lt, h0pt⟩ := Lvm6.Subfield32.decode_low h0
  obtain ⟨h1lt, h1pt⟩ := Lvm6.Subfield32.decode_low h1
  set d0 := Lvm6.Subfield32.decode (q32 (2 * w)).toBitVec.toNat
  set d1 := Lvm6.Subfield32.decode (q32 (2 * w + 1)).toBitVec.toNat
  have hvlt : d0 + d1 * 2 ^ 32 < 2 ^ 64 := by
    have : d0 + d1 * 2 ^ 32 < 2 ^ 32 + 2 ^ 32 * 2 ^ 32 := by nlinarith
    omega
  have huEq : unpackStack32 q32 w = Lvm6.Subfield32.point (d0 + d1 * 2 ^ 32) := by
    unfold unpackStack32
    rw [← h0pt, ← h1pt, ← Lvm6.Ring32.point_split32 h0lt h1lt]
  have hlane : (K.lane (unpackStack32 q32 w)).toNat = Lvm6.Subfield32.encode (d0 + d1 * 2 ^ 32) := by
    rw [huEq, Lvm6.Subfield32.point]
    change (BF64.ofBitVec (BitVec.ofNat 64 (Lvm6.Subfield32.encode (d0 + d1 * 2 ^ 32)))).toBitVec.toNat = _
    rw [BF64.toBitVec_ofBitVec, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Lvm6.Subfield32.encode_bounded hvlt)
  have hdec : Lvm6.Subfield32.decode (K.lane (unpackStack32 q32 w)).toNat = d0 + d1 * 2 ^ 32 := by
    rw [hlane, Lvm6.Subfield32.decode_encode]
  have htb : (d0 + d1 * 2 ^ 32).testBit j = d0.testBit j := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsp : d1 * 2 ^ 32 = (d1 * 2 ^ (32 - j)) * 2 ^ j := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    have hd : (d0 + d1 * 2 ^ 32) / 2 ^ j = d0 / 2 ^ j + d1 * 2 ^ (32 - j) := by
      rw [hsp, Nat.add_mul_div_right _ _ (by positivity)]
    rw [hd]
    obtain ⟨k, hk⟩ : 2 ∣ d1 * 2 ^ (32 - j) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) d1
    rw [hk, Nat.add_mul_mod_self_left]
  unfold NodeB.wBit Lvm6.Ring32.bitOf32
  change (algebraMap K E2) (if (Lvm6.Subfield32.decode (K.lane (unpackStack32 q32 w)).toNat).testBit j then 1 else 0) = _
  rw [hdec, htb]
  change (algebraMap K E2) (if d0.testBit j then 1 else 0) = if d0.testBit j then 1 else 0
  split_ifs <;> simp

/-- **Exact Direct-Frobenius soundness of merged `W = h31`** on any `Subfield32.low`-valued `q32`:
the Frobenius trace of the 32 conjugate `wFrobWtB` evaluations equals `wBitTrue`. -/
theorem wFrobWtB_sum (out : OutB) (hry : 16 ≤ out.ry.length) (q32 : Lvm6.Stack)
    (hlow : ∀ idx < 2 ^ 22, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 22), wFrobWtB out k (Lvm6.boolPt 22 idx) * Lvm6.Ring.ofK2 (q32 idx)) =
    wBitTrue q32 out.ry out.c0 out.c1 := by
  let pt0 : List E2 := (0 : E2) :: (out.ry.take 16 ++ bitsF 31 5)
  have hpt16 : List.ofFn (fun i : Fin 16 ↦ out.ry.getD i.1 0) = out.ry.take 16 := by
    apply List.ext_getElem (by simp [hry])
    intro i hi _
    simp only [List.getElem_ofFn, List.getElem_take]
    exact List.getD_eq_getElem _ _ (by simp at hi; omega)
  have hptLen : pt0.length = 22 := by simp [pt0, hry]
  let W : Fin 32 → ℕ → E2 := fun b idx ↦ wPlaneWt out.ry out.c0 out.c1 b.1 * Lvm6.eqPt pt0 (Lvm6.boolPt 22 idx)
  have heqK : ∀ (k : Fin 32) (idx : ℕ),
      Lvm6.eqPt ((0 : E2) :: (List.ofFn (fun i : Fin 16 ↦ invFrobE2 k.1 (out.ry.getD i.1 0)) ++ bitsF 31 5))
          (Lvm6.boolPt 22 idx) =
        invFrobE2 k.1 (Lvm6.eqPt pt0 (Lvm6.boolPt 22 idx)) := by
    intro k idx
    have hptK : ((0 : E2) :: (List.ofFn (fun i : Fin 16 ↦ invFrobE2 k.1 (out.ry.getD i.1 0)) ++ bitsF 31 5)) =
        pt0.map (invFrobE2 k.1) := by
      simp only [pt0, List.map_cons, invFrobE2_zero, List.map_append, ← hpt16, List.map_ofFn]
      congr 2
      have hbf : ∀ n m, (bitsF n m : List E2).map (invFrobE2 k.1) = bitsF n m := by
        intro n m
        induction m generalizing n with
        | zero => rfl
        | succ m ih =>
          simp only [bitsF, List.map_cons, ih]
          congr 1
          split_ifs <;> simp [Lvm6.Tower32.invFrobE2_one, invFrobE2_zero]
      exact (hbf 31 5).symm
    have hptKLen : (pt0.map (invFrobE2 k.1)).length = 22 := by simp [hptLen]
    rw [hptK, show (22 : ℕ) = (pt0.map (invFrobE2 k.1)).length from hptKLen.symm, Lvm6.K.eqPt_boolPt,
      show (pt0.map (invFrobE2 k.1)).length = pt0.length by simp, Lvm6.K.eqPt_boolPt, invFrobE2_eqAtF]
  have hwt : ∀ (k : Fin 32) (idx : Fin (2 ^ 22)),
      wFrobWtB out k (Lvm6.boolPt 22 idx) = ∑ b : Fin 32, tau32E2 b * invFrobE2 k.1 (W b idx.1) := by
    intro k idx
    unfold wFrobWtB
    rw [heqK k idx.1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [W]
    rw [invFrobE2_mul]; ring
  have hL : ∑ k : Fin 32, frobE2 k.1
        (∑ idx : Fin (2 ^ 22), wFrobWtB out k (Lvm6.boolPt 22 idx) * Lvm6.Ring.ofK2 (q32 idx)) =
      ∑ idx : Fin (2 ^ 22), ∑ b : Fin 32, W b idx.1 * Lvm6.Ring32.bitOf32 (q32 idx.1) b := by
    rw [sum_bitOf32_eq_frob32 22 q32 (fun x ↦ hlow x.1 x.2) W]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (frobE2 k.1) (Finset.sum_congr rfl fun idx _ ↦ ?_)
    rw [hwt k idx]
  rw [hL, Finset.sum_comm]
  have hplane : ∀ b : Fin 32,
      ∑ idx : Fin (2 ^ 22), Lvm6.eqPt pt0 (Lvm6.boolPt 22 idx) * Lvm6.Ring32.bitOf32 (q32 idx) b =
        ∑ u ∈ range (2 ^ 16), eqAtF (out.ry.take 16) u * algebraMap K E2 (NodeB.wBit (unpackStack32 q32) b.1 u) := by
    intro b
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ Lvm6.eqPt pt0 (Lvm6.boolPt 22 x) * Lvm6.Ring32.bitOf32 (q32 x) b),
      show (2 : ℕ) ^ 22 = 2 * 2 ^ 21 by norm_num, sum_range_two_mulW, Finset.sum_add_distrib]
    have hodd : ∑ w ∈ range (2 ^ 21), Lvm6.eqPt pt0 (Lvm6.boolPt 22 (2 * w + 1)) *
        Lvm6.Ring32.bitOf32 (q32 (2 * w + 1)) b = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      rw [Lvm6.Tower32.boolPt_succ_two_mul_add_one]
      simp [pt0, Lvm6.eqPt, CharTwo.add_self_eq_zero]
    rw [hodd, add_zero]
    have hev : ∀ w ∈ range (2 ^ 21),
        Lvm6.eqPt pt0 (Lvm6.boolPt 22 (2 * w)) = eqAtF (out.ry.take 16 ++ bitsF 31 5) w := fun w _ ↦ by
      rw [Lvm6.Tower32.boolPt_succ_two_mul]
      unfold pt0 Lvm6.eqPt
      simp only [List.zipWith_cons_cons, List.prod_cons, zero_mul, add_zero, zero_add, one_mul]
      change Lvm6.eqPt (out.ry.take 16 ++ bitsF 31 5) (Lvm6.boolPt 21 w) = _
      rw [show (21 : ℕ) = (out.ry.take 16 ++ bitsF 31 5).length by simp [hry], Lvm6.K.eqPt_boolPt]
    rw [Finset.sum_congr rfl fun w hw ↦ by rw [hev w hw],
      show (2 : ℕ) ^ 21 = 32 * 2 ^ 16 by norm_num, sum_range_mul 32 (2 ^ 16)]
    rw [Finset.sum_eq_single 31]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu' : u < 2 ^ 16 := Finset.mem_range.mp hu
      have heq : eqAtF (out.ry.take 16 ++ bitsF 31 5) (31 * 2 ^ 16 + u) = eqAtF (out.ry.take 16) u := by
        rw [eqAtF_append, eqAtF_mod (out.ry.take 16), List.length_take, Nat.min_eq_left hry,
          show (31 * 2 ^ 16 + u) % 2 ^ 16 = u by omega,
          show (31 * 2 ^ 16 + u) / 2 ^ 16 = 31 by omega,
          eqAtF_bitsF_lt (by norm_num : 31 < 2 ^ 5) (by norm_num : 31 < 2 ^ 5)]
        simp
      rw [heq, wBit_unpack32 q32 hlow b.2 hu']
    · intro h hh hne
      have hh' : h < 32 := Finset.mem_range.mp hh
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hu' : u < 2 ^ 16 := Finset.mem_range.mp hu
      have heq : eqAtF (out.ry.take 16 ++ bitsF 31 5) (h * 2 ^ 16 + u) = 0 := by
        rw [eqAtF_append, List.length_take, Nat.min_eq_left hry,
          show (h * 2 ^ 16 + u) / 2 ^ 16 = h by omega,
          eqAtF_bitsF_lt (by norm_num : 31 < 2 ^ 5) (by omega : h < 2 ^ 5),
          ite_eq_right hne, mul_zero]
      rw [heq, zero_mul]
    · intro h31; exact absurd (Finset.mem_range.mpr (by norm_num : 31 < 32)) h31
  have hsumB : ∑ b : Fin 32, ∑ idx : Fin (2 ^ 22), W b idx.1 * Lvm6.Ring32.bitOf32 (q32 idx.1) b =
      ∑ b ∈ range 32, wPlaneWt out.ry out.c0 out.c1 b *
        ∑ u ∈ range (2 ^ 16), eqAtF (out.ry.take 16) u * algebraMap K E2 (NodeB.wBit (unpackStack32 q32) b u) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [W]
    simp_rw [mul_assoc, ← Finset.mul_sum, hplane b]
  rw [hsumB, show (32 : ℕ) = (8 + 5) + 19 from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have hz19 : ∑ j ∈ range 19, wPlaneWt out.ry out.c0 out.c1 (8 + 5 + j) *
      ∑ u ∈ range (2 ^ 16), eqAtF (out.ry.take 16) u *
        algebraMap K E2 (NodeB.wBit (unpackStack32 q32) (8 + 5 + j) u) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [wPlaneWt, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  rw [hz19, add_zero]
  unfold wBitTrue
  rw [Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) (Finset.sum_congr rfl fun j hj ↦ ?_)
  · have hj' := Finset.mem_range.mp hj
    rw [wPlaneWt, ite_eq_left hj']; ring
  · have hj' := Finset.mem_range.mp hj
    rw [wPlaneWt, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]; ring

/-! ## The index map stays in the `M = 21` unpacked `K`-stack (`< 2^21`) -/

theorem vB_lt {t w i : ℕ} (ht : t < 2) (h : vB t w = some i) : i < 2 ^ 21 :=
  NodeB.vB_lt ht h

theorem viewB_ge (t : ℕ) (q : Lvm6.Stack) {n : ℕ} (hn : 2 ^ 22 ≤ n) : viewB t q n = 0 := by
  unfold viewB
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

theorem viewB_zero (t : ℕ) (q : Lvm6.Stack) : viewB t q 0 = 0 := by
  unfold viewB
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- **The cube sum of one weight**: copy `t`'s weight of `n` against the `M = 21` `K`-stack reads `(vB t n).elim 0 q`. -/
theorem sum_wtB_vB {μ : ℕ} (hμ : 21 ≤ μ) {t : ℕ} (ht : t < 2) (n : ℕ) (q : Lvm6.Stack) :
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
      rw [eqAtF_bitsF_lt (Finset.mem_range.mp hx) hi, ite_eq_right (Ne.symm hne), zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h

/-! ## Region claims on `21` `K`-vars -/

theorem holds_regClaimB_vB (Ti0 Ti1 : TInst6) (s : YSrc) (ry : List E2) (c0 c1 v : E2) (q : Lvm6.Stack) :
    Lvm6.StackClaim6.Holds 21 (regClaimB Ti0 Ti1 s ry c0 c1 v) q ↔
      c0 * regSumT Ti0 (· == s)
        (fun y ↦ algebraMap K E2 ((vB 0 (pW Ti0 s y)).elim 0 q)) ry +
      c1 * regSumT Ti1 (· == s)
        (fun y ↦ algebraMap K E2 ((vB 1 (pW Ti1 s y)).elim 0 q)) ry = v := by
  unfold Lvm6.StackClaim6.Holds regClaimB
  refine Eq.congr_left ?_
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun x ↦
    (c0 * regSumT Ti0 (· == s) (fun y ↦ wtB 0 (pW Ti0 s y) (Lvm6.boolPt 21 x)) ry +
     c1 * regSumT Ti1 (· == s) (fun y ↦ wtB 1 (pW Ti1 s y) (Lvm6.boolPt 21 x)) ry) *
    algebraMap K E2 (q x)) (2 ^ 21)]
  simp only [boolPt_eq_bitsF, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg (c0 * ·) ?_
    simp only [regSumT, regSumW_mul]
    rw [sum_regSumW]
    refine regSumW_congr Ti0 _ fun reg _ _ i _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_wtB_vB le_rfl (by norm_num)]
  · refine congrArg (c1 * ·) ?_
    simp only [regSumT, regSumW_mul]
    rw [sum_regSumW]
    refine regSumW_congr Ti1 _ fun reg _ _ i _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_wtB_vB le_rfl (by norm_num)]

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

/-- Copy 0's `W = h31` contribution (`wHalfs0`, 8 planes `0..7`) in terms of `NodeB.wBit`. -/
private theorem regSumT_com_wViewB_0 (Ti0 : TInst6) (hC0 : ComRegOk Ti0) (out : OutB)
    (hry : out.ry.length = yVars) (q32 : Lvm6.Stack) :
    regSumT Ti0 (· == .com) (fun y ↦ algebraMap K E2 (wViewB 0 (unpackStack32 q32) (pW Ti0 .com y)))
        out.ry =
      ∑ idx ∈ range 8, eqAtF (out.ry.drop 16) (NodeB.wHalfs0.getD idx 0) *
        ∑ u ∈ range (2 ^ 16), eqAtF (out.ry.take 16) u * algebraMap K E2 (NodeB.wBit (unpackStack32 q32) idx u) := by
  have hry16 : 16 ≤ out.ry.length := by rw [hry]; simp [yVars]
  have hr_split : ∀ h < 16, ∀ u < 2 ^ 16,
      eqAtF out.ry (h * 2 ^ 16 + u) = eqAtF (out.ry.take 16) u * eqAtF (out.ry.drop 16) h := fun h _ u hu ↦ by
    conv_lhs => rw [← List.take_append_drop 16 out.ry]
    rw [eqAtF_append, eqAtF_mod (out.ry.take 16), List.length_take, Nat.min_eq_left hry16,
      show (h * 2 ^ 16 + u) % 2 ^ 16 = u by omega, show (h * 2 ^ 16 + u) / 2 ^ 16 = h by omega]
  unfold regSumT
  rw [regSumW_filter_eq, hC0.comFilter]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.zero_add]
  rw [list_sum_map_range, show 2 ^ 20 = 16 * 2 ^ 16 by norm_num, sum_range_mul 16 (2 ^ 16)]
  have hslot : ∀ h ∈ range 16,
      ∑ u ∈ range (2 ^ 16), eqAtF out.ry (h * 2 ^ 16 + u) *
          algebraMap K E2 (wViewB 0 (unpackStack32 q32) (pW Ti0 .com (h * 2 ^ 16 + u))) =
        (NodeB.wSlot0 h).elim 0 fun idx ↦ eqAtF (out.ry.drop 16) h *
          ∑ u ∈ range (2 ^ 16), eqAtF (out.ry.take 16) u * algebraMap K E2 (NodeB.wBit (unpackStack32 q32) idx u) :=
    fun h hh ↦ by
      have hh' : h < 16 := Finset.mem_range.mp hh
      have hinner : ∀ u ∈ range (2 ^ 16),
          eqAtF out.ry (h * 2 ^ 16 + u) *
            algebraMap K E2 (wViewB 0 (unpackStack32 q32) (pW Ti0 .com (h * 2 ^ 16 + u))) =
          (NodeB.wSlot0 h).elim 0 fun idx ↦
            eqAtF (out.ry.drop 16) h *
              (eqAtF (out.ry.take 16) u * algebraMap K E2 (NodeB.wBit (unpackStack32 q32) idx u)) := by
        intro u hu
        have hu' : u < 2 ^ 16 := Finset.mem_range.mp hu
        have hy : h * 2 ^ 16 + u < 2 ^ 20 := by omega
        rw [pW, hC0.comW_eq _ hy, hr_split h hh' u hu']
        unfold wViewB NodeB.wPlaneOpt
        by_cases h13 : h < 13
        · have hbound : 3 * 2 ^ 20 ≤ 3 * 2 ^ 20 + (h * 2 ^ 16 + u) ∧
              3 * 2 ^ 20 + (h * 2 ^ 16 + u) < 3 * 2 ^ 20 + 13 * 2 ^ 16 := by omega
          simp only [hbound, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [show (h * 2 ^ 16 + u) / 2 ^ 16 = h by omega, show (h * 2 ^ 16 + u) % 2 ^ 16 = u by omega]
          cases hs : NodeB.wSlot0 h with
          | none => simp
          | some idx => simp only [Option.elim_some]; ring
        · have hnb : ¬(3 * 2 ^ 20 ≤ 3 * 2 ^ 20 + (h * 2 ^ 16 + u) ∧
              3 * 2 ^ 20 + (h * 2 ^ 16 + u) < 3 * 2 ^ 20 + 13 * 2 ^ 16) := by omega
          simp only [hnb, ↓reduceIte, map_zero, mul_zero]
          have hnone : NodeB.wSlot0 h = none := by
            rcases (show h = 13 ∨ h = 14 ∨ h = 15 by omega) with rfl | rfl | rfl <;> rfl
          rw [hnone]; rfl
      rw [Finset.sum_congr rfl hinner]
      cases hs : NodeB.wSlot0 h with
      | none => simp
      | some idx => simp only [Option.elim_some, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hslot]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, NodeB.wSlot0, NodeB.wHalfs0,
    Option.elim_none, Option.elim_some, List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- Copy 1's `W = h31` contribution (`wHalfs1`, 5 planes `8..12`) in terms of `NodeB.wBit`. -/
private theorem regSumT_com_wViewB_1 (Ti1 : TInst6) (hC1 : ComRegOk Ti1) (out : OutB)
    (hry : out.ry.length = yVars) (q32 : Lvm6.Stack) :
    regSumT Ti1 (· == .com) (fun y ↦ algebraMap K E2 (wViewB 1 (unpackStack32 q32) (pW Ti1 .com y)))
        out.ry =
      ∑ idx ∈ range 5, eqAtF (out.ry.drop 16) (NodeB.wHalfs1.getD idx 0) *
        ∑ u ∈ range (2 ^ 16), eqAtF (out.ry.take 16) u * algebraMap K E2 (NodeB.wBit (unpackStack32 q32) (8 + idx) u) := by
  have hry16 : 16 ≤ out.ry.length := by rw [hry]; simp [yVars]
  have hr_split : ∀ h < 16, ∀ u < 2 ^ 16,
      eqAtF out.ry (h * 2 ^ 16 + u) = eqAtF (out.ry.take 16) u * eqAtF (out.ry.drop 16) h := fun h _ u hu ↦ by
    conv_lhs => rw [← List.take_append_drop 16 out.ry]
    rw [eqAtF_append, eqAtF_mod (out.ry.take 16), List.length_take, Nat.min_eq_left hry16,
      show (h * 2 ^ 16 + u) % 2 ^ 16 = u by omega, show (h * 2 ^ 16 + u) / 2 ^ 16 = h by omega]
  unfold regSumT
  rw [regSumW_filter_eq, hC1.comFilter]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.zero_add]
  rw [list_sum_map_range, show 2 ^ 20 = 16 * 2 ^ 16 by norm_num, sum_range_mul 16 (2 ^ 16)]
  have hslot : ∀ h ∈ range 16,
      ∑ u ∈ range (2 ^ 16), eqAtF out.ry (h * 2 ^ 16 + u) *
          algebraMap K E2 (wViewB 1 (unpackStack32 q32) (pW Ti1 .com (h * 2 ^ 16 + u))) =
        (NodeB.wSlot1 h).elim 0 fun idx ↦ eqAtF (out.ry.drop 16) h *
          ∑ u ∈ range (2 ^ 16), eqAtF (out.ry.take 16) u * algebraMap K E2 (NodeB.wBit (unpackStack32 q32) (8 + idx) u) :=
    fun h hh ↦ by
      have hh' : h < 16 := Finset.mem_range.mp hh
      have hinner : ∀ u ∈ range (2 ^ 16),
          eqAtF out.ry (h * 2 ^ 16 + u) *
            algebraMap K E2 (wViewB 1 (unpackStack32 q32) (pW Ti1 .com (h * 2 ^ 16 + u))) =
          (NodeB.wSlot1 h).elim 0 fun idx ↦
            eqAtF (out.ry.drop 16) h *
              (eqAtF (out.ry.take 16) u * algebraMap K E2 (NodeB.wBit (unpackStack32 q32) (idx + 8) u)) := by
        intro u hu
        have hu' : u < 2 ^ 16 := Finset.mem_range.mp hu
        have hy : h * 2 ^ 16 + u < 2 ^ 20 := by omega
        rw [pW, hC1.comW_eq _ hy, hr_split h hh' u hu']
        unfold wViewB NodeB.wPlaneOpt
        by_cases h13 : h < 13
        · have hbound : 3 * 2 ^ 20 ≤ 3 * 2 ^ 20 + (h * 2 ^ 16 + u) ∧
              3 * 2 ^ 20 + (h * 2 ^ 16 + u) < 3 * 2 ^ 20 + 13 * 2 ^ 16 := by omega
          simp only [hbound, and_self, ↓reduceIte, Nat.add_sub_cancel_left, show ¬ ((1 : ℕ) = 0) by decide]
          rw [show (h * 2 ^ 16 + u) / 2 ^ 16 = h by omega, show (h * 2 ^ 16 + u) % 2 ^ 16 = u by omega]
          cases hs : NodeB.wSlot1 h with
          | none => simp
          | some idx => simp only [Option.map_some, Option.elim_some]; ring
        · have hnb : ¬(3 * 2 ^ 20 ≤ 3 * 2 ^ 20 + (h * 2 ^ 16 + u) ∧
              3 * 2 ^ 20 + (h * 2 ^ 16 + u) < 3 * 2 ^ 20 + 13 * 2 ^ 16) := by omega
          simp only [hnb, ↓reduceIte, map_zero, mul_zero]
          have hnone : NodeB.wSlot1 h = none := by
            rcases (show h = 13 ∨ h = 14 ∨ h = 15 by omega) with rfl | rfl | rfl <;> rfl
          rw [hnone]; rfl
      rw [Finset.sum_congr rfl hinner]
      cases hs : NodeB.wSlot1 h with
      | none => simp
      | some idx => simp only [Option.elim_some, ← Finset.mul_sum, Nat.add_comm idx 8]
  rw [Finset.sum_congr rfl hslot]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, NodeB.wSlot1, NodeB.wHalfs1,
    Option.elim_none, Option.elim_some, List.getD_cons_zero, List.getD_cons_succ]
  ring

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK)

/-- Copy `t`'s word at a region word of source `s ∈ {com, ks, sflat, σ′}` is the view's at `pW s`. -/
theorem zwE_view (q : Column 21 × Column 16) (t : ℕ) (s : YSrc)
    (hs : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma) {y : ℕ} (hy : (tiOfB Ti0 Ti1 t).src? y = some s) :
    Ty.zwE (zzB Ti0 Ti1 pwA pwB q t) y = algebraMap K E2 (viewB t (sOfB q) (pW (tiOfB Ti0 Ti1 t) s y)) := by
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
    by_cases h : (tiOfB Ti0 Ti1 t).sflatW y < 2 ^ 16
    · have h' : (tiOfB Ti0 Ti1 t).sflatW y < 2 ^ L6.nuRec := h
      rw [dite_eq_left h', ite_eq_left h]
      simp [colOf]
    · have h' : ¬ (tiOfB Ti0 Ti1 t).sflatW y < 2 ^ L6.nuRec := h
      rw [dite_eq_right h', ite_eq_right h, viewB_zero]
      rfl
  · simp only [hy, pW]
    rw [kG_ofBF64]
    congr 1
    unfold TInst6.comCell
    by_cases h : (tiOfB Ti0 Ti1 t).sigmaW y < 2 ^ 16
    · have h' : (tiOfB Ti0 Ti1 t).sigmaW y < 2 ^ L6.nuRec := h
      rw [dite_eq_left h', ite_eq_left h]
      simp [colOf]
    · have h' : ¬ (tiOfB Ti0 Ti1 t).sigmaW y < 2 ^ L6.nuRec := h
      rw [dite_eq_right h', ite_eq_right h, viewB_zero]
      rfl

/-- **The region values of `OutTrueB` are the views' region sums.** -/
theorem regB_eq (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok) (q : Column 21 × Column 16) (s : YSrc)
    (hs : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma) (ry : List E2) (c0 c1 : E2) :
    regB Ti0 Ti1 pwA pwB s ry c0 c1 q =
      c0 * regSumT Ti0 (· == s) (fun y ↦ algebraMap K E2 (viewB 0 (sOfB q) (pW Ti0 s y))) ry +
      c1 * regSumT Ti1 (· == s) (fun y ↦ algebraMap K E2 (viewB 1 (sOfB q) (pW Ti1 s y))) ry := by
  have hc0 : regSumT Ti0 (· == s) (Ty.zwE (zzB Ti0 Ti1 pwA pwB q 0)) ry =
      regSumT Ti0 (· == s) (fun y ↦ algebraMap K E2 (viewB 0 (sOfB q) (pW Ti0 s y))) ry := by
    unfold regSumT
    refine regSumW_congr Ti0 _ fun reg hreg hS i hi ↦ ?_
    have hS' : reg.src = s := by simpa using hS
    exact congrArg (eqAtF ry (reg.base + i) * ·)
      (zwE_view Ti0 Ti1 pwA pwB q 0 s hs (by show Ti0.src? _ = some s; rw [src?_mem Ti0 hTi0 hreg hi, hS']))
  have hc1 : regSumT Ti1 (· == s) (Ty.zwE (zzB Ti0 Ti1 pwA pwB q 1)) ry =
      regSumT Ti1 (· == s) (fun y ↦ algebraMap K E2 (viewB 1 (sOfB q) (pW Ti1 s y))) ry := by
    unfold regSumT
    refine regSumW_congr Ti1 _ fun reg hreg hS i hi ↦ ?_
    have hS' : reg.src = s := by simpa using hS
    exact congrArg (eqAtF ry (reg.base + i) * ·)
      (zwE_view Ti0 Ti1 pwA pwB q 1 s hs (by show Ti1.src? _ = some s; rw [src?_mem Ti1 hTi1 hreg hi, hS']))
  unfold regB
  rw [hc0, hc1]

/-- Candidate pair of a `21`-var `K`-stack (`colOf 21 q`). -/
def toPairBK (q : Lvm6.Stack) : Column 21 × Column 16 := (colOf 21 q, colOf 16 fun _ ↦ 0)

theorem sOfB_toPairBK_lt (q : Lvm6.Stack) {x : ℕ} (hx : x < 2 ^ 21) : sOfB (toPairBK q) x = q x :=
  colOf_getD q hx

attribute [local irreducible] toPairBK

private theorem elim_congr {o : Option ℕ} {f g : ℕ → K} (h : ∀ i, o = some i → f i = g i) :
    o.elim 0 f = o.elim 0 g := by
  cases o with
  | none => rfl
  | some i => exact h i rfl

theorem viewB_sOfB_toPairBK (t : ℕ) (ht : t < 2) (q : Lvm6.Stack) {w : ℕ}
    (hsp : ¬ (2 ^ 21 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12)) :
    viewB t (sOfB (toPairBK q)) w = viewB t q w := by
  rw [viewB_eq_vB_add_wViewB t _ hsp, viewB_eq_vB_add_wViewB t _ hsp]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact elim_congr fun i hv ↦ sOfB_toPairBK_lt q (vB_lt ht hv)
  · unfold wViewB
    split_ifs with hw
    · refine elim_congr fun j _ ↦ ?_
      unfold NodeB.wBit
      have hlt : 31 * 2 ^ 16 + (w - 3 * 2 ^ 20) % 2 ^ 16 < 2 ^ 21 := by
        have := Nat.mod_lt (w - 3 * 2 ^ 20) (show 0 < 2 ^ 16 by norm_num)
        omega
      rw [sOfB_toPairBK_lt q hlt]
    · rfl

/-! ## All the typed claims (`M_32 = 22` via `liftTower`) -/

/-- **Non-`W` lifted region claim + merged `W = h31` scalar equality imply `RegsB`** on `q32`. -/
theorem holds_regionTotalB_and_wBit (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok) (hC0 : ComRegOk Ti0) (hC1 : ComRegOk Ti1)
    (out : OutB) (hry : out.ry.length = yVars) (q32 : Lvm6.Stack)
    (hreg : Lvm6.StackClaim6.Holds 22 (liftTower (regionTotalB Ti0 Ti1 out.ry out.c0 out.c1 (sumF out.rv))) q32)
    (hw : wBitTrue q32 out.ry out.c0 out.c1 = out.wEval) :
    RegsB Ti0 Ti1 pwA pwB out.ry out.c0 out.c1 out.rv out.wEval
      (toPairBK (unpackStack32 q32)) := by
  set q := unpackStack32 q32
  have hreg21 : Lvm6.StackClaim6.Holds 21 (regionTotalB Ti0 Ti1 out.ry out.c0 out.c1 (sumF out.rv)) q :=
    (liftTower_holds_iff 21 _ q32).mp hreg
  have part_vB (s : YSrc) :
      ∑ x : Fin (2 ^ 21), (regClaimB Ti0 Ti1 s out.ry out.c0 out.c1 0).1 (Lvm6.boolPt 21 x) * algebraMap K E2 (q x) =
        out.c0 * regSumT Ti0 (· == s)
          (fun y ↦ algebraMap K E2 ((vB 0 (pW Ti0 s y)).elim 0 q)) out.ry +
        out.c1 * regSumT Ti1 (· == s)
          (fun y ↦ algebraMap K E2 ((vB 1 (pW Ti1 s y)).elim 0 q)) out.ry :=
    (holds_regClaimB_vB Ti0 Ti1 s out.ry out.c0 out.c1 _ q).mpr rfl
  have part_nonW (s : YSrc) (hs : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma)
      (h0lt : ∀ y, pW Ti0 s y < 3 * 2 ^ 20) (h0sp : ∀ y, ¬ (2 ^ 21 ≤ pW Ti0 s y ∧ pW Ti0 s y < 2 ^ 21 + 200 * 2 ^ 12))
      (h1lt : ∀ y, pW Ti1 s y < 3 * 2 ^ 20) (h1sp : ∀ y, ¬ (2 ^ 21 ≤ pW Ti1 s y ∧ pW Ti1 s y < 2 ^ 21 + 200 * 2 ^ 12)) :
      out.c0 * regSumT Ti0 (· == s)
          (fun y ↦ algebraMap K E2 ((vB 0 (pW Ti0 s y)).elim 0 q)) out.ry +
      out.c1 * regSumT Ti1 (· == s)
          (fun y ↦ algebraMap K E2 ((vB 1 (pW Ti1 s y)).elim 0 q)) out.ry =
        regB Ti0 Ti1 pwA pwB s out.ry out.c0 out.c1 (toPairBK q) := by
    rw [regB_eq Ti0 Ti1 pwA pwB hTi0 hTi1 (toPairBK q) s hs]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg (out.c0 * ·) ?_
      unfold regSumT
      refine regSumW_congr Ti0 _ fun reg _ _ i _ ↦ ?_
      dsimp only
      rw [viewB_sOfB_toPairBK 0 (by norm_num) q (h0sp _), viewB_eq_vB_add_wViewB 0 q (h0sp _),
        NodeB.wViewB_eq_zero_of_lt 0 q (h0lt _), add_zero]
    · refine congrArg (out.c1 * ·) ?_
      unfold regSumT
      refine regSumW_congr Ti1 _ fun reg _ _ i _ ↦ ?_
      dsimp only
      rw [viewB_sOfB_toPairBK 1 (by norm_num) q (h1sp _), viewB_eq_vB_add_wViewB 1 q (h1sp _),
        NodeB.wViewB_eq_zero_of_lt 1 q (h1lt _), add_zero]
  have hcomNonSP : ∀ (Ti : TInst6) (hC : ComRegOk Ti) (reg : YReg), reg ∈ Ti.lay.yregs → (reg.src == .com) = true →
      ∀ i < 2 ^ reg.log, ¬ (2 ^ 21 ≤ pW Ti .com (reg.base + i) ∧ pW Ti .com (reg.base + i) < 2 ^ 21 + 200 * 2 ^ 12) := by
    intro Ti hC reg hreg hS i hi
    have hmem : reg ∈ Ti.lay.yregs.filter (fun r ↦ r.src == .com) := List.mem_filter.mpr ⟨hreg, hS⟩
    rw [hC.comFilter, List.mem_singleton] at hmem
    subst hmem
    dsimp only at hi ⊢
    rw [pW, hC.comW_eq _ (by omega)]
    omega
  have hcom :
      regB Ti0 Ti1 pwA pwB .com out.ry out.c0 out.c1 (toPairBK q) =
        (out.c0 * regSumT Ti0 (· == .com)
          (fun y ↦ algebraMap K E2 ((vB 0 (pW Ti0 .com y)).elim 0 q)) out.ry +
         out.c1 * regSumT Ti1 (· == .com)
          (fun y ↦ algebraMap K E2 ((vB 1 (pW Ti1 .com y)).elim 0 q)) out.ry) +
        out.wEval := by
    rw [regB_eq Ti0 Ti1 pwA pwB hTi0 hTi1 (toPairBK q) .com (by simp), ← hw]
    unfold wBitTrue
    have h0 : regSumT Ti0 (· == .com) (fun y ↦ algebraMap K E2 (viewB 0 (sOfB (toPairBK q)) (pW Ti0 .com y)))
          out.ry =
        regSumT Ti0 (· == .com) (fun y ↦ algebraMap K E2 ((vB 0 (pW Ti0 .com y)).elim 0 q)) out.ry +
        ∑ idx ∈ range 8, eqAtF (out.ry.drop 16) (NodeB.wHalfs0.getD idx 0) *
          ∑ u ∈ range (2 ^ 16), eqAtF (out.ry.take 16) u * algebraMap K E2 (NodeB.wBit q idx u) := by
      rw [← regSumT_com_wViewB_0 Ti0 hC0 out hry q32]
      unfold regSumT
      rw [← regSumW_add]
      refine regSumW_congr Ti0 _ fun reg hreg hS i hi ↦ ?_
      have hnsp := hcomNonSP Ti0 hC0 reg hreg hS i hi
      dsimp only
      rw [viewB_sOfB_toPairBK 0 (by norm_num) q hnsp, viewB_eq_vB_add_wViewB 0 q hnsp, map_add, mul_add]
    have h1 : regSumT Ti1 (· == .com) (fun y ↦ algebraMap K E2 (viewB 1 (sOfB (toPairBK q)) (pW Ti1 .com y)))
          out.ry =
        regSumT Ti1 (· == .com) (fun y ↦ algebraMap K E2 ((vB 1 (pW Ti1 .com y)).elim 0 q)) out.ry +
        ∑ idx ∈ range 5, eqAtF (out.ry.drop 16) (NodeB.wHalfs1.getD idx 0) *
          ∑ u ∈ range (2 ^ 16), eqAtF (out.ry.take 16) u * algebraMap K E2 (NodeB.wBit q (8 + idx) u) := by
      rw [← regSumT_com_wViewB_1 Ti1 hC1 out hry q32]
      unfold regSumT
      rw [← regSumW_add]
      refine regSumW_congr Ti1 _ fun reg hreg hS i hi ↦ ?_
      have hnsp := hcomNonSP Ti1 hC1 reg hreg hS i hi
      dsimp only
      rw [viewB_sOfB_toPairBK 1 (by norm_num) q hnsp, viewB_eq_vB_add_wViewB 1 q hnsp, map_add, mul_add]
    rw [h0, h1]
    ring
  have hsf_lt (Ti : TInst6) (y : ℕ) : pW Ti .sflat y < 3 * 2 ^ 20 := by dsimp only [pW, Ty.recOff]; split_ifs <;> omega
  have hsf_sp (Ti : TInst6) (y : ℕ) : ¬ (2 ^ 21 ≤ pW Ti .sflat y ∧ pW Ti .sflat y < 2 ^ 21 + 200 * 2 ^ 12) := by
    dsimp only [pW, Ty.recOff]; split_ifs <;> omega
  have hsg_lt (Ti : TInst6) (y : ℕ) : pW Ti .sigma y < 3 * 2 ^ 20 := by dsimp only [pW, Ty.recOff]; split_ifs <;> omega
  have hsg_sp (Ti : TInst6) (y : ℕ) : ¬ (2 ^ 21 ≤ pW Ti .sigma y ∧ pW Ti .sigma y < 2 ^ 21 + 200 * 2 ^ 12) := by
    dsimp only [pW, Ty.recOff]; split_ifs <;> omega
  simp only [Lvm6.StackClaim6.Holds, regionTotalB, add_mul, Finset.sum_add_distrib] at hreg21
  rw [part_vB .com, part_vB .sflat, part_vB .sigma, part_vB .ks,
    part_nonW .sflat (by simp) (hsf_lt Ti0) (hsf_sp Ti0) (hsf_lt Ti1) (hsf_sp Ti1),
    part_nonW .sigma (by simp) (hsg_lt Ti0) (hsg_sp Ti0) (hsg_lt Ti1) (hsg_sp Ti1),
    part_nonW .ks (by simp) hC0.ksW_lt hC0.ksW_nonSP hC1.ksW_lt hC1.ksW_nonSP] at hreg21
  unfold RegsB
  rw [← hreg21, hcom]
  ring

/-! ## Multiaffinity -/

theorem isMA_wtB (ν t n : ℕ) : IsMA ν (wtB t n) := by
  unfold wtB
  cases vB t n with
  | none => exact isMA_const 0 ν
  | some i => exact isMA_eqAtF ν i

theorem isMA_regSumB (Ti : TInst6) (s : YSrc) (r : List E2) (ν t : ℕ) :
    IsMA ν (fun X ↦ regSumT Ti (· == s) (fun y ↦ wtB t (pW Ti s y) X) r) := by
  refine (isMA_listSum (fun reg X ↦ if (reg.src == s) = true then ((List.range (2 ^ reg.log)).map
    fun i ↦ eqAtF r (reg.base + i) * wtB t (pW Ti s (reg.base + i)) X).sum else 0) Ti.lay.yregs
      fun reg _ ↦ ?_).congr fun X _ ↦ by simp only [regSumT, regSumW]
  by_cases hS : (reg.src == s) = true
  · exact (isMA_listSum (fun i X ↦ eqAtF r (reg.base + i) * wtB t (pW Ti s (reg.base + i)) X)
      (List.range (2 ^ reg.log)) fun i _ ↦ (isMA_wtB ν t _).smul _).congr fun X _ ↦ by simp [hS]
  · exact (isMA_const 0 ν).congr fun X _ ↦ by simp [hS]

theorem isMA_regClaimB (Ti0 Ti1 : TInst6) (s : YSrc) (ry : List E2) (c0 c1 v : E2) (ν : ℕ) :
    IsMA ν (regClaimB Ti0 Ti1 s ry c0 c1 v).1 :=
  IsMA.add (IsMA.smul c0 (isMA_regSumB Ti0 s ry ν 0))
    (IsMA.smul c1 (isMA_regSumB Ti1 s ry ν 1))

end Lvm6.PhB
