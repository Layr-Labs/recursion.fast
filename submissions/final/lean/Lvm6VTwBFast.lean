-- Fast M2 twins of the Step-16 `1-SP` phases (`M_K = 20` / `M_32 = 21` `GF(2^32)` direct stack,
-- `T0-3L-S6D4-Mid` `[25, 24, 24]`, `SP-NO-SEG0` `D = 4, S = 6` `080` `9`-rd sponge,
-- `Phi_two` (`tiPure4` + `tiLeaf4Copy1`), `O(1)` dyadic `ksConstSumF`, `fFrobEndB` (`G(2) E(31)`),
-- `4×8` `frobCombine` 13 draws, zero legacy 3L imports).
import Lvm6VTwBReg
import Lvm6NodeBThm

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)
open Lvm6.Tower32 (FrobBundleF32 liftTowerF frobCombineF)
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 guardInner4All)
open Lvm6.Inner4Ary.Node (ksRegAffInner4B)
open Finset

/-! ## Sponge body & commitment (no `.B` separator, `SP-NO-SEG0`) -/

def fSpongeBodyBB : VF (KClaimF × KClaimF) := VBMulti.fSpCaller6MultiB 12

theorem fSpongeBodyBB_eq : fSpongeBodyBB = fSpongeBodyB := congrFun VBMulti.fSpCaller6MultiB_eq 12

def fCommitBB : VF (FClaim × FClaim) :=
  VF.bind (fCommit ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd) fun _ =>
  VF.bind (fGrp (P17B.lvl 0).gOod (2 * P17B.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.bind fReadF fun y' => VF.pure (pcFB (z.take P17B.M, y), pcFB (z.drop P17B.M, y'))

theorem fCommitBB_eq : fCommitBB = fCommitB := by
  simp only [fCommitBB, fCommitB, pcFB_eq]

/-! ## Typed phase (`Pure4` + `Leaf4`, folded 21-rd wiring, 44-var `Φ_both`, `O(1)` `ksConstSumF`) -/

def fZeroQ2B : VF (List FE2 × List FE2) :=
  VF.bind (fE2Samples gTau PhB.xVars2) fun τ => VF.bind (fSumcheckB gZero 0 3 (τ.map some)) fun rf =>
  VF.bind (fE2Reads 2) fun v2 =>
  let v : List FE2 := [v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0]
  VF.guard (decide (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) (VF.pure (rf.1, v))

theorem fZeroQ2B_eq : fZeroQ2B = fZeroQ2 := by
  simp only [fZeroQ2B, fZeroQ2, fSumcheckB_eq]

def fWireSumQ2BB (v : List FE2) : VF WireOutF :=
  VF.bind (fE2Sample gGamma) fun γ =>
  VF.bind (fSumcheckB gWire (wBatchF γ v) 3 (List.replicate yVars none)) fun rf =>
  VF.bind fReadF fun wEval =>
  VF.pure (γ, rf, wEval)

theorem fWireSumQ2BB_eq : fWireSumQ2BB = fWireSumQ2B := by
  funext v
  simp only [fWireSumQ2BB, fWireSumQ2B, fSumcheckB_eq]

abbrev fAccProgBB := fAccProgBoth

theorem fAccProgBB_eq : fAccProgBB = fAccProgBoth := rfl

section VirtB
open Lvm.E2V
open Lvm6.QD (pubBase onesOf)

theorem fe2MulK_eq (a : FE2) (k : FK) : FE2.mulK a k = a * FE2.ofK k :=
  FE2.toE2_injective (by rw [FE2.toE2_mulK, FE2.fe2_mul_eq, FE2.toE2_ofK])

@[inline] def mKU (c : UInt64) (x : FE2) : U6 :=
  let xr := x.re.val; let xi := x.im.val; let rc := rev64 c; let rxr := rev64 xr; let rxi := rev64 xi
  ⟨bmul64 c xr, 0, bmul64 c (xr ^^^ xi), bmul64 rc rxr, 0, bmul64 rc (rxr ^^^ rxi)⟩

private theorem bmul64_zero_left (y : UInt64) : bmul64 0 y = 0 := by simp [bmul64]

private theorem mKU_eq (c : UInt64) (x : FE2) : mKU c x = m2U ⟨⟨c⟩, ⟨0⟩⟩ x := by
  simp only [mKU, m2U, rev64_zero, bmul64_zero_left, UInt64.xor_zero]

private theorem fin_mKU (c : UInt64) (x : FE2) : (mKU c x).fin = ⟨⟨c⟩, ⟨0⟩⟩ * x := by
  rw [mKU_eq, fin_m2U_eq]

@[inline] def pubDotB (t : Array FE2) (pw : ℕ → FK) (pb : ℕ) : FE2 :=
  sumU (fun j => mKU (pw (pb + j)).val (t.getD j 0)) 0 1024

private theorem list_range_sum_eq_finset' {f : ℕ → FE2} :
    ∀ n, ((List.range n).map f).sum = ∑ z ∈ Finset.range n, f z
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      list_range_sum_eq_finset' n, Finset.sum_range_succ]

private theorem sumU_finset (f : ℕ → U6) (n : ℕ) : sumU f 0 n = ∑ j ∈ Finset.range n, (f j).fin := by
  rw [sumU_eq, Nat.sub_zero, ← List.range_eq_range', list_range_sum_eq_finset']

private theorem mKU_zero (x : FE2) : (mKU (0 : FK).val x).fin = 0 := by
  rw [fin_mKU]
  change (⟨⟨0⟩, ⟨0⟩⟩ : FE2) * x = 0
  rw [show (⟨⟨0⟩, ⟨0⟩⟩ : FE2) = 0 from rfl, zero_mul]

private theorem mKU_one (x : FE2) : (mKU (1 : FK).val x).fin = x := by
  rw [fin_mKU]
  change (⟨⟨1⟩, ⟨0⟩⟩ : FE2) * x = x
  rw [show (⟨⟨1⟩, ⟨0⟩⟩ : FE2) = 1 from rfl, one_mul]

/-- Sparse O(98)-term `pubDotB` specialized for Copy 0 (`pwCopy0 true c' vk accW pb`). -/
@[inline] def pubDotHdr0 (t : Array FE2) (c' vk : Digest) (accW : Array FK) : FE2 :=
  t.getD 1 0 +
    sumU (fun k => mKU (Lvm6.Inner4Ary.Ty2.digWordK c' k).val (t.getD (7 + k) 0)) 0 4 +
    sumU (fun k => mKU (Lvm6.Inner4Ary.Ty2.digWordK vk k).val (t.getD (11 + k) 0)) 0 4 +
    sumU (fun k => mKU (accW.getD k 0).val (t.getD (15 + k) 0)) 0 90

/-- Sparse O(8)-term `pubDotB` specialized for Copy 1 (`pwCopy1 h vk pb`). -/
@[inline] def pubDotHdr1 (t : Array FE2) (h vk : Digest) : FE2 :=
  t.getD 1 0 +
    sumU (fun k => mKU (Lvm6.Inner4Ary.Ty2.digWordK h k).val (t.getD (7 + k) 0)) 0 4 +
    sumU (fun k => mKU (Lvm6.Inner4Ary.Ty2.digWordK vk k).val (t.getD (11 + k) 0)) 0 4

theorem pubDotHdr0_eq (t : Array FE2) (c' vk : Digest) (accWList : List FK) (pb : ℕ) :
    pubDotHdr0 t c' vk accWList.toArray =
      pubDotB t (Lvm6.Inner4Ary.Ty2.pwCopy0 true c' vk accWList pb) pb := by
  unfold pubDotHdr0 pubDotB
  simp only [sumU_finset]
  let g : ℕ → FE2 := fun j =>
    (mKU (Lvm6.Inner4Ary.Ty2.pwCopy0 true c' vk accWList pb (pb + j)).val (t.getD j 0)).fin
  change t.getD 1 0 + _ + _ + _ = ∑ j ∈ Finset.range 1024, g j
  have h0 : g 0 = 0 := by simp [g, Lvm6.Inner4Ary.Ty2.pwCopy0, mKU_zero]
  have h1 : g 1 = t.getD 1 0 := by simp [g, Lvm6.Inner4Ary.Ty2.pwCopy0, mKU_one]
  have h26 : ∀ j ∈ ({2, 3, 4, 5, 6} : Finset ℕ), g j = 0 := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [g, Lvm6.Inner4Ary.Ty2.pwCopy0, mKU_zero]
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [g, Lvm6.Inner4Ary.Ty2.pwCopy0, mKU_zero]
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [g, Lvm6.Inner4Ary.Ty2.pwCopy0, mKU_zero]
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · simp [g, Lvm6.Inner4Ary.Ty2.pwCopy0, mKU_zero]
          · rw [Finset.mem_singleton] at hj; subst hj
            simp [g, Lvm6.Inner4Ary.Ty2.pwCopy0, mKU_zero]
  have hlo7 : ∑ j ∈ Finset.range 7, g j = t.getD 1 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [h0, h1, h26 2 (by simp), h26 3 (by simp), h26 4 (by simp), h26 5 (by simp), h26 6 (by simp)]
    simp only [zero_add, add_zero]
  have hc' : ∀ k ∈ Finset.range 4,
      (mKU (Lvm6.Inner4Ary.Ty2.digWordK c' k).val (t.getD (7 + k) 0)).fin = g (7 + k) := by
    intro k hk
    have hk4 := Finset.mem_range.mp hk
    have hp : Lvm6.Inner4Ary.Ty2.pwCopy0 true c' vk accWList pb (pb + (7 + k)) =
        Lvm6.Inner4Ary.Ty2.digWordK c' k := by
      unfold Lvm6.Inner4Ary.Ty2.pwCopy0
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
    simp [g, hp]
  have hvk : ∀ k ∈ Finset.range 4,
      (mKU (Lvm6.Inner4Ary.Ty2.digWordK vk k).val (t.getD (11 + k) 0)).fin = g (11 + k) := by
    intro k hk
    have hk4 := Finset.mem_range.mp hk
    have hp : Lvm6.Inner4Ary.Ty2.pwCopy0 true c' vk accWList pb (pb + (11 + k)) =
        Lvm6.Inner4Ary.Ty2.digWordK vk k := by
      unfold Lvm6.Inner4Ary.Ty2.pwCopy0
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
    simp [g, hp]
  have hacc : ∀ k ∈ Finset.range 90,
      (mKU (accWList.toArray.getD k 0).val (t.getD (15 + k) 0)).fin = g (15 + k) := by
    intro k hk
    have hk90 := Finset.mem_range.mp hk
    have hp : Lvm6.Inner4Ary.Ty2.pwCopy0 true c' vk accWList pb (pb + (15 + k)) =
        accWList.getD k 0 := by
      unfold Lvm6.Inner4Ary.Ty2.pwCopy0
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by simp only [true_and]; omega)]
      congr 1; omega
    have ha : accWList.toArray.getD k 0 = accWList.getD k 0 := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]
    simp [g, hp, ha]
  have htail : ∑ k ∈ Finset.range 919, g (105 + k) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      have hp : Lvm6.Inner4Ary.Ty2.pwCopy0 true c' vk accWList pb (pb + (105 + k)) = 0 := by
        unfold Lvm6.Inner4Ary.Ty2.pwCopy0
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [g, hp, mKU_zero]
  rw [Finset.sum_congr rfl hc', Finset.sum_congr rfl hvk, Finset.sum_congr rfl hacc]
  rw [show (1024 : ℕ) = 105 + 919 from rfl, Finset.sum_range_add, htail, add_zero]
  rw [show (105 : ℕ) = 7 + 98 from rfl, Finset.sum_range_add, hlo7]
  rw [show (98 : ℕ) = 4 + 94 from rfl, Finset.sum_range_add]
  simp_rw [show ∀ k, 7 + (4 + k) = 11 + k from fun k => by omega]
  rw [show (94 : ℕ) = 4 + 90 from rfl, Finset.sum_range_add]
  simp_rw [show ∀ k, 11 + (4 + k) = 15 + k from fun k => by omega]
  simp only [add_assoc]

theorem pubDotHdr1_eq (t : Array FE2) (h vk : Digest) (pb : ℕ) :
    pubDotHdr1 t h vk =
      pubDotB t (Lvm6.Inner4Ary.Ty2.pwCopy1 h vk pb) pb := by
  unfold pubDotHdr1 pubDotB
  simp only [sumU_finset]
  let g : ℕ → FE2 := fun j =>
    (mKU (Lvm6.Inner4Ary.Ty2.pwCopy1 h vk pb (pb + j)).val (t.getD j 0)).fin
  change t.getD 1 0 + _ + _ = ∑ j ∈ Finset.range 1024, g j
  have h0 : g 0 = 0 := by simp [g, Lvm6.Inner4Ary.Ty2.pwCopy1, mKU_zero]
  have h1 : g 1 = t.getD 1 0 := by simp [g, Lvm6.Inner4Ary.Ty2.pwCopy1, mKU_one]
  have h26 : ∀ j ∈ ({2, 3, 4, 5, 6} : Finset ℕ), g j = 0 := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [g, Lvm6.Inner4Ary.Ty2.pwCopy1, mKU_zero]
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [g, Lvm6.Inner4Ary.Ty2.pwCopy1, mKU_zero]
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [g, Lvm6.Inner4Ary.Ty2.pwCopy1, mKU_zero]
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · simp [g, Lvm6.Inner4Ary.Ty2.pwCopy1, mKU_zero]
          · rw [Finset.mem_singleton] at hj; subst hj
            simp [g, Lvm6.Inner4Ary.Ty2.pwCopy1, mKU_zero]
  have hlo7 : ∑ j ∈ Finset.range 7, g j = t.getD 1 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [h0, h1, h26 2 (by simp), h26 3 (by simp), h26 4 (by simp), h26 5 (by simp), h26 6 (by simp)]
    simp only [zero_add, add_zero]
  have hh : ∀ k ∈ Finset.range 4,
      (mKU (Lvm6.Inner4Ary.Ty2.digWordK h k).val (t.getD (7 + k) 0)).fin = g (7 + k) := by
    intro k hk
    have hk4 := Finset.mem_range.mp hk
    have hp : Lvm6.Inner4Ary.Ty2.pwCopy1 h vk pb (pb + (7 + k)) =
        Lvm6.Inner4Ary.Ty2.digWordK h k := by
      unfold Lvm6.Inner4Ary.Ty2.pwCopy1
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
    simp [g, hp]
  have hvk : ∀ k ∈ Finset.range 4,
      (mKU (Lvm6.Inner4Ary.Ty2.digWordK vk k).val (t.getD (11 + k) 0)).fin = g (11 + k) := by
    intro k hk
    have hk4 := Finset.mem_range.mp hk
    have hp : Lvm6.Inner4Ary.Ty2.pwCopy1 h vk pb (pb + (11 + k)) =
        Lvm6.Inner4Ary.Ty2.digWordK vk k := by
      unfold Lvm6.Inner4Ary.Ty2.pwCopy1
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
    simp [g, hp]
  have htail : ∑ k ∈ Finset.range 1009, g (15 + k) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      have hp : Lvm6.Inner4Ary.Ty2.pwCopy1 h vk pb (pb + (15 + k)) = 0 := by
        unfold Lvm6.Inner4Ary.Ty2.pwCopy1
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [g, hp, mKU_zero]
  rw [Finset.sum_congr rfl hh, Finset.sum_congr rfl hvk]
  rw [show (1024 : ℕ) = 15 + 1009 from rfl, Finset.sum_range_add, htail, add_zero]
  rw [show (15 : ℕ) = 7 + 8 from rfl, Finset.sum_range_add, hlo7]
  rw [show (8 : ℕ) = 4 + 4 from rfl, Finset.sum_range_add]
  simp_rw [show ∀ k, 7 + (4 + k) = 11 + k from fun k => by omega]
  simp only [add_assoc]

theorem pubDotB_eq (t : Array FE2) (pw : ℕ → FK) (pb : ℕ) :
    pubDotB t pw pb = sumF ((List.range (2 ^ 10)).map fun j => FE2.mulK (t.getD j 0) (pw (pb + j))) := by
  have hm : ∀ (a : FE2) (k : FK), (mKU k.val a).fin = FE2.mulK a k := by
    intro a k; rw [fin_mKU, fe2MulK_eq, mul_comm]; rfl
  simp only [pubDotB, sumU_eq, Nat.sub_zero, ← List.range_eq_range', hm, sumF_eq_sum]
  rfl

/-- `virtBF` for two circuits (`Ti0`, `Ti1`) sharing `kerF (ry.take 10)`, including `ksConstSumF`, on `m2B`. -/
def virtBFSB (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (ry : List FE2) (c0 c1 : FE2) : FE2 :=
  let t := kerF (ry.take 10)
  let pb0 := pubBase Ti0
  let pb1 := pubBase Ti1
  let E0 := eqAtFB (ry.drop 10) (pb0 / 2 ^ 10)
  let E1 := eqAtFB (ry.drop 10) (pb1 / 2 ^ 10)
  let O0 := sumF ((onesOf Ti0).map fun R => eqAtFB (ry.drop R.log) (R.base / 2 ^ R.log))
  let O1 := sumF ((onesOf Ti1).map fun R => eqAtFB (ry.drop R.log) (R.base / 2 ^ R.log))
  m2B c0 (m2B E0 (pubDotB t pwA pb0) + O0 + ksConstSumF Ti0 ry) +
  m2B c1 (m2B E1 (pubDotB t pwB pb1) + O1 + ksConstSumF Ti1 ry)

theorem virtBFSB_eq (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (ry : List FE2) (c0 c1 : FE2) :
    virtBFSB Ti0 Ti1 pwA pwB ry c0 c1 = virtBF Ti0 Ti1 pwA pwB ry c0 c1 := by
  simp only [virtBFSB, virtBF, virtF, pubDotB_eq, kerF_eq, eqAtFB_eq, m2B_mul]

/-- Precomputed `(p.log, p.base / 2^p.log, c0)` pieces for all nonzero `.ks` constant regions of `Ti`. -/
def ksConstPiecesOf (Ti : TInst6) : List (ℕ × ℕ × FE2) :=
  (Ti.lay.yregs.filter fun reg => reg.src == .ks).flatMap fun reg =>
    (splitKsConstB Ti 12 reg).filterMap fun p =>
      let c0 := NodeB.jointConst (Ti.ksW p.base)
      if c0 == 0 then none else some (p.log, p.base / 2 ^ p.log, FE2.ofK (FK.ofBF64 c0))

/-- Evaluate `ksConstSumF` directly from precomputed `(log, idx, c0)` pieces. -/
def ksConstSumPre (ps : List (ℕ × ℕ × FE2)) (ry : List FE2) : FE2 :=
  ps.foldl (fun acc e => acc + m2B (eqAtFB (ry.drop e.1) e.2.1) e.2.2) 0

private theorem foldl_add_list {α : Type} (f : α → FE2) :
    ∀ (l : List α) (acc0 : FE2), l.foldl (fun acc x => acc + f x) acc0 = acc0 + (l.map f).sum
  | [], acc0 => by simp
  | x :: xs, acc0 => by simp [List.foldl_cons, foldl_add_list f xs, add_assoc]

private theorem sum_filterMap_ks (Ti : TInst6) (ry : List FE2) :
    ∀ (l : List YReg),
      ((l.filterMap fun p =>
          let c0 := NodeB.jointConst (Ti.ksW p.base)
          if c0 == 0 then none else some (p.log, p.base / 2 ^ p.log, FE2.ofK (FK.ofBF64 c0))).map
        fun e => m2B (eqAtFB (ry.drop e.1) e.2.1) e.2.2).sum =
      (l.map (ksConstPieceF Ti ry)).sum
  | [] => rfl
  | p :: ps => by
    have ih := sum_filterMap_ks Ti ry ps
    by_cases hc : NodeB.jointConst (Ti.ksW p.base) = 0
    · have hbt : (NodeB.jointConst (Ti.ksW p.base) == 0) = true := beq_iff_eq.mpr hc
      rw [List.filterMap_cons]
      dsimp only
      rw [if_pos hbt]
      dsimp only
      rw [ih, List.map_cons, List.sum_cons]
      simp [ksConstPieceF, hbt]
    · have hbn : (NodeB.jointConst (Ti.ksW p.base) == 0) = false := beq_false_of_ne hc
      rw [List.filterMap_cons]
      dsimp only
      rw [if_neg (by simp [hbn])]
      dsimp only
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, m2B_mul, eqAtFB_eq]
      simp [ksConstPieceF, hbn]

private theorem sum_flatMap_fe2 {α : Type} (f : α → List FE2) :
    ∀ (xs : List α), (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum
  | [] => rfl
  | x :: xs => by simp [List.flatMap_cons, sum_flatMap_fe2 f xs]

private theorem sum_filter_map_fe2 {α : Type} (p : α → Bool) (f : α → FE2) :
    ∀ (xs : List α), ((xs.filter p).map f).sum = (xs.map fun x => if p x = true then f x else 0).sum
  | [] => rfl
  | x :: xs => by
    by_cases hx : p x = true
    · simp [hx, sum_filter_map_fe2 p f xs]
    · simp [hx, sum_filter_map_fe2 p f xs]

theorem ksConstSumPre_eq (Ti : TInst6) (ry : List FE2) :
    ksConstSumPre (ksConstPiecesOf Ti) ry = ksConstSumF Ti ry := by
  unfold ksConstSumPre ksConstPiecesOf ksConstSumF
  rw [foldl_add_list, zero_add, List.map_flatMap, sum_flatMap_fe2]
  rw [congrArg List.sum (List.map_congr_left fun reg _ => sum_filterMap_ks Ti ry (splitKsConstB Ti 12 reg))]
  exact sum_filter_map_fe2 (fun reg : YReg => reg.src == .ks)
    (fun reg => ((splitKsConstB Ti 12 reg).map (ksConstPieceF Ti ry)).sum) Ti.lay.yregs

/-- Cached `.ks` constant pieces, `.one` regions, and `pubBase` for `tiPure4` and `tiLeaf4Copy1`. -/
def ksConstPiecesPure4 : List (ℕ × ℕ × FE2) := ksConstPiecesOf tiPure4
def ksConstPiecesLeaf4 : List (ℕ × ℕ × FE2) := ksConstPiecesOf tiLeaf4Copy1
def onesPure4 : List (ℕ × ℕ) := (onesOf tiPure4).map fun R => (R.log, R.base / 2 ^ R.log)
def onesLeaf4 : List (ℕ × ℕ) := (onesOf tiLeaf4Copy1).map fun R => (R.log, R.base / 2 ^ R.log)
def pbPure4 : ℕ := pubBase tiPure4
def pbLeaf4 : ℕ := pubBase tiLeaf4Copy1

/-- `virtBFSB` using precomputed `pubBase`, `onesOf`, and `ksConstPiecesOf` tables. -/
def virtBFSBPre (pb0 pb1 : ℕ) (os0 os1 : List (ℕ × ℕ)) (ks0 ks1 : List (ℕ × ℕ × FE2))
    (pwA pwB : ℕ → FK) (ry : List FE2) (c0 c1 : FE2) : FE2 :=
  let t := kerF (ry.take 10)
  let E0 := eqAtFB (ry.drop 10) (pb0 / 2 ^ 10)
  let E1 := eqAtFB (ry.drop 10) (pb1 / 2 ^ 10)
  let O0 := os0.foldl (fun acc r => acc + eqAtFB (ry.drop r.1) r.2) 0
  let O1 := os1.foldl (fun acc r => acc + eqAtFB (ry.drop r.1) r.2) 0
  m2B c0 (m2B E0 (pubDotB t pwA pb0) + O0 + ksConstSumPre ks0 ry) +
  m2B c1 (m2B E1 (pubDotB t pwB pb1) + O1 + ksConstSumPre ks1 ry)

theorem virtBFSBPre_eq (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (ry : List FE2) (c0 c1 : FE2) :
    virtBFSBPre (pubBase Ti0) (pubBase Ti1)
      ((onesOf Ti0).map fun R => (R.log, R.base / 2 ^ R.log))
      ((onesOf Ti1).map fun R => (R.log, R.base / 2 ^ R.log))
      (ksConstPiecesOf Ti0) (ksConstPiecesOf Ti1) pwA pwB ry c0 c1 =
    virtBFSB Ti0 Ti1 pwA pwB ry c0 c1 := by
  unfold virtBFSBPre virtBFSB
  simp only [foldl_add_list, zero_add, List.map_map, sumF_eq_sum, ksConstSumPre_eq]
  rfl

/-- Sparse header-specialized `virtBFSBPre` avoiding 2,048 `pwA`/`pwB` evaluations. -/
def virtBFSBHdr (pb0 pb1 : ℕ) (os0 os1 : List (ℕ × ℕ)) (ks0 ks1 : List (ℕ × ℕ × FE2))
    (x : Hdr) (accW : Array FK) (ry : List FE2) (c0 c1 : FE2) : FE2 :=
  let t := kerF (ry.take 10)
  let E0 := eqAtFB (ry.drop 10) (pb0 / 2 ^ 10)
  let E1 := eqAtFB (ry.drop 10) (pb1 / 2 ^ 10)
  let O0 := os0.foldl (fun acc r => acc + eqAtFB (ry.drop r.1) r.2) 0
  let O1 := os1.foldl (fun acc r => acc + eqAtFB (ry.drop r.1) r.2) 0
  m2B c0 (m2B E0 (pubDotHdr0 t x.c' x.vk accW) + O0 + ksConstSumPre ks0 ry) +
  m2B c1 (m2B E1 (pubDotHdr1 t (leafStmtF x.h x.n.toNat) x.vk) + O1 + ksConstSumPre ks1 ry)

theorem virtBFSBHdr_eq (Ti0 Ti1 : TInst6) (x : Hdr) (ry : List FE2) (c0 c1 : FE2) :
    virtBFSBHdr (pubBase Ti0) (pubBase Ti1)
      ((onesOf Ti0).map fun R => (R.log, R.base / 2 ^ R.log))
      ((onesOf Ti1).map fun R => (R.log, R.base / 2 ^ R.log))
      (ksConstPiecesOf Ti0) (ksConstPiecesOf Ti1) x (Lvm6.PhB.accWordsOf44 x.accIn).toArray ry c0 c1 =
    virtBFSB Ti0 Ti1 (Lvm6.PhB.pwAOf Ti0 x) (Lvm6.PhB.pwBOf Ti1 x) ry c0 c1 := by
  unfold virtBFSBHdr virtBFSB
  simp only [pubDotHdr0_eq _ _ _ _ (pubBase Ti0), pubDotHdr1_eq _ _ _ (pubBase Ti1),
    foldl_add_list, zero_add, List.map_map, sumF_eq_sum, ksConstSumPre_eq]
  rfl

end VirtB

def fTypedProgBB (Ti0 Ti1 : TInst6) (ev0 ev1 : List FE2 → FE2) (pwA pwB : ℕ → FK)
    (acc : List FE2 × FE2) : VF OutBF :=
  VF.bind fZeroQ2B fun z =>
  VF.bind (fWireSumQ2BB z.2) fun w =>
  VF.bind (fAccProgBB ev0 ev1 acc) fun _ =>
  let rx := z.1.take xVars
  let tx := z.1.getD xVars 0
  let ry := w.2.1.1
  let c0 := eqAtF [tx] 0 * phiG4F ev0 w.1 (rx ++ ry)
  let c1 := eqAtF [tx] 1 * phiG4F ev1 w.1 (rx ++ ry)
  let virt := virtBFSB Ti0 Ti1 pwA pwB ry c0 c1
  let wEval := w.2.2
  let rv0 := w.2.1.2 + virt + wEval
  VF.pure ⟨ry, c0, c1, [rv0], wEval⟩

theorem fTypedProgBB_eq : fTypedProgBB = fTypedProgB := by
  funext Ti0 Ti1 ev0 ev1 pwA pwB acc
  simp only [fTypedProgBB, fTypedProgB, fZeroQ2B_eq, fWireSumQ2BB_eq, fAccProgBB_eq, virtBFSB_eq]

/-- Deployed `fTypedProgBB` with single-pass `γ`-weighted `Φ_{Pure4}`/`Φ_{Leaf4}` evaluators
(`phiFastPure4G`, `phiFastLeaf4G`). -/
def fTypedProgBBD (Ti0 Ti1 : TInst6) (ev0 ev1 : List FE2 → FE2)
    (ev0G ev1G : FE2 → List FE2 → FE2) (pwA pwB : ℕ → FK)
    (acc : List FE2 × FE2) : VF OutBF :=
  VF.bind fZeroQ2B fun z =>
  VF.bind (fWireSumQ2BB z.2) fun w =>
  VF.bind (fAccProgBB ev0 ev1 acc) fun _ =>
  let rx := z.1.take xVars
  let tx := z.1.getD xVars 0
  let ry := w.2.1.1
  let c0 := eqAtF [tx] 0 * ev0G w.1 (rx ++ ry)
  let c1 := eqAtF [tx] 1 * ev1G w.1 (rx ++ ry)
  let virt := virtBFSB Ti0 Ti1 pwA pwB ry c0 c1
  let wEval := w.2.2
  let rv0 := w.2.1.2 + virt + wEval
  VF.pure ⟨ry, c0, c1, [rv0], wEval⟩

theorem fTypedProgBBD_eq (Ti0 Ti1 : TInst6) (ev0 ev1 : List FE2 → FE2)
    (ev0G ev1G : FE2 → List FE2 → FE2)
    (hG0 : ∀ γ rxy, ev0G γ rxy = phiG4F ev0 γ rxy)
    (hG1 : ∀ γ rxy, ev1G γ rxy = phiG4F ev1 γ rxy)
    (pwA pwB : ℕ → FK) (acc : List FE2 × FE2) :
    fTypedProgBBD Ti0 Ti1 ev0 ev1 ev0G ev1G pwA pwB acc =
      fTypedProgBB Ti0 Ti1 ev0 ev1 pwA pwB acc := by
  unfold fTypedProgBBD fTypedProgBB
  simp only [hG0, hG1]

/-- Paired `fAccProgBoth` evaluating both circuits together in one pass. -/
def fAccProgBothPair (evPair : List FE2 → FE2 × FE2) (acc : List FE2 × FE2) : VF Unit :=
  let s := acc.1.getD 0 0
  let p := evPair (acc.1.drop 1)
  VF.guard (decide ((1 + s) * p.1 + s * p.2 = acc.2)) (VF.pure ())

theorem fAccProgBothPair_eq (ev0 ev1 : List FE2 → FE2) (evPair : List FE2 → FE2 × FE2)
    (hP : ∀ r, evPair r = (ev0 r, ev1 r)) :
    fAccProgBothPair evPair = fAccProgBoth ev0 ev1 := by
  funext acc
  simp only [fAccProgBothPair, fAccProgBoth, hP]

/-- Deployed `fTypedProgBB` with precomputed `virtBFSBPre` and paired `Pure4 + Leaf4` evaluators
(`phiFastInner4Pair`, `phiFastInner4PairG`). -/
def fTypedProgBBDPre (pb0 pb1 : ℕ) (os0 os1 : List (ℕ × ℕ)) (ks0 ks1 : List (ℕ × ℕ × FE2))
    (evPair : List FE2 → FE2 × FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (pwA pwB : ℕ → FK) (acc : List FE2 × FE2) : VF OutBF :=
  VF.bind fZeroQ2B fun z =>
  VF.bind (fWireSumQ2BB z.2) fun w =>
  VF.bind (fAccProgBothPair evPair acc) fun _ =>
  let rx := z.1.take xVars
  let tx := z.1.getD xVars 0
  let ry := w.2.1.1
  let pG := evPairG w.1 (rx ++ ry)
  let c0 := eqAtF [tx] 0 * pG.1
  let c1 := eqAtF [tx] 1 * pG.2
  let virt := virtBFSBPre pb0 pb1 os0 os1 ks0 ks1 pwA pwB ry c0 c1
  let wEval := w.2.2
  let rv0 := w.2.1.2 + virt + wEval
  VF.pure ⟨ry, c0, c1, [rv0], wEval⟩

theorem fTypedProgBBDPre_eq (Ti0 Ti1 : TInst6) (ev0 ev1 : List FE2 → FE2)
    (evPair : List FE2 → FE2 × FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (hP : ∀ r, evPair r = (ev0 r, ev1 r))
    (hG : ∀ γ rxy, evPairG γ rxy = (phiG4F ev0 γ rxy, phiG4F ev1 γ rxy))
    (pwA pwB : ℕ → FK) (acc : List FE2 × FE2) :
    fTypedProgBBDPre (Lvm6.QD.pubBase Ti0) (Lvm6.QD.pubBase Ti1)
        ((Lvm6.QD.onesOf Ti0).map fun R => (R.log, R.base / 2 ^ R.log))
        ((Lvm6.QD.onesOf Ti1).map fun R => (R.log, R.base / 2 ^ R.log))
        (ksConstPiecesOf Ti0) (ksConstPiecesOf Ti1)
        evPair evPairG pwA pwB acc =
      fTypedProgBB Ti0 Ti1 ev0 ev1 pwA pwB acc := by
  unfold fTypedProgBBDPre fTypedProgBB
  simp only [fAccProgBothPair_eq ev0 ev1 evPair hP, fAccProgBB_eq, hG, virtBFSBPre_eq]

/-- Deployed `fTypedProgBB` with precomputed `virtBFSBHdr` (sparse `pubDotHdr0`/`pubDotHdr1`) and
paired `Pure4 + Leaf4` evaluators (`phiFastInner4Pair`, `phiFastInner4PairG`). -/
def fTypedProgBBDHdr (pb0 pb1 : ℕ) (os0 os1 : List (ℕ × ℕ)) (ks0 ks1 : List (ℕ × ℕ × FE2))
    (evPair : List FE2 → FE2 × FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (x : Hdr) : VF OutBF :=
  let accW := (Lvm6.PhB.accWordsOf44 x.accIn).toArray
  let acc := (x.accIn.1.map FE2.ofE2, FE2.ofE2 x.accIn.2)
  VF.bind fZeroQ2B fun z =>
  VF.bind (fWireSumQ2BB z.2) fun w =>
  VF.bind (fAccProgBothPair evPair acc) fun _ =>
  let rx := z.1.take xVars
  let tx := z.1.getD xVars 0
  let ry := w.2.1.1
  let pG := evPairG w.1 (rx ++ ry)
  let c0 := eqAtF [tx] 0 * pG.1
  let c1 := eqAtF [tx] 1 * pG.2
  let virt := virtBFSBHdr pb0 pb1 os0 os1 ks0 ks1 x accW ry c0 c1
  let wEval := w.2.2
  let rv0 := w.2.1.2 + virt + wEval
  VF.pure ⟨ry, c0, c1, [rv0], wEval⟩

theorem fTypedProgBBDHdr_eq (Ti0 Ti1 : TInst6) (ev0 ev1 : List FE2 → FE2)
    (evPair : List FE2 → FE2 × FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (hP : ∀ r, evPair r = (ev0 r, ev1 r))
    (hG : ∀ γ rxy, evPairG γ rxy = (phiG4F ev0 γ rxy, phiG4F ev1 γ rxy))
    (x : Hdr) :
    fTypedProgBBDHdr (Lvm6.QD.pubBase Ti0) (Lvm6.QD.pubBase Ti1)
        ((Lvm6.QD.onesOf Ti0).map fun R => (R.log, R.base / 2 ^ R.log))
        ((Lvm6.QD.onesOf Ti1).map fun R => (R.log, R.base / 2 ^ R.log))
        (ksConstPiecesOf Ti0) (ksConstPiecesOf Ti1)
        evPair evPairG x =
      fTypedProgBB Ti0 Ti1 ev0 ev1 (Lvm6.PhB.pwAOf Ti0 x) (Lvm6.PhB.pwBOf Ti1 x)
        (x.accIn.1.map FE2.ofE2, FE2.ofE2 x.accIn.2) := by
  unfold fTypedProgBBDHdr fTypedProgBB
  simp only [fAccProgBothPair_eq ev0 ev1 evPair hP, fAccProgBB_eq, hG, virtBFSBHdr_eq]

def claimsBFFB (Ti0 Ti1 : TInst6) (o : OutBF) : List FClaim := claimsBFF Ti0 Ti1 o

theorem claimsBFFB_eq : claimsBFFB = claimsBFF := rfl

abbrev fRingPhaseBB := fRingPhaseB

theorem fRingPhaseBB_eq : fRingPhaseBB = fRingPhaseB := rfl

/-! ## Halving folds for the final polynomial and its multilinear extension -/

theorem sumR_add' (f : ℕ → FE2) (m : ℕ) : ∀ n, sumR f (m + n) = sumR f m + sumR (fun j => f (m + j)) n
  | 0 => by simp [sumR]
  | n + 1 => by rw [← Nat.add_assoc, sumR, sumR, sumR_add' f m n, add_assoc]

theorem sumR_congr' (f g : ℕ → FE2) : ∀ n, (∀ j, j < n → f j = g j) → sumR f n = sumR g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumR, sumR, sumR_congr' f g n (fun j hj => h j (by omega)), h n (by omega)]

theorem sumR_mul' (f : ℕ → FE2) (c : FE2) : ∀ n, sumR f n * c = sumR (fun j => f j * c) n
  | 0 => by simp [sumR]
  | n + 1 => by rw [sumR, sumR, add_mul, sumR_mul' f c n]

def novFoldB (W : List FK) : ℕ → List FE2 → FE2
  | 0, s => s.headD 0
  | k + 1, s => novFoldB W k s + FE2.mulK (novFoldB W k (s.drop (1 <<< k))) (W.getD k 0)

theorem novN_two_pow_add (W : List FK) (k j : ℕ) : ∀ m, m ≤ k → novN W (2 ^ k + j) m = novN W j m
  | 0, _ => rfl
  | m + 1, h => by
    rw [novN, novN, novN_two_pow_add W k j m (by omega), Nat.testBit_two_pow_add_gt (by omega)]

theorem novN_succ_lt (W : List FK) (k j : ℕ) (hj : j < 2 ^ k) : novN W j (k + 1) = novN W j k := by
  rw [novN, Nat.testBit_lt_two_pow hj]; simp

theorem novN_succ_hi (W : List FK) (k j : ℕ) (hj : j < 2 ^ k) :
    novN W (2 ^ k + j) (k + 1) = novN W j k * W.getD k 0 := by
  rw [novN, novN_two_pow_add W k j k le_rfl, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj]; rfl

theorem novFoldB_eq (W : List FK) : ∀ (k : ℕ) (s : List FE2),
    novFoldB W k s = sumR (fun j => s.getD j 0 * FE2.ofK (novN W j k)) (2 ^ k)
  | 0, s => by
    cases s with
    | nil => show (0 : FE2) = 0 + 0 * _; rw [zero_mul, zero_add]
    | cons a t => show a = 0 + a * 1; rw [zero_add, mul_one]
  | k + 1, s => by
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    have e1 : sumR (fun j => s.getD j 0 * FE2.ofK (novN W j (k + 1))) (2 ^ k) =
        sumR (fun j => s.getD j 0 * FE2.ofK (novN W j k)) (2 ^ k) :=
      sumR_congr' _ _ _ fun j hj => by rw [novN_succ_lt W k j hj]
    have e2 : sumR (fun j => s.getD (2 ^ k + j) 0 * FE2.ofK (novN W (2 ^ k + j) (k + 1))) (2 ^ k) =
        sumR (fun j => (s.drop (2 ^ k)).getD j 0 * FE2.ofK (novN W j k) * FE2.ofK (W.getD k 0)) (2 ^ k) := by
      refine sumR_congr' _ _ _ fun j hj => ?_
      rw [novN_succ_hi W k j hj, ← FE2.algebraMap_eq_ofK, ← FE2.algebraMap_eq_ofK, ← FE2.algebraMap_eq_ofK,
        map_mul, mul_assoc]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [novFoldB, Nat.one_shiftLeft, novFoldB_eq W k s, novFoldB_eq W k (s.drop (2 ^ k)), h2, sumR_add', e1, e2,
      fe2MulK_eq, sumR_mul']

def novFoldN (W : List FK) : ℕ → ℕ → List FE2 → FE2
  | 0, _, s => s.headD 0
  | k + 1, n, s =>
    let h := n / 2
    novFoldN W k h s + fe2MulKB (novFoldN W k h (s.drop h)) (W.getD k 0)

theorem novFoldN_eq (W : List FK) : ∀ (k : ℕ) (s : List FE2), novFoldN W k (2 ^ k) s = novFoldB W k s
  | 0, _ => rfl
  | k + 1, s => by
    have h : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    rw [novFoldN, novFoldB, h, fe2MulKB_eq, novFoldN_eq W k s, novFoldN_eq W k, Nat.one_shiftLeft]

def fpolyEvalB (τ ℓ : ℕ) (s : List FE2) (W : List FK) : FE2 :=
  let n := 2 ^ τ
  novFoldN W τ n s + highEvalF τ ℓ (s.drop n) W

theorem fpolyEvalB_eq : fpolyEvalB = fpolyEvalF := by
  funext τ ℓ s W
  rw [fpolyEvalB, fpolyEvalF, novFoldN_eq, novFoldB_eq]

theorem sumR_eq_sum' (f : ℕ → FE2) : ∀ n, sumR f n = ∑ j ∈ Finset.range n, f j
  | 0 => by simp [sumR]
  | n + 1 => by rw [sumR, sumR_eq_sum' f n, Finset.sum_range_succ]

theorem prodLF_congr' : ∀ (n : ℕ) (a b : ℕ → FE2 → FE2), (∀ i, i < n → ∀ X, a i X = b i X) →
    ∀ y, prodLF a n y = prodLF b n y
  | 0, _, _, _, _ => rfl
  | n + 1, a, b, h, y => by
    rw [prodLF, prodLF, h 0 (by omega), prodLF_congr' n (fun i => a (i + 1)) (fun i => b (i + 1))
      (fun i hi X => h (i + 1) (by omega) X) y.tail]

theorem prodLF_snoc' : ∀ (n : ℕ) (a : ℕ → FE2 → FE2) (y : List FE2),
    prodLF a (n + 1) y = prodLF a n y * a n (y.getD n 0)
  | 0, a, y => by
    show a 0 (y.headD 0) * 1 = 1 * a 0 (y.getD 0 0)
    cases y <;> simp
  | n + 1, a, y => by
    rw [prodLF, prodLF_snoc' n (fun i => a (i + 1)) y.tail, prodLF, mul_assoc]
    cases y <;> rfl

def eqBitsF (κ j : ℕ) (y : List FE2) : FE2 := prodLF (fun i X => if j.testBit i then X else 1 - X) κ y

theorem mleLF_sumR (κ : ℕ) (s y : List FE2) :
    mleLF κ s y = sumR (fun j => s.getD j 0 * eqBitsF κ j y) (2 ^ κ) := by
  rw [sumR_eq_sum', ← Fin.sum_univ_eq_sum_range, mleLF]
  refine Fintype.sum_equiv (LeanVM.Protocol.Whir.bitsEquiv κ) _ _ fun c => ?_
  rw [LeanVM.Protocol.Whir.bitsEquiv_val, eqBitsF]
  congr 1
  refine prodLF_congr' κ _ _ (fun i hi X => ?_) y
  rw [dif_pos hi, LeanVM.Protocol.Whir.testBit_bitsToNat c ⟨i, hi⟩]

def mleFoldB (y : List FE2) : ℕ → List FE2 → FE2
  | 0, s => s.headD 0
  | k + 1, s =>
    let a := mleFoldB y k s
    let b := mleFoldB y k (s.drop (1 <<< k))
    a + m2B (y.getD k 0) (b - a)

theorem eqBitsF_two_pow_add (k j : ℕ) (y : List FE2) : eqBitsF k (2 ^ k + j) y = eqBitsF k j y :=
  prodLF_congr' k _ _ (fun i hi X => by rw [Nat.testBit_two_pow_add_gt hi]) y

theorem mleFoldB_eq (y : List FE2) : ∀ (k : ℕ) (s : List FE2),
    mleFoldB y k s = sumR (fun j => s.getD j 0 * eqBitsF k j y) (2 ^ k)
  | 0, s => by
    cases s with
    | nil => show (0 : FE2) = 0 + 0 * _; rw [zero_mul, zero_add]
    | cons a t => show a = 0 + a * 1; rw [zero_add, mul_one]
  | k + 1, s => by
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    have e1 : sumR (fun j => s.getD j 0 * eqBitsF (k + 1) j y) (2 ^ k) =
        sumR (fun j => s.getD j 0 * eqBitsF k j y * (1 - y.getD k 0)) (2 ^ k) :=
      sumR_congr' _ _ _ fun j hj => by
        rw [eqBitsF, prodLF_snoc', ← eqBitsF, Nat.testBit_lt_two_pow hj, mul_assoc]; rfl
    have e2 : sumR (fun j => s.getD (2 ^ k + j) 0 * eqBitsF (k + 1) (2 ^ k + j) y) (2 ^ k) =
        sumR (fun j => (s.drop (2 ^ k)).getD j 0 * eqBitsF k j y * y.getD k 0) (2 ^ k) := by
      refine sumR_congr' _ _ _ fun j hj => ?_
      rw [eqBitsF, prodLF_snoc', ← eqBitsF, eqBitsF_two_pow_add, Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow hj, mul_assoc]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rfl
    rw [mleFoldB, Nat.one_shiftLeft, mleFoldB_eq y k s, mleFoldB_eq y k (s.drop (2 ^ k)), h2, sumR_add', e1, e2,
      ← sumR_mul', ← sumR_mul', m2B_mul]
    ring

theorem mleFoldB_mleLF (κ : ℕ) (s y : List FE2) : mleFoldB y κ s = mleLF κ s y := by
  rw [mleFoldB_eq, mleLF_sumR]

theorem mleFoldB_fun (κ : ℕ) (s : List FE2) : (fun y => mleFoldB y κ s) = mleLF κ s :=
  funext fun y => mleFoldB_mleLF κ s y

/-! ## Deployed Step-16 `1-SP` instance and start-up guard (`flagB`) -/

abbrev iBfast : Hdr → ProgB.InstB := iBdep

theorem iBfast_eq : iBfast = iBdep := rfl

def tyFfastB (_x : Hdr) (o : OutBF) : List FClaim := claimsBFF tiPure4 tiLeaf4Copy1 o

theorem tyFfastB_eq : tyFfastB = tyFfast := rfl

/-- The run-time flag as one constant (evaluated once per process):
`guardInner4All && ksRegAffInner4B && regChkB && ksConstChkB (both) && regBoundsChkB (both)`. -/
def flagB : Bool :=
  guardInner4All && ksRegAffInner4B &&
  regChkB tiPure4 tiLeaf4Copy1 &&
  ksConstChkB tiPure4 && ksConstChkB tiLeaf4Copy1 &&
  regBoundsChkB 0 tiPure4 && regBoundsChkB 1 tiLeaf4Copy1

end Lvm6.V
