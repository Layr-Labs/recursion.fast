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

/-! ## Typed phase (`Pure4` + `Leaf4`, folded 21-rd wiring, 44-var `Φ_both`, `O(1)` `ksConstSumF`) -/

def fZeroQ2B : VF (List FE2 × List FE2) :=
  VF.bind (fE2Samples gTau PhB.xVars2) fun τ => VF.bind (fSumcheckB gZero 0 3 (τ.map some)) fun rf =>
  VF.bind (fE2Reads 2) fun v2 =>
  let v : List FE2 := [v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0]
  VF.guard (decide (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) (VF.pure (rf.1, v))

def fWireSumQ2BB (v : List FE2) : VF WireOutF :=
  VF.bind (fE2Sample gGamma) fun γ =>
  VF.bind (fSumcheckB gWire (wBatchF γ v) 3 (List.replicate yVars none)) fun rf =>
  VF.bind fReadF fun wEval =>
  VF.pure (γ, rf, wEval)

section VirtB
open Lvm.E2V
open Lvm6.QD (pubBase onesOf)

theorem fe2MulK_eq (a : FE2) (k : FK) : FE2.mulK a k = a * FE2.ofK k :=
  FE2.toE2_injective (by rw [FE2.toE2_mulK, FE2.fe2_mul_eq, FE2.toE2_ofK])

@[inline] def mKU (c : UInt64) (x : FE2) : U6 :=
  let xr := x.re.val; let xi := x.im.val; let rc := rev64 c; let rxr := rev64 xr; let rxi := rev64 xi
  ⟨bmul64 c xr, 0, bmul64 c (xr ^^^ xi), bmul64 rc rxr, 0, bmul64 rc (rxr ^^^ rxi)⟩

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

/-- Precomputed `(p.log, p.base / 2^p.log, c0)` pieces for all nonzero `.ks` constant regions of `Ti`. -/
def ksConstPiecesOf (Ti : TInst6) : List (ℕ × ℕ × FE2) :=
  (Ti.lay.yregs.filter fun reg => reg.src == .ks).flatMap fun reg =>
    (splitKsConstB Ti 12 reg).filterMap fun p =>
      let c0 := NodeB.jointConst (Ti.ksW p.base)
      if c0 == 0 then none else some (p.log, p.base / 2 ^ p.log, FE2.ofK (FK.ofBF64 c0))

/-- Evaluate `ksConstSumF` directly from precomputed `(log, idx, c0)` pieces. -/
def ksConstSumPre (ps : List (ℕ × ℕ × FE2)) (ry : List FE2) : FE2 :=
  ps.foldl (fun acc e => acc + m2B (eqAtFB (ry.drop e.1) e.2.1) e.2.2) 0

/-- Cached `.ks` constant pieces, `.one` regions, and `pubBase` for `tiPure4` and `tiLeaf4Copy1`. -/
def ksConstPiecesPure4 : List (ℕ × ℕ × FE2) := ksConstPiecesOf tiPure4
def ksConstPiecesLeaf4 : List (ℕ × ℕ × FE2) := ksConstPiecesOf tiLeaf4Copy1
def onesPure4 : List (ℕ × ℕ) := (onesOf tiPure4).map fun R => (R.log, R.base / 2 ^ R.log)
def onesLeaf4 : List (ℕ × ℕ) := (onesOf tiLeaf4Copy1).map fun R => (R.log, R.base / 2 ^ R.log)
def pbPure4 : ℕ := pubBase tiPure4
def pbLeaf4 : ℕ := pubBase tiLeaf4Copy1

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

end VirtB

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

/-! ## Halving folds for the final polynomial and its multilinear extension -/

def novFoldN (W : List FK) : ℕ → ℕ → List FE2 → FE2
  | 0, _, s => s.headD 0
  | k + 1, n, s =>
    let h := n / 2
    novFoldN W k h s + fe2MulKB (novFoldN W k h (s.drop h)) (W.getD k 0)

def fpolyEvalB (τ ℓ : ℕ) (s : List FE2) (W : List FK) : FE2 :=
  let n := 2 ^ τ
  novFoldN W τ n s + highEvalF τ ℓ (s.drop n) W

theorem sumR_eq_sum' (f : ℕ → FE2) : ∀ n, sumR f n = ∑ j ∈ Finset.range n, f j
  | 0 => by simp [sumR]
  | n + 1 => by rw [sumR, sumR_eq_sum' f n, Finset.sum_range_succ]

/-! ## Deployed Step-16 `1-SP` instance and start-up guard (`flagB`) -/

/-- The run-time flag as one constant (evaluated once per process):
`guardInner4All && ksRegAffInner4B && regChkB && ksConstChkB (both) && regBoundsChkB (both)`. -/
def flagB : Bool :=
  guardInner4All && ksRegAffInner4B &&
  regChkB tiPure4 tiLeaf4Copy1 &&
  ksConstChkB tiPure4 && ksConstChkB tiLeaf4Copy1 &&
  regBoundsChkB 0 tiPure4 && regBoundsChkB 1 tiLeaf4Copy1

end Lvm6.V
