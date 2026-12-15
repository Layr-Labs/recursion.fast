-- Shape B (3-level rate-jump WHIR) with L14's slack package: the computable twin of shape B's opening
-- `Lvm6WOBOpen.whirPB` (`ladPS` over the slack ladder `ladB`: threshold fold, query groups; two OOD points per level of
-- grind 0; 3 levels of fold 5, next commitment width `64`, final level with bind `.B` after `E(261)` and 8 tail
-- sumcheck rounds).
import Lvm6VTwBW
import Lvm6FVTwin
import Lvm6WOBOpen
import Lvm6VTwThr
import Subfield32Spec
import Subfield32Good
import Lvm6VM2W
import Lvm6VS1Wh
import Subfield32TwinVTwO2

/-! Merged from module `Subfield32TwinVM2W` (formerly its own file; content unchanged). -/
section
/-! Merged from module `Subfield32TwinVS1Wh` (formerly its own file; content unchanged). -/
section
/-! Merged from module `Subfield32TwinFVTwin` (formerly its own file; content unchanged). -/
section
set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Whir (bitsToNat)

theorem fpolyEvalG_eq (κ ℓ : ℕ) (hκ : κ < 20) (hℓ : ℓ ≤ 8) (s : List FE2) (a : FK) :
    (Lvm6.Subfield32.Deployed.fpolyE κ ℓ (s.map FE2.toE2) Lvm6.Whir.lane0).eval (FE2.toE2 (FE2.ofK a)) =
      FE2.toE2 (fpolyEvalG κ ℓ s (nwF a)) := by
  show (Lvm6.Subfield32.Deployed.msgPolyF κ (fun u => (s.map FE2.toE2).getD (bitsToNat u) 0) +
    Lvm6.Subfield32.Deployed.highF κ ℓ ((s.map FE2.toE2).drop (2 ^ κ))).eval _ = _
  rw [Polynomial.eval_add, ← List.map_drop, highEval_eq κ ℓ (by omega) hℓ, fpolyEvalG_def, toE2_add',
    toE2_sumR]
  congr 1
  have hre : ∀ F : ℕ → E2, ∑ u : Fin κ → Bool, F (bitsToNat u) = ∑ j ∈ Finset.range (2 ^ κ), F j := by
    intro F
    calc ∑ u : Fin κ → Bool, F (bitsToNat u) = ∑ j : Fin (2 ^ κ), F j :=
          Fintype.sum_equiv (Lvm6.Subfield32.Whir.bitsEquiv κ) _ _
            (fun u => by rw [Lvm6.Subfield32.Whir.bitsEquiv_val])
      _ = _ := Fin.sum_univ_eq_sum_range F _
  show (∑ u : Fin κ → Bool, (s.map FE2.toE2).getD (bitsToNat u) 0 • Lvm6.Subfield32.Deployed.novelF (F := E2) (bitsToNat u)).eval _ = _
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, smul_eq_mul]
  rw [hre (fun j => (s.map FE2.toE2).getD j 0 * (Lvm6.Subfield32.Deployed.novelF (F := E2) j).eval (FE2.toE2 (FE2.ofK a)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < 2 ^ κ := Finset.mem_range.mp hj
  rw [toE2_mul', toE2_ofK', ← toE2_getD, toE2_ofK', eval_mapK, Lvm6.Subfield32.Whir.eval_novel,
    novN_eq a j κ hκ.le hjk]

end Lvm6.Subfield32.Fast
end
/-! End of merged module `Subfield32TwinFVTwin`. -/

set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V

theorem nwFH_eq : nwFH = nwF := by
  funext a
  have hl : rootsN.length = 20 := (rootsUpTo_spec 20).1
  have hv : (vanL rootsN a).length = 21 := by rw [vanL_length, hl]
  have hi : invRootsN.length = 20 := by rw [invRootsN, List.length_map, hl]
  apply List.ext_getElem
  · simp only [nwFH, nwF, List.length_zipWith, hv, hi, List.length_ofFn]
    rfl
  · intro i h1 h2
    simp only [nwFH, List.length_zipWith, hv, hi] at h1
    simp only [nwFH, nwF, List.getElem_zipWith, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < (vanL rootsN a).length by omega),
      List.getElem?_eq_getElem (show i < invRootsN.length by omega), Option.getD_some]

def valAtFH (κ ℓ : ℕ) (rs : List RndF) (hi : List FE2) (p : ℕ) (lane : ℕ → FE2) : FE2 :=
  let a := kOfNat p
  foldRowF (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwFH a)

theorem valAtFH_eq : valAtFH = valAtF := by
  funext κ ℓ rs hi p lane
  simp only [valAtFH, valAtF, nwFH_eq]

def valsMidFH (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtFH κ ℓ rs hi (posNF h c qv k) (laneF z π r r.os[(k : ℕ)]?)

theorem valsMidFH_eq : valsMidFH = valsMidF := by
  funext z κ ℓ h c t rs π hi qv r
  simp only [valsMidFH, valsMidF, valAtFH_eq]

def glueFH (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (psum lam (fun k => colGo (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

theorem glueFH_eq : glueFH = glueF := by
  funext ko t φ zv lam pk y
  simp only [glueFH, glueF, nwFH_eq, colGo_eq]

end Lvm6.Subfield32.Fast
end
/-! End of merged module `Subfield32TwinVS1Wh`. -/

set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring
open Lvm.M3 Lvm6.Mb
open Lvm6.Ty (TInst6 TyInst6)

theorem valAtFB_eq : valAtFB = valAtFH := by
  funext κ ℓ rs hi p lane
  simp only [valAtFB, valAtFH, foldRowFB_eq]

theorem valsMidFB_eq : valsMidFB = valsMidFH := by
  funext z κ ℓ h c t rs π hi qv r
  simp only [valsMidFB, valsMidFH, valAtFB_eq]

theorem glueFB_eq : glueFB = glueFH := by
  funext ko t φ zv lam pk y
  simp only [glueFB, glueFH, colGoB_eq]

end Lvm6.Subfield32.Fast
end
/-! End of merged module `Subfield32TwinVM2W`. -/

/-!
# Fast twin: the shape-B opening (slack ladder)

* `ladB_lit` (`ladB` as its literal 3-level ladder, `rfl`); `padFB` (`padDB` in the word field), `padDB_map`.
* `TailOut2F`, `fTail2`, `tw_tail2` (a level's interface with two OOD points at threshold groups).
* `glueF2`, `wGlueE2_eq`, `gluedCF2`, `gluedC2_eq` (the two-point glue in the word field).
* `fMidWS`, `tw_midLWS` (a mid level at thresholds); `finRowsOKW`, `fFinBWS`, `tw_finB`, `tw_LB1`.
* **`fWhirPB`**, **`tw_whirPBw`**, **`tw_whirPB`**.
-/

set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **`ladB` with literal level parameters**. -/
theorem ladB_lit : Lvm6.Subfield32.Deployed.ladB = .mid Lvm6.Subfield32.Deployed.midB0L (.mid Lvm6.Subfield32.Deployed.midB1 (.fin Lvm6.Subfield32.Deployed.finB)) := rfl

/-- The first 23 entries of a word-field list, zero-padded (`padDB` in the word field). -/
def padFB (y : List FE2) : List FE2 := List.ofFn fun i : Fin 23 => y.getD i 0

theorem padDB_map (x : List FE2) : Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2) = (padFB x).map FE2.toE2 :=
  List.ext_getElem (by simp [Lvm6.Subfield32.Deployed.padDB, padFB]) fun i _ _ => by
    simp only [Lvm6.Subfield32.Deployed.padDB, padFB, List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases x[i]? <;> simp [FE2.toE2_zero]

theorem ladPS_claim {n ℓ : ℕ} {lad : Lvm6.Whir.LadS E2 Lvm6.Subfield32.Deployed.WtE n ℓ} {w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)} {s s' : E2}
    {fp : VF Bool} (h : s = s') (H : TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T lad w s') fp) :
    TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T lad w s) fp := h ▸ H

/-! ## A level's interface with two OOD points -/

/-- A level's interface output with two OOD points in the word field (`zv`: the pair group's `2(ko + 1)` values). -/

def glueF2 (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + lam * lam * eqLF (ko + 1) (zv.drop (ko + 1)) y +
    lam * (psum lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) y) t).1

theorem wGlueE2_eq (κ' ℓ' ko t h : ℕ) (hko : ko + 1 ≤ 20) (w : Lvm6.Subfield32.Deployed.WtE.Wt 0) (φ : List FE2 → FE2)
    (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)) (o : Lvm6.Whir.TailOut2 E2 ko t (2 ^ h))
    (zv : List FE2) (hz : o.z = Lvm6.Whir.gv (zv.map FE2.toE2))
    (hz' : o.z' = Lvm6.Whir.gv ((zv.drop (ko + 1)).map FE2.toE2)) (lam : FE2) (hlam : o.lam = FE2.toE2 lam)
    (pk : ℕ → ℕ) (hpk : ∀ k : Fin t, (o.ps k : ℕ) = pk k) (x : List FE2) :
    (Lvm6.Subfield32.Deployed.wGlueE2 κ' ℓ' ko t h w o).2 (x.map FE2.toE2) = FE2.toE2 (glueF2 ko t φ zv lam pk x) := by
  show w.2 (x.map FE2.toE2) + o.lam * Lvm6.Subfield32.Deployed.eqL o.z (x.map FE2.toE2) + o.lam ^ 2 * Lvm6.Subfield32.Deployed.eqL o.z' (x.map FE2.toE2) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * Lvm6.Subfield32.Deployed.colL (ko + 1) (o.ps k) (x.map FE2.toE2) = _
  have hcol : ∀ k : Fin t, Lvm6.Subfield32.Deployed.colL (ko + 1) (o.ps k) (x.map FE2.toE2) =
      FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x) := fun k => by
    rw [hpk k, toE2_colLF (ko + 1) (pk k) hko x]
  simp only [hcol]
  rw [hφ, hz, hz', hlam, ← toE2_eqLF (ko + 1) zv x, ← toE2_eqLF (ko + 1) (zv.drop (ko + 1)) x,
    Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 3) * FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x)) t]
  have hs := (toE2_psum lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) x) t).1
  have hsum : ∑ k ∈ Finset.range t, FE2.toE2 lam ^ (k + 3) * FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x) =
      FE2.toE2 lam * ∑ k ∈ Finset.range t, FE2.toE2 lam ^ (k + 2) *
        FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [glueF2, toE2_add', toE2_mul', hs, hsum]
  ring

/-- **The next level's claim with two OOD answers** `σ + λ y + λ² y' + λ Σ_{k<t} λ^(k+2) c_k`. -/
def gluedCF2 (σ y y' lam : FE2) (t : ℕ) (cs : List FE2) : FE2 :=
  σ + lam * y + lam * lam * y' + lam * (psum lam (fun k => cs.getD k 0) t).1

theorem gluedC2_eq (t : ℕ) (σ y y' lam : FE2) (cs : List FE2) :
    Lvm6.Whir.gluedC2 (FE2.toE2 σ) (FE2.toE2 y) (FE2.toE2 y') (FE2.toE2 lam) (fun k : Fin t => FE2.toE2 (cs.getD k 0)) =
      FE2.toE2 (gluedCF2 σ y y' lam t cs) := by
  rw [Lvm6.Whir.gluedC2, Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 3) * FE2.toE2 (cs.getD k 0)) t]
  have hs := (toE2_psum lam (fun k => cs.getD k 0) t).1
  have hsum : ∑ k ∈ Finset.range t, FE2.toE2 lam ^ (k + 3) * FE2.toE2 (cs.getD k 0) =
      FE2.toE2 lam * ∑ k ∈ Finset.range t, FE2.toE2 lam ^ (k + 2) * FE2.toE2 (cs.getD k 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [gluedCF2, toE2_add', toE2_mul', hs, hsum]
  ring

/-! ## A level with a next one at thresholds -/

/-- **Fast mid level at thresholds** (fold `TF`, pair OOD `TO`, query `TQ`), next commitment row width `wd'`: the
rounds, the interface, then the next level on the two-point glued weight and claim. -/
def fMidWS (TF TO TQ wd' i ko ℓ h h' kq t c : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs =>
  VF.bind (fTail2 ℓ h' wd' i TO ko TQ kq (posListF h c t) (valsMidF z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueF2 ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF2 (foldsCF ℓ rs σ) o.y o.y' (o.qv.getD (kq + 1) 0) t o.c)

/-- A mid level at thresholds in `ladPS` has the fast twin `fMidWS`. -/
theorem tw_midLWS (TF TO TQ b wd' : ℕ) (pl : Lvm6.Whir.PLv) (i ko ℓ h κ' ℓ' h' kq t c A' : ℕ) (z : Bool)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hko20 : ko + 1 < 20) (hℓ8 : ℓ ≤ 8)
    (rest : Lvm6.Whir.LadS E2 Lvm6.Subfield32.Deployed.WtE (2 ^ h') ℓ') (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (hrest : ∀ w φ σ, WR κ' ℓ' w φ → TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest w (FE2.toE2 σ)) (frest φ σ))
    (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR (ko + 1) ℓ w φ) :
    TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T
      (.mid (Lvm6.Subfield32.Deployed.midEOfWS TF TO TQ b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht) rest) w
        (FE2.toE2 σ))
      (fMidWS TF TO TQ wd' i ko ℓ h h' kq t c z frest φ σ) := by
  rw [Lvm6.Whir.ladPS]
  unfold fMidWS
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Lvm6.Whir.qPos
      (Lvm6.Subfield32.Deployed.midEOfWS TF TO TQ b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht).L
        (qv.map FE2.toE2) k : ℕ)) =
      posListF h c t qv := fun qv => congrArg List.ofFn (funext fun k => posE2_val h c (kq + 1) t hc ht qv k)
  refine tw_bind (tw_roundsT TF ℓ) fun rs => tw_bind (tw_tail2 _ h' wd' i TO TQ _ (posListF h c t) hps
    (valsMidF z (ko + 1) ℓ h c t rs) fun π hi qv r k => ?_) fun o => ?_
  · rw [valsMidF, getD_ofFn (t := t) _ k k.isLt]
    exact valsE_eq z h ℓ (ko + 1) hh hko20 hℓ8 rs hi _ (r.dec π) k (posNF h c qv k)
      (posE2_val h c (kq + 1) t hc ht qv k) _ (fun s => laneVal_eq z π r k s)
  · refine ladPS_claim ?_ (hrest _ _ _ ⟨Lvm6.Subfield32.Deployed.hglue_E2 hκ w hw.1 _ _, fun x => ?_⟩)
    · show Lvm6.Whir.gluedC2 (Lvm6.Whir.foldsC ℓ (rs.map RndF.dec) (FE2.toE2 σ)) (FE2.toE2 o.y) (FE2.toE2 o.y')
        ((o.qv.map FE2.toE2).getD (kq + 1) 0) (fun k => FE2.toE2 (o.c.getD k 0)) = _
      rw [foldsC_eq, ← toE2_getD]
      exact gluedC2_eq t _ _ _ _ o.c
    · exact wGlueE2_eq κ' ℓ' ko t h hko20.le _ (fun y => φ (alphasF ℓ rs ++ y))
        (fun x => wFolds_val ℓ rs w φ (MA_le ℓ (ko + 1) w.2 hw.1.2) hw.2 x) _ o.zv rfl rfl
        (o.qv.getD (kq + 1) 0) (toE2_getD _ _).symm (posNF h c o.qv)
        (fun k => posE2_val h c (kq + 1) t hc ht o.qv k) x

/-! ## The final level at thresholds -/

/-- Final-level row check with fold `ℓ` and residual `τ`. -/
def finRowsOKW (ℓ h c t τ : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowF (FE2.ofK (kOfNat (posNF h c qv k))) ℓ rs (laneF false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalG τ ℓ s (nwF (kOfNat (posNF h c qv k))))

/-- Fast final level at thresholds (fold `TF`, positions `TQ`) with fold `ℓ`, residual `τ`, and a Fiat–Shamir bind
`fSep` after reading the final scalars. -/
def fFinBWS (TF TQ i ℓ h c t kq τ : ℕ) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs => VF.bind (fE2Reads (2 ^ τ + ℓ)) fun s =>
  VF.bind fSep fun _ => VF.bind (fGrpT TQ kq) fun qv =>
  VF.bind (fQuery i (posListF h c t qv)) fun r => fun π tr =>
    if finRowsOKW ℓ h c t τ π rs s qv r then
      fSumP 2 (fun y => φ (alphasF ℓ rs ++ y)) (mleLF τ s) τ [] (foldsCF ℓ rs σ) π tr
    else none

/-- `finRowsOKW 5 21 6 17 8` is the final level's row check at `P17B`. -/
theorem finRowsOKB_iffL (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOKW 5 21 6 17 8 π rs s qv r = true ↔ ∀ k : Fin Lvm6.Subfield32.Deployed.finB.Fv.t,
      Lvm6.Subfield32.Deployed.finB.fv (rs.map RndF.dec) (Lvm6.Whir.fPos Lvm6.Subfield32.Deployed.finB.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (Lvm6.Subfield32.Deployed.finB.Fv.fpoly (s.map FE2.toE2) Lvm6.Whir.lane0).eval
          (Lvm6.Subfield32.Deployed.finB.Fv.dom (Lvm6.Whir.fPos Lvm6.Subfield32.Deployed.finB.Fv (qv.map FE2.toE2) k)) := by
  unfold finRowsOKW
  rw [decide_eq_true_iff]
  refine forall_congr' fun k => ?_
  have hp := posE2_val 21 6 3 17 (by norm_num) (by norm_num) qv k
  show _ ↔ Lvm6.Subfield32.Deployed.fvE false 21 5 (by norm_num) (rs.map RndF.dec)
      (Lvm6.Whir.posE2 21 6 3 17 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
    (Lvm6.Subfield32.Deployed.fpolyE 8 5 (s.map FE2.toE2) Lvm6.Whir.lane0).eval
      (Lvm6.Subfield32.Deployed.domE 21 (by norm_num) (Lvm6.Whir.posE2 21 6 3 17 (by norm_num) (by norm_num)
        (fun i => (qv.map FE2.toE2).getD i 0) k))
  rw [fvE_eq false 21 5 (by norm_num) rs _ (r.dec π) k (posNF 21 6 qv k) hp _
    (fun s => laneVal_eq false π r k s), domE_eq 21 (by norm_num) _ _ hp,
    fpolyEvalG_eq 8 5 (by norm_num) (by norm_num) s]
  exact ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩

/-- **The fast final level at `P17B`** (fold threshold `foldT[2]`, query threshold `queryT[2]`) is a twin of `finB`'s
`ladPS` program. -/
theorem tw_finB (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 5)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 8 5 w φ) :
    TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.fin Lvm6.Subfield32.Deployed.finB) w (FE2.toE2 σ))
      (fFinBWS 5203990085931360 34993251782869 2 5 21 6 17 2 8 φ σ) := by
  rw [Lvm6.Whir.ladPS]
  unfold Lvm6.Whir.finPS fFinBWS
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Lvm6.Whir.fPos Lvm6.Subfield32.Deployed.finB.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 21 6 17 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 21 6 3 17 (by norm_num) (by norm_num) qv k)
  refine tw_bind (tw_roundsT 5203990085931360 5) fun rs => tw_bind (tw_readFs 261) fun s =>
    tw_bind tw_sep fun _ => tw_bind (tw_grpT 34993251782869 2) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 2 (posListF 21 6 17 qv)) fun π r rows hr tr => ?_
  subst hr
  by_cases hok : finRowsOKW 5 21 6 17 8 π rs s qv r = true
  · rw [if_pos hok, if_pos ((finRowsOKB_iffL π rs s qv r).mp hok)]
    exact tw_sumP 2 (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE 5 (rs.map RndF.dec) w).2 (Lvm6.Subfield32.Deployed.mleL (Lvm6.Subfield32.Deployed.msgOf 8 (s.map FE2.toE2)))
      (fun y => φ (alphasF 5 rs ++ y)) (mleLF 8 s) (wFolds_val 5 rs w φ (MA_le 5 8 w.2 hw.1.2) hw.2)
      (fun x => (toE2_mleLF 8 s x).symm) 8 [] (foldsCF 5 rs σ) [] _ rfl (foldsC_eq 5 rs σ) π tr
  · rw [if_neg hok, if_neg (fun h => hok ((finRowsOKB_iffL π rs s qv r).mpr h)), replayP_fail]
    exact Option.Rel.none

/-- The fast level 1 and final level of the slack ladder. -/
def fLB1 : (List FE2 → FE2) → FE2 → VF Bool :=
  fMidWS 5759992775524776 (2 ^ 64) 13258827647987 64 1 12 4 22 21 4 24 5 false
    (fFinBWS 5203990085931360 34993251782869 2 5 21 6 17 2 8)

/-- Levels 1… of the slack ladder have the fast twin. -/
theorem tw_LB1 (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 13 4 w φ) :
    TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.mid Lvm6.Subfield32.Deployed.midB1 (.fin Lvm6.Subfield32.Deployed.finB)) w (FE2.toE2 σ)) (fLB1 φ σ) :=
  tw_midLWS 5759992775524776 (2 ^ 64) 13258827647987 3201 64 _ 1 12 4 22 8 5 21 4 24 5 (24640 - 5) false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ _ tw_finB w φ σ hw

/-- **The fast shape-B opening** of a claim given in the word field (read on the first 23 entries, rotated by the
six lane bits, as `w₀B`): the slack ladder (thresholds `foldT`, `queryT`; pair OOD groups at `2^64`). -/
def fWhirPB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidWS 5369172065944906 (2 ^ 64) 1896442844830 32 0 16 6 23 22 6 35 5 true fLB1
    (fun y => Lvm6.Whir.transposeWeight f ((padFB y).drop 6 ++ (padFB y).take 6)) v

/-- **`fWhirPB` is a fast twin of `whirPB`** for a claim whose level-0 table `w₀B` is affine in its 23 variables. -/
theorem tw_whirPBw (f : List FE2 → FE2) (v : FE2) (hma : Lvm6.Whir.MA 23 (Lvm6.Subfield32.Deployed.w₀B (clDec f v)).2) :
    TwinF id (Lvm6.Subfield32.Deployed.whirPB (clDec f v)) (fWhirPB f v) := by
  have hval : ∀ x : List FE2, (Lvm6.Subfield32.Deployed.w₀B (clDec f v)).2 (x.map FE2.toE2) =
      FE2.toE2 ((fun y => Lvm6.Whir.transposeWeight f ((padFB y).drop 6 ++ (padFB y).take 6)) x) := fun x => by
    change Lvm6.Whir.transposeWeight (clDec f v).1 ((Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2)).drop 6 ++
      (Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2)).take 6) = _
    rw [padDB_map, ← List.map_drop, ← List.map_take, ← List.map_append]
    dsimp only
    generalize (padFB x).drop 6 ++ (padFB x).take 6 = pt
    have plugZero (point : Fin 23 → FE2) (idx : Fin 23) :
        Lvm6.Whir.plugCoord (fun j ↦ FE2.toE2 (point j)) idx 0 =
          fun pos ↦ FE2.toE2 (Lvm6.Whir.plugCoord point idx 0 pos) := by
      funext pos
      unfold Lvm6.Whir.plugCoord
      split <;> simp only [toE2_zero']
    have plugOne (point : Fin 23 → FE2) (idx : Fin 23) :
        Lvm6.Whir.plugCoord (fun j ↦ FE2.toE2 (point j)) idx 1 =
          fun pos ↦ FE2.toE2 (Lvm6.Whir.plugCoord point idx 1 pos) := by
      funext pos
      unfold Lvm6.Whir.plugCoord
      split <;> simp only [toE2_one']
    simp only [Lvm6.Whir.transposeWeight, Lvm6.Whir.transposeAt, Lvm6.Whir.splitCoord, clDec, ← toE2_getD,
      List.map_ofFn, Function.comp_def, plugZero, plugOne, FE2.ofE2_toE2, toE2_add', toE2_mul', toE2_one']

  unfold Lvm6.Subfield32.Deployed.whirPB
  rw [ladB_lit]
  exact tw_midLWS 5369172065944906 (2 ^ 64) 1896442844830 3434 32 _ 0 16 6 23 13 4 22 6 35 5 (187436 - 4) true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ _ tw_LB1 (Lvm6.Subfield32.Deployed.w₀B (clDec f v)) _ v ⟨⟨rfl, hma⟩, hval⟩

/-- **`fWhirPB` is a fast twin of `whirPB`** for a fast claim whose decoding is multiaffine on 23 variables. -/
theorem tw_whirPB (c : FClaim) (hcl : c.dec.Multiaffine 23) : TwinF id (Lvm6.Subfield32.Deployed.whirPB c.dec) (fWhirPB c.f c.v) :=
  tw_whirPBw c.f c.v (Lvm6.Subfield32.Deployed.MA_w₀B c.dec hcl)

end Lvm6.Subfield32.Fast
