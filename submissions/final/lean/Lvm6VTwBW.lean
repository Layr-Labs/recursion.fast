-- Shape B (3-level rate-jump WHIR) with L14's slack package: the computable twin of shape B's opening
-- `Lvm6WOBOpen.whirPB` (`ladPS` over the slack ladder `ladB`: threshold fold, query groups; two OOD points per level of
-- grind 0; 3 levels of fold 5, next commitment width `64`, final level with bind `.B` after `E(261)` and 8 tail
-- sumcheck rounds).
import Lvm6FVTwin
import Lvm6WOBOpen
import Lvm6VTwThr

/-!
# Fast twin: the shape-B opening (slack ladder)

* `ladB_lit` (`ladB` as its literal 3-level ladder, `rfl`); `padFB` (`padDB` in the word field), `padDB_map`.
* `TailOut2F`, `fTail2`, `tw_tail2` (a level's interface with two OOD points at threshold groups).
* `glueF2`, `wGlueE2_eq`, `gluedCF2`, `gluedC2_eq` (the two-point glue in the word field).
* `fMidWS`, `tw_midLWS` (a mid level at thresholds); `finRowsOKW`, `fFinBWS`, `tw_finB`, `tw_LB1`.
* **`fWhirPB`**, **`tw_whirPBw`**, **`tw_whirPB`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **`ladB` with literal level parameters**. -/
theorem ladB_lit : Lvm6.ladB = .mid Lvm6.midB0L (.mid Lvm6.midB1 (.fin Lvm6.finB)) := rfl

/-- The first 23 entries of a word-field list, zero-padded (`padDB` in the word field). -/
def padFB (y : List FE2) : List FE2 := List.ofFn fun i : Fin 23 => y.getD i 0

theorem padDB_map (x : List FE2) : Whir.padDB (x.map FE2.toE2) = (padFB x).map FE2.toE2 :=
  List.ext_getElem (by simp [Whir.padDB, padFB]) fun i _ _ => by
    simp only [Whir.padDB, padFB, List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases x[i]? <;> simp [FE2.toE2_zero]

theorem ladPS_claim {n ℓ : ℕ} {lad : Whir.LadS E2 Whir.WtE n ℓ} {w : Whir.WtE.Wt (0 + ℓ)} {s s' : E2}
    {fp : VF Bool} (h : s = s') (H : TwinF id (Whir.ladPS Whir.WtE Whir.chalE2T lad w s') fp) :
    TwinF id (Whir.ladPS Whir.WtE Whir.chalE2T lad w s) fp := h ▸ H

/-! ## A level's interface with two OOD points -/

/-- A level's interface output with two OOD points in the word field (`zv`: the pair group's `2(ko + 1)` values). -/
structure TailOut2F where
  hi : List FE2
  zv : List FE2
  y : FE2
  y' : FE2
  qv : List FE2
  c : List FE2

/-- Its value. -/
noncomputable def TailOut2F.dec {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (o : TailOut2F) :
    Whir.TailOut2 E2 L.ko L.t n :=
  ⟨o.hi.map FE2.toE2, Whir.gv (o.zv.map FE2.toE2), Whir.gv ((o.zv.drop (L.ko + 1)).map FE2.toE2), FE2.toE2 o.y,
    FE2.toE2 o.y', Whir.qPos L (o.qv.map FE2.toE2), Whir.qLam L (o.qv.map FE2.toE2), fun k => FE2.toE2 (o.c.getD k 0)⟩

/-- The pair group's two points are the list's first `ν` values and the next `ν`. -/
theorem ood2Split_gv {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (v : List E2) :
    Whir.ood2Split L (Whir.gv v) = (Whir.gv v, Whir.gv (v.drop (L.ko + 1))) := by
  refine Prod.ext (funext fun i => rfl) (funext fun i => ?_)
  show v.getD (L.ko + 1 + i) 0 = (v.drop (L.ko + 1)).getD i 0
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Fast `tailP2 chalE2T`: the high part, the next commitment, the bind, the pair group at `TO` and both values,
the query group at `TQ`, the openings, and the values `valsF` derives from the opened rows. -/
def fTail2 (nh ht wd i TO ko TQ kq : ℕ) (psF : List FE2 → List ℕ)
    (valsF : ByteArray → List FE2 → List FE2 → RowsF → List FE2) : VF TailOut2F :=
  VF.bind (fE2Reads nh) fun hi => VF.bind (fCommit ht wd) fun _ => VF.bind fSep fun _ =>
  VF.bind (fGrpT TO ((ko + 1) + ko)) fun zv => VF.bind fReadF fun y => VF.bind fReadF fun y' =>
  VF.bind (fGrpT TQ (kq + 1)) fun qv =>
  VF.bind (fQuery i (psF qv)) fun r => fun π tr => some (⟨hi, zv, y, y', qv, valsF π hi qv r⟩, tr)

theorem tw_tail2 {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (ht wd i TO TQ : ℕ)
    (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2) (psF : List FE2 → List ℕ)
    (hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.qPos L (qv.map FE2.toE2) k : ℕ)) = psF qv)
    (valsF : ByteArray → List FE2 → List FE2 → RowsF → List FE2)
    (hv : ∀ π hi qv (r : RowsF) (k : Fin L.t), vals (hi.map FE2.toE2) (Whir.qPos L (qv.map FE2.toE2)) (r.dec π) k =
      FE2.toE2 ((valsF π hi qv r).getD k 0)) :
    TwinF (TailOut2F.dec L) (Whir.tailP2 L Whir.chalE2T ht wd i TO TQ vals)
      (fTail2 L.nh ht wd i TO L.ko TQ L.kq psF valsF) := by
  unfold Whir.tailP2 fTail2
  refine tw_bind (tw_readFs L.nh) fun hi => tw_bind (tw_commit ht wd) fun _ => tw_bind tw_sep fun _ =>
    tw_bind (tw_grpT TO _) fun zv => tw_bind tw_readF fun y => tw_bind tw_readF fun y' =>
      tw_bind (tw_grpT TQ (L.kq + 1)) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query i (psF qv)) fun π r rows hr tr => ?_
  subst hr
  refine Option.Rel.some ⟨?_, rfl⟩
  rw [ood2Split_gv]
  show Whir.TailOut2.mk _ _ _ _ _ _ _ (fun k => FE2.toE2 ((valsF π hi qv r).getD k 0)) =
    Whir.TailOut2.mk _ _ _ _ _ _ _ (vals (hi.map FE2.toE2) (Whir.qPos L (qv.map FE2.toE2)) (r.dec π))
  congr 1
  · rw [List.map_drop]
  · funext k
    exact (hv π hi qv r k).symm

/-! ## The two-point glue in the word field -/

/-- **The next level's weight with two OOD points** (`wGlueE2` on the substituted weight `φ`): `φ + λ eq(z, ·) +
λ² eq(z', ·) + λ Σ λ^(k+2) col_k`. -/
def glueF2 (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + lam * lam * eqLF (ko + 1) (zv.drop (ko + 1)) y +
    lam * (psum lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) y) t).1

theorem wGlueE2_eq (κ' ℓ' ko t h : ℕ) (hko : ko + 1 ≤ 20) (w : Whir.WtE.Wt 0) (φ : List FE2 → FE2)
    (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)) (o : Whir.TailOut2 E2 ko t (2 ^ h))
    (zv : List FE2) (hz : o.z = Whir.gv (zv.map FE2.toE2))
    (hz' : o.z' = Whir.gv ((zv.drop (ko + 1)).map FE2.toE2)) (lam : FE2) (hlam : o.lam = FE2.toE2 lam)
    (pk : ℕ → ℕ) (hpk : ∀ k : Fin t, (o.ps k : ℕ) = pk k) (x : List FE2) :
    (Whir.wGlueE2 κ' ℓ' ko t h w o).2 (x.map FE2.toE2) = FE2.toE2 (glueF2 ko t φ zv lam pk x) := by
  show w.2 (x.map FE2.toE2) + o.lam * Whir.eqL o.z (x.map FE2.toE2) + o.lam ^ 2 * Whir.eqL o.z' (x.map FE2.toE2) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * Whir.colL (ko + 1) (o.ps k) (x.map FE2.toE2) = _
  have hcol : ∀ k : Fin t, Whir.colL (ko + 1) (o.ps k) (x.map FE2.toE2) =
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
    Whir.gluedC2 (FE2.toE2 σ) (FE2.toE2 y) (FE2.toE2 y') (FE2.toE2 lam) (fun k : Fin t => FE2.toE2 (cs.getD k 0)) =
      FE2.toE2 (gluedCF2 σ y y' lam t cs) := by
  rw [Whir.gluedC2, Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 3) * FE2.toE2 (cs.getD k 0)) t]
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
theorem tw_midLWS (TF TO TQ b wd' : ℕ) (pl : Whir.PLv) (i ko ℓ h κ' ℓ' h' kq t c A' : ℕ) (z : Bool)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hko20 : ko + 1 < 20) (hℓ8 : ℓ ≤ 8)
    (rest : Whir.LadS E2 Whir.WtE (2 ^ h') ℓ') (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (hrest : ∀ w φ σ, WR κ' ℓ' w φ → TwinF id (Whir.ladPS Whir.WtE Whir.chalE2T rest w (FE2.toE2 σ)) (frest φ σ))
    (w : Whir.WtE.Wt (0 + ℓ)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR (ko + 1) ℓ w φ) :
    TwinF id (Whir.ladPS Whir.WtE Whir.chalE2T
      (.mid (Whir.midEOfWS TF TO TQ b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht) rest) w
        (FE2.toE2 σ))
      (fMidWS TF TO TQ wd' i ko ℓ h h' kq t c z frest φ σ) := by
  rw [Whir.ladPS]
  unfold fMidWS
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.qPos
      (Whir.midEOfWS TF TO TQ b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht).L
        (qv.map FE2.toE2) k : ℕ)) =
      posListF h c t qv := fun qv => congrArg List.ofFn (funext fun k => posE2_val h c (kq + 1) t hc ht qv k)
  refine tw_bind (tw_roundsT TF ℓ) fun rs => tw_bind (tw_tail2 _ h' wd' i TO TQ _ (posListF h c t) hps
    (valsMidF z (ko + 1) ℓ h c t rs) fun π hi qv r k => ?_) fun o => ?_
  · rw [valsMidF, getD_ofFn (t := t) _ k k.isLt]
    exact valsE_eq z h ℓ (ko + 1) hh hko20 hℓ8 rs hi _ (r.dec π) k (posNF h c qv k)
      (posE2_val h c (kq + 1) t hc ht qv k) _ (fun s => laneVal_eq z π r k s)
  · refine ladPS_claim ?_ (hrest _ _ _ ⟨Whir.hglue_E2 hκ w hw.1 _ _, fun x => ?_⟩)
    · show Whir.gluedC2 (Whir.foldsC ℓ (rs.map RndF.dec) (FE2.toE2 σ)) (FE2.toE2 o.y) (FE2.toE2 o.y')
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

/-- `finRowsOKW 5 17 7 26 8` is the final level's row check at `P17B`. -/
theorem finRowsOKB_iffL (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOKW 5 17 7 26 8 π rs s qv r = true ↔ ∀ k : Fin Lvm6.finB.Fv.t,
      Lvm6.finB.fv (rs.map RndF.dec) (Whir.fPos Lvm6.finB.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (Lvm6.finB.Fv.fpoly (s.map FE2.toE2) Whir.lane0).eval
          (Lvm6.finB.Fv.dom (Whir.fPos Lvm6.finB.Fv (qv.map FE2.toE2) k)) := by
  unfold finRowsOKW
  rw [decide_eq_true_iff]
  refine forall_congr' fun k => ?_
  have hp := posE2_val 17 7 4 26 (by norm_num) (by norm_num) qv k
  show _ ↔ Whir.fvE false 17 5 (by norm_num) (rs.map RndF.dec)
      (Whir.posE2 17 7 4 26 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
    (Whir.fpolyE 8 5 (s.map FE2.toE2) Whir.lane0).eval
      (Whir.domE 17 (by norm_num) (Whir.posE2 17 7 4 26 (by norm_num) (by norm_num)
        (fun i => (qv.map FE2.toE2).getD i 0) k))
  rw [fvE_eq false 17 5 (by norm_num) rs _ (r.dec π) k (posNF 17 7 qv k) hp _
    (fun s => laneVal_eq false π r k s), domE_eq 17 (by norm_num) _ _ hp,
    fpolyEvalG_eq 8 5 (by norm_num) (by norm_num) s]
  exact ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩

/-- **The fast final level at `P17B`** (fold threshold `foldT[2]`, query threshold `queryT[2]`) is a twin of `finB`'s
`ladPS` program. -/
theorem tw_finB (w : Whir.WtE.Wt (0 + 5)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 8 5 w φ) :
    TwinF id (Whir.ladPS Whir.WtE Whir.chalE2T (.fin Lvm6.finB) w (FE2.toE2 σ))
      (fFinBWS 33487346606837878 1097167090952411 2 5 17 7 26 3 8 φ σ) := by
  rw [Whir.ladPS]
  unfold Whir.finPS fFinBWS
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.fPos Lvm6.finB.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 17 7 26 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 17 7 4 26 (by norm_num) (by norm_num) qv k)
  refine tw_bind (tw_roundsT 33487346606837878 5) fun rs => tw_bind (tw_readFs 261) fun s =>
    tw_bind tw_sep fun _ => tw_bind (tw_grpT 1097167090952411 3) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 2 (posListF 17 7 26 qv)) fun π r rows hr tr => ?_
  subst hr
  by_cases hok : finRowsOKW 5 17 7 26 8 π rs s qv r = true
  · rw [if_pos hok, if_pos ((finRowsOKB_iffL π rs s qv r).mp hok)]
    exact tw_sumP 2 (Whir.wFolds Whir.WtE 5 (rs.map RndF.dec) w).2 (Whir.mleL (Whir.msgOf 8 (s.map FE2.toE2)))
      (fun y => φ (alphasF 5 rs ++ y)) (mleLF 8 s) (wFolds_val 5 rs w φ (MA_le 5 8 w.2 hw.1.2) hw.2)
      (fun x => (toE2_mleLF 8 s x).symm) 8 [] (foldsCF 5 rs σ) [] _ rfl (foldsC_eq 5 rs σ) π tr
  · rw [if_neg hok, if_neg (fun h => hok ((finRowsOKB_iffL π rs s qv r).mpr h)), replayP_fail]
    exact Option.Rel.none

/-- The fast level 1 and final level of the slack ladder. -/
def fLB1 : (List FE2 → FE2) → FE2 → VF Bool :=
  fMidWS 6270746334302975 (2 ^ 64) 549905373760765 64 1 12 4 19 17 6 38 6 false
    (fFinBWS 33487346606837878 1097167090952411 2 5 17 7 26 3 8)

/-- Levels 1… of the slack ladder have the fast twin. -/
theorem tw_LB1 (w : Whir.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 13 4 w φ) :
    TwinF id (Whir.ladPS Whir.WtE Whir.chalE2T (.mid Lvm6.midB1 (.fin Lvm6.finB)) w (FE2.toE2 σ)) (fLB1 φ σ) :=
  tw_midLWS 6270746334302975 (2 ^ 64) 549905373760765 2574 64 _ 1 12 4 19 8 5 17 6 38 6 (6250 - 5) false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ _ tw_finB w φ σ hw

/-- **The fast shape-B opening** of a claim given in the word field (read on the first 23 entries, rotated by the
six lane bits, as `w₀B`): the slack ladder (thresholds `foldT`, `queryT`; pair OOD groups at `2^64`). -/
def fWhirPB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidWS 4549295677704582 (2 ^ 64) 375786886298097 32 0 16 6 21 19 9 57 6 true fLB1
    (fun y => Whir.transposeWeight f ((padFB y).drop 6 ++ (padFB y).take 6)) v

/-- **`fWhirPB` is a fast twin of `whirPB`** for a claim whose level-0 table `w₀B` is affine in its 23 variables. -/
theorem tw_whirPBw (f : List FE2 → FE2) (v : FE2) (hma : Whir.MA 23 (Whir.w₀B (clDec f v)).2) :
    TwinF id (Whir.whirPB (clDec f v)) (fWhirPB f v) := by
  have hval : ∀ x : List FE2, (Whir.w₀B (clDec f v)).2 (x.map FE2.toE2) =
      FE2.toE2 ((fun y => Whir.transposeWeight f ((padFB y).drop 6 ++ (padFB y).take 6)) x) := fun x => by
    change Whir.transposeWeight (clDec f v).1 ((Whir.padDB (x.map FE2.toE2)).drop 6 ++
      (Whir.padDB (x.map FE2.toE2)).take 6) = _
    rw [padDB_map, ← List.map_drop, ← List.map_take, ← List.map_append]
    dsimp only
    generalize (padFB x).drop 6 ++ (padFB x).take 6 = pt
    have plugZero (point : Fin 23 → FE2) (idx : Fin 23) :
        Whir.plugCoord (fun j ↦ FE2.toE2 (point j)) idx 0 =
          fun pos ↦ FE2.toE2 (Whir.plugCoord point idx 0 pos) := by
      funext pos
      unfold Whir.plugCoord
      split <;> simp only [toE2_zero']
    have plugOne (point : Fin 23 → FE2) (idx : Fin 23) :
        Whir.plugCoord (fun j ↦ FE2.toE2 (point j)) idx 1 =
          fun pos ↦ FE2.toE2 (Whir.plugCoord point idx 1 pos) := by
      funext pos
      unfold Whir.plugCoord
      split <;> simp only [toE2_one']
    simp only [Whir.transposeWeight, Whir.transposeAt, Whir.splitCoord, clDec, ← toE2_getD,
      List.map_ofFn, Function.comp_def, plugZero, plugOne, FE2.ofE2_toE2, toE2_add', toE2_mul', toE2_one']

  unfold Whir.whirPB
  rw [ladB_lit]
  exact tw_midLWS 4549295677704582 (2 ^ 64) 375786886298097 3548 32 _ 0 16 6 21 13 4 19 9 57 6 (66124 - 4) true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ _ tw_LB1 (Whir.w₀B (clDec f v)) _ v ⟨⟨rfl, hma⟩, hval⟩

/-- **`fWhirPB` is a fast twin of `whirPB`** for a fast claim whose decoding is multiaffine on 23 variables. -/
theorem tw_whirPB (c : FClaim) (hcl : c.dec.Multiaffine 23) : TwinF id (Whir.whirPB c.dec) (fWhirPB c.f c.v) :=
  tw_whirPBw c.f c.v (Whir.MA_w₀B c.dec hcl)

end Lvm6.V
