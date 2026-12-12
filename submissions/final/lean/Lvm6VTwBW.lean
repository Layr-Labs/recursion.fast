-- Shape B (3-level rate-jump WHIR): the computable twin of shape B's opening `Lvm6WOBOpen.whirPB` (`ladPB` over
-- `ladB`: folds 6/4/5, next commitment widths `32` and `64`, final level with bind `.B` after `E(261)` and 8 tail
-- sumcheck rounds).
import Lvm6FVTwin
import Lvm6WOBOpen

/-!
# Fast twin: the shape-B opening

* `ladB_lit` (`ladB` as literal 3-level ladder, `rfl`); `padFB` (`padDB` in the word field), `padDB_map`.
* `fMidW`, `tw_midLW` (next commitment row width `wd'` as a parameter, over `Whir.ladPB`).
* `finRowsOKW`, `fFinBW` (fold `ℓ`, residual `τ`, final-level bind `fSep` after `fE2Reads`), `tw_finB`.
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

theorem ladPB_claim {n ℓ : ℕ} {lad : Whir.LadPair E2 Whir.WtE n ℓ} {w : Whir.WtE.Wt (0 + ℓ)} {s s' : E2}
    {fp : VF Bool} (h : s = s') (H : TwinF id (Whir.ladPB Whir.WtE Whir.chalE2 lad w s') fp) :
    TwinF id (Whir.ladPB Whir.WtE Whir.chalE2 lad w s) fp := h ▸ H

/-- `(Σ_{k<n} λ^(k+3) f(k), λ^(n+3))`, with a running power. -/
def psumPair (lam : FE2) (f : ℕ → FE2) : ℕ → FE2 × FE2
  | 0 => (0, lam * lam * lam)
  | n + 1 => let r := psumPair lam f n; (r.1 + r.2 * f n, r.2 * lam)

theorem toE2_psumPair (lam : FE2) (f : ℕ → FE2) : ∀ n,
    FE2.toE2 (psumPair lam f n).1 = ∑ k ∈ Finset.range n, FE2.toE2 lam ^ (k + 3) * FE2.toE2 (f k) ∧
    FE2.toE2 (psumPair lam f n).2 = FE2.toE2 lam ^ (n + 3)
  | 0 => ⟨by simp [psumPair], by simp [psumPair, pow_succ]⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := toE2_psumPair lam f n
    refine ⟨?_, ?_⟩
    · show FE2.toE2 ((psumPair lam f n).1 + (psumPair lam f n).2 * f n) = _
      rw [toE2_add', toE2_mul', h1, h2, Finset.sum_range_succ]
    · show FE2.toE2 ((psumPair lam f n).2 * lam) = _
      rw [toE2_mul', h2]
      ring

/-- **The next level's weight** (`wGlueEPair` on the substituted weight `φ`): `φ + λ eq(z₁, ·) + λ² eq(z₂, ·) + Σ λ^(k+3) col_k`. -/
def glueFPair (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (lam * lam) * eqLF (ko + 1) (zv.drop (ko+1)) y + (psumPair lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) y) t).1

theorem wGlueE_eqPair (κ' ℓ' ko t h : ℕ) (hko : ko + 1 ≤ 20) (w : Whir.WtE.Wt 0) (φ : List FE2 → FE2)
    (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)) (o : Whir.TailOutPair E2 ko t (2 ^ h))
    (zv : List FE2) (hz : o.z = Whir.gv (zv.map FE2.toE2)) (lam : FE2) (hlam : o.lam = FE2.toE2 lam)
    (pk : ℕ → ℕ) (hpk : ∀ k : Fin t, (o.ps k : ℕ) = pk k) (x : List FE2) :
    (Whir.wGlueEPair κ' ℓ' ko t h w o).2 (x.map FE2.toE2) = FE2.toE2 (glueFPair ko t φ zv lam pk x) := by
  show w.2 (x.map FE2.toE2) + o.lam * Whir.eqL (Whir.leftPt o.z) (x.map FE2.toE2) +
    o.lam ^ 2 * Whir.eqL (Whir.rightPt o.z) (x.map FE2.toE2) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * Whir.colL (ko + 1) (o.ps k) (x.map FE2.toE2) = _
  have hcol : ∀ k : Fin t, Whir.colL (ko + 1) (o.ps k) (x.map FE2.toE2) =
      FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x) := fun k => by
    rw [hpk k, toE2_colLF (ko + 1) (pk k) hko x]
  simp only [hcol]
  have hl : Whir.leftPt o.z = Whir.gv (k := ko+1) (zv.map FE2.toE2) := by rw [hz]; rfl
  have hr : Whir.rightPt o.z = Whir.gv (k := ko+1) ((zv.drop (ko+1)).map FE2.toE2) := by
    rw [hz]
    funext j
    simp only [Whir.rightPt, Whir.gv, List.map_drop, List.getD_eq_getElem?_getD,
      List.getElem?_drop, Fin.val_natAdd]
  rw [hφ, hl, hr, hlam, ← toE2_eqLF (ko + 1) zv x, ← toE2_eqLF (ko+1) (zv.drop (ko+1)) x,
    Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 3) * FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x)) t,
    ← (toE2_psumPair lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) x) t).1, glueFPair]
  simp only [toE2_add', toE2_mul', pow_two]

/-- **The next level's claim** `σ + λ y₁ + λ² y₂ + Σ_{k<t} λ^(k+3) c_k`. -/
def gluedCFPair (σ : FE2) (y : FE2 × FE2) (lam : FE2) (t : ℕ) (cs : List FE2) : FE2 :=
  σ + lam * y.1 + lam * lam * y.2 + (psumPair lam (fun k => cs.getD k 0) t).1

theorem gluedC_eqPair (t : ℕ) (σ : FE2) (y : FE2 × FE2) (lam : FE2) (cs : List FE2) :
    Whir.gluedCPair (FE2.toE2 σ) (FE2.toE2 y.1, FE2.toE2 y.2) (FE2.toE2 lam) (fun k : Fin t => FE2.toE2 (cs.getD k 0)) =
      FE2.toE2 (gluedCFPair σ y lam t cs) := by
  rw [Whir.gluedCPair, gluedCFPair, toE2_add', (toE2_psumPair lam _ t).1,
    ← Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 3) * FE2.toE2 (cs.getD k 0)) t]
  simp only [toE2_add', toE2_mul', pow_two]

structure TailOutFPair where
  hi : List FE2
  zv : List FE2
  y : FE2 × FE2
  qv : List FE2
  c : List FE2

/-- Its value. -/
noncomputable def TailOutFPair.dec {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (o : TailOutFPair) :
    Whir.TailOutPair E2 L.ko L.t n :=
  ⟨o.hi.map FE2.toE2, Whir.gv (o.zv.map FE2.toE2), (FE2.toE2 o.y.1, FE2.toE2 o.y.2), Whir.qPos L (o.qv.map FE2.toE2),
    Whir.qLam L (o.qv.map FE2.toE2), fun k => FE2.toE2 (o.c.getD k 0)⟩

/-- Fast `tailPPair`: the high part, the next commitment, the bind, the OOD group and value, the query group, the
openings, and the values `valsF` derives from the opened rows. -/
def fTailPair (nh ht wd i gO ko gQ kq : ℕ) (psF : List FE2 → List ℕ)
    (valsF : ByteArray → List FE2 → List FE2 → RowsF → List FE2) : VF TailOutFPair :=
  VF.bind (fE2Reads nh) fun hi => VF.bind (fCommit ht wd) fun _ => VF.bind fSep fun _ =>
  VF.bind (fGrp gO (ko+1+ko)) fun zv => VF.bind fReadF fun a => VF.bind fReadF fun b => VF.bind (fGrp gQ (kq + 1)) fun qv =>
  VF.bind (fQuery i (psF qv)) fun r => fun π tr => some (⟨hi, zv, (a,b), qv, valsF π hi qv r⟩, tr)

theorem tw_tailPair {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (ht wd i gO gQ : ℕ)
    (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2) (psF : List FE2 → List ℕ)
    (hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.qPos L (qv.map FE2.toE2) k : ℕ)) = psF qv)
    (valsF : ByteArray → List FE2 → List FE2 → RowsF → List FE2)
    (hv : ∀ π hi qv (r : RowsF) (k : Fin L.t), vals (hi.map FE2.toE2) (Whir.qPos L (qv.map FE2.toE2)) (r.dec π) k =
      FE2.toE2 ((valsF π hi qv r).getD k 0)) :
    TwinF (TailOutFPair.dec L) (Whir.tailPPair L Whir.chalE2 ht wd i gO gQ vals)
      (fTailPair L.nh ht wd i gO L.ko gQ L.kq psF valsF) := by
  unfold Whir.tailPPair fTailPair
  refine tw_bind (tw_readFs L.nh) fun hi => tw_bind (tw_commit ht wd) fun _ => tw_bind tw_sep fun _ =>
    tw_bind (tw_grp gO (L.ko+1+L.ko)) fun zv => tw_bind tw_readF fun a => tw_bind tw_readF fun b => tw_bind (tw_grp gQ (L.kq + 1)) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query i (psF qv)) fun π r rows hr tr => ?_
  subst hr
  refine Option.Rel.some ⟨?_, rfl⟩
  show Whir.TailOutPair.mk _ _ _ _ _ (fun k => FE2.toE2 ((valsF π hi qv r).getD k 0)) =
    Whir.TailOutPair.mk _ _ _ _ _ (vals (hi.map FE2.toE2) (Whir.qPos L (qv.map FE2.toE2)) (r.dec π))
  congr 1
  funext k
  exact (hv π hi qv r k).symm


def fMidW (gOd wd' i ko ℓ h h' kq t c gQ : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds (if i = 0 then 10 else 11) ℓ) fun rs =>
  VF.bind (fTailPair ℓ h' wd' i gOd ko gQ kq (posListF h c t) (valsMidF z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueFPair ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCFPair (foldsCF ℓ rs σ) o.y (o.qv.getD (kq + 1) 0) t o.c)

/-- A mid level with next commitment width `wd'` in `ladPB` has the fast twin `fMidW`. -/
theorem tw_midLW (gOd wd' : ℕ) (pl : Whir.PLv) (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hko20 : ko + 1 < 20) (hℓ8 : ℓ ≤ 8)
    (rest : Whir.LadPair E2 Whir.WtE (2 ^ h') ℓ') (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (hrest : ∀ w φ σ, WR κ' ℓ' w φ → TwinF id (Whir.ladPB Whir.WtE Whir.chalE2 rest w (FE2.toE2 σ)) (frest φ σ))
    (w : Whir.WtE.Wt (0 + ℓ)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR (ko + 1) ℓ w φ) :
    TwinF id (Whir.ladPB Whir.WtE Whir.chalE2
      (.mid (Whir.midEOfW gOd wd' pl i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht) rest) w
        (FE2.toE2 σ))
      (fMidW gOd wd' i ko ℓ h h' kq t c gQ z frest φ σ) := by
  rw [Whir.ladPB]
  unfold fMidW
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.qPos
      (Whir.midEOfW gOd wd' pl i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht).L
        (qv.map FE2.toE2) k : ℕ)) =
      posListF h c t qv := fun qv => congrArg List.ofFn (funext fun k => posE2_val h c (kq + 1) t hc ht qv k)
  refine tw_bind (tw_rounds (if i = 0 then 10 else 11) ℓ) fun rs => tw_bind (tw_tailPair _ h' wd' i gOd gQ _ (posListF h c t) hps
    (valsMidF z (ko + 1) ℓ h c t rs) fun π hi qv r k => ?_) fun o => ?_
  · rw [valsMidF, getD_ofFn (t := t) _ k k.isLt]
    exact valsE_eq z h ℓ (ko + 1) hh hko20 hℓ8 rs hi _ (r.dec π) k (posNF h c qv k)
      (posE2_val h c (kq + 1) t hc ht qv k) _ (fun s => laneVal_eq z π r k s)
  · refine ladPB_claim ?_ (hrest _ _ _ ⟨Whir.hglue_EPair hκ w hw.1 _ _, fun x => ?_⟩)
    · show Whir.gluedCPair (Whir.foldsC ℓ (rs.map RndF.dec) (FE2.toE2 σ)) (FE2.toE2 o.y.1, FE2.toE2 o.y.2)
        ((o.qv.map FE2.toE2).getD (kq + 1) 0) (fun k => FE2.toE2 (o.c.getD k 0)) = _
      rw [foldsC_eq, ← toE2_getD]
      exact gluedC_eqPair t _ _ _ o.c
    · exact wGlueE_eqPair κ' ℓ' ko t h hko20.le _ (fun y => φ (alphasF ℓ rs ++ y))
        (fun x => wFolds_val ℓ rs w φ (MA_le ℓ (ko + 1) w.2 hw.1.2) hw.2 x) _ o.zv rfl
        (o.qv.getD (kq + 1) 0) (toE2_getD _ _).symm (posNF h c o.qv)
        (fun k => posE2_val h c (kq + 1) t hc ht o.qv k) x

/-- Final-level row check with fold `ℓ` and residual `τ`. -/
def finRowsOKW (ℓ h c t τ : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowF (FE2.ofK (kOfNat (posNF h c qv k))) ℓ rs (laneF false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalG τ ℓ s (nwF (kOfNat (posNF h c qv k))))

/-- Fast final level with fold `ℓ`, residual `τ`, and a Fiat–Shamir bind `fSep` after reading the final scalars. -/
def fFinBW (gF gQ i ℓ h c t kq τ : ℕ) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds gF ℓ) fun rs => VF.bind (fE2Reads (2 ^ τ + ℓ)) fun s =>
  VF.bind fSep fun _ => VF.bind (fGrp gQ kq) fun qv =>
  VF.bind (fQuery i (posListF h c t qv)) fun r => fun π tr =>
    if finRowsOKW ℓ h c t τ π rs s qv r then
      fSumP 2 (fun y => φ (alphasF ℓ rs ++ y)) (mleLF τ s) τ [] (foldsCF ℓ rs σ) π tr
    else none

/-- **The final level at `P17B`** as its literal `finEOfIG` row (`finB_eq`: fold grind 12, index 2, `κ = 8`, `ℓ = 5`,
`2^22` positions, `kq = 3`, 16 openings, 5 positions a draw, query grind 20). -/
noncomputable abbrev finLitB : Whir.FinLv E2 Whir.WtE (2 ^ 21) 5 :=
  Whir.finEOfIG 11 Lvm6.Params17B.levels 2 8 5 21 2 17 6 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- `finRowsOKW 5 21 6 17 8` is the final level's row check at `P17B`. -/
theorem finRowsOKB_iffL (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOKW 5 21 6 17 8 π rs s qv r = true ↔ ∀ k : Fin finLitB.Fv.t,
      finLitB.fv (rs.map RndF.dec) (Whir.fPos finLitB.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (finLitB.Fv.fpoly (s.map FE2.toE2) Whir.lane0).eval
          (finLitB.Fv.dom (Whir.fPos finLitB.Fv (qv.map FE2.toE2) k)) := by
  unfold finRowsOKW
  rw [decide_eq_true_iff]
  refine forall_congr' fun k => ?_
  have hp := posE2_val 21 6 3 17 (by norm_num) (by norm_num) qv k
  show _ ↔ Whir.fvE false 21 5 (by norm_num) (rs.map RndF.dec)
      (Whir.posE2 21 6 3 17 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
    (Whir.fpolyE 8 5 (s.map FE2.toE2) Whir.lane0).eval
      (Whir.domE 21 (by norm_num) (Whir.posE2 21 6 3 17 (by norm_num) (by norm_num)
        (fun i => (qv.map FE2.toE2).getD i 0) k))
  rw [fvE_eq false 21 5 (by norm_num) rs _ (r.dec π) k (posNF 21 6 qv k) hp _
    (fun s => laneVal_eq false π r k s), domE_eq 21 (by norm_num) _ _ hp,
    fpolyEvalG_eq 8 5 (by norm_num) (by norm_num) s]
  exact ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩

/-- **The fast final level at `P17B`** is a twin of `finB`'s `ladPB` program. -/
theorem tw_finB (w : Whir.WtE.Wt (0 + 5)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 8 5 w φ) :
    TwinF id (Whir.ladPB Whir.WtE Whir.chalE2 (.fin Lvm6.finB) w (FE2.toE2 σ))
      (fFinBW 11 20 2 5 21 6 17 2 8 φ σ) := by
  rw [Lvm6.finB_eq, Whir.ladPB]
  unfold Whir.finPB fFinBW
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.fPos finLitB.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 21 6 17 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 21 6 3 17 (by norm_num) (by norm_num) qv k)
  refine tw_bind (tw_rounds 11 5) fun rs => tw_bind (tw_readFs 261) fun s =>
    tw_bind tw_sep fun _ => tw_bind (tw_grp 20 2) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 2 (posListF 21 6 17 qv)) fun π r rows hr tr => ?_
  subst hr
  by_cases hok : finRowsOKW 5 21 6 17 8 π rs s qv r = true
  · rw [if_pos hok, if_pos ((finRowsOKB_iffL π rs s qv r).mp hok)]
    exact tw_sumP 2 (Whir.wFolds Whir.WtE 5 (rs.map RndF.dec) w).2 (Whir.mleL (Whir.msgOf 8 (s.map FE2.toE2)))
      (fun y => φ (alphasF 5 rs ++ y)) (mleLF 8 s) (wFolds_val 5 rs w φ (MA_le 5 8 w.2 hw.1.2) hw.2)
      (fun x => (toE2_mleLF 8 s x).symm) 8 [] (foldsCF 5 rs σ) [] _ rfl (foldsC_eq 5 rs σ) π tr
  · rw [if_neg hok, if_neg (fun h => hok ((finRowsOKB_iffL π rs s qv r).mpr h)), replayP_fail]
    exact Option.Rel.none

/-- Levels 1… of the `P17B` ladder have the fast twin. -/
theorem tw_LB1 (w : Whir.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 13 4 w φ) :
    TwinF id (Whir.ladPB Whir.WtE Whir.chalE2 (.mid Lvm6.midB1 (.fin Lvm6.finB)) w (FE2.toE2 σ))
      (fMidW 0 64 1 12 4 22 21 4 24 5 21 false (fFinBW 11 20 2 5 21 6 17 2 8) φ σ) := by
  rw [Lvm6.midB1_eq]
  exact tw_midLW 0 64 _ 1 12 4 22 8 5 21 4 24 5 21 (25457 - 5) false (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_finB w φ σ hw

/-- **The fast shape-B opening** of a claim given in the word field (read on the first 23 entries, rotated by the
six lane bits, as `w₀B`). -/
def fWhirPB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidW 0 32 0 16 6 23 22 7 36 5 21 true
    (fMidW 0 64 1 12 4 22 21 4 24 5 21 false (fFinBW 11 20 2 5 21 6 17 2 8))
    (fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) v

/-- **`fWhirPB` is a fast twin of `whirPB`** for a claim whose level-0 table `w₀B` is affine in its 23 variables. -/
theorem tw_whirPBw (f : List FE2 → FE2) (v : FE2) (hma : Whir.MA 23 (Whir.w₀B (clDec f v)).2) :
    TwinF id (Whir.whirPB (clDec f v)) (fWhirPB f v) := by
  have hval : ∀ x : List FE2, (Whir.w₀B (clDec f v)).2 (x.map FE2.toE2) =
      FE2.toE2 ((fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) x) := fun x => by
    show FE2.toE2 (f (((Whir.padDB (x.map FE2.toE2)).drop 6 ++
      (Whir.padDB (x.map FE2.toE2)).take 6).map FE2.ofE2)) = _
    rw [padDB_map]
    simp only [← List.map_drop, ← List.map_take, ← List.map_append, List.map_map, Function.comp_def,
      FE2.ofE2_toE2, List.map_id']
  unfold Whir.whirPB
  rw [ladB_lit, Lvm6.midB0L_eq]
  exact tw_midLW 0 32 _ 0 16 6 23 13 4 22 7 36 5 21 (189679 - 4) true (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_LB1 (Whir.w₀B (clDec f v)) _ v ⟨⟨rfl, hma⟩, hval⟩

/-- **`fWhirPB` is a fast twin of `whirPB`** for a fast claim whose decoding is multiaffine on 23 variables. -/
theorem tw_whirPB (c : FClaim) (hcl : c.dec.Multiaffine 23) : TwinF id (Whir.whirPB c.dec) (fWhirPB c.f c.v) :=
  tw_whirPBw c.f c.v (Whir.MA_w₀B c.dec hcl)

end Lvm6.V
