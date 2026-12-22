-- Shape B (`M = 22`, `CONV-CROWN-24`, zero SpongeTranspose): the computable twin of
-- `Lvm6.Subfield32.Deployed.whirPB` (`ladPS` over `ladB`: threshold fold & query groups,
-- two OOD points per mid level at grind 0, folds `[6, 4, 4]`, next widths `[32, 32]`,
-- final level with `260` scalars + bind `.B` + 8 tail sumcheck rounds).
import PackedBundle0277
import PackedBundle0185Part1

/-!
# Fast twin: the shape-B opening (`CONV-CROWN-24`)

* `ladB_lit`; `padFB` (`Fin 22`), `padDB_map`.
* `TailOut2F`, `ood2Split_gv`, `fTail2`, `tw_tail2`.
* `glueF2`, `wGlueE2_eq`, `gluedCF2`, `gluedC2_eq`.
* `fMidWS`, `tw_midLWS`; `finRowsOKW`, `fFinBWS`, `tw_finB`, `tw_LB1`.
* **`fWhirPB`**, **`tw_whirPBw`**, **`tw_whirPB`**.
-/

set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **`ladB` with literal level parameters**. -/
theorem ladB_lit : Lvm6.Subfield32.Deployed.ladB = .mid Lvm6.Subfield32.Deployed.midB0L (.mid Lvm6.Subfield32.Deployed.midB1 (.fin Lvm6.Subfield32.Deployed.finB)) := rfl

/-- The first 21 entries of a word-field list, zero-padded (`padDB` in the word field). -/
def padFB (y : List FE2) : List FE2 := List.ofFn fun i : Fin 21 => y.getD i 0

theorem padDB_map (x : List FE2) : Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2) = (padFB x).map FE2.toE2 :=
  List.ext_getElem (by simp [Lvm6.Subfield32.Deployed.padDB, padFB]) fun i _ _ => by
    simp only [Lvm6.Subfield32.Deployed.padDB, padFB, List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases x[i]? <;> simp [FE2.toE2_zero]

theorem ladPS_claim {n ℓ : ℕ} {lad : Lvm6.Whir.LadS E2 Lvm6.Subfield32.Deployed.WtE n ℓ} {w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)} {s s' : E2}
    {fp : VF Bool} (h : s = s') (H : TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T lad w s') fp) :
    TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T lad w s) fp := h ▸ H

/-! ## A level's interface with two OOD points -/

/-- A level's interface output with two OOD points in the word field (`zv`: the pair group's `2(ko + 1)` values;
`qv`: the position group's `kq + 1` values; `lam`: post-opening batching challenge). -/
structure TailOut2F where
  hi : List FE2
  zv : List FE2
  y : FE2
  y' : FE2
  qv : List FE2
  lam : FE2
  cSum : FE2

/-- Its value. -/
noncomputable def TailOut2F.dec {n n' m' : ℕ} (L : Lvm6.Whir.TailIface E2 n n' m') (o : TailOut2F) :
    Lvm6.Whir.TailOut2 E2 L.ko L.t n :=
  ⟨o.hi.map FE2.toE2, Lvm6.Whir.gv (o.zv.map FE2.toE2), Lvm6.Whir.gv ((o.zv.drop (L.ko + 1)).map FE2.toE2),
    FE2.toE2 o.y, FE2.toE2 o.y', Lvm6.Whir.qPos L (o.qv.map FE2.toE2), FE2.toE2 o.lam, FE2.toE2 o.cSum⟩

/-- The pair group's two points are the list's first `ν` values and the next `ν`. -/
theorem ood2Split_gv {n n' m' : ℕ} (L : Lvm6.Whir.TailIface E2 n n' m') (v : List E2) :
    Lvm6.Whir.ood2Split L (Lvm6.Whir.gv v) = (Lvm6.Whir.gv v, Lvm6.Whir.gv (v.drop (L.ko + 1))) := by
  refine Prod.ext (funext fun i => rfl) (funext fun i => ?_)
  show v.getD (L.ko + 1 + i) 0 = (v.drop (L.ko + 1)).getD i 0
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Query-value combination `λ Σ_{k<t} λ^(k+2) c_k` in `FE2`. -/
def cSumF2 (lam : FE2) (t : ℕ) (cs : List FE2) : FE2 :=
  lam * (psum lam (fun k => cs.getD k 0) t).1

theorem cSumF2_eq (t : ℕ) (lam : FE2) (cs : List FE2) :
    (∑ k : Fin t, FE2.toE2 lam ^ ((k : ℕ) + 3) * FE2.toE2 (cs.getD k 0)) = FE2.toE2 (cSumF2 lam t cs) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 3) * FE2.toE2 (cs.getD k 0)) t]
  have hs := (toE2_psum lam (fun k => cs.getD k 0) t).1
  have hsum : ∑ k ∈ Finset.range t, FE2.toE2 lam ^ (k + 3) * FE2.toE2 (cs.getD k 0) =
      FE2.toE2 lam * ∑ k ∈ Finset.range t, FE2.toE2 lam ^ (k + 2) * FE2.toE2 (cs.getD k 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [cSumF2, toE2_mul', hs, hsum]

/-- Fast `rowToE2` directly from a `RowsF` leaf offset in `π`. -/
def rowToFE2 (π : ByteArray) (r : RowsF) (o : ℕ) : List FE2 :=
  (List.range 16).map fun j => ⟨rowWordF π r o (2 * j), rowWordF π r o (2 * j + 1)⟩

/-- Fast `rowsToE2` directly from a `RowsF` record in `π`. -/
def rowsToFE2 (π : ByteArray) (r : RowsF) : List FE2 :=
  r.os.flatMap (rowToFE2 π r)

theorem padRowOf_length (dec : List UInt8 → K) (wd oc : ℕ) (b : List UInt8) :
    (padRowOf dec wd oc b).length = wd := by
  simp only [padRowOf, rowOf, List.length_append, List.length_replicate, List.length_map, List.length_range]
  omega

theorem rowsToFE2_map_toE2 (π : ByteArray) (r : RowsF) :
    (rowsToFE2 π r).map FE2.toE2 = Lvm6.Subfield32.Deployed.rowsToE2 (r.dec π) := by
  simp only [rowsToFE2, Lvm6.Subfield32.Deployed.rowsToE2, RowsF.dec, List.map_flatMap, List.flatMap_map]
  congr 1; funext o
  simp only [rowToFE2, Lvm6.Subfield32.Deployed.rowToE2, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  exact QuadraticAlgebra.ext (toBF64_rowWordF π r o (2 * j)) (toBF64_rowWordF π r o (2 * j + 1))

theorem rowsShape_iff (π : ByteArray) (r : RowsF) (t : ℕ) :
    (r.os.length == t && (r.os.isEmpty || r.wd == 32)) = true ↔
      (r.dec π).length = t ∧ (r.dec π).all (fun row => row.length == 32) = true := by
  simp only [RowsF.dec, List.length_map, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff,
    List.all_map, List.all_eq_true, Function.comp_apply, padRowOf_length]
  constructor
  · rintro ⟨hlen, hemp | hwd⟩
    · exact ⟨hlen, fun o ho => by simp [hemp] at ho⟩
    · exact ⟨hlen, fun _ _ => hwd⟩
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, ?_⟩
    cases hos : r.os with
    | nil => exact Or.inl rfl
    | cons o os => exact Or.inr (hall o (by simp [hos]))

/-- Fast `tailP2 chalE2T` (`open-before-lam`): the high part, the next commitment, the bind, the pair group at
`TO` and both values, the position group at `TQ`, the openings, the `16 * t` raw-leaf binding reads checked
against `rowsToFE2`, a bind, and the post-opening `λ` group at `TLam`. -/
def fTail2 (nh ht wd i TO ko TQ kq t TLam : ℕ) (psF : List FE2 → List ℕ)
    (valsF : ByteArray → List FE2 → List FE2 → RowsF → List FE2) : VF TailOut2F :=
  VF.bind (fE2Reads nh) fun hi => VF.bind (fCommit ht wd) fun _ => VF.bind fSep fun _ =>
  VF.bind (fGrpT TO ((ko + 1) + ko)) fun zv => VF.bind fReadF fun y => VF.bind fReadF fun y' =>
  VF.bind (VF.bind (fGrpT TQ kq) fun qv =>
    VF.bind (fQuery i (psF qv)) fun r => fun π tr =>
      some ((qv, valsF π hi qv r, rowsToFE2 π r, r.os.length == t && (r.os.isEmpty || r.wd == 32)), tr)) fun qr =>
  VF.bind (fE2Reads (16 * t)) fun rb =>
  VF.guard (decide (rb = qr.2.2.1) && qr.2.2.2)
    (VF.bind fSep fun _ =>
     VF.bind (fGrpT TLam 0) fun lv =>
     let lam := lv.getD 0 0
     VF.pure ⟨hi, zv, y, y', qr.1, lam, cSumF2 lam t qr.2.1⟩)

theorem tw_tail2 {n n' m' : ℕ} (L : Lvm6.Whir.TailIface E2 n n' m') (ht wd i TO TQ TLam : ℕ)
    (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2) (psF : List FE2 → List ℕ)
    (hps : ∀ qv : List FE2, (List.ofFn fun k => (Lvm6.Whir.qPos L (qv.map FE2.toE2) k : ℕ)) = psF qv)
    (valsF : ByteArray → List FE2 → List FE2 → RowsF → List FE2)
    (hv : ∀ π hi qv (r : RowsF) (k : Fin L.t), vals (hi.map FE2.toE2) (Lvm6.Whir.qPos L (qv.map FE2.toE2)) (r.dec π) k =
      FE2.toE2 ((valsF π hi qv r).getD k 0)) :
    TwinF (TailOut2F.dec L) (Lvm6.Whir.tailP2 L Lvm6.Whir.chalE2T ht wd i TO TQ TLam (16 * L.t)
        Lvm6.Subfield32.Deployed.rowsToE2 vals)
      (fTail2 L.nh ht wd i TO L.ko TQ L.kq L.t TLam psF valsF) := by
  unfold Lvm6.Whir.tailP2 fTail2
  refine tw_bind (tw_readFs L.nh) fun hi => tw_bind (tw_commit ht wd) fun _ => tw_bind tw_sep fun _ =>
    tw_bind (tw_grpT TO _) fun zv => tw_bind tw_readF fun y => tw_bind tw_readF fun y' => ?_
  let relQR : ByteArray → (List FE2 × List FE2 × List FE2 × Bool) → (List E2 × List (List K)) → Prop := fun _ b a =>
    a.1 = b.1.map FE2.toE2 ∧
    (∀ k : Fin L.t, vals (hi.map FE2.toE2) (Lvm6.Whir.qPos L a.1) a.2 k = FE2.toE2 (b.2.1.getD k 0)) ∧
    b.2.2.1.map FE2.toE2 = Lvm6.Subfield32.Deployed.rowsToE2 a.2 ∧
    (b.2.2.2 = true ↔ a.2.length = L.t ∧ a.2.all (fun row => row.length == 32) = true)
  refine tw_bindR (R := relQR) ?_ fun π qr₂ qr₁ hqr => ?_
  · refine twin_bind' (R' := relQR)
      (fg := fun qv => VF.bind (fQuery i (psF qv)) fun r π tr =>
        some ((qv, valsF π hi qv r, rowsToFE2 π r, r.os.length == L.t && (r.os.isEmpty || r.wd == 32)), tr))
      (tw_grpT TQ L.kq) fun π' qv₂ qv₁ hqv tr => ?_
    subst hqv
    rw [hps qv₂]
    exact twin_bind' (R' := relQR)
      (fg := fun r π tr =>
        some ((qv₂, valsF π hi qv₂ r, rowsToFE2 π r, r.os.length == L.t && (r.os.isEmpty || r.wd == 32)), tr))
      (twin_query i (psF qv₂)) (fun π'' r rows hr tr' => by
        subst hr
        exact Option.Rel.some ⟨⟨rfl, fun k => hv π'' hi qv₂ r k,
          rowsToFE2_map_toE2 π'' r, rowsShape_iff π'' r L.t⟩, rfl⟩) π' tr
  · refine (tw_bind (tw_readFs (16 * L.t)) fun rb => tw_guard _ _ ?_ ?_) π
    · rw [Bool.and_eq_true, decide_eq_true_eq, hqr.2.2.2, ← hqr.2.2.1,
        (List.map_injective_iff.mpr FE2.toE2_injective).eq_iff]
    · refine tw_bind tw_sep fun _ => tw_bind (tw_grpT TLam 0) fun lv π' tr => ?_
      refine Option.Rel.some ⟨?_, rfl⟩
      rw [ood2Split_gv]
      have hlam : (lv.map FE2.toE2).getD 0 0 = FE2.toE2 (lv.getD 0 0) := (toE2_getD lv 0).symm
      have hsum : (∑ k : Fin L.t, ((lv.map FE2.toE2).getD 0 0) ^ ((k : ℕ) + 3) *
            vals (hi.map FE2.toE2) (Lvm6.Whir.qPos L qr₁.1) qr₁.2 k) =
          FE2.toE2 (cSumF2 (lv.getD 0 0) L.t qr₂.2.1) := by
        simp_rw [hlam, hqr.2.1]
        exact cSumF2_eq L.t (lv.getD 0 0) qr₂.2.1
      rw [hqr.1] at hsum
      simp only [TailOut2F.dec, hqr.1, List.map_drop]
      rw [hsum, hlam]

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

/-- **The next level's claim with two OOD answers and committed query combination `cSum`**. -/
def gluedCF2 (σ y y' lam cSum : FE2) : FE2 :=
  σ + lam * y + lam * lam * y' + cSum

theorem gluedCSum_eq_F (σ y y' lam cSum : FE2) :
    Lvm6.Whir.gluedCSum (FE2.toE2 σ) (FE2.toE2 y) (FE2.toE2 y') (FE2.toE2 lam) (FE2.toE2 cSum) =
      FE2.toE2 (gluedCF2 σ y y' lam cSum) := by
  simp only [Lvm6.Whir.gluedCSum, gluedCF2, toE2_add', toE2_mul']
  ring

/-! ## A level with a next one at thresholds -/

/-- **Fast mid level at thresholds (`open-before-lam`)** (fold `TF`, pair OOD `TO`, position `TQ`, `λ` `TLam`),
next commitment row width `wd'`: the rounds, the interface, then the next level on the two-point glued weight and claim. -/
def fMidWS (TF TO TQ TLam wd' i ko ℓ h h' kq t c : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs =>
  VF.bind (fTail2 ℓ h' wd' i TO ko TQ kq t TLam (posListF h c t) (valsMidF z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueF2 ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv o.lam (posNF h c o.qv))
    (gluedCF2 (foldsCF ℓ rs σ) o.y o.y' o.lam o.cSum)

/-- A mid level at thresholds in `ladPS` has the fast twin `fMidWS`. -/
theorem tw_midLWS (TF TO TQ TLam b wd' : ℕ) (pl : Lvm6.Whir.PLv) (i ko ℓ h κ' ℓ' h' kq t c A' : ℕ) (z : Bool)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hko20 : ko + 1 < 20) (hℓ8 : ℓ ≤ 8)
    (rest : Lvm6.Whir.LadS E2 Lvm6.Subfield32.Deployed.WtE (2 ^ h') ℓ') (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (hrest : ∀ w φ σ, WR κ' ℓ' w φ → TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest w (FE2.toE2 σ)) (frest φ σ))
    (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR (ko + 1) ℓ w φ) :
    TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T
      (.mid (Lvm6.Subfield32.Deployed.midEOfWS TF TO TQ TLam b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht) rest) w
        (FE2.toE2 σ))
      (fMidWS TF TO TQ TLam wd' i ko ℓ h h' kq t c z frest φ σ) := by
  rw [Lvm6.Whir.ladPS]
  unfold fMidWS
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Lvm6.Whir.qPos
      (Lvm6.Subfield32.Deployed.midEOfWS TF TO TQ TLam b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht).L
        (qv.map FE2.toE2) k : ℕ)) =
      posListF h c t qv := fun qv => congrArg List.ofFn (funext fun k => posE2_val h c (kq + 1) t hc ht qv k)
  refine tw_bind (tw_roundsT TF ℓ) fun rs => tw_bind (tw_tail2 _ h' wd' i TO TQ TLam _ (posListF h c t) hps
    (valsMidF z (ko + 1) ℓ h c t rs) fun π hi qv r k => ?_) fun o => ?_
  · rw [valsMidF, getD_ofFn (t := t) _ k k.isLt]
    exact valsE_eq z h ℓ (ko + 1) hh hko20 hℓ8 rs hi _ (r.dec π) k (posNF h c qv k)
      (posE2_val h c (kq + 1) t hc ht qv k) _ (fun s => laneVal32_eq z π r k s)
  · refine ladPS_claim ?_ (hrest _ _ _ ⟨Lvm6.Subfield32.Deployed.hglue_E2 hκ w hw.1 _ _, fun x => ?_⟩)
    · show Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ (rs.map RndF.dec) (FE2.toE2 σ)) (FE2.toE2 o.y) (FE2.toE2 o.y')
        (FE2.toE2 o.lam) (FE2.toE2 o.cSum) = _
      rw [foldsC_eq]
      exact gluedCSum_eq_F _ _ _ o.lam o.cSum
    · exact wGlueE2_eq κ' ℓ' ko t h hko20.le _ (fun y => φ (alphasF ℓ rs ++ y))
        (fun x => wFolds_val ℓ rs w φ (MA_le ℓ (ko + 1) w.2 hw.1.2) hw.2 x) _ o.zv rfl rfl
        o.lam rfl (posNF h c o.qv)
        (fun k => posE2_val h c (kq + 1) t hc ht o.qv k) x

/-! ## The final level at thresholds -/

/-- Final-level row check with fold `ℓ` and residual `τ`. -/
def finRowsOKW (ℓ h c t τ : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowF (FE2.ofK (kOfNat (posNF h c qv k))) ℓ rs (laneF32 false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalF τ ℓ s (nwF (kOfNat (posNF h c qv k))))

/-- Cube point `j` of length `τ` in `FE2` (bit `i` at index `i`). -/
def cubePtF (τ j : ℕ) : List FE2 := List.ofFn fun i : Fin τ => if j.testBit i.1 then 1 else 0

/-- Direct terminal inner product `⟨φ, s⟩` over `{0, 1}^τ` (`tail = 0`, Rank 1). -/
def directDotF (φ : List FE2 → FE2) (s : List FE2) (τ : ℕ) : FE2 :=
  sumR (fun j => φ (cubePtF τ j) * s.getD j 0) (2 ^ τ)

private theorem sumR_eq_finset_sum (f : ℕ → FE2) : ∀ n, sumR f n = ∑ j ∈ Finset.range n, f j
  | 0 => by simp [sumR]
  | n + 1 => by rw [sumR, sumR_eq_finset_sum f n, Finset.sum_range_succ]

theorem toE2_directDotF {w : Lvm6.Subfield32.Deployed.WtE.Wt 0} {φ : List FE2 → FE2}
    (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)) (s : List FE2) (τ : ℕ) :
    FE2.toE2 (directDotF φ s τ) =
      Lvm6.Whir.cubeSum τ (fun x => w.2 ([] ++ x) *
        Lvm6.Subfield32.Deployed.mleL (Lvm6.Subfield32.Deployed.msgOf τ (s.map FE2.toE2)) ([] ++ x)) := by
  rw [Lvm6.Subfield32.Deployed.cubeSum_eq_sum, directDotF, sumR_eq_finset_sum,
    ← Fin.sum_univ_eq_sum_range, ← coe_tE, map_sum]
  symm
  refine Fintype.sum_equiv (Lvm6.Subfield32.Whir.bitsEquiv τ) _ _ fun c => ?_
  have hpt : (cubePtF τ (Lvm6.Subfield32.Whir.bitsEquiv τ c).val).map FE2.toE2 = Lvm6.Subfield32.Deployed.bl c := by
    rw [cubePtF, List.map_ofFn, Lvm6.Subfield32.Deployed.bl]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply, Lvm6.Subfield32.Whir.bitsEquiv_val, Lvm6.Subfield32.Whir.testBit_bitsToNat]
    cases c i <;> simp [FE2.toE2_zero, FE2.toE2_one]
  simp only [List.nil_append]
  rw [Lvm6.Subfield32.Deployed.mleL_bl]
  simp only [Lvm6.Subfield32.Deployed.msgOf, Lvm6.Subfield32.Whir.bitsEquiv_val, ← hpt, hφ, map_mul, coe_tE, toE2_getD]

/-- Fast final level at thresholds (fold `TF`, positions `TQ`) with fold `ℓ`, residual `τ`, a Fiat–Shamir bind
`fSep` after reading the final scalars, and direct terminal dot product (`tail = 0`, Rank 1). -/
def fFinBWS (TF TQ i ℓ h c t kq τ : ℕ) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs => VF.bind (fE2Reads (2 ^ τ + ℓ)) fun s =>
  VF.bind fSep fun _ => VF.bind (fGrpT TQ kq) fun qv =>
  VF.bind (fQuery i (posListF h c t qv)) fun r => fun π tr =>
    if finRowsOKW ℓ h c t τ π rs s qv r then
      some (decide (directDotF (fun y => φ (alphasF ℓ rs ++ y)) s τ = foldsCF ℓ rs σ), tr)
    else none

/-- `finRowsOKW 4 24 5 13 7` is the final level's row check at `P17B` (`T0-3L-S6D4-Mid` `[25, 24, 24]`). -/
theorem finRowsOKB_iffL (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOKW 4 24 5 13 7 π rs s qv r = true ↔ ∀ k : Fin Lvm6.Subfield32.Deployed.finB.Fv.t,
      Lvm6.Subfield32.Deployed.finB.fv (rs.map RndF.dec) (Lvm6.Whir.fPos Lvm6.Subfield32.Deployed.finB.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (Lvm6.Subfield32.Deployed.finB.Fv.fpoly (s.map FE2.toE2) Lvm6.Whir.lane0).eval
          (Lvm6.Subfield32.Deployed.finB.Fv.dom (Lvm6.Whir.fPos Lvm6.Subfield32.Deployed.finB.Fv (qv.map FE2.toE2) k)) := by
  unfold finRowsOKW
  rw [decide_eq_true_iff]
  refine forall_congr' fun k => ?_
  have hp := posE2_val 24 5 3 13 (by norm_num) (by norm_num) qv k
  show _ ↔ Lvm6.Subfield32.Deployed.fvE false 24 4 (by norm_num) (rs.map RndF.dec)
      (Lvm6.Whir.posE2 24 5 3 13 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
    (Lvm6.Subfield32.Deployed.fpolyE 7 4 (s.map FE2.toE2) Lvm6.Whir.lane0).eval
      (Lvm6.Subfield32.Deployed.domE 24 (by norm_num) (Lvm6.Whir.posE2 24 5 3 13 (by norm_num) (by norm_num)
        (fun i => (qv.map FE2.toE2).getD i 0) k))
  rw [fvE_eq false 24 4 (by norm_num) rs _ (r.dec π) k (posNF 24 5 qv k) hp _
    (fun s => laneVal32_eq false π r k s), domE_eq 24 (by norm_num) _ _ hp,
    fpolyEvalF_eq 7 4 (by norm_num) (by norm_num) s]
  exact ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩

/-- **The fast final level at `P17B`** (`T0-3L-S6D4-Mid` `[25, 24, 24]`) is a twin of `finB`'s `ladPS` program. -/
theorem tw_finB (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 7 4 w φ) :
    TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.fin Lvm6.Subfield32.Deployed.finB) w (FE2.toE2 σ))
      (fFinBWS (Lvm6.Params17BS.foldT.getD 2 0) (Lvm6.Params17BS.queryT.getD 2 0) 2 4 24 5 13 2 7 φ σ) := by
  rw [Lvm6.Whir.ladPS]
  unfold Lvm6.Whir.finPS fFinBWS
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Lvm6.Whir.fPos Lvm6.Subfield32.Deployed.finB.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 24 5 13 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 24 5 3 13 (by norm_num) (by norm_num) qv k)
  refine tw_bind (tw_roundsT (Lvm6.Params17BS.foldT.getD 2 0) 4) fun rs => tw_bind (tw_readFs 132) fun s =>
    tw_bind tw_sep fun _ => tw_bind (tw_grpT (Lvm6.Params17BS.queryT.getD 2 0) 2) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 2 (posListF 24 5 13 qv)) fun π r rows hr tr => ?_
  subst hr
  by_cases hok : finRowsOKW 4 24 5 13 7 π rs s qv r = true
  · rw [if_pos hok, if_pos ((finRowsOKB_iffL π rs s qv r).mp hok)]
    refine Option.Rel.some ⟨?_, rfl⟩
    simp only [id]
    rw [foldsC_eq 4 rs σ, ← toE2_directDotF (wFolds_val 4 rs w φ (MA_le 4 7 w.2 hw.1.2) hw.2) s 7]
    exact decide_eq_decide.mpr ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩
  · rw [if_neg hok, if_neg (fun h => hok ((finRowsOKB_iffL π rs s qv r).mpr h)), replayP_fail]
    exact Option.Rel.none

/-- The fast level 1 and final level of the slack ladder (`T0-3L-S6D4-Mid` `[25, 24, 24]`). -/
def fLB1 : (List FE2 → FE2) → FE2 → VF Bool :=
  fMidWS (Lvm6.Params17BS.foldT.getD 1 0) (2 ^ 64) (Lvm6.Params17BS.queryT.getD 1 0) (Lvm6.Params17BS.lamT.getD 1 0) 32 1 10 4 24 24 3 17 5 false
    (fFinBWS (Lvm6.Params17BS.foldT.getD 2 0) (Lvm6.Params17BS.queryT.getD 2 0) 2 4 24 5 13 2 7)

/-- Levels 1… of the slack ladder have the fast twin. -/
theorem tw_LB1 (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 11 4 w φ) :
    TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.mid Lvm6.Subfield32.Deployed.midB1 (.fin Lvm6.Subfield32.Deployed.finB)) w (FE2.toE2 σ)) (fLB1 φ σ) :=
  tw_midLWS (Lvm6.Params17BS.foldT.getD 1 0) (2 ^ 64) (Lvm6.Params17BS.queryT.getD 1 0) (Lvm6.Params17BS.lamT.getD 1 0) 50457 32 _ 1 10 4 24 7 4 24 3 17 5 (50397 - 4) false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ _ tw_finB w φ σ hw

/-- **The fast shape-B opening** (`T0-3L-S6D4-Mid` `M_32 = 21`, `[25, 24, 24]`, `256 B` L0). -/
def fWhirPB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidWS (Lvm6.Params17BS.foldT.getD 0 0) (2 ^ 64) (Lvm6.Params17BS.queryT.getD 0 0) (Lvm6.Params17BS.lamT.getD 0 0) 32 0 14 6 25 24 4 22 5 true fLB1
    (fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) v

/-- **`fWhirPB` is a fast twin of `whirPB`** for a claim whose level-0 table `w₀B` is affine in its 21 variables. -/
theorem tw_whirPBw (f : List FE2 → FE2) (v : FE2) (hma : Lvm6.Whir.MA 21 (Lvm6.Subfield32.Deployed.w₀B (clDec f v)).2) :
    TwinF id (Lvm6.Subfield32.Deployed.whirPB (clDec f v)) (fWhirPB f v) := by
  have hval : ∀ x : List FE2, (Lvm6.Subfield32.Deployed.w₀B (clDec f v)).2 (x.map FE2.toE2) =
      FE2.toE2 ((fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) x) := fun x => by
    change (clDec f v).1 ((Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2)).drop 6 ++
      (Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2)).take 6) = _
    rw [padDB_map, ← List.map_drop, ← List.map_take, ← List.map_append]
    simp only [clDec, List.map_map, Function.comp_def, FE2.ofE2_toE2, List.map_id']
  unfold Lvm6.Subfield32.Deployed.whirPB
  rw [ladB_lit]
  exact tw_midLWS (Lvm6.Params17BS.foldT.getD 0 0) (2 ^ 64) (Lvm6.Params17BS.queryT.getD 0 0) (Lvm6.Params17BS.lamT.getD 0 0) 51069 32 _ 0 14 6 25 11 4 24 4 22 5 (188987 - 4) true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ _ tw_LB1 (Lvm6.Subfield32.Deployed.w₀B (clDec f v)) _ v ⟨⟨rfl, hma⟩, hval⟩

/-- **`fWhirPB` is a fast twin of `whirPB`** for a fast claim whose decoding is multiaffine on 21 variables. -/
theorem tw_whirPB (c : FClaim) (hcl : c.dec.Multiaffine 21) : TwinF id (Lvm6.Subfield32.Deployed.whirPB c.dec) (fWhirPB c.f c.v) :=
  tw_whirPBw c.f c.v (Lvm6.Subfield32.Deployed.MA_w₀B c.dec hcl)

end Lvm6.Subfield32.Fast
