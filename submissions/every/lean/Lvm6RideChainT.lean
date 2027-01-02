-- New for M-c3g (C7 stage 2, package 3, E-assembly item 2 (d)): the stage-2 certificate chain at a transcript shape
-- map `tv : Shape → V.VShape`. Stage 2's transcript is `stage2A`'s (M-c3v's `vS2`, `toV P17` with `sched := itemsOf
-- stage2A`), which no `Shape` gives through `toV` (`sched6` is computed from the shape's parts).
import Lvm6RideChain

/-!
# The stage-2 certificate chain at a transcript shape map

`schemeOfT tv prog sh vk := V.schemeP (tv sh) vk (prog sh vk)`; `schemeOf = schemeOfT toV` (`rfl`). Copies, with
`schemeOfT tv` in place of `schemeOf`:

* `kcert6T`, `εFS_kcert6T`, `sound6T` (of `kcert6`, `εFS_kcert6`, `sound6`; the ledger does not depend on the shape);
* `SI6GRT`, **`kcertAsmGRT`**, **`sound_asmGRT`** (of `SI6GR`, `kcertAsmGR`, `sound_asmGR`);
* `ext_of_availT`, **`goodL6RT`** (of `ext_of_avail`, `goodL6`: `SFront6.goodL` for `kcertAsmGRT`);
* `F6RT`, `VSasmRT`, **`refines6_asmRT`** (of `F6R`, `VSasmR`, `refines6_asmR`);
* **`sound_asmGRWT`**: at the deployed stage-2 phases `K.RideP.phasesRW inst`.
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal

/-- **The scheme of a program at a transcript shape map.** -/
def schemeOfT (tv : Shape → V.VShape) (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (sh : Shape)
    (vk : Digest) : Lvm.FS.Scheme :=
  V.schemeP (tv sh) vk (prog sh vk)

theorem schemeOfT_toV (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) :
    schemeOfT toV prog = schemeOf prog := rfl

/-! ## The certificate at a transcript shape map -/

section T

variable {R : Digest → Wit → Prop} {Ext : List UInt8 → List Ev → Prop} {L : ℝ≥0∞}

set_option maxRecDepth 4000 in
/-- **T5 at a transcript shape map** (`kcert6`'s copy). -/
noncomputable def kcert6T (tv : Shape → V.VShape) (prog : Shape → Digest → List UInt8 → VerifierProgram Bool)
    (sh : Shape) (vk : Digest)
    (SI : ∀ x, Spec ((schemeOfT tv prog sh vk).P x) (fun h ↦ h = []) (fun b h ↦ b = true → Ext x h)
      (εI6 : ℝ≥0∞) L 0)
    (hL : L ≤ εI6) (hng : ∀ x, (prog sh vk x).NoGrind) (X : Ext6 (schemeOfT tv prog sh vk) R Ext) :
    KCert (schemeOfT tv prog sh vk) R :=
  kcertOfInv (S := schemeOfT tv prog sh vk) (εI := εI6) (εL := εL6) SI hL
    (fun x _ hr ↦ reach_grindBits (hng x) hr) X.BL X.BL_nil X.BL_read X.BL_commit
    X.BL_group εI6_add_εL6_lt_one X.ext X.extract

set_option maxRecDepth 4000 in
/-- **The ledger** at a transcript shape map (`εFS_kcert6`'s copy). -/
theorem εFS_kcert6T {tv : Shape → V.VShape} {prog : Shape → Digest → List UInt8 → VerifierProgram Bool}
    {sh : Shape} {vk : Digest}
    {SI : ∀ x, Spec ((schemeOfT tv prog sh vk).P x) (fun h ↦ h = []) (fun b h ↦ b = true → Ext x h)
      (εI6 : ℝ≥0∞) L 0}
    {hL : L ≤ εI6} {hng : ∀ x, (prog sh vk x).NoGrind} {X : Ext6 (schemeOfT tv prog sh vk) R Ext} :
    Scheme.εFS (kcert6T tv prog sh vk SI hL hng X) ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
  Scheme.εFS_le_of _ (by
    show (0 : ℝ≥0) + (εI6 + εL6) + 3 * (2 : ℝ≥0)⁻¹ ^ 132 ≤ (2 : ℝ≥0)⁻¹ ^ 128
    exact Params17.ledger_total)

end T

/-- **`Open6.sound` from `kcert6T`** (`sound6`'s copy). -/
theorem sound6T {tv : Shape → V.VShape} {VS : Shape → SProg} {sh : Shape}
    {prog : Shape → Digest → List UInt8 → VerifierProgram Bool}
    {EX : Digest → RecursionFast.Proof → Log → Option Wit}
    {Ext : Digest → List UInt8 → List Ev → Prop} {L : ℝ≥0∞}
    (SI : ∀ vk x, Spec ((schemeOfT tv prog sh vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Ext vk x h) (εI6 : ℝ≥0∞) L 0)
    (hL : L ≤ εI6) (hng : ∀ vk x, (prog sh vk x).NoGrind)
    (X : ∀ vk, Ext6 (schemeOfT tv prog sh vk) (Rel (accV (VS sh) vk)) (Ext vk))
    (hE : ∀ vk, ExtEq6 EX (kcert6T tv prog sh vk (SI vk) hL (hng vk) (X vk))) :
    ∀ vk, ∃ K : KCert (schemeOfT tv prog sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K :=
  fun vk ↦ ⟨_, εFS_kcert6T, hE vk⟩

/-- **`kcert6T`'s hypothesis `SI` with the extractor's conjuncts** for `prog6R`. -/
noncomputable def SI6GRT (tv : Shape → V.VShape) {Φ : PhasesR} {I : Shape → OpeningIface}
    {SGood TGood : Hdr → Stack → Prop}
    (H : PhaseSpecsR Φ I SGood TGood) {GWc : Shape → StackClaim6 → List Ev → Prop}
    (HG : Stmt.openGoodC GWc Φ.whir) (sh : Shape) (vk : Digest) (x : List UInt8) :
    Spec ((schemeOfT tv (prog6R Φ) sh vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (spec6GR H HG sh vk x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl

/-- **T5 with the extractor's conjuncts** for `prog6R` at a transcript shape map. -/
noncomputable def kcertAsmGRT (tv : Shape → V.VShape) {Φ : PhasesR} {sh : Shape} {rideOps : List Op}
    {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop} {R : Digest → Wit → Prop}
    {GWc : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecsR Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir) (hF : PhasesFollowR Φ sh rideOps)
    (vk : Digest)
    (X : Ext6 (schemeOfT tv (prog6R Φ) sh vk) R (fun x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h)) :
    KCert (schemeOfT tv (prog6R Φ) sh vk) R :=
  kcert6T tv (prog6R Φ) sh vk (SI6GRT tv H HG sh vk) zero_le_εI6 (prog6R_noGrind hF vk) X

/-- **`Open6.sound` for `prog6R` with the extractor's conjuncts** at a transcript shape map. -/
theorem sound_asmGRT (tv : Shape → V.VShape) {VS : Shape → SProg}
    {EX : Digest → RecursionFast.Proof → Log → Option Wit}
    {Φ : PhasesR} {sh : Shape} {rideOps : List Op}
    {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    {GWc : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecsR Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir) (hF : PhasesFollowR Φ sh rideOps)
    (X : ∀ vk, Ext6 (schemeOfT tv (prog6R Φ) sh vk) (Rel (accV (VS sh) vk))
      (fun x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h))
    (hE : ∀ vk, ExtEq6 EX (kcertAsmGRT tv H HG hF vk (X vk))) :
    ∀ vk, ∃ K : KCert (schemeOfT tv (prog6R Φ) sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K :=
  sound6T (Ext := fun _ x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h)
    (fun vk ↦ SI6GRT tv H HG sh vk) zero_le_εI6 (fun vk ↦ prog6R_noGrind hF vk) X hE

/-! ## `goodL` at a transcript shape map -/

/-- **On an available log the replayed history satisfies `SI`'s `Ext`** (`X.ext_of_avail`'s copy). -/
theorem ext_of_availT {tv : Shape → V.VShape}
    {prog : Shape → Digest → List UInt8 → VerifierProgram Bool}
    {sh : Shape} {vk : Digest} {R : Digest → Wit → Prop} {Ext : List UInt8 → List Ev → Prop} {L' : ℝ≥0∞}
    {SI : ∀ x, Spec ((schemeOfT tv prog sh vk).P x) (fun h ↦ h = []) (fun b h ↦ b = true → Ext x h)
      (εI6 : ℝ≥0∞) L' 0}
    {hL : L' ≤ εI6} {hng : ∀ x, (prog sh vk x).NoGrind} {X : Ext6 (schemeOfT tv prog sh vk) R Ext}
    {c : Digest} {π : RecursionFast.Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hA : Avail (kcert6T tv prog sh vk SI hL hng X) c π L)
    (hE : (schemeOfT tv prog sh vk).Ex (fun _ x h ↦ (x, h)) c π L = some (x, h)) : Ext x h := by
  obtain ⟨-, -, hμ, hacc⟩ := hA
  obtain ⟨x', h', -, hr, ha, hB, -, -, hEx⟩ := Scheme.final_good _ L c π hμ hacc
  rw [hEx] at hE
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE)
  have hD : (SI x').D [] h' := by
    by_contra hD
    exact hB (Or.inl hD)
  exact (SI x').post (LeanVM.Protocol.Compile.VerifierProgram.reach_nil_iff.2 hr) ha hD rfl

/-- **`SFront6.goodL`** for `kcertAsmGRT` (`X.goodL6`'s copy, any shape and seam). -/
theorem goodL6RT (tv : Shape → V.VShape) {Φ : PhasesR} {sh : Shape} {rideOps : List Op}
    {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop} {GWc : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecsR Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir) (hF : PhasesFollowR Φ sh rideOps)
    (vk : Digest) {R : Digest → Wit → Prop}
    (X : Ext6 (schemeOfT tv (prog6R Φ) sh vk) R (fun x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h))
    (c : Digest) (π : RecursionFast.Proof) (L : Log)
    (hA : Avail (kcertAsmGRT tv H HG hF vk X) c π L) (x : List UInt8) (h : List Ev)
    (hE : (schemeOfT tv (prog6R Φ) sh vk).Ex (fun _ x h ↦ (x, h)) c π L = some (x, h)) :
    ExtAll I SGood TGood sh x h ∧ RG I GWc sh h :=
  ext_of_availT hA hE

/-! ## The executable front at a transcript shape map -/

/-- **V1's decision for `prog6R`** at a transcript shape map. -/
def F6RT (tv : Shape → V.VShape) (Φ : PhasesR) (sh : Shape) (vk : Digest) (π : ByteArray) (acc : List V.NV) :
    Bool :=
  V.replay (prog6R Φ sh vk ((Lvm.Replay.bl π).take (V.hdrLen (tv sh)))) (acc.map (V.NV.val π)).reverse

/-- **`V_S` for `prog6R`** at a transcript shape map. -/
def VSasmRT (tv : Shape → V.VShape) (Φ : PhasesR) (sh : Shape) : SProg :=
  fun vk c π ↦ V.VS6 (tv sh) (F6RT tv Φ sh vk) vk c π

/-- **T7 `refines6` for `prog6R`** at a transcript shape map. -/
theorem refines6_asmRT (tv : Shape → V.VShape) (Φ : PhasesR) (sh : Shape) :
    Refines (VSasmRT tv Φ sh) (schemeV (schemeOfT tv (prog6R Φ) sh)) := by
  intro vk L c π _ h
  rw [VSasmRT, V.VS6_refines (tv sh) vk (fun x acc ↦ V.replay (prog6R Φ sh vk x) acc.reverse)
    (F6RT tv Φ sh vk) (fun _ _ ↦ rfl)] at h
  exact V.replay_refines (tv sh) vk (prog6R Φ sh vk) L c π h

/-! ## The deployed stage-2 phases -/

/-- **The certificate's soundness at the deployed stage-2 phases** at a transcript shape map (`sound_asmGRT` with
`PhaseSpecsR`, the schedule and the opening's facts discharged). -/
theorem sound_asmGRWT (tv : Shape → V.VShape) {VS : Shape → SProg}
    {EX : Digest → RecursionFast.Proof → Log → Option Wit}
    (inst : Hdr → Ty.TyInst6) (sh : Shape)
    (hw : ∀ cl, Follows ((V.phasesW inst).whir sh cl) (opsOf sh.levs sh.openPart))
    (X : ∀ vk, Ext6 (schemeOfT tv (prog6R (K.RideP.phasesRW inst)) sh vk) (Rel (accV (VS sh) vk))
      (fun x h ↦ ExtAll Whir.I6 (fun _ q ↦ SP.SGood6 q) (fun x q ↦ Ty.TGood6 (inst x) q) sh x h ∧
        RG Whir.I6 Whir.GWDc sh h))
    (hE : ∀ vk, ExtEq6 EX (kcertAsmGRT tv (K.RideP.phaseSpecsRW' inst) (K.RideP.openGoodRW inst)
      (K.RideP.phasesFollowRW inst sh hw) vk (X vk))) :
    ∀ vk, ∃ K : KCert (schemeOfT tv (prog6R (K.RideP.phasesRW inst)) sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K :=
  sound_asmGRT tv (K.RideP.phaseSpecsRW' inst) (K.RideP.openGoodRW inst) (K.RideP.phasesFollowRW inst sh hw) X hE

#print axioms kcert6T
#print axioms εFS_kcert6T
#print axioms sound_asmGRT
#print axioms goodL6RT
#print axioms refines6_asmRT
#print axioms sound_asmGRWT

end Lvm6
