-- New for M-c3g (C7 stage 2, package 3, E-assembly item 2 (d)): the certificate chain of `Lvm6AsmSpec.lean` copied
-- over the stage-2 phase structure `PhasesR` (one middle phase), and its instance at the deployed stage-2 phases.
import Lvm6RideCert

/-!
# The certificate chain over `PhasesR`

Copies of `Lvm6AsmProg.lean`'s schedule facts and `Lvm6AsmSpec.lean`'s certificate chain with `prog6R`/`PhaseSpecsR`/
`spec6R` (`Lvm6RideJoint.lean`) in place of `prog6`/`PhaseSpecs`/`spec6`:

1. **`PhasesFollowR Φ sh rideOps`** (the middle phase follows `rideOps`), `schedR`, `prog6R_sched`, `schedR_eq`
   (at `rideOps = opsOf sh.levs mid` the composed schedule is `opsOf sh.levs (commitPart ++ mid ++ ringPart ++
   openPart)`), **`prog6R_noGrind`**.
2. **`SI6R`**, **`kcertAsmR`**, **`sound_asmR`**.
3. The G-form: **`extChainGR`** (the middle phase is one `extTSpec` of `Φ.ride`, `ncRide`, `maRide` via `retInv`),
   `restSpecGR`, **`spec6GR`**, then **`SI6GR`**, **`kcertAsmGR`**, **`sound_asmGR`**.
4. **`F6R`**, **`VSasmR`**, **`refines6_asmR`**.
5. The deployed stage-2 phases `phasesRW inst` (`⟨commit, rideProgS inst, ring, whir⟩` of `V.phasesW inst`):
   **`rideProgS_follows`** (the middle phase follows `stage2A`'s tree items at any shape), **`phasesFollowRW`**,
   **`openGoodRW`**, `phaseSpecsRW'`, and the certificate's soundness at the deployed stage-2 phases
   **`sound_asmGRW`** (`sound_asmGR` with every phase input discharged; the extractor's obligations `X` and `ExtEq6`
   stay hypotheses as in today's `sound_asmG` users).
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol.Compile Lvm.FS RecursionFast Lvm.T
open LeanVM.Protocol.EndToEnd.Front (Doomed)
open scoped ENNReal NNReal

/-! ## 1. The schedule -/

/-- **Each stage-2 phase follows its part of the schedule**; the middle phase follows `rideOps`. -/
structure PhasesFollowR (Φ : PhasesR) (sh : Shape) (rideOps : List Op) : Prop where
  commit : Follows (Φ.commit sh) (opsOf sh.levs sh.commitPart)
  ride : ∀ x, Follows (Φ.ride sh x) rideOps
  ring : ∀ sl st, Follows (Φ.ring sh sl st) (opsOf sh.levs sh.ringPart)
  whir : ∀ cl, Follows (Φ.whir sh cl) (opsOf sh.levs sh.openPart)

/-- The composed stage-2 schedule (operations). -/
def schedR (sh : Shape) (rideOps : List Op) : List Op :=
  opsOf sh.levs sh.commitPart ++ (rideOps ++ (opsOf sh.levs sh.ringPart ++ opsOf sh.levs sh.openPart))

/-- At `rideOps = opsOf sh.levs mid` the composed schedule is that of the item list
`commitPart ++ mid ++ ringPart ++ openPart`. -/
theorem schedR_eq (sh : Shape) (mid : List Item) :
    schedR sh (opsOf sh.levs mid) = opsOf sh.levs (sh.commitPart ++ mid ++ sh.ringPart ++ sh.openPart) := by
  simp only [schedR, opsOf_append, List.append_assoc]

/-- **`prog6R_sched`**: the composed stage-2 program follows `schedR sh rideOps`. -/
theorem prog6R_sched {Φ : PhasesR} {sh : Shape} {rideOps : List Op} (h : PhasesFollowR Φ sh rideOps)
    (vk : Digest) (x : List UInt8) : Follows (prog6R Φ sh vk x) (schedR sh rideOps) :=
  Follows.bind' h.commit fun _ ↦ Follows.bind' (h.ride _) fun _ ↦
    Follows.bind' (Follows.bind' (o₁ := []) (o₂ := opsOf sh.levs sh.ringPart)
      (follows_require _) fun _ ↦ h.ring _ _) fun cl ↦ h.whir cl

/-- **`prog6R_noGrind`** (`kcert6`'s `hng`). -/
theorem prog6R_noGrind {Φ : PhasesR} {sh : Shape} {rideOps : List Op} (h : PhasesFollowR Φ sh rideOps)
    (vk : Digest) (x : List UInt8) : (prog6R Φ sh vk x).NoGrind :=
  (prog6R_sched h vk x).noGrind

/-! ## 2. The certificate at the assembly level -/

/-- **`kcert6`'s hypothesis `SI`** for `schemeOf prog6R`. -/
noncomputable def SI6R {Φ : PhasesR} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    (H : PhaseSpecsR Φ I SGood TGood) (sh : Shape) (vk : Digest) (x : List UInt8) :
    Spec ((schemeOf (prog6R Φ) sh vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h) ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (spec6R H sh vk x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl

/-- **T5 for the composed stage-2 scheme**: `kcert6` on `schemeOf prog6R` at a shape `sh` whose phases follow. -/
noncomputable def kcertAsmR {Φ : PhasesR} {sh : Shape} {rideOps : List Op} {I : Shape → OpeningIface}
    {SGood TGood : Hdr → Stack → Prop} {R : Digest → Wit → Prop}
    (H : PhaseSpecsR Φ I SGood TGood) (hF : PhasesFollowR Φ sh rideOps) (vk : Digest)
    (X : Ext6 (schemeOf (prog6R Φ) sh vk) R (ExtAll I SGood TGood sh)) :
    KCert (schemeOf (prog6R Φ) sh vk) R :=
  kcert6 (prog6R Φ) sh vk (SI6R H sh vk) zero_le_εI6 (prog6R_noGrind hF vk) X

/-- **`Open6.sound` for `prog6R`** (`sound_asm`'s copy). -/
theorem sound_asmR {VS : Shape → SProg} {EX : Digest → RecursionFast.Proof → Log → Option Wit}
    {Φ : PhasesR} {sh : Shape} {rideOps : List Op}
    {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    (H : PhaseSpecsR Φ I SGood TGood) (hF : PhasesFollowR Φ sh rideOps)
    (X : ∀ vk, Ext6 (schemeOf (prog6R Φ) sh vk) (Rel (accV (VS sh) vk))
      (ExtAll I SGood TGood sh))
    (hE : ∀ vk, ExtEq6 EX (kcertAsmR H hF vk (X vk))) :
    ∀ vk, ∃ K : KCert (schemeOf (prog6R Φ) sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K :=
  sound6 (Ext := fun _ ↦ ExtAll I SGood TGood sh) (fun vk ↦ SI6R H sh vk) zero_le_εI6
    (fun vk ↦ prog6R_noGrind hF vk) X hE

/-! ## 3. The G-form -/

section ChainGR

variable {Φ : PhasesR} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
  (H : PhaseSpecsR Φ I SGood TGood) {GWc : Shape → StackClaim6 → List Ev → Prop}
  (HG : Stmt.openGoodC GWc Φ.whir) (sh : Shape)

open Classical in
/-- **The `ExtAll` branch with the opening's and the ring's facts** (`extChainG`'s copy): the middle phase keeps
`ExtT` (its claims multiaffine by `maRide`), the ring phase runs `ringSpecU` on `ball`, the opening adds `GWc sh cl`. -/
noncomputable def extChainGR (x : List UInt8) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6R Φ sh (hdrView sh x) c0) (ExtT I SGood TGood sh x c0)
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) εI 0 0 :=
  ((extTSpec sh (Φ.ride sh (hdrView sh x)) (H.ncRide sh _) x c0).retInv
    (fun o : TreeOut × TreeOut × List StackClaim6 ↦ (∀ c ∈ o.1.claims, c.Multiaffine sh.M) ∧
      (∀ c ∈ o.2.1.claims, c.Multiaffine sh.M) ∧ ∀ c ∈ o.2.2, c.Multiaffine sh.M)
    (H.maRide sh _).ret).bind' fun o ↦
  if hma : (∀ c ∈ o.1.claims, c.Multiaffine sh.M) ∧ (∀ c ∈ o.2.1.claims, c.Multiaffine sh.M) ∧
      ∀ c ∈ o.2.2, c.Multiaffine sh.M then
  ((Spec.require (c := [o.1.slices, o.2.1.slices].length + (stackedOf c0 o.1 o.2.1 o.2.2).length ≤ sh.J₀)
      (Post := fun _ h ↦ ExtT I SGood TGood sh x c0 h ∧
        [o.1.slices, o.2.1.slices].length + (stackedOf c0 o.1 o.2.1 o.2.2).length ≤ sh.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : [o.1.slices, o.2.1.slices].length + (stackedOf c0 o.1 o.2.1 o.2.2).length ≤ sh.J₀ then
      ((ringSpecU H.ring sh [o.1.slices, o.2.1.slices] (stackedOf c0 o.1 o.2.1 o.2.2) (by simp) hc
          (stackedOf_ma h0 hma.1 hma.2.1 hma.2.2) (I sh).ball (I sh).pinned (I sh).ball_append fun h hp ↦
          ⟨((I sh).ball_card h hp).1, ((I sh).ball_card h hp).2.trans (H.listL sh)⟩).frame
        (ExtT I SGood TGood sh x c0) fun h₀ l hr hj ↦
          extT_append sh x c0 (H.ncRing sh _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨hp.1.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
  ((HG sh cl).some.frame
    (fun h ↦ ExtAll I SGood TGood sh x h ∧ cl.Multiaffine sh.M ∧ BatchTie I sh cl h)
    fun h₀ l _ h ↦ ⟨extAll_append sh x h₀ l h.1, h.2.1, batchTie_append l h.1.1 h.2.2⟩).mono
    (fun _ hp ↦ ⟨hp.2.1.2, hp.2.1.1, hp.1.1, fun q hq hcl ↦
      (hp.2.2 q hq).1 ((hp.1.2 q hq hcl).2 c0 (by simp [stackedOf]))⟩)
    (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hma hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **After the commitment, with the opening's and the ring's facts** (`restSpecG`'s copy). -/
noncomputable def restSpecGR (x : List UInt8) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6R Φ sh (hdrView sh x) c0)
      (fun h ↦ (I sh).pinned h ∧ (commits h).length = 1 ∧ (I sh).Tied sh.M c0 h)
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) εI 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (ExtT I SGood TGood sh x c0)
    (fun h ↦ JT I sh c0 h ∧ Doomed (I sh).cands (fun q ↦ GoodAll SGood TGood sh
      (hdrView sh x) q) h)) fun i ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases i
    · exact (doomChainR H sh (hdrView sh x) c0 h0).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact extChainGR H HG sh x c0 h0
  · by_cases he : ExtAll I SGood TGood sh x h
    · exact ⟨true, ⟨he, hp.2.1⟩, hp.2.2⟩
    · exact ⟨false, hp, fun q hq hg ↦ he ⟨hp.1, q, hq, hg⟩⟩

open Classical in
/-- **The composed stage-2 specification with the extractor's conjuncts** (`spec6G`'s copy). -/
noncomputable def spec6GR (vk : Digest) (x : List UInt8) :
    Spec (prog6R Φ sh vk x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) εI 0 0 :=
  ((H.commit sh).some.retInv (fun c0 ↦ c0.Multiaffine sh.M) (H.maCommit sh).ret).bind' fun c0 ↦
    if h0 : c0.Multiaffine sh.M then
      (restSpecGR H HG sh x c0 h0).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end ChainGR

/-- **`kcert6`'s hypothesis `SI` with the extractor's conjuncts** for `prog6R`. -/
noncomputable def SI6GR {Φ : PhasesR} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    (H : PhaseSpecsR Φ I SGood TGood) {GWc : Shape → StackClaim6 → List Ev → Prop}
    (HG : Stmt.openGoodC GWc Φ.whir) (sh : Shape) (vk : Digest) (x : List UInt8) :
    Spec ((schemeOf (prog6R Φ) sh vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (spec6GR H HG sh vk x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl

/-- **T5 with the extractor's conjuncts** for `prog6R` (`kcertAsmG`'s copy). -/
noncomputable def kcertAsmGR {Φ : PhasesR} {sh : Shape} {rideOps : List Op} {I : Shape → OpeningIface}
    {SGood TGood : Hdr → Stack → Prop} {R : Digest → Wit → Prop}
    {GWc : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecsR Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir) (hF : PhasesFollowR Φ sh rideOps)
    (vk : Digest)
    (X : Ext6 (schemeOf (prog6R Φ) sh vk) R (fun x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h)) :
    KCert (schemeOf (prog6R Φ) sh vk) R :=
  kcert6 (prog6R Φ) sh vk (SI6GR H HG sh vk) zero_le_εI6 (prog6R_noGrind hF vk) X

/-- **`Open6.sound` for `prog6R` with the extractor's conjuncts** (`sound_asmG`'s copy). -/
theorem sound_asmGR {VS : Shape → SProg} {EX : Digest → RecursionFast.Proof → Log → Option Wit}
    {Φ : PhasesR} {sh : Shape} {rideOps : List Op}
    {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    {GWc : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecsR Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir) (hF : PhasesFollowR Φ sh rideOps)
    (X : ∀ vk, Ext6 (schemeOf (prog6R Φ) sh vk) (Rel (accV (VS sh) vk))
      (fun x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h))
    (hE : ∀ vk, ExtEq6 EX (kcertAsmGR H HG hF vk (X vk))) :
    ∀ vk, ∃ K : KCert (schemeOf (prog6R Φ) sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K :=
  sound6 (Ext := fun _ x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h)
    (fun vk ↦ SI6GR H HG sh vk) zero_le_εI6 (fun vk ↦ prog6R_noGrind hF vk) X hE

/-! ## 4. The executable front refines `schemeOf prog6R` -/

/-- **V1's decision for `prog6R`**: replay `prog6R` on the transcript read off `π`. -/
def F6R (Φ : PhasesR) (sh : Shape) (vk : Digest) (π : ByteArray) (acc : List V.NV) : Bool :=
  V.replay (prog6R Φ sh vk ((Lvm.Replay.bl π).take (V.hdrLen (toV sh))))
    (acc.map (V.NV.val π)).reverse

/-- **`V_S` for `prog6R`**: V1's front with the decision `F6R`. -/
def VSasmR (Φ : PhasesR) (sh : Shape) : SProg := fun vk c π ↦ V.VS6 (toV sh) (F6R Φ sh vk) vk c π

/-- **T7 `refines6` for `prog6R`** (`refines6_asm`'s copy). -/
theorem refines6_asmR (Φ : PhasesR) : Stmt.refines6 (VSasmR Φ) (prog6R Φ) := by
  intro sh vk L c π _ h
  rw [VSasmR, V.VS6_refines (toV sh) vk (fun x acc ↦ V.replay (prog6R Φ sh vk x) acc.reverse)
    (F6R Φ sh vk) (fun _ _ ↦ rfl)] at h
  exact V.replay_refines (toV sh) vk (prog6R Φ sh vk) L c π h

/-- Today's front is the special case (`prog6 Φ = prog6R Φ.toR`). -/
theorem VSasm_toR (Φ : Phases) : VSasm Φ = VSasmR Φ.toR := by
  have hF : F6 Φ = F6R Φ.toR := by
    funext sh vk π acc
    unfold F6 F6R
    rw [prog6_toR]
  funext sh vk c π
  unfold VSasm VSasmR
  rw [hF]

end Lvm6

/-! ## 5. The deployed stage-2 phases -/

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.FS RecursionFast
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.KPack
open scoped ENNReal NNReal

/-- **The deployed stage-2 phases** at a typed instance map: today's commitment, ring and opening (`V.phasesW inst`)
with the joint middle phase `rideProgS inst`. -/
noncomputable def phasesRW (inst : Lvm6.Hdr → Ty.TyInst6) : Lvm6.PhasesR :=
  ⟨(V.phasesW inst).commit, rideProgS inst, (V.phasesW inst).ring, (V.phasesW inst).whir⟩

/-- `phaseSpecsRW` at `phasesRW`. -/
theorem phaseSpecsRW' (inst : Lvm6.Hdr → Ty.TyInst6) :
    Lvm6.PhaseSpecsR (phasesRW inst) Whir.I6 (fun _ q ↦ SP.SGood6 q) (fun x q ↦ Ty.TGood6 (inst x) q) :=
  phaseSpecsRW inst

/-- The stage-2 middle phase's items (`stage2A`'s tree part). -/
abbrev rideItems := Ride.itemsOf (Ride.treeEAK Ride.kdH Ride.PH preE)

/-- **The middle phase follows the schedule's tree items** at any shape, host layers of the kinds `kd`, placement
`P` whose tree items are the program's (`htie`). -/
theorem rideProgSK_follows (kd : ℕ → Ride.LKind) (P : List Ride.Stretch)
    (htie : Ride.itemsOf (Ride.treeEAK kd P preE) = treeItemsRK kd P 18 (Ride.itemsOf preE))
    (inst : Lvm6.Hdr → Ty.TyInst6) (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    Lvm6.Follows (rideProgSK kd P inst sh x) (opsOf sh.levs (Ride.itemsOf (Ride.treeEAK kd P preE))) := by
  unfold rideProgSK
  split_ifs with hs
  · have hlog : sh.logN + 1 = 18 := by
      have h1 := hs.1.1
      have h2 : sh.M = 22 := hs.2.2
      omega
    rw [hlog]
    simp only [rideProgK, bind_assoc, pure_bind]
    rw [← List.append_nil (opsOf sh.levs (Ride.itemsOf (Ride.treeEAK kd P preE)))]
    exact Lvm6.Follows.bind' (rideTree_followsK sh.levs kd P htie _ _ _) fun _ ↦ (rfl : ([] : List Op) = [])
  · trivial

/-- **The middle phase follows `stage2A`'s tree items** at any shape (on shapes it does not serve it fails). -/
theorem rideProgS_follows (inst : Lvm6.Hdr → Ty.TyInst6) (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    Lvm6.Follows (rideProgS inst sh x) (opsOf sh.levs rideItems) := by
  rw [← rideProgSK_inst]
  exact rideProgSK_follows Ride.kdH Ride.PH tie_PH inst sh x

/-- **The stage-2 phases with host layers of the kinds `kd`, placement `P`.** -/
noncomputable def phasesRWK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (inst : Lvm6.Hdr → Ty.TyInst6) :
    Lvm6.PhasesR :=
  ⟨(V.phasesW inst).commit, rideProgSK kd P inst, (V.phasesW inst).ring, (V.phasesW inst).whir⟩

theorem phasesRWK_inst (inst : Lvm6.Hdr → Ty.TyInst6) : phasesRWK Ride.kdH Ride.PH inst = phasesRW inst := by
  simp only [phasesRWK, phasesRW, rideProgSK_inst]

/-- `phasesFollowRW` for `phasesRWK kd P`. -/
theorem phasesFollowRWK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch)
    (htie : Ride.itemsOf (Ride.treeEAK kd P preE) = treeItemsRK kd P 18 (Ride.itemsOf preE))
    (inst : Lvm6.Hdr → Ty.TyInst6) (sh : Lvm6.Shape)
    (hw : ∀ cl, Lvm6.Follows ((V.phasesW inst).whir sh cl) (opsOf sh.levs sh.openPart)) :
    Lvm6.PhasesFollowR (phasesRWK kd P inst) sh (opsOf sh.levs (Ride.itemsOf (Ride.treeEAK kd P preE))) :=
  ⟨Lvm6.commit6_follows sh, rideProgSK_follows kd P htie inst sh, Lvm6.ringPhase6_follows sh, hw⟩

/-- `phasesFollowRWK` at `P17`. -/
theorem phasesFollowRW17K (kd : ℕ → Ride.LKind) (P : List Ride.Stretch)
    (htie : Ride.itemsOf (Ride.treeEAK kd P preE) = treeItemsRK kd P 18 (Ride.itemsOf preE))
    (inst : Lvm6.Hdr → Ty.TyInst6) :
    Lvm6.PhasesFollowR (phasesRWK kd P inst) Lvm6.P17 (opsOf Lvm6.P17.levs (Ride.itemsOf (Ride.treeEAK kd P preE))) :=
  phasesFollowRWK kd P htie inst Lvm6.P17 V.whirAt_follows

/-- **`PhasesFollowR` for the deployed stage-2 phases** at a shape `sh` where the opening follows its part (at `P17`:
`V.whirAt_follows`). -/
theorem phasesFollowRW (inst : Lvm6.Hdr → Ty.TyInst6) (sh : Lvm6.Shape)
    (hw : ∀ cl, Lvm6.Follows ((V.phasesW inst).whir sh cl) (opsOf sh.levs sh.openPart)) :
    Lvm6.PhasesFollowR (phasesRW inst) sh (opsOf sh.levs rideItems) :=
  ⟨Lvm6.commit6_follows sh, rideProgS_follows inst sh, Lvm6.ringPhase6_follows sh, hw⟩

/-- `phasesFollowRW` at `P17`. -/
theorem phasesFollowRW17 (inst : Lvm6.Hdr → Ty.TyInst6) :
    Lvm6.PhasesFollowR (phasesRW inst) Lvm6.P17 (opsOf Lvm6.P17.levs rideItems) :=
  phasesFollowRW inst Lvm6.P17 V.whirAt_follows

/-- **The opening's good-history facts** for the deployed stage-2 phases (the opening is today's). -/
theorem openGoodRW (inst : Lvm6.Hdr → Ty.TyInst6) : Lvm6.Stmt.openGoodC Whir.GWDc (phasesRW inst).whir :=
  V.openGoodW inst

end Lvm6.K.RideP

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol.Compile Lvm.FS RecursionFast Lvm.T
open scoped ENNReal NNReal

/-- **The certificate's soundness at the deployed stage-2 phases** (`sound_asmGR` with `PhaseSpecsR`, the schedule
and the opening's facts discharged) at a shape where the opening follows; the extractor's obligations `X` and
`ExtEq6` remain the caller's, as for `sound_asmG` today. -/
theorem sound_asmGRW {VS : Shape → SProg} {EX : Digest → RecursionFast.Proof → Log → Option Wit}
    (inst : Hdr → Ty.TyInst6) (sh : Shape)
    (hw : ∀ cl, Follows ((V.phasesW inst).whir sh cl) (opsOf sh.levs sh.openPart))
    (X : ∀ vk, Ext6 (schemeOf (prog6R (K.RideP.phasesRW inst)) sh vk) (Rel (accV (VS sh) vk))
      (fun x h ↦ ExtAll Whir.I6 (fun _ q ↦ SP.SGood6 q) (fun x q ↦ Ty.TGood6 (inst x) q) sh x h ∧
        RG Whir.I6 Whir.GWDc sh h))
    (hE : ∀ vk, ExtEq6 EX (kcertAsmGR (K.RideP.phaseSpecsRW' inst) (K.RideP.openGoodRW inst)
      (K.RideP.phasesFollowRW inst sh hw) vk (X vk))) :
    ∀ vk, ∃ K : KCert (schemeOf (prog6R (K.RideP.phasesRW inst)) sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K :=
  sound_asmGR (K.RideP.phaseSpecsRW' inst) (K.RideP.openGoodRW inst) (K.RideP.phasesFollowRW inst sh hw) X hE

#print axioms Lvm6.prog6R_noGrind
#print axioms Lvm6.kcertAsmR
#print axioms Lvm6.sound_asmR
#print axioms Lvm6.spec6GR
#print axioms Lvm6.kcertAsmGR
#print axioms Lvm6.sound_asmGR
#print axioms Lvm6.refines6_asmR
#print axioms Lvm6.VSasm_toR
#print axioms K.RideP.rideProgS_follows
#print axioms K.RideP.phasesFollowRW17
#print axioms sound_asmGRW

end Lvm6
