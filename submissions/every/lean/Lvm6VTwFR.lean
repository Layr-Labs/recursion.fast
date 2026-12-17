-- New for M-c7e (C7 stage 2, final assembly item C, DESIGN layer 5): the fast decision of the stage-2 program
-- `prog6R (phasesRW inst)` and its agreement with V1's decision `F6RT`. Copy of `Lvm6VTwF`'s `fRest6`/`fProg6`/
-- `tw_rest6`/`tw_prog6`/`F`/`F_eq` with the joint middle phase `fRideProgS` (`tw_rideProgS`, M-c3v) in place of the
-- tree, sponge and typed phases, and of `Lvm6VM2F`'s `FB` (commitment, ring and opening on the `B` variants).
import Lvm6RideTwinS
import Lvm6RideCert
import Lvm6RideChainT
import Lvm6VM2F
import Lvm6VTwF
import Lvm6CertMA

/-!
# The fast stage-2 decision

* **`fRest6R inst ev sh x c0`**, **`fProg6R`**: the fast program after the commitment: `fRideProgS`, the batch
  guard, `fRingPhase6`, `fWhir`.
* **`tw_rest6R`**, **`tw_prog6R`**: twins of `rest6R (phasesRW inst)`, `prog6R (phasesRW inst)` at a shape with
  `M = P17.M` and the pinned opening constants (`openKey`), when every `inst x` has CD's layout and `ev x` evaluates
  its `Φ_Q`.
* **`FR inst ev v sh`**: the decision (header read at `hdrLen v`) on `fProg6RB` (the `B` variants);
  **`FR_eq`**: `FR inst ev v sh = F6RT (fun _ ↦ v) (phasesRW inst) sh vk`.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **The fast stage-2 program after the commitment.** -/
def fRest6R (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) (c0 : FClaim) :
    VF Bool :=
  VF.bind (K.RideP.fRideProgS inst ev sh x) fun o =>
  VF.guard (decide ([(treePhF o.1).1, o.2.1.1].length + (c0 :: ((treePhF o.1).2 ++ (o.2.1.2 ++ o.2.2))).length
      ≤ sh.J₀))
    (VF.bind (fRingPhase6 sh [(treePhF o.1).1, o.2.1.1] (c0 :: ((treePhF o.1).2 ++ (o.2.1.2 ++ o.2.2))))
      fun cl => fWhir cl.f cl.v)

/-- **The fast stage-2 program** on the header view `x`. -/
def fProg6R (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) : VF Bool :=
  VF.bind (fCommit6 sh) fun c0 => fRest6R inst ev sh x c0

theorem tw_rest6R (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (htab : ∀ x, PhiOk (ev x) (inst x).Ti.Q (inst x).Ti.lay)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (hk : openKey sh = true) (x : Hdr) (c0 : FClaim)
    (h0 : c0.dec.Multiaffine sh.M) :
    TwinF id (rest6R (K.RideP.phasesRW inst) sh x c0.dec) (fRest6R inst ev sh x c0) := by
  unfold rest6R fRest6R
  refine tw_bindRA (K.RideP.tw_rideProgS inst ev sh x (hlay x) (htab x)) (K.RideP.rideProgS_ma inst sh x)
    fun o ho => ?_
  obtain ⟨h1, h2, h3⟩ := ho
  show TwinF id ((batchJR (K.RideP.phasesRW inst) sh [o.1.dec.slices, o.2.1.dec.slices]
    (stackedOf c0.dec o.1.dec o.2.1.dec (o.2.2.map FClaim.dec))) >>= fun cl => (K.RideP.phasesRW inst).whir sh cl) _
  have e1 : o.1.dec = (treePhF o.1).dec := (treePhF_dec o.1).symm
  have h1' : ∀ c ∈ (treePhF o.1).2.map FClaim.dec, c.Multiaffine sh.M := by
    have e : (treePhF o.1).2.map FClaim.dec = o.1.dec.claims := by rw [e1]; rfl
    rw [e]
    exact h1
  rw [e1, stacked_dec]
  unfold batchJR
  refine (congrArg (fun p => TwinF id p _) (VerifierProgram.bind_assoc _ _ _)).mpr ?_
  refine tw_guard _ _ ?_ ?_
  · rw [decide_eq_true_iff, List.length_map]; exact Iff.rfl
  have hst : ∀ c ∈ (c0 :: ((treePhF o.1).2 ++ (o.2.1.2 ++ o.2.2))).map FClaim.dec, c.Multiaffine sh.M := by
    intro c hc
    simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | hc | hc
    · exact h0
    · exact h1' c hc
    · exact h2 c hc
    · exact h3 c hc
  have hring := tw_ringPhase6 sh [(treePhF o.1).1, o.2.1.1] (c0 :: ((treePhF o.1).2 ++ (o.2.1.2 ++ o.2.2)))
  refine tw_bindRA hring (Lvm6.ringPhase6_ma sh _ _ hst) fun cl hcl => ?_
  rw [hM] at hcl
  show TwinF id (whirAt Whir.whirP sh (FClaim.dec cl)) _
  rw [whirAt_key hk]
  exact tw_whirPw cl.f cl.v (Whir.MA_w₀ cl.dec hcl)

theorem tw_prog6R (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (htab : ∀ x, PhiOk (ev x) (inst x).Ti.Q (inst x).Ti.lay)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (hk : openKey sh = true) (vk : Digest) (x : List UInt8) :
    TwinF id (prog6R (K.RideP.phasesRW inst) sh vk x) (fProg6R inst ev sh (hdrView sh x)) := by
  unfold prog6R fProg6R
  exact tw_bindRA (tw_commit6 sh) (Lvm6.commit6_ma sh) fun c0 h0 =>
    tw_rest6R inst ev hlay htab sh hM hk _ c0 h0

/-! ## The decision -/

/-- `fRest6R` with the ring and the opening on the `B` variants. -/
def fRest6RB (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) (c0 : FClaim) :
    VF Bool :=
  VF.bind (K.RideP.fRideProgS inst ev sh x) fun o =>
  VF.guard (decide ([(treePhF o.1).1, o.2.1.1].length + (c0 :: ((treePhF o.1).2 ++ (o.2.1.2 ++ o.2.2))).length
      ≤ sh.J₀))
    (VF.bind (fRingPhase6B sh [(treePhF o.1).1, o.2.1.1] (c0 :: ((treePhF o.1).2 ++ (o.2.1.2 ++ o.2.2))))
      fun cl => fWhirB cl.f cl.v)

/-- `fProg6R` with the commitment, the ring and the opening on the `B` variants. -/
def fProg6RB (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) : VF Bool :=
  VF.bind (fCommit6B sh) fun c0 => fRest6RB inst ev sh x c0

theorem fProg6RB_eq (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) : fProg6RB inst ev = fProg6R inst ev := by
  funext sh x
  simp only [fProg6RB, fProg6R, fRest6RB, fRest6R, fCommit6B_eq, fRingPhase6B_eq, fWhirB_eq, fWhirH_eq]

/-- **The fast stage-2 decision**: the fast program on the driver's transcript (oldest first), the header read at
`hdrLen v`, accepting when it returns `true` with the transcript used up. -/
def FR (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (v : VShape) (sh : Lvm6.Shape) (π : ByteArray)
    (acc : List NV) : Bool :=
  match fProg6RB inst ev sh (hdrView sh ((bl π).take (hdrLen v))) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- **`FR` is V1's decision of `prog6R (phasesRW inst)`** (`F6RT` at the transcript shape `v`). -/
theorem FR_eq (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (htab : ∀ x, PhiOk (ev x) (inst x).Ti.Q (inst x).Ti.lay) (v : VShape)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (hk : openKey sh = true) (vk : Digest) (π : ByteArray) (acc : List NV) :
    FR inst ev v sh π acc = F6RT (fun _ ↦ v) (K.RideP.phasesRW inst) sh vk π acc := by
  unfold FR F6RT
  rw [fProg6RB_eq, replay_eq, ← List.map_reverse]
  have h := tw_prog6R inst ev hlay htab sh hM hk vk ((bl π).take (hdrLen v)) π acc.reverse
  revert h
  generalize fProg6R inst ev sh (hdrView sh ((bl π).take (hdrLen v))) π acc.reverse = u
  generalize replayP (prog6R (K.RideP.phasesRW inst) sh vk ((bl π).take (hdrLen v)))
    (acc.reverse.map (NV.val π)) = w
  intro h
  cases h with
  | none => rfl
  | some h =>
    obtain ⟨hb, hrest⟩ := h
    rename_i b a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    simp only [id] at hb hrest
    subst hb hrest
    cases b2 <;> rfl

end Lvm6.V

#print axioms Lvm6.V.FR_eq
