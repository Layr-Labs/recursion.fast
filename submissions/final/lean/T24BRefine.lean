/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the T24 step-16 fast
  decision is the replay decision of the T24 spec program.

  * `ProgB.R11F.restB24`, `progB24`, `FBspec24`: PR #78's `ProgB.restB`, `progB`, `FBspec` with the T24 sponge
    body (`SPB.spongeBodyB24`) and typed phase (`PhB.R11F.typedProgB24`); commit, ring phase and WHIR are #78's.
  * `tw_restB24`, `tw_progB24` (from `tw_spongeBodyB24`, `tw_typedProgB24` and #78's `tw_commitB`,
    `tw_ringPhaseB`, `tw_whirPB`).
  * **`FBcB24_eq`**: R11's frozen fast decision `T24B.FBcB24 = FBspec24`, under `MAOKB24`, the instance facts
    `InstOkB`, the typed claims' twins and copy B's public words (PR #78's `FBc_eq` with `FBcB_eq`).
  * **`FBcB24_deployed`**: at R11's deployed instance map `iBfast24 Ti`, under `regChkB24 Ti = true` and
    `∀ x, InstOkB (iBfast24 Ti x) P.eval8`.
  * **`VSBcompactRaw24_spec`**: `T24B.VSBcompactRaw24 Ti P` (the T24 compact runner) is the same runner on
    `FBspec24`.

  Open hypothesis: `InstOkB (iBfast24 Ti x) P.eval8` (`Ti.Ok`, `TyLayOk Ti`, `StreamRegs6 Ti`, `PhiOk`) from the
  T24 start-up flag `flagB24` (the 11 T24 guard conjuncts, G3-R's concrete guard). `regChkB24` is the flag's.

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24BTyped

set_option autoImplicit false

namespace Lvm6.ProgB.R11F

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Lvm
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.Ring

/-- **The program after `p_B` and claim 0 at T24** (PR #78's `restB` with the T24 sponge body and typed phase). -/
noncomputable def restB24 (i : InstB) (ty : PhB.OutB → List StackClaim6) (pB : List E2) (c0 : StackClaim6) :
    VerifierProgram Bool :=
  SPB.spongeBodyB24 >>= fun s ↦ PhB.R11F.typedProgB24 i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB >>= fun o ↦
    VerifierProgram.require (2 + (c0 :: (s.claims ++ ty o)).length ≤ P17B.J₀) >>= fun _ ↦
      ringPhaseB P17B s.slices o.ptr (c0 :: (s.claims ++ ty o)) >>= fun cl ↦ Whir.whirPB cl

/-- **The composed T24 shape-B program** of header bytes `x`. -/
noncomputable def progB24 (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    VerifierProgram Bool :=
  e2Reads phiVarsE >>= fun pB ↦ commitB >>= fun c0 ↦ restB24 (iB (hdrView P17B x)) (tyC (hdrView P17B x)) pB c0

/-- **The decision of `progB24`** on the driver's transcript (newest first). -/
noncomputable def FBspec24 (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (π : ByteArray)
    (acc : List V.NV) : Bool :=
  V.replay (progB24 iB tyC ((Lvm.Replay.bl π).take (V.hdrLen (toVB P17B)))) (acc.map (V.NV.val π)).reverse

end Lvm6.ProgB.R11F

namespace Lvm6.V.T24B.R11F

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.QD (TyLayOk StreamRegs6)

theorem tw_restB24 (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB24 iB tyC)
    (x : Hdr) (ev : List FE2 → FE2) (hi : InstOkB (iB x) ev) (tyF : OutBF → List FClaim)
    (hty : ∀ o, (tyF o).map FClaim.dec = tyC x (outBD o)) (pwBS : FE2 → PwFn) (pB : List FE2)
    (hpw : ∀ y, (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y) = (pwBS y).f) (c0 : FClaim)
    (h0 : c0.dec.Multiaffine P17B.M) :
    TwinF id (ProgB.R11F.restB24 (iB x) (tyC x) (pB.map FE2.toE2) c0.dec) (fRestBB24 (iB x) ev tyF pwBS pB c0) := by
  unfold ProgB.R11F.restB24 fRestBB24
  simp only [fRingPhaseBB_eq, fWhirPBB_eq]
  refine tw_bindRA tw_spongeBodyB24 hMA.sponge fun s hs => ?_
  have hT := tw_typedProgB24 hi.ok hi.lay hi.phi (iB x).pwA ((iB x).pwB (pB.map FE2.toE2)) pwBS hpw (iB x).tabs
    ((iB x).acc.1.map FE2.ofE2, FE2.ofE2 (iB x).acc.2) pB (iB x).acc _ (by rw [map_toE2_ofE2, FE2.toE2_ofE2]) rfl
  refine tw_bindRA hT (hMA.typed x _) fun o ho => ?_
  have e : c0.dec :: ((PhF.dec s).claims ++ tyC x (outBD o)) = (c0 :: (s.2 ++ tyF o)).map FClaim.dec := by
    simp only [PhF.dec, ← hty o, List.map_cons, List.map_append]
  rw [e]
  refine tw_guard _ _ ?_ ?_
  · simp only [List.length_map, decide_eq_true_iff]
  have hst : ∀ c ∈ (c0 :: (s.2 ++ tyF o)).map FClaim.dec, c.Multiaffine P17B.M := by
    rw [← e]
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | hc
    · exact h0
    · exact hs c hc
    · exact ho c hc
  refine tw_bindRA (tw_ringPhaseB P17B s.1 o.ptr (c0 :: (s.2 ++ tyF o))) (hMA.ring _ _ _ hst) fun cl hcl => ?_
  exact tw_whirPB cl hcl

theorem tw_progB24 (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB24 iB tyC)
    (ev : List FE2 → FE2) (hi : ∀ x, InstOkB (iB x) ev) (tyF : Hdr → OutBF → List FClaim)
    (hty : ∀ x o, (tyF x o).map FClaim.dec = tyC x (outBD o)) (pwS : Hdr → List FE2 → FE2 → PwFn)
    (hpw : ∀ x pB y, (pwS x pB y).f = (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) (x : List UInt8) :
    TwinF id (ProgB.R11F.progB24 iB tyC x) (fProgBB24 iB ev tyF pwS (hdrView P17B x)) := by
  unfold ProgB.R11F.progB24 fProgBB24
  simp only [fCommitBB_eq]
  exact tw_bind (tw_e2Reads _) fun pB => tw_bindRA tw_commitB hMA.commit fun c0 h0 =>
    tw_restB24 iB tyC hMA _ ev (hi _) (tyF _) (hty _) (pwS _ pB) pB (fun y => (hpw _ pB y).symm) c0 h0

/-- **R11's fast T24 decision is the replay decision of `progB24`** (PR #78's `FBc_eq` and `FBcB_eq`). -/
theorem FBcB24_eq (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB24 iB tyC)
    (ev : List FE2 → FE2) (hi : ∀ x, InstOkB (iB x) ev) (tyF : Hdr → OutBF → List FClaim)
    (hty : ∀ x o, (tyF x o).map FClaim.dec = tyC x (outBD o)) (pwS : Hdr → List FE2 → FE2 → PwFn)
    (hpw : ∀ x pB y, (pwS x pB y).f = (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) (π : ByteArray) (acc : List NV) :
    FBcB24 iB ev tyF pwS π acc = ProgB.R11F.FBspec24 iB tyC π acc := by
  unfold FBcB24 ProgB.R11F.FBspec24
  rw [replay_eq, ← List.map_reverse, ← hdrBytesB_eq]
  have h := tw_progB24 iB tyC hMA ev hi tyF hty pwS hpw (hdrBytesB π) π acc.reverse
  revert h
  generalize fProgBB24 iB ev tyF pwS (hdrView P17B (hdrBytesB π)) π acc.reverse = u
  generalize replayP (ProgB.R11F.progB24 iB tyC (hdrBytesB π)) (acc.reverse.map (NV.val π)) = w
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

/-- Copy B's public words of the deployed T24 runner are the instance map's (`pwSdep_f`). -/
theorem pwSdep24_f (Ti : TInst6) (x : Hdr) (pB : List FE2) (y : FE2) :
    (pwSdep24 Ti x pB y).f = (iBfast24 Ti x).pwB (pB.map FE2.toE2) (FE2.toE2 y) := rfl

/-- **The deployed T24 fast decision is `FBspec24`** at `iBfast24 Ti`, `claimsOnStackB24 Ti`. -/
theorem FBcB24_deployed (Ti : TInst6) (P : PT) (hreg : regChkB24 Ti = true)
    (hi : ∀ x, InstOkB (iBfast24 Ti x) P.eval8) (π : ByteArray) (acc : List NV) :
    FBcB24 (iBfast24 Ti) P.eval8 (tyFfastB24 Ti) (pwSdep24 Ti) π acc =
      ProgB.R11F.FBspec24 (iBfast24 Ti) (fun x o => claimsOnStackB24 (iBfast24 Ti x).Ti o) π acc :=
  FBcB24_eq _ _ (maokB24 _) _ hi _ (fun x o => tyFfastB24_dec Ti hreg x o) _ (fun x pB y => pwSdep24_f Ti x pB y)
    π acc

/-- `VSBcompactRaw24` on the spec decision. -/
noncomputable def VSBcompactRawSpec24 (Ti : TInst6) : Lvm.T.SProg := fun vk c π =>
  if π.size = CompactB.pzBC then
    match CompactB.expandFront π with
    | none => .ret false
    | some front =>
      let payload := π.extract CompactB.shortFrontBytes CompactB.pzBC
      (CompactB.verifyCompactWith (toVB P17B)
          (ProgB.R11F.FBspec24 (iBfast24 Ti) (fun x o => claimsOnStackB24 (iBfast24 Ti x).Ti o))
          vk c front payload).bind fun res => .ret res.isSome
  else .ret false

/-- **The T24 compact runner is the same runner on `FBspec24`**, given the start-up facts. -/
theorem VSBcompactRaw24_spec (Ti : TInst6) (P : PT) (hreg : regChkB24 Ti = true)
    (hi : ∀ x, InstOkB (iBfast24 Ti x) P.eval8) : VSBcompactRaw24 Ti P = VSBcompactRawSpec24 Ti := by
  have e : FBcB24 (iBfast24 Ti) P.eval8 (tyFfastB24 Ti) (pwSdep24 Ti) =
      ProgB.R11F.FBspec24 (iBfast24 Ti) (fun x o => claimsOnStackB24 (iBfast24 Ti x).Ti o) := by
    funext π acc
    exact FBcB24_deployed Ti P hreg hi π acc
  funext vk c π
  unfold VSBcompactRaw24 VSBcompactRawSpec24
  rw [e]
  rfl

end Lvm6.V.T24B.R11F
