-- Fast twin of `Subfield32.SpecB.progB` (`M = 22`, zero Hotwire, zero mini-bus, the Frobenius switch `rf6`,
-- `rf7`: the typed sumchecks ride the sponge core's rounds).
import Lvm6VTwBInst
import Subfield32TwinVTwBW

set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.QD (TyLayOk StreamRegs6)

/-- `tw_bindRA` for a first step that also carries a property of its fast value. -/
theorem twP_bindRA {α β α' β' : Type} {P : β → Prop} {d : β → α} {R' : ByteArray → β' → α' → Prop} {Q : α → Prop}
    {p : VerifierProgram α} {fp : VF β} {f : α → VerifierProgram α'} {fg : β → VF β'} (hp : TwinP P d p fp)
    (hR : RetAll Q p) (hf : ∀ b, P b → Q (d b) → Twin R' (f (d b)) (fg b)) :
    Twin R' (p >>= f) (VF.bind fp fg) := by
  intro π tr
  show Option.Rel _ ((fp π tr).bind fun r => fg r.1 π r.2) (replayP (p.bind f) (tr.map (NV.val π)))
  rw [replayP_bind]
  have h := hp π tr
  rcases hf1 : fp π tr with _ | b <;> rcases hr1 : replayP p (tr.map (NV.val π)) with _ | a <;> rw [hf1, hr1] at h
  · exact Option.Rel.none
  · cases h
  · cases h
  · cases h with
    | some h =>
      obtain ⟨⟨hd, hP⟩, hrest⟩ := h
      have hQ : Q a.1 := retAll_replayP p _ a hR hr1
      simp only [Option.bind_some]
      rw [hrest, ← hd]
      rw [← hd] at hQ
      exact hf b.1 hP hQ π b.2

/-- The fast rest of the shape-B program (`rf7`): the sponge body with the typed rounds riding, the typed end, the
Frobenius switch, the batch and the opening. -/
def fRestB (i : ProgB.InstB) (ev : List FE2 → FE2) (tyF : OutBF → List FClaim) (pB : List FE2) (c0 c1 : FClaim) :
    VF Bool :=
  VF.bind fSpongeBodyR fun s =>
  VF.bind (fTypedEndB i.Ti ev i.pwA (fun y => i.pwB (pB.map FE2.toE2) (FE2.toE2 y))
      (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2) pB s.2) fun o =>
  VF.bind (fFrobEndB s.1.1 (wBitOfF o)) fun fin =>
  VF.guard (decide ((c0 :: c1 :: (s.1.2 ++ tyF o)).length + 1 ≤ P17B.J₀))
    (VF.bind (fRingPhaseB P17B fin (c0 :: c1 :: (s.1.2 ++ tyF o))) fun cl => fWhirPB cl.f cl.v)

theorem tw_restB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (x : Hdr) (ev : List FE2 → FE2) (hi : InstOkB (iB x) ev) (tyF : OutBF → List FClaim)
    (hty : ∀ o, (tyF o).map FClaim.dec = tyC x (outBD o)) (pB : List FE2) (c0 c1 : FClaim)
    (h0 : c0.dec.Multiaffine P17B.M) (h1 : c1.dec.Multiaffine P17B.M) :
    TwinF id (Lvm6.Subfield32.SpecB.restB (iB x) (tyC x) (pB.map FE2.toE2) c0.dec c1.dec) (fRestB (iB x) ev tyF pB c0 c1) := by
  unfold Lvm6.Subfield32.SpecB.restB fRestB
  refine twP_bindRA tw_spongeBodyR hMA.sponge fun s hry hs => ?_
  have hT := tw_typedEndB hi.ok hi.lay hi.phi (iB x).pwA ((iB x).pwB (pB.map FE2.toE2))
    (fun y => (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y))
    (fun _ => rfl) ((iB x).acc.1.map FE2.ofE2, FE2.ofE2 (iB x).acc.2) pB s.2 hry (iB x).acc _ (spBodyRD s).2
    (by rw [map_toE2_ofE2, FE2.toE2_ofE2]) rfl rfl
  refine tw_bindRA hT (hMA.typed x _ _) fun o ho => ?_
  have e : c0.dec :: c1.dec :: ((spBodyRD s).1.claims ++ tyC x (outBD o)) =
      (c0 :: c1 :: (s.1.2 ++ tyF o)).map FClaim.dec := by
    simp only [spBodyRD, SpOutDF.dec, ← hty o, List.map_cons, List.map_append]
  rw [e, ← wBitOfF_dec o, show (spBodyRD s).1.bit = s.1.1.dec from rfl]
  refine tw_bindRA (tw_frobEndB s.1.1 (wBitOfF o)) (hMA.frob _ _) fun fin hfin => ?_
  refine tw_guard _ _ ?_ ?_
  · simp only [List.length_map, decide_eq_true_iff]
  have hst : ∀ c ∈ (c0 :: c1 :: (s.1.2 ++ tyF o)).map FClaim.dec, c.Multiaffine P17B.M := by
    rw [← e]
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | hc | hc
    · exact h0
    · exact h1
    · exact hs c hc
    · exact ho c hc
  refine tw_bindRA (tw_ringPhaseB P17B fin (c0 :: c1 :: (s.1.2 ++ tyF o))) (hMA.ring _ _ hfin hst) fun cl hcl => ?_
  exact tw_whirPB cl hcl

/-- **The fast shape-B program** on the header view `x`. -/
def fProgB (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim) (x : Hdr) : VF Bool :=
  VF.bind (fE2Reads phiVarsE) fun pB => VF.bind fCommitB fun c => fRestB (iB x) ev (tyF x) pB c.1 c.2

theorem tw_progB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (ev : List FE2 → FE2) (hi : ∀ x, InstOkB (iB x) ev) (tyF : Hdr → OutBF → List FClaim)
    (hty : ∀ x o, (tyF x o).map FClaim.dec = tyC x (outBD o)) (x : List UInt8) :
    TwinF id (Lvm6.Subfield32.SpecB.progB iB tyC x) (fProgB iB ev tyF (hdrView P17B x)) := by
  unfold Lvm6.Subfield32.SpecB.progB fProgB
  exact tw_bind (tw_e2Reads _) fun pB => tw_bindRA tw_commitB hMA.commit fun c h0 =>
    tw_restB iB tyC hMA _ ev (hi _) (tyF _) (hty _) pB c.1 c.2 h0.1 h0.2

/-! ## The decision -/

/-- The header bytes of a shape-B proof. -/
def hdrBytesB (π : ByteArray) : List UInt8 := bl (π.extract 0 (Lvm6.V.hdrLen (toVB P17B)))

theorem hdrBytesB_eq (π : ByteArray) : hdrBytesB π = (bl π).take (Lvm6.V.hdrLen (toVB P17B)) := by
  rw [hdrBytesB, bl_extract, List.drop_zero, Nat.sub_zero]

/-- **The fast shape-B decision**: the fast program on the driver's transcript (oldest first), accepting when it
returns `true` with the transcript used up. -/
def FBc (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim) (π : ByteArray)
    (acc : List NV) : Bool :=
  match fProgB iB ev tyF (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- **`FBc` is the replay decision of `progB`.** -/
theorem FBc_eq (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (ev : List FE2 → FE2) (hi : ∀ x, InstOkB (iB x) ev) (tyF : Hdr → OutBF → List FClaim)
    (hty : ∀ x o, (tyF x o).map FClaim.dec = tyC x (outBD o)) (π : ByteArray) (acc : List NV) :
    FBc iB ev tyF π acc = Lvm6.Subfield32.SpecB.FBspec iB tyC π acc := by
  unfold FBc Lvm6.Subfield32.SpecB.FBspec
  rw [replay_eq, ← List.map_reverse, ← hdrBytesB_eq]
  have h := tw_progB iB tyC hMA ev hi tyF hty (hdrBytesB π) π acc.reverse
  revert h
  generalize fProgB iB ev tyF (hdrView P17B (hdrBytesB π)) π acc.reverse = u
  generalize replayP (Lvm6.Subfield32.SpecB.progB iB tyC (hdrBytesB π)) (acc.reverse.map (NV.val π)) = w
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

end Lvm6.Subfield32.Fast
