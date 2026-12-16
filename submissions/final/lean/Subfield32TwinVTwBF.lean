-- Fast twin of `Subfield32.SpecB.progB` (`A3b` Wave 6: `M_32 = 22`, zero `p_B`, `Phi_two` (`Ti0` + `Ti1`),
-- Direct-Frobenius-SP + Merged-W-Frob `fFrobEndB` (`G(1) E(31)`), single `4×8` `frobCombine` bundle).
import Lvm6VTwBInst
import Subfield32TwinVTwBW

set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.QD (TyLayOk StreamRegs6)

def fRestB (i : ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : OutBF → List FClaim) (c0 c1 : FClaim) :
    VF Bool :=
  VF.bind fSpongeBodyB fun s =>
  VF.bind (fTypedProgB i.Ti0 i.Ti1 ev0 ev1 i.pwA i.pwB (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2)) fun o =>
  VF.bind (fFrobEndB s.1 o) fun fb =>
  VF.guard (decide (1 + (c0 :: c1 :: (s.2 ++ tyF o)).length ≤ P17B.J₀))
    (VF.bind (fRingPhaseB P17B fb (c0 :: c1 :: (s.2 ++ tyF o))) fun cl => fWhirPB cl.f cl.v)

theorem tw_restB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (x : Hdr) (ev0 ev1 : List FE2 → FE2) (hi : InstOkB (iB x) ev0 ev1) (tyF : OutBF → List FClaim)
    (hty : ∀ o, (tyF o).map FClaim.dec = tyC x (outBD o)) (c0 c1 : FClaim)
    (h0 : c0.dec.Multiaffine P17B.M) (h1 : c1.dec.Multiaffine P17B.M) :
    TwinF id (Lvm6.Subfield32.SpecB.restB (iB x) (tyC x) c0.dec c1.dec) (fRestB (iB x) ev0 ev1 tyF c0 c1) := by
  unfold Lvm6.Subfield32.SpecB.restB fRestB
  refine tw_bindRA tw_spongeBodyB hMA.sponge fun s hs => ?_
  have hT := tw_typedProgB hi.ok0 hi.lay0 hi.ok1 hi.lay1 hi.phi0 hi.phi1 (iB x).pwA (iB x).pwB
    ((iB x).acc.1.map FE2.ofE2, FE2.ofE2 (iB x).acc.2) (iB x).acc
    (by rw [map_toE2_ofE2, FE2.toE2_ofE2])
  refine tw_bindRA hT (hMA.typed x) fun o ho => ?_
  refine tw_bindRA (tw_frobEndB s.1 o) (hMA.frob _ _) fun fb hfb => ?_
  have e : c0.dec :: c1.dec :: ((PhF32.dec s).claims ++ tyC x (outBD o)) =
      (c0 :: c1 :: (s.2 ++ tyF o)).map FClaim.dec := by
    simp only [PhF32.dec, ← hty o, List.map_cons, List.map_append]
  rw [e]
  refine tw_guard _ _ ?_ ?_
  · simp only [List.length_map, decide_eq_true_iff]
  have hst : ∀ c ∈ (c0 :: c1 :: (s.2 ++ tyF o)).map FClaim.dec, c.Multiaffine P17B.M := by
    rw [← e]
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | hc | hc
    · exact h0
    · exact h1
    · exact hs c hc
    · exact ho c hc
  refine tw_bindRA (tw_ringPhaseB P17B fb (c0 :: c1 :: (s.2 ++ tyF o))) (hMA.ring _ _ hfb hst) fun cl hcl => ?_
  exact tw_whirPB cl hcl

/-- **The fast shape-B program** on the header view `x` (zero `p_B`, two circuits `ev0`/`ev1`). -/
def fProgB (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim) (x : Hdr) : VF Bool :=
  VF.bind fCommitB fun c => fRestB (iB x) ev0 ev1 (tyF x) c.1 c.2

theorem tw_progB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (ev0 ev1 : List FE2 → FE2) (hi : ∀ x, InstOkB (iB x) ev0 ev1) (tyF : Hdr → OutBF → List FClaim)
    (hty : ∀ x o, (tyF x o).map FClaim.dec = tyC x (outBD o)) (x : List UInt8) :
    TwinF id (Lvm6.Subfield32.SpecB.progB iB tyC x) (fProgB iB ev0 ev1 tyF (hdrView P17B x)) := by
  unfold Lvm6.Subfield32.SpecB.progB fProgB
  exact tw_bindRA tw_commitB hMA.commit fun c h0 =>
    tw_restB iB tyC hMA _ ev0 ev1 (hi _) (tyF _) (hty _) c.1 c.2 h0.1 h0.2

/-! ## The decision -/

/-- The header bytes of a shape-B proof. -/
def hdrBytesB (π : ByteArray) : List UInt8 := bl (π.extract 0 (Lvm6.V.hdrLen (toVB P17B)))

theorem hdrBytesB_eq (π : ByteArray) : hdrBytesB π = (bl π).take (Lvm6.V.hdrLen (toVB P17B)) := by
  rw [hdrBytesB, bl_extract, List.drop_zero, Nat.sub_zero]

/-- **The fast shape-B decision**: the fast program on the driver's transcript (oldest first), accepting when it
returns `true` with the transcript used up. -/
def FBc (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim) (π : ByteArray)
    (acc : List NV) : Bool :=
  match fProgB iB ev0 ev1 tyF (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- **`FBc` is the replay decision of `progB`.** -/
theorem FBc_eq (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (ev0 ev1 : List FE2 → FE2) (hi : ∀ x, InstOkB (iB x) ev0 ev1) (tyF : Hdr → OutBF → List FClaim)
    (hty : ∀ x o, (tyF x o).map FClaim.dec = tyC x (outBD o)) (π : ByteArray) (acc : List NV) :
    FBc iB ev0 ev1 tyF π acc = Lvm6.Subfield32.SpecB.FBspec iB tyC π acc := by
  unfold FBc Lvm6.Subfield32.SpecB.FBspec
  rw [replay_eq, ← List.map_reverse, ← hdrBytesB_eq]
  have h := tw_progB iB tyC hMA ev0 ev1 hi tyF hty (hdrBytesB π) π acc.reverse
  revert h
  generalize fProgB iB ev0 ev1 tyF (hdrView P17B (hdrBytesB π)) π acc.reverse = u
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
