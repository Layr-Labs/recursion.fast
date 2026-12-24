import Lvm6XBHist
import Lvm6VTwBInst
import Subfield32TwinVTwBW

section ScopeLvm6XBSem
-- Shape B (`M = 22`, `081-43L-23`): chain query metadata (`ChainOKB`, `msgB_ok`, `msgB_cap`,
-- `fsQB_data`, `stateIn_fsQB`).


set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6.FD
open Lvm6.X

/-- The static facts of Shape B's chain, as one proposition. -/
abbrev ChainOKB : Prop := msgsB.all msgOkB = true ∧ nChB = 324 ∧ pzB < 2 ^ 32

theorem tabEntB_length (p : ℕ) : (tabEntB p).length = 4 := by unfold tabEntB; split <;> rfl

theorem tabB_getD {p k : ℕ} (hp : p ≤ nChB) (hk : k < 4) :
    (tabB).getD (4 * p + k) 0 = (tabEntB p).getD k 0 :=
  getD_flatMap4 (tabEntB) (tabEntB_length) _ p k (by omega) hk

theorem msgB_ok (hok : ChainOKB) {p : ℕ} (hp0 : 0 < p) (hpN : p < nChB) :
    (msgB p).1 % 8 = 0 ∧ (msgB p).2 % 8 = 0 ∧ (msgB p).1 + (msgB p).2 ≤ pzB ∧
      32 + (msgB p).2 ≤ queryCap := by
  have hl : p - 1 < (msgsB).length := by simp only [nChB] at hpN; omega
  have h := List.all_eq_true.mp hok.1 _ (List.getElem_mem hl)
  rw [msgB, List.getD_eq_getElem _ _ hl]
  simp only [msgOkB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem msgB_cap (hok : ChainOKB) (p : ℕ) : 32 + (msgB p).2 ≤ queryCap := by
  rw [msgB]
  by_cases h : p - 1 < (msgsB).length
  · rw [List.getD_eq_getElem _ _ h]
    have h' := List.all_eq_true.mp hok.1 _ (List.getElem_mem h)
    simp only [msgOkB, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.2
  · rw [List.getD_eq_default _ _ (by omega)]; decide

theorem fsQB_data {π : Proof} (p : ℕ) (hp0 : 0 < p) (d : Digest) :
    (fsQB π p d).data.toList =
      d.toList ++ (π.extract (msgB p).1 ((msgB p).1 + (msgB p).2)).data.toList := by
  rw [fsQB, if_neg (by omega), ByteArray.data_append, Array.toList_append]
  rfl

theorem stateIn_fsQB (hok : ChainOKB) (π : Proof) {p : ℕ} (hp0 : 0 < p) (d : Digest) :
    stateIn (fsQB π p d) = some d := by
  have hc := msgB_cap hok p
  have hd := fsQB_data (π := π) p hp0 d
  have hz : (fsQB π p d).size = 32 + (π.extract (msgB p).1 ((msgB p).1 + (msgB p).2)).size := by
    rw [fsQB, if_neg (by omega), ByteArray.size_append, digestBytes_size]
  generalize msgB p = m at hc hd hz
  have he : (π.extract m.1 (m.1 + m.2)).size ≤ m.2 := by
    rw [ByteArray.size_extract]; omega
  generalize fsQB π p d = q at hd hz ⊢
  generalize π.extract m.1 (m.1 + m.2) = x at hd hz he
  have hl : q.data.toList.length = q.size := Array.length_toList
  rw [stateIn, if_pos ⟨by omega, by omega⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by omega), List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega), Vector.getElem_toList]

end Lvm6.XB

end ScopeLvm6XBSem

section ScopeSubfield32TwinVTwBF
-- Fast twin of `Subfield32.SpecB.progB` (`A3b`: `M_32 = 22`, zero `p_B`, `Phi_two` (`Ti0` + `Ti1`), `W = h31` `E(13)`, `Ring32`).



set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.QD (TyLayOk StreamRegs6)

def fRestB (i : ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : OutBF → List FClaim) (c0 c1 : FClaim) :
    VF Bool :=
  VF.bind fSpongeBodyB fun sp =>
  VF.bind (fTypedProgB i.Ti0 i.Ti1 ev0 ev1 i.pwA i.pwB (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2)) fun o =>
  VF.bind (fFrobEndB sp o) fun fb =>
  VF.guard (decide (1 + (c0 :: c1 :: tyF o).length ≤ P17B.J₀))
    (VF.bind (fRingPhaseB P17B fb (c0 :: c1 :: tyF o)) fun cl => fWhirPB cl.f cl.v)

theorem tw_restB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (x : Hdr) (ev0 ev1 : List FE2 → FE2) (hi : InstOkB (iB x) ev0 ev1) (tyF : OutBF → List FClaim)
    (hty : ∀ o, (tyF o).map FClaim.dec = tyC x (outBD o)) (c0 c1 : FClaim)
    (h0 : c0.dec.Multiaffine P17B.M) (h1 : c1.dec.Multiaffine P17B.M) :
    TwinF id (Lvm6.Subfield32.SpecB.restB (iB x) (tyC x) c0.dec c1.dec) (fRestB (iB x) ev0 ev1 tyF c0 c1) := by
  unfold Lvm6.Subfield32.SpecB.restB fRestB
  refine tw_bind tw_spongeBodyB fun sp => ?_
  have hT := tw_typedProgB hi.ok0 hi.lay0 hi.kc0 hi.ok1 hi.lay1 hi.kc1 hi.phi0 hi.phi1 (iB x).pwA (iB x).pwB
    ((iB x).acc.1.map FE2.ofE2, FE2.ofE2 (iB x).acc.2) (iB x).acc
    (by rw [map_toE2_ofE2, FE2.toE2_ofE2])
  refine tw_bindRA hT (hMA.typed x) fun o ho => ?_
  refine tw_bindRA (tw_frobEndB sp o) (hMA.frob _ _) fun fb hfb => ?_
  have e : c0.dec :: c1.dec :: tyC x (outBD o) = (c0 :: c1 :: tyF o).map FClaim.dec := by
    simp only [← hty o, List.map_cons]
  rw [e]
  refine tw_guard _ _ ?_ ?_
  · simp only [List.length_map, decide_eq_true_iff]
  have hst : ∀ c ∈ (c0 :: c1 :: tyF o).map FClaim.dec, c.Multiaffine P17B.M := by
    rw [← e]
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact h0
    · exact h1
    · exact ho c hc
  refine tw_bindRA (tw_ringPhaseB P17B fb (c0 :: c1 :: tyF o)) (hMA.ring _ _ hfb hst) fun cl hcl => ?_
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

end ScopeSubfield32TwinVTwBF
