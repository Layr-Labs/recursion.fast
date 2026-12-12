import G3RSponge
import G3RTranscript

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

namespace Lvm6.V.T24N

open RecursionFast Lvm Lvm.E2V Lvm.Replay Lvm.FS LeanVM.Parameters LeanVM.Protocol.Ring
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Verifier
open Lvm6.Ty Lvm6.QD Lvm6.V.T24 Lvm6.Node.T24

/-- The recursive claims lifted from the T24 stream column, with the parent typed-program output. -/
noncomputable def typedPhase24 (sh : Lvm6.Shape) (Ti : TInst6) (pw : ℕ → FK) (acc : List E2 × E2) :
    VerifierProgram (List StackClaim6) :=
  if sh.M = L6.nuMain then
    typedProgE Ti L6 pw acc >>= fun out ↦ pure (out.1.map (recClaimG 18 T24.recOff24) ++ out.2)
  else VerifierProgram.fail

theorem recClaimF24_dec (c : FClaim) : (T24.recClaimF24 c).dec = recClaimG 18 T24.recOff24 c.dec := by
  simp only [FClaim.dec, T24.recClaimF24, recClaimG, Prod.mk.injEq, and_true]
  funext X
  rw [toE2_mul', toE2_eqAboveF, map_toE2_ofE2, List.map_take]

theorem tw_typedPhase24 (sh : Lvm6.Shape) (Ti : TInst6) (pw : ℕ → FK) (acc : List E2 × E2)
    (hok : Ti.Ok) (hlay : TyLayOk Ti) (hreg : regsOkB Ti = true) {tab : List FE2 → FE2}
    (htab : PhiOk tab Ti.Q Ti.lay) :
    TwinF (List.map FClaim.dec) (typedPhase24 sh Ti pw acc) (fTypedPhase24 sh Ti pw acc tab) := by
  unfold typedPhase24 fTypedPhase24
  split_ifs
  · have hex : fTypedProgEX Ti L6 pw tab (acc.1.map FE2.ofE2) (FE2.ofE2 acc.2) =
        fTypedProgE Ti L6 pw tab (acc.1.map FE2.ofE2) (FE2.ofE2 acc.2) := by
      unfold fTypedProgEX fTypedProgE
      rw [typedClaimsFX_eq Ti hreg]
    rw [hex]
    have h := tw_typedProgE hok hlay L6 pw htab (acc.1.map FE2.ofE2) (FE2.ofE2 acc.2)
    rw [map_toE2_ofE2, FE2.toE2_ofE2] at h
    refine tw_bind h fun out ↦ tw_pure ?_
    simp only [List.map_append, List.map_map, Function.comp_def, recClaimF24_dec, tcD]
  · exact tw_fail _

noncomputable def claimOf24 (sl : List SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) : StackClaim6 :=
  Ring.batch o.2 (placeRingOf 12 (ringOf (sl.getD 0 ⟨[], 0⟩) o.1.1.1 o.1.1.2)
    (ringOf (sl.getD 1 ⟨[], 0⟩) o.1.2.1 o.1.2.2) st)

noncomputable def ringPhase24 (sh : Lvm6.Shape) (sl : List SliceClaim) (st : List StackClaim6) :
    VerifierProgram StackClaim6 :=
  VerifierProgram.require (ringOK sh sl) >>= fun _ ↦ e2Sep >>= fun _ ↦
  VerifierProgram.readScalar >>= fun _ ↦ VerifierProgram.sampleChallenges 33 >>= fun cs ↦
  VerifierProgram.require (powOK sh.gRing (cs.headD 0)) >>= fun _ ↦ pure (claimOf24 sl st (ringOut6 cs))

theorem claimOf24F_dec (sl : List SliceF) (st : List FClaim) (as : List Digest) :
    (claimOf24F sl st (ringOut6F as)).dec =
      claimOf24 (sl.map SliceF.dec) (st.map FClaim.dec) (ringOut6 (as.map chalOf)) := by
  simp only [claimOf24F, claimOf24, batchF_dec, placeRingF24, placeRingOf, ringOfF_dec, sl_getD,
    ringOut6F, ringOut6, decAns, map_fe2OfAns, List.map_take, List.map_drop, List.map_append, List.map_cons]

theorem tw_ringPhase24 (sh : Lvm6.Shape) (sl : List SliceF) (st : List FClaim) :
    TwinF FClaim.dec (ringPhase24 sh (sl.map SliceF.dec) (st.map FClaim.dec)) (fRingPhase24 sh sl st) := by
  unfold ringPhase24
  refine tw_guard _ _ ?_ ?_
  · simp only [ringOK, decide_eq_true_iff, List.forall_mem_map, SliceF.dec, List.length_map]
  refine tw_bind (d := fun _ => ()) (tw_sample fun _ => tw_pure rfl) fun _ ↦ ?_
  refine tw_skipRead ?_
  refine tw_bindR (twin_samples 33) fun π as cs hcs tr ↦ ?_
  subst hcs
  exact tw_guard _ _ (powHead_iff _ as) (tw_pure (claimOf24F_dec sl st as)) π tr

theorem ringPhase24_follows (sh : Lvm6.Shape) (sl : List SliceClaim) (st : List StackClaim6) :
    Follows (ringPhase24 sh sl st) (opsOf sh.levs sh.ringPart) := by
  rw [ringOps]
  exact Follows.bind' (follows_require _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_sampleChallenges 33) fun _ ↦
      Follows.bind' (follows_require _) fun _ ↦ rfl

noncomputable def phases24 (inst : Inst24) : Phases where
  commit := commit6
  tree := treeProgS24
  sponge sh _ := spongePhase24 sh
  typed sh x := typedPhase24 sh (inst x).1 (inst x).2.1 (inst x).2.2
  ring := ringPhase24
  whir _ cl := Whir.whirP cl

end Lvm6.V.T24N
