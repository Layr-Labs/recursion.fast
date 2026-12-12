import G3R24CC
import G3R24RingSpec
import Lvm6NodeTailO

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

namespace Lvm6.Node.T24

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK Lvm6.QC
open Lvm6.Ring (ringTarget)
open Lvm6.V.T24N

/-- The ring gadget and the logical batch agree on its result at the T24 placement. -/
def RingPhRep24 (sl : List SliceClaim) (st : List StackClaim6) (M : Mem) (rp : RingPhC) (out : StackClaim6) : Prop :=
  out = claimOfAt 12 sl st
      (((rp.ft.map (ev2 M), rp.gt.map (ev2 M)), (rp.fs.map (ev2 M), rp.gs.map (ev2 M))), ev2 M rp.lam) ∧
    ev2 M rp.val = out.2

theorem map_placeC24 {α β : Type} (f : α → β) (rt rs : α) (st : List α) :
    (placeC24 rt rs st).map f = placeC24 (f rt) (f rs) (st.map f) := by
  simp [placeC24, List.map_append, List.map_take, List.map_drop]

theorem map_placeRing24 {β : Type} (f : StackClaim6 → β) (rt rs : StackClaim6) (st : List StackClaim6) :
    (placeRingOf 12 rt rs st).map f = placeC24 (f rt) (f rs) (st.map f) :=
  map_placeC24 f rt rs st

theorem runsO_ringPhase24 (M : Mem) (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6)
    (hok : ringOK sh sl) (svT svS vs : List C2) (a : ℕ) (v : C2)
    (hv : sl.map (fun c ↦ List.ofFn c.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
      st.map (·.2) = vs.map (ev2 M) → ev2 M v = (claimOfAt 12 sl st
        ((((ring6Cells (a + 9) v).ft.map (ev2 M), (ring6Cells (a + 9) v).gt.map (ev2 M)),
          ((ring6Cells (a + 9) v).fs.map (ev2 M), (ring6Cells (a + 9) v).gs.map (ev2 M))),
          ev2 M (ring6Cells (a + 9) v).lam)).2) :
    RunsO M (layRing6 sh.gRing a) (ringPhase24 sh sl st)
      (fun out ↦ sl.map (fun c ↦ List.ofFn c.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
        st.map (·.2) = vs.map (ev2 M) → RingPhRep24 sl st M (ring6Cells (a + 9) v) out) := by
  intro hpw
  have hg : sh.gRing ≤ 64 := hok.2.1
  have e : layRing6 sh.gRing a = [] ++ ([.b (.d a 0)] ++ ([.b (.k (a + 9))] ++
      (([.b (.d (a + 9 + 1) sh.gRing)] ++
        (bl ((List.range 32).map fun i ↦ LEv.d (a + 9 + 10 + 9 * i) 0) ++ [])) ++ ([] ++ [])))) := by
    simp [layRing6, layItems, bl]
  have hpow : kToNat (lk M (a + 9 + 1 + 2)) < 2 ^ (64 - sh.gRing) :=
    hpw (a + 9 + 1) sh.gRing (by rw [e]; simp)
  rw [e] at hpw ⊢
  have hS : RunsO M ([.b (.d (a + 9 + 1) sh.gRing)] ++
      (bl ((List.range 32).map fun i ↦ LEv.d (a + 9 + 10 + 9 * i) 0) ++ []))
      (VerifierProgram.sampleChallenges 33) (fun cs ↦ cs.map e2OfE =
        ev2 M (ld2 (a + 9 + 1)) :: draws M (a + 9 + 10) 32 ∧ powOK sh.gRing (cs.headD 0)) := by
    show RunsO M _ (VerifierProgram.sampleChallenge >>= fun x ↦
      VerifierProgram.sampleChallenges 32 >>= fun xs ↦ pure (x :: xs)) _
    refine runsO_bind (runsO_sample M (a + 9 + 1) sh.gRing) fun x hx ↦
      runsO_bind (runsO_samples M 32 (a + 9 + 10)) fun xs hxs ↦ runsO_pure ⟨by rw [List.map_cons, hx.1, hxs], ?_⟩
    rw [List.headD_cons, powOK_iff_lane2 hg, hx.2]
    exact hpow
  rw [← ringPhaseAt_tape]
  unfold ringPhaseAt ringBodyAt
  refine runsO_bind (runsO_require hok) (fun _ _ ↦ runsO_bind (runsO_sep M a) fun _ _ ↦
    runsO_bind (p := VerifierProgram.readScalar) (runsO_readScalar M (a + 9)) fun _ _ ↦
    runsO_bind (p := VerifierProgram.sampleChallenges 33) hS fun cs hcs ↦
      runsO_bind (runsO_require hcs.2) fun _ _ ↦ runsO_pure ?_) hpw
  intro h1 h2
  have hO : ringOut6 cs = ((((ring6Cells (a + 9) v).ft.map (ev2 M), (ring6Cells (a + 9) v).gt.map (ev2 M)),
      ((ring6Cells (a + 9) v).fs.map (ev2 M), (ring6Cells (a + 9) v).gs.map (ev2 M))),
      ev2 M (ring6Cells (a + 9) v).lam) := by
    have b0 := ans_slice hcs.1 0 8 (by omega)
    have b1 := ans_slice hcs.1 8 8 (by omega)
    have b2 := ans_slice hcs.1 16 8 (by omega)
    have b3 := ans_slice hcs.1 24 8 (by omega)
    simp only [List.drop_zero, Nat.zero_add] at b0
    simp only [ringOut6, ring6Cells, List.map_map, Function.comp_def, b0, b1, b2, b3,
      List.drop_drop]
    rw [ground_ansE hcs.1 (j := 32) (by omega)]
  rw [hO]
  exact ⟨rfl, hv h1 h2⟩

/-- The actual 52-claim ring gadget runs the T24 ring program under the checked lane relation. -/
theorem ringPhaseHar24 (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6)
    (hok : ringOK sh sl) (svT svS vs : List C2) (a : ℕ) (c : Ctx) (M : Mem) :
    HsA c M (ringPhaseGen24 svT svS vs a) fun rp ↦
      RunsO M (layRing6 sh.gRing a) (ringPhase24 sh sl st)
        (fun out ↦ sl.map (fun cl ↦ List.ofFn cl.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
          st.map (·.2) = vs.map (ev2 M) → RingPhRep24 sl st M rp out) := by
  dsimp only [ringPhaseGen24]
  have hlz : ∀ v : C2, (ring6Cells (a + 9) v).lam = ansAt (a + 9) 32 := fun _ ↦ rfl
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const (FE2.ofK FK.x) _)
    fun x hx ↦ hs_bind (tgt_ev2 hz hx svT _ _) fun tT hT ↦ hs_bind (tgt_ev2 hz hx svS _ _)
    fun tS hS' ↦ hs_bind (hs_hornerG hz _ (placeC24 tT tS vs)) fun v hvv ↦ hs_pure ?_)
  refine runsO_ringPhase24 M sh sl st hok svT svS vs a v fun h1 h2 ↦ ?_
  obtain ⟨cT, cS, rfl⟩ : ∃ cT cS, sl = [cT, cS] := by
    rcases sl with _ | ⟨cT, _ | ⟨cS, _ | ⟨c3, rest⟩⟩⟩ <;> simp at h1
    exact ⟨cT, cS, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
  simp only [claimOfAt, Ring.batch, List.getD_cons_zero, List.getD_cons_succ]
  rw [map_placeRing24, ← List.length_map (f := fun c : StackClaim6 ↦ c.2), map_placeRing24, dotF_powersF, h2]
  simp only [ringOf, Ring.ringClaim, h1.1, h1.2]
  dsimp only [ring6Cells] at hT hS' ⊢
  rw [← hT, ← hS', ← map_placeC24]
  show FE2.toE2 (v.val M) = _
  rw [hvv, toE2_polyEvalF, ← map_ev2]
  rfl

#print axioms ringPhaseHar24

end Lvm6.Node.T24
