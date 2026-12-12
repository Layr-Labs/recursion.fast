import G3RFront

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace R9T24

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KPack
open Lvm.ASM (εS)
open RecursionFast
open scoped ENNReal

variable {β : Type} {C : List Ev → Set β} [Finite β]

/-- Keep the lane point in the tape reduction's output for the tree HAR interface. -/
def laneLayersPair24 (P : ℕ) (inst output : List E2) : VerifierProgram (List E2 × KClaim E2) :=
  gPoint gSeg 4 >>= fun lp ↦ layers6Sh LeanVM.Protocol.KeccakGkr.Shape.tape (P + 5) (List.range 24)
    (firstClaimSF LeanVM.Protocol.KeccakGkr.Shape.tape inst [] lp output 0) >>= fun claim ↦ pure (lp, claim)

open LeanVM.Protocol.KeccakGkr (Shape tapeStates)

noncomputable def laneLayersPairSpec24 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → KeccakState) (P : ℕ) {inst output : List E2} (hi : inst.length = P + 5)
    (ho : output.length = 25) :
    Spec (laneLayersPair24 P inst output)
      (Doomed C (fun q ↦ (∀ l < 25, stepMleF (P + 5) inst
        (fun x ↦ laneWord (keccakF1600 (Iq q x)) l) = output.getD l 0) ∧ R q))
      (fun out h ↦ ClaimShapeF P out.2 ∧
        Doomed C (fun q ↦ ClaimTrueF (tapeStates P (Iq q) 24) P out.2 ∧ R q) h) εS 0 0 :=
  let delta : β → ℕ → E2 := fun q ↦ laneDelta P inst output (Iq q)
  ((gPointSpec (T := 0) hst hcard (g := gSeg) (by norm_num) 4 (ZeroAliveF delta R 5) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) delta R 5 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hr⟩ ↦ ⟨laneDelta_of_zeroOn_nil P inst output (Iq q) hz, hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lp ↦
  if hl : lp.length = 5 then
    let claim := firstClaimSF Shape.tape inst [] lp output 0
    have hpre : ∀ h, (lp.length = 5 ∧ Doomed C (ZeroAliveF delta R 5 lp) h) →
        Doomed C (fun q ↦ ClaimTrueF (tapeStates P (Iq q) 0) P claim ∧ R q) h := by
      intro h hh
      exact Doomed.mono hh.2 fun q hc ↦
        ⟨hl.le, laneDelta_zeroOn_of_first P (Iq q) hi hl ho hc.1, hc.2⟩
    (Spec.congr (layers24_eq P claim).symm <|
      (layers24Spec hst hcard R (fun q _ ↦ Iq q) P errG_c2' claim (firstClaim_shapeE2 hi)).mono
        hpre (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c ↦
          Spec.ret (Post := fun out h ↦ ClaimShapeF P out.2 ∧
            Doomed C (fun q ↦ ClaimTrueF (tapeStates P (Iq q) 24) P out.2 ∧ R q) h) (lp, c)
  else Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- Tape row count as `P+5`, with the input end's `P+1` row coordinates. -/
def treeFlat24 (P : ℕ) : VerifierProgram TreeOut24 :=
  kReads 4 >>= fun δ ↦
  gPoint gRho (P + 3) >>= fun ρ ↦
  e2Reads 8 >>= fun dd ↦
  e2Sample gU >>= fun u ↦
  e2Reads 21 >>= fun o' ↦
  laneLayersPair24 P (u :: ρ) (oLow u dd ++ o') >>= fun out ↦
  treeEnd6 (P + 1) out.2 >>= fun en ↦ pure ⟨(δ, ρ, dd, u, o', out.1), out.2, en⟩

theorem treeFlat24_eq (P : ℕ) : treeProg24 (P + 5) = treeFlat24 P := by
  simp only [treeProg24, treeHeadProg24, treeFlat24, laneLayersPair24, firstClaim24, bind_assoc, pure_bind,
    show P + 5 - 2 = P + 3 by omega, G3P.tapeEndWidth]

/-- Root, wire and slice claims left by the tree reduction. -/
def TreeClaims24 (κ : ℕ) (stk : Stack) (h : Digest) (t : TreeOut24) : Prop :=
  SlicesTrue6 (κ + 6) stk t.en.pt t.en.s ∧ WireOk κ stk t.v.1 t.v.2.1 t.v.2.2.1 ∧ RootOk κ stk h

open Classical in
/-- The tape tree reduction with the circuit's reads, grinds and precise logical outputs. -/
noncomputable def treeTapeSpec (hst : Stable C) (hcard : ∀ hist, (C hist).ncard ≤ 1) (stk : β → Stack)
    (h : Digest) (R : β → Prop) {T : ℝ≥0∞} (hT : T ≤ εS) (P : ℕ) (hP : P + 4 ≤ 28) :
    Spec (treeProg24 (P + 5)) (Doomed C (fun q ↦ TreeOkAt (P + 4) (stk q) h ∧ R q))
      (fun t hist ↦ t.v.2.1.length = P + 4 ∧ t.en.pt.length = P + 5 + 6 ∧ t.en.s.length = 64 ∧
        Doomed C (fun q ↦ TreeClaims24 (P + 5) (stk q) h t ∧ R q) hist) εS 0 T :=
  Spec.congr (treeFlat24_eq P).symm <|
  (kReadsSpec (T := 0) hst (fun q ↦ TreeOkAt (P + 4) (stk q) h ∧ R q) zero_le 3).bind' fun δ ↦
  ((gPointSpec (T := 0) hst hcard (g := gRho) (by norm_num) (P + 3)
      (AliveR24 (P + 4 + 1) stk h R δ) (errG 0 1)
      (fun acc q hq ↦ aliveR24_escape (N := P + 4) stk h R δ acc q hq)
      εS_lt_one (grp_le (grp_rho hP))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ha ↦ treeOkAt_of_aliveR24 ha)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun ρ ↦
  if hρ : ρ.length = P + 4 then
    ((e2ReadsSpec (T := 0) hst (fun q ↦ AliveR24 (P + 5) stk h R δ ρ q) zero_le 7).mono
      (fun _ hd ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun dd ↦
    ((doomE2SampleSpec (T := 0) hst hcard (g := gU) (fun q ↦ AliveR24 (P + 5) stk h R δ ρ q)
        (fun u q ↦ AliveU24 (P + 5) stk h R δ ρ dd u q) (errG gU 1)
        (fun q hq ↦ aliveU24_escape (N := P + 4) (by norm_num) stk h R δ hρ dd q hq) errG_c1).mono
      (fun _ hd ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun u ↦
    (e2ReadsSpec (T := 0) hst (fun q ↦ AliveU24 (P + 5) stk h R δ ρ dd u q) zero_le 20).bind' fun o' ↦
    if ho : o'.length = 21 then
      let R' : β → Prop := fun q ↦ WireOk (P + 5) (stk q) δ ρ dd ∧ RootOk (P + 5) (stk q) h ∧ R q
      ((laneLayersPairSpec24 hst hcard R' (fun q ↦ inTree (P + 5) (stk q)) P
          (inst := u :: ρ) (output := oLow u dd ++ o')
          (by simp [hρ]) (by simp [oLow, ho])).mono
        (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout, hw, hr, hR⟩ ↦
          ⟨hw, hr, fun m hm ↦ by
            have he := hout m (by omega)
            rwa [oLow_append_getD u dd o' hm] at he, hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun out ↦
      if hc : ClaimShapeF P out.2 then
        ((tapeEndSpec hst hcard R' stk P out.2 hc hT).mono
          (fun _ hd ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun en ↦
          (Spec.ret (Post := fun t hist ↦ t.v.2.1.length = P + 4 ∧ t.en.pt.length = P + 5 + 6 ∧ t.en.s.length = 64 ∧
            Doomed C (fun q ↦ TreeClaims24 (P + 5) (stk q) h t ∧ R q) hist)
            (⟨⟨δ, ρ, dd, u, o', out.1⟩, out.2, en⟩ : TreeOut24)).mono (fun _ hd ↦
            ⟨hρ, hd.2.1, hd.2.2.1, Doomed.mono hd.2.2.2 fun q ⟨⟨hs, hw, hr⟩, hR⟩ ↦ ⟨hs, ⟨hw, hr, hR⟩⟩⟩)
            (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ ho hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hρ hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

end R9T24
