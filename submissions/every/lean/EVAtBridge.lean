import EVTransfer
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 24000
namespace Lvm6.Node2.EV.Row
open Lvm6.Node.Dep Lvm6.QC Lvm6.QC.PQ2 Lvm6.QC.L1PQ2 Lvm6.QC.Frob6
open LeanVM.Parameters LeanVM.Protocol.Compile
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6.Node2.EV.OpenSlots Lvm6.Whir.PQ Lvm6.Whir.PQ.TermP1
open Lvm6.Whir.PQ.BLD (bFmt)
open RecursionFast
variable {c : Ctx} {M : Mem}

def splitSamples (s : Fin 160 → E2) (v : List E2) : PQ2Smp :=
  ⟨List.ofFn fun j : Fin 80 => s ⟨2 * j.1,by omega⟩,
    List.ofFn fun j : Fin 80 => s ⟨2 * j.1 + 1,by omega⟩,v⟩

/-- Exact interface of CCHar.after_finPQP_of_pq2FinP. -/
def AfterBridge : Prop :=
  ∀ (w : Lvm6.Subfield32.Deployed.WtEB32.Wt (0 + 4)),
    Whir.MA 13 w.2 → ∀ (σ : E2) (s : Fin 160 → E2) (v : List E2),
    smpOKD s = true → ∀ evs,
    (pq2FinP 2 6 4 17 2 w.2 (splitSamples s v) σ).after evs = some (.ret true) →
    (finPQP Whir.chalE2 (V2 bFmt) w σ s v).after evs = some (.ret true)

theorem sampleFromSuffix (I : Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1)
    (fp : FrobPhC) (l : C0) (k : C1) (v : U1) (hk : shaped k) (hv : repOne M k v) :
    HsA c M (suffixEV I B gate fp l k) fun _ => smpOKD v.2.s = true := by
  unfold suffixEV
  refine nextStep fun _ => nextStep fun _ => nextStep fun s => ?_
  refine hsA_bind (xiFromFin (finalPos B fp) (finalWeight I fp l k) lev2PQ2 32 (I.aL 2)
    (sampleCells k) s gate hg hk.2.2.2) fun _ nz => ?_
  refine hsA_pure ?_
  unfold smpOKD
  apply decide_eq_true
  intro i
  have hx : ev2 M (k.2.1.xi.getD i default) = v.2.s (ixi i) := hv.2.2.1 i
  rw [← hx]
  apply nz
  have hi : i.val < k.2.1.xi.length := by rw [hk.2.1]; exact i.isLt
  change k.2.1.xi.getD i default ∈ k.2.1.xi
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

noncomputable def wFinal (cl : Cl) (u : U0) (v : U1) :=
  mid1PQ_17.wGlue (Whir.wFolds Whir.WtE 4 v.1
    (Whir.mid0.wGlue (Whir.wFolds Whir.WtE 5 u.1 (Whir.w₀ cl)) u.2)) v.2

theorem maFinal (cl : Cl) (u : U0) (v : U1) (h : Whir.wokE 17 5 (Whir.w₀ cl)) :
    Whir.MA 13 (wFinal cl u v).2 := by
  have h1 : Whir.wokE 13 4 (weightAtOne cl u) :=
    Whir.hglue_E (κ' := 13) (ℓ' := 4) (ko := 16) (t := 75) (h := 20) (ℓ := 5) rfl
      (Whir.w₀ cl) h u.1 u.2
  exact (Lvm6.Subfield32.Deployed.hglue0_L1toL2 (ko := 12) (ℓ := 4) (κ' := 9) (ℓ' := 4)
    (t := 46) (h := 18) rfl (weightAtOne cl u) h1 v.1 v.2.lam v.2.ps).2

theorem replayAtClaim (bridge : AfterBridge) (I : Inp) (vT vS : C2) (B : ℕ)
    (gate : Cell) (hg : gate.val M = 1) (hp : I.aL 0 = a0EV) (hq : I.aL 1 = a1EV)
    (hr : I.aL 2 = a2EV) (cl : Cl)
    (hfp : HsA c M (frobPhaseGen P17.gRing vT vS I.vs I.aRing gate) fun fp => baseAt M I fp cl) :
    HsA c M (ccGIEV I vT vS B gate) fun _ =>
      RunsO M layOEV (whirPPQ2 cl) (fun y => y = true) := by
  refine withCCSample I vT vS B gate hg fun hs => ?_
  unfold ccGIEV
  refine hsA_bind hfp fun fp hf => ?_
  refine hsA_bind (bothFacts (zeroCall I B gate hg hp) (zeroShape I B gate)) fun l hl => ?_
  refine hsA_bind (bothFacts (oneCall I B gate hg hq hs) (oneShape (I.aL 1) B gate)) fun k hk => ?_
  intro p holds asserts
  refine openingFromLast cl l k hl.1 hk.1 fun u v hu hv hw pow evs hm => ?_
  have hj := concreteLast (c := c) I B gate hg hr fp cl l k u v hf hl.2 hk.2 hu hv hw
  obtain ⟨_,hy,rfl⟩ := hj p holds asserts pow evs hm
  have hsmp := sampleFromSuffix I B gate hg fp l k v hk.2 hv p holds asserts
  exact ⟨true,bridge (wFinal cl u v) (maFinal cl u v hf.1) (claim1 cl.2 u v)
    v.2.s v.2.v hsmp evs hy,rfl⟩

end Lvm6.Node2.EV.Row
