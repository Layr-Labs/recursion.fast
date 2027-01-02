import EVFinCall
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 24000
namespace Lvm6.Node2.EV.Row
open Lvm6.Node.Dep Lvm6.QC Lvm6.QC.PQ2 Lvm6.QC.L1PQ2 Lvm6.QC.Frob6
open LeanVM.Parameters LeanVM.Protocol.Compile
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6.Node2.EV.OpenSlots
open Lvm6.Whir.PQ.TermP1 (whirPPQ2)
variable {c : Ctx} {M : Mem}

theorem batchBase (I : Inp) (fp : FrobPhC) (cs : List Ring.Claim) (lam : E2)
    (hgs : List.Forall₂ (fun G cl => ClaimAt (fun m => m = M) cl G) (claimGsEV I fp) cs)
    (hl : ev2 M fp.lam = lam)
    (hma : Whir.MA 22 (fun y => (Ring.batch lam cs).1 (y.drop 5 ++ y.take 5)))
    (hb : ev2 M fp.batchVal = (Ring.batch lam cs).2) :
    baseAt M I fp (Ring.batch lam cs) :=
  ⟨⟨rfl,MA_ofFn_getD 22 _ hma⟩,wBatchHar cs (claimGsEV I fp) lam fp.lam (fun m => m = M)
    hgs (fun _m e => e.symm ▸ hl) hma,hb⟩

/-- Remaining semantic obligation. Transfer success on the same events at the same
    memory, for the represented intermediate values only. -/
def eventTransfer (M : Mem) (cl : Cl) (u : U0) (v : U1) : Prop :=
  PowLayO M (lay2EV a2EV) → ∀ evs, OEvMatch M (lay2EV a2EV) evs →
    (circuitFin cl u v).after evs = some (.ret true) →
      (lastProgram cl u v).after evs = some (.ret true)

def transferAt (M : Mem) (cl : Cl) : Prop :=
  ∀ (l : C0) (k : C1) (u : U0) (v : U1), l.1.length = 5 → shaped k → repZero M l u → repOne M k v →
    WsRep M k.2.1.ps k.2.2 14 → eventTransfer M cl u v

theorem bothFacts {α : Type} {m : BM α} {P Q : α → Prop} (h : HsA c M m P) (g : HsA c M m Q) :
    HsA c M m (fun x => P x ∧ Q x) :=
  fun p holds asserts => ⟨h p holds asserts,g p holds asserts⟩

theorem replayPrefix (I : Inp) (vT vS : C2) (B : ℕ) (gate : Cell) (hg : gate.val M = 1)
    (hp : I.aL 0 = a0EV) (hq : I.aL 1 = a1EV) (hr : I.aL 2 = a2EV)
    {F : FrobPhC → Prop} {pre : Cl → Prop}
    (hfp : HsA c M (frobPhaseGen P17.gRing vT vS I.vs I.aRing gate) F)
    (hb : ∀ fp, F fp → ∀ cl, pre cl → baseAt M I fp cl)
    (he : ∀ cl, pre cl → transferAt M cl) :
    HsA c M (ccGIEV I vT vS B gate) fun _ =>
      ∀ cl, pre cl → RunsO M layOEV (whirPPQ2 cl) (fun y => y = true) := by
  refine withCCSample I vT vS B gate hg fun hs => ?_
  unfold ccGIEV
  refine hsA_bind hfp fun fp hf => ?_
  refine hsA_bind (bothFacts (zeroCall I B gate hg hp) (zeroShape I B gate)) fun l hl => ?_
  refine hsA_bind (bothFacts (oneCall I B gate hg hq hs) (oneShape (I.aL 1) B gate)) fun k hk => ?_
  intro p holds asserts cl hcl
  refine openingFromLast cl l k hl.1 hk.1 fun u v hu hv hw pow evs hm => ?_
  have hj := concreteLast (c := c) I B gate hg hr fp cl l k u v (hb fp hf cl hcl) hl.2 hk.2 hu hv hw
  obtain ⟨_,hy,rfl⟩ := hj p holds asserts pow evs hm
  exact ⟨true,he cl hcl l k u v hl.2 hk.2 hu hv hw pow evs hm hy,rfl⟩
end Lvm6.Node2.EV.Row
