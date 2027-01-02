import EVGluedClaim
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 24000
namespace Lvm6.Node2.EV.Row
open Lvm6.Node.Dep Lvm6.QC Lvm6.QC.PQ2 Lvm6.QC.L1PQ2 Lvm6.QC.Frob6
open LeanVM.Parameters LeanVM.Protocol.Compile
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6.Node2.EV.OpenSlots
variable {c : Ctx} {M : Mem}

def baseWeight (I : Inp) (fp : FrobPhC) := wBatchG (claimGsEV I fp) fp.lam
def finalWeight (I : Inp) (fp : FrobPhC) (l : C0) (k : C1) :=
  PQ2.glueGWNoOod (glueGW (baseWeight I fp) l.1 l.2.1 l.2.2) k.1 k.2.1.lam 13 k.2.2

noncomputable def weightAtOne (cl : Cl) (u : U0) :=
  Whir.wGlueE 13 4 16 75 20 (Whir.wFolds Whir.WtE 5 u.1 (Whir.w₀ cl)) u.2
noncomputable def weightThirteen (cl : Cl) (u : U0) (v : U1) :=
  wGlueNoOodE 13 46 18 (Whir.wFolds Whir.WtE 4 v.1 (weightAtOne cl u)) v.2.lam v.2.ps

def baseAt (M : Mem) (I : Inp) (fp : FrobPhC) (cl : Cl) : Prop :=
  Whir.wokE 17 5 (Whir.w₀ cl) ∧ WAt (ℓ := 5) (fun m => m = M) (Whir.w₀ cl) (baseWeight I fp) ∧
  ev2 M fp.batchVal = cl.2

theorem weightCall (I : Inp) (fp : FrobPhC) (cl : Cl) (l : C0) (k : C1) (u : U0) (v : U1)
    (h : baseAt M I fp cl) (hl : l.1.length = 5) (hk : shaped k)
    (hu : repZero M l u) (hv : repOne M k v) (hw : WsRep M k.2.1.ps k.2.2 14) :
    W13At (fun m => m = M) (weightThirteen cl u v) (finalWeight I fp l k) := by
  have rn : u.1.length = 5 := hu.1.1.length_eq.symm.trans hl
  have sn : v.1.length = 4 := hv.1.length_eq.symm.trans hk.1
  have ha := glueHarW 13 4 16 75 20 5 18 (by decide) (by decide) (Whir.w₀ cl) (fun m => m = M)
    (baseWeight I fp) h.1 h.2.1 l.1 u.1 l.2.1 u.2 l.2.2 rn
  have hb := glueHarWNoOod (nw := 14) (h := 18) (ℓ := 4) (by decide)
    (weightAtOne cl u) _ _ rfl ha k.1 v.1 k.2.1.lam v.2.lam k.2.1.ps v.2.ps k.2.2 sn
  intro C m he
  subst m
  exact hb C M ⟨⟨rfl,hu.1.1,hu.1.2,hu.2⟩,hv.1,hv.2.2.2.2.2.2.1,hv.2.2.2.2.2.1,hw⟩

def finalPos (B : ℕ) (fp : FrobPhC) (ds : Fin 3 → C2) (g : Cell) : BM (List Cell) :=
  posGenB32 (bOf B 2) 17 7 2 17 ds g >>= fun ps =>
    PQ2.kLin 0 0 fp.lam.re fp.lam.re >>= fun _ => pure ps

theorem positionCall (B : ℕ) (fp : FrobPhC) :
    PosB32OK 17 (pq2Pos (kq := 2) (t := 17) 17 7) (finalPos B fp) := by
  intro C m ds g hg
  unfold finalPos
  exact hsA_bind (posGenB32_ok (bOf B 2) 17 7 2 17 (by decide) (by decide) (by decide)
    (by decide) C m ds g hg) fun _ hp => nextStep fun _ => hsA_pure hp

noncomputable def circuitFin (cl : Cl) (u : U0) (v : U1) :=
  pq2FinP 2 6 4 17 2 (weightThirteen cl u v) (samples v) (claim1 cl.2 u v)

theorem concreteLast (I : Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1)
    (ha : I.aL 2 = a2EV) (fp : FrobPhC) (cl : Cl) (l : C0) (k : C1) (u : U0) (v : U1)
    (h : baseAt M I fp cl) (hl : l.1.length = 5) (hk : shaped k)
    (hu : repZero M l u) (hv : repOne M k v) (hw : WsRep M k.2.1.ps k.2.2 14) :
    HsA c M (suffixEV I B gate fp l k) fun _ =>
      RunsO M (lay2EV a2EV) (circuitFin cl u v) (fun y => y = true) := by
  have hwgt := weightCall I fp cl l k u v h hl hk hu hv hw
  unfold suffixEV
  refine nextStep fun _ => ?_
  refine hsA_bind (cell0 l u hl hu cl.2 fp.batchVal h.2.2) fun r hr => ?_
  refine hsA_bind (cell1 k u v hk hv cl.2 r hr) fun s hs => ?_
  refine hsA_bind (pq2FinHar (finalPos B fp) (positionCall B fp) _ _ _ hwgt
    2 6 4 17 2 (by decide) (by decide) (by decide) (by decide) lev2PQ2 32 (I.aL 2)
    (samples v) (sampleCells k) hk.2.1 hk.2.2.2 (claim1 cl.2 u v) s gate c M hg) fun _ hrun => ?_
  refine hsA_pure ?_
  rw [ha] at hrun
  intro pow events he
  obtain ⟨out,hok,hout⟩ := hrun pow events he
  exact ⟨out,hok,hout rfl (sampleRep k v hk hv) hs⟩
end Lvm6.Node2.EV.Row
