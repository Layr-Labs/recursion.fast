import EVPhysicalLast
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1200000
namespace Lvm6.Node2.EV.Row
open Lvm6.Node.Split Lvm6.PQ2Params17 Lvm6.K.RideP.EV Lvm6.Node.Dep
open Multiproof.SmallCaps2 (vS2)
open Lvm6.Whir.PQ.TermP1 (whirPPQ2)
open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters
open Multiproof.SmallCaps
set_option hygiene false in
local notation "τW" => decode6 P6 ws
set_option hygiene false in
local notation "πW" => reassemble6 P6 (decode6 P6 ws)
open Lvm6.Node2.EV.OpenSlots Lvm6.QC.Frob6 Lvm6.QC
variable {c : Ctx} {M : Mem}

/-- Unchanged suffix of ccGIEV, including the framing and both claim glues. -/
def suffixEV (I : Inp) (B : ℕ) (gate : Cell) (fp : FrobPhC) (l0 : C0) (l1 : C1) : BM Unit :=
  (Lvm6.QC.PQ2.kLin 0 0 fp.lam.re fp.lam.re >>= fun _ ↦ pure ()) >>= fun _ ↦
  claimGlueG fp.batchVal l0.1 l0.2.1 >>= fun s1 ↦
  Lvm6.QC.PQ2.claimGlueNoOodG s1 l1.1 l1.2.1.lam l1.2.1.c >>= fun s2 ↦
  let w0 := wBatchG (claimGsEV I fp) fp.lam
  let w1 := glueGW w0 l0.1 l0.2.1 l0.2.2
  let w2 := Lvm6.QC.PQ2.glueGWNoOod w1 l1.1 l1.2.1.lam 13 l1.2.2
  let smpC : Lvm6.QC.PQ2.PQ2SmpC := ⟨l1.2.1.xi, l1.2.1.alpha, l1.2.1.v⟩
  let posG (ds : Fin 3 → C2) (g : Cell) : BM (List Cell) :=
    Lvm6.QC.PQ2.posGenB32 (bOf B 2) 17 7 2 17 ds g >>= fun ps ↦
    Lvm6.QC.PQ2.kLin 0 0 fp.lam.re fp.lam.re >>= fun _ ↦ pure ps
  Lvm6.QC.PQ2.pq2FinGen posG w2 lev2PQ2 32 (I.aL 2) smpC s2 gate >>= fun _ ↦
  pure ()

/-- Keep the specific prefix and both level outputs under their binders when proving the suffix. -/
theorem underLevels (I : Inp) (vT vS : C2) (B : ℕ) (gate : Cell) (hg : gate.val M = 1)
    (hp : I.aL 0 = a0EV) (hq : I.aL 1 = a1EV)
    {F : FrobPhC → Prop} {Q : Unit → Prop}
    (hfp : HsA c M (frobPhaseGen P17.gRing vT vS I.vs I.aRing gate) F)
    (finish : ∀ fp, F fp → ∀ l k, zeroOK M l → level1Rep M a1EV k →
       HsA c M (suffixEV I B gate fp l k) Q) :
    HsA c M (ccGIEV I vT vS B gate) Q := by
  refine withCCSample I vT vS B gate hg fun hs => ?_
  unfold ccGIEV
  refine hsA_bind hfp fun fp hf => ?_
  refine hsA_bind (zeroCall I B gate hg hp) fun l hl => ?_
  refine hsA_bind (oneCall I B gate hg hq hs) fun k hk => ?_
  exact finish fp hf l k hl hk

abbrev Cl := (List E2 → E2) × E2
def beforeLast (M : Mem) (pre : Cl → Prop) (l : C0) (k : C1) : Prop :=
  ∀ cl, pre cl → lastOK M l k cl

theorem runsUsingSuffix (I : Inp) (vT vS : C2) (B : ℕ) (gate : Cell) (hg : gate.val M = 1)
    (hp : I.aL 0 = a0EV) (hq : I.aL 1 = a1EV)
    {F : FrobPhC → Prop} {pre : Cl → Prop}
    (hfp : HsA c M (frobPhaseGen P17.gRing vT vS I.vs I.aRing gate) F)
    (finish : ∀ fp, F fp → ∀ l k, zeroOK M l → level1Rep M a1EV k →
       HsA c M (suffixEV I B gate fp l k) fun _ => beforeLast M pre l k) :
    HsA c M (ccGIEV I vT vS B gate) fun _ =>
       ∀ cl, pre cl → QC.RunsO M layOEV (whirPPQ2 cl) (fun y => y = true) := by
  refine underLevels I vT vS B gate hg hp hq hfp fun fp hf l k hl hk => ?_
  intro p holds asserts cl hcl
  exact openingFromLast cl l k hl hk (finish fp hf l k hl hk p holds asserts cl hcl)

end Lvm6.Node2.EV.Row
