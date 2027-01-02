import Child76Inputs
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
variable {ctx : Ctx} {M : Mem} {q : Stack} {x : Lvm6.Hdr} {h : Hdr4}
attribute [local irreducible] layLeaf4 layPure4 geo typedAt treeG6 spG6MultiD8 ksLinkG6_2
def Own (M : Mem) : Prop :=
  phiBothE (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
    (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay (ownC44.map (ev2 M)) = ev2 M ownYC44
theorem typed_runs (flag : M.k (pbC+1) = 1) (phi : Own M) (hdr : Inputs M h) (a : Nat) :
    HsA ctx M (typed a gateC) (tyRuns M h a) := by
  have gate : gateC.val M = 1 := by
    change FE.ofK (M.k (pbC+1)) = 1
    rw [flag]; rfl
  rw [typed_eq]
  refine hsA_mono (typedAt_sound layLeaf4 layPure4 h accIn accValue ownC44 ownYC44
    (by decide) (by decide) a gateC gate hdr.right hdr.left hdr.key (acc_words hdr.point hdr.value))
    fun o ht => ?_
  have ht := ht phi
  rw [hdr.point,hdr.value] at ht
  exact ht
theorem reduced (flag : M.k (pbC+1) = 1) (phi : Own M) (hdr : Inputs M h) :
    HsA ctx M reduce (fun p => Reduced M h p.1 p.2) := by
  have gate : gateC.val M = 1 := by
    change FE.ofK (M.k (pbC+1)) = 1
    rw [flag]; rfl
  unfold reduce
  refine hsA_bind (Lvm6.QK.treeHar 18 (by decide) (geo.laneAt itree) gateC ctx M gate) fun t ht => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 _)) fun b hb => ?_
  have eb : ev2 M b = 1 := by simp [ev2,hb]
  refine hsA_bind (spG6MultiD8_har 12 (geo.laneAt isp) gateC gate) fun sp hs => ?_
  refine hsA_bind (ksLinkG6_2_har true (layEnd (spItemsD8 12) (geo.laneAt isp)) b gateC gate eb)
    fun l hl => ?_
  refine hsA_bind (typed_runs flag phi hdr (geo.laneAt ity)) fun ty hy => ?_
  exact hsA_pure ⟨ht,eb,hs,hl,hy⟩
end Trial.Entry.Child76.Refine
