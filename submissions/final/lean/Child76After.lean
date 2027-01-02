import Child76Glue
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
private theorem draws_eq : DynamicMatrix.Child.geometry.drawsIn 1 2 = geo.drawsIn 1 2 := plan_geometry.2.2.2
theorem suffix_eq (a b : Array Nat) (t : TreeOutC) (o : PureOutE) (z one : C2) (rp : RingPhC) :
    afterRing a b t o z one rp =
      suffixProgram (positions Auth.first a) (positions Auth.second b) rp.val
        (Terminal.initialWeight t o z one rp) := by
  simp only [afterRing,Trial.batch,suffixProgram,openingProgram]
  rw [draws_eq]
  rfl
end Trial.Entry.Child76.Refine
