import GuardRead76Rows
import DynamicMatrix76Specialize
namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Node.Asm
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
def readCheck (ly : Lay) : Bool :=
  ReadGuard.distinct &&
    readdChk6F (ReadGuard.inst ly (program blank nK 0 (assemble nK 0 codeT)))
attribute [local irreducible] codeT child readdChk6F
theorem readCheck_ok (ly : Lay) (ok : readCheck ly = true)
    (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) :
    readdChk6F (Child76.instance76 a b ly) = true := by
  have eq := code_ok a b ha hb
  rw [run_assemble] at eq
  rw [readCheck,Bool.and_eq_true] at ok
  change readdChk6F (ReadGuard.inst ly (child a b)) = true
  rw [← eq,ReadGuard.readd_eq _ ok.1]
  exact ok.2
end Trial.Entry.DynamicMatrix.Child.Shape
