import LvmQWhirBatch
import LvmQSumcheckCore
import LvmQSigHdr
section
set_option autoImplicit false
namespace Lvm.QAcc
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1
variable {c:Ctx} {M:Mem}
def ldE (q:Nat):BM Cell:=loadE (kc q) (kc (q + 1)) (kc (q + 2))
def ldEs (qs:List Nat):BM (List Cell):=seqAll (qs.map ldE)
def ldEsB (qs:List Nat):BM Nat:=do
  let p ← getPtr
  let _ ← ldEs qs
  pure p.e
def consts (x:Nat):BM (Cell × Cell):=do
  let z ← const .E 0 (kc x)
  let o ← const .E 1 (kc x)
  pure (z,o)
def macChain:List (Cell × Cell)→Cell→BM Cell
  | [],acc => pure acc
  | ab :: l,acc => do
    let acc' ← mulAdd .E ab.1 ab.2 acc
    macChain l acc'
def horner:List Cell→Cell→Cell→BM Cell
  | [],_,z => pure z
  | c₀ :: cs,t,z => do
    let r ← horner cs t z
    mulAdd .E r t c₀
def linePt (a b t:Cell):BM Cell:=do
  let s ← add a b
  mulAdd .E t s a
def linePts (ab:List (Cell × Cell)) (t:Cell):BM (List Cell) :=
  seqAll (ab.map fun x => linePt x.1 x.2 t)
def assertEqE (a b g:Cell):BM Unit:=assertEq a b g
theorem assertEqE_spec {a b g:Cell} {p:Ptr} (h:Ok c M (assertEqE a b g) p) (hg:g.val M=1) :
    a.val M=b.val M:=by
  obtain ⟨h1,h2⟩:=h
  simp only [assertEqE,assertEq,bind_apply] at h1 h2
  rw [segsHold_append] at h1
  rw [segsAssert_append] at h2
  have hs:=lin_spec h1.1
  have ha:=assert0_spec h2.2
  simp only [add] at hs ha
  rw [hg,one_mul] at ha
  have:(lin (jn a.ty b.ty) 1 0 a b p).1.val M=0:=ha
  rw [hs,ofK_one,ofK_zero,one_mul,add_zero] at this
  exact (CharTwo.add_eq_zero (R:=FE)).mp this
def assertEqs (ab:List (Cell × Cell)) (g:Cell):BM (List Unit) :=
  seqAll (ab.map fun x => assertEqE x.1 x.2 g)
end Lvm.QAcc
end
set_option autoImplicit false
namespace Lvm.QAcc
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1
variable {c:Ctx} {M:Mem}
def eqDot (al:Nat→Cell) (la dk:Nat) (z one:Cell) (xs:List Cell):BM Cell:=do
  let eL ← eqTab al z one false la
  let eH ← eqTab (fun i => al (la + i)) z one false (dk - la)
  let accs ← forN ((xs.length + 2 ^ la - 1) / 2 ^ la) fun h =>
    macChain ((List.range (2 ^ la)).map fun l => (ec (eL + l),xs.getD (h * 2 ^ la + l) z)) z
  macChain ((List.range ((xs.length + 2 ^ la - 1) / 2 ^ la)).map fun h =>
    (ec (eH + h),accs.getD h default)) z
def qyown (kb la dk:Nat) (z one:Cell) (fx:List Cell):BM Cell :=
  eqDot (fun i => ec (kb + i)) la dk z one fx
def pubLaneC (hd vkc i:Nat):Cell:=if 1≤ i∧i < 5 then kc (vkc + (i - 1)) else kc (hd + i)
def qpub (al:Nat→Cell) (z one:Cell) (τp hd vkc nL:Nat):BM Cell :=
  eqDot al (τp / 2) τp z one ((List.range nL).map (pubLaneC hd vkc))
end Lvm.QAcc
