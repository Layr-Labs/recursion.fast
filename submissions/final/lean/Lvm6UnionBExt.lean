import Lvm6XBOut
set_option autoImplicit false
namespace Lvm6.XB
open RecursionFast Lvm.X Lvm.Nb
open Lvm Lvm.T Lvm.FS
open Lvm6.X
open scoped NNReal
def pzB:ℕ:=71784
def mem6B:ℕ:=17179869184
def fuel6B (t:ℕ):ℕ:=281474976710656 + 8192 * t
noncomputable def declared6B:Declared where
  ε:=(1:ℝ≥0) / 340282366920938463463374607431768211456
  δ:=(0:ℝ≥0) / 1
  qV:=qVlvm
  fuel t:=281474976710656 + 8192 * t
def submissionOfB (VS:SProg) (EX:Digest→Proof→Log→Option Wit) (extX:XProg):Submission :=
  { submissionOf VS EX extX with fuel:=fuel6B }
structure DecOkB (decB:XIR):Prop where
  wf:WF decB
  safe : ∀ c (π:Proof) (L:Log),π.size=pzB→(∀ e∈L,e.1.size < 2 ^ 64) →
    (extractorInput c π L).length≤2 ^ 64 →
    Safe (extractorInput c π L).toArray (extractorInput c π L).length decB
  cost : ∀ t,cost decB t≤2 ^ 48 - 2 ^ 35 + 8000 * t
  outs : ∀ t,outs decB t≤outCap
def decBOf (frontB descB:XIR):XIR := .seq frontB (.seq descB nodeOutIRB)
end Lvm6.XB
