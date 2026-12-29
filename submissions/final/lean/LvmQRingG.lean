import LvmQSumcheckCore
import LvmQRing
import LvmQWhirBase
section
-- New for lvm (WP-11b-QA2, helper H1); `polyEval_sum` adapted from our `LvmPolyLE.polyEval_eq_sum`
-- (leanVM formal `EndToEnd/Complete/Sumcheck.lean` rev 40f877dc), restated on `Lvm.FE`.
set_option autoImplicit false
namespace Lvm.Loop.QRing
open Lvm Lvm.Loop Lvm.Loop.Build
variable {c:Ctx} {M:Mem}
-- adapted from LvmPolyLE.polyEval_eq_sum (leanVM formal Complete/Sumcheck.lean), on Lvm.FE
def phiStage (b f z:Nat):BM Unit:=do
  let p ← getPtr
  let _ ← madL [6,b] (eA (p.e - 64) [1,64]) (eA (p.e - 64) [1,64]) (eA z [])
  let _ ← madL [6] (eA f []) (eA (p.e + 64 * (2 ^ b - 1)) [1]) (eA (p.e - 64) [1])
  pure ()
def phiStages (z:Nat):List (Nat × Nat)→BM Unit
  | [] => pure ()
  | (b,f) :: rest => do
    phiStage b f z
    phiStages z rest
def phiList (ch:Nat):List (Nat × Nat) :=
  [(5,ch),(4,ch + 1),(3,ch + 2),(2,ch + 3),(1,ch + 4),(0,ch + 5)]
def ringTargetG (lb ch z:Nat):BM Nat:=do
  let _ ← loadL [6] ⟨.K,lb,[3]⟩ ⟨.K,lb + 1,[3]⟩ ⟨.K,lb + 2,[3]⟩
  phiStages z (phiList ch)
  let p ← getPtr
  let q ← copy (ec z)
  let _ ← linL [6] (FK.x)⁻¹ 0 (eA (p.e - 64) [1]) (eA q.n [1])
  let t ← lin .E (Build.gpow 63) 0 (ec z) (ec (q.n + 64))
  pure t.n
end Lvm.Loop.QRing
end
set_option autoImplicit false
namespace Lvm.Har
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Loop.QRing Lvm.Q1 DM
def vs (M:Mem) (l:List Cell):List FE:=l.map (Cell.val M)
def loadAt:List Nat→BM (List Cell)
  | [] => pure []
  | q :: qs => do
    let c ← loadE (kc q) (kc (q + 1)) (kc (q + 2))
    let cs ← loadAt qs
    pure (c :: cs)
variable {c:Ctx} {M:Mem}
def ringLanes (q:Nat):List Nat:=(List.range ringStages).map fun i => q + 9 * i
structure RingOut where
  cs:List Cell
  target:Cell
def ringG (q lb z:Nat):BM RingOut:=do
  let p ← getPtr
  let _ ← loadAt (ringLanes q)
  let cb ← coeffs p.e z
  let t ← ringTargetG lb p.e z
  pure ⟨(List.range kBits).map fun k => ec (cb + k),ec t⟩
end Lvm.Har
