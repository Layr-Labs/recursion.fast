import Lvm6XIndChain
import Subfield32Good
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open Lvm6.FocusWire (fillIRBC fillTabBC)
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev)

open scoped ENNReal

def RepAt (M : Mem) (L : LevelX) (d n : ℕ) {m : ℕ} (U : Tup E2 m) : Prop :=
  ∃ Tc : Lvm6.Subfield32.X.CT E2 m, Lvm6.Subfield32.X.RepT d Tc U ∧ ColsRepN d n (fun q x ↦ rdK M (L.colB + L.str * q + x)) Tc

section Steps

variable {WI : WtIface E2} {I' : ChalIface E2} {εmax : ℝ≥0∞}

end Steps

end Lvm6.Subfield32.X
