import PackedBundle0037
import LvmDecideBase
import PackedBundle0090Part1
import LvmXLayout
section ScopeLvmDecideM3Real
set_option autoImplicit false
namespace Lvm.M3
open Lvm DM
structure FixCol where
  tab : Nat
  τ : Nat
  col : Nat
  ev : List FE → FE
def fixColsR (tabs : List Tab) (pubTab : Nat) : List FixCol :=
  tabs.zipIdx.flatMap fun (t, j) =>
    t.cols.zipIdx.filterMap fun (c, i) => match c with
      | .com _ _ => none
      | .fix _ e => if j == pubTab && i == 0 then none else some ⟨j, t.τ, i, e⟩
def fixValsR (tabs : List Tab) (pubTab : Nat) (p : List FE) : List FE :=
  (fixColsR tabs pubTab).map fun c => c.ev (p.take c.τ)
def sumcheckTabs (tabs : List Tab) : List Tab :=
  tabs.filter fun t => !t.cons.isEmpty || !t.reads.isEmpty || !t.seeds.isEmpty
def pushLeavesR (tabs : List Tab) : Nat :=
  ((sumcheckTabs tabs).map fun t => (t.reads.length + t.seeds.length) * 2 ^ t.τ).sum
end Lvm.M3
end ScopeLvmDecideM3Real
