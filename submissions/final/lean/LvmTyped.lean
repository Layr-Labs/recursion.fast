import LvmTypedLHolds
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop
def ReaddOk (Q:Program) (M:Mem):Prop :=
  ∀ i∈Q.insts,∀ lo m,i.row.op = .readd lo m→Q.RowDef M i
def NoE2 (Q:Program):Prop := ∀ i∈Q.insts,∀ f h,i.row.op ≠ .e2 f h
theorem auxRow_of_wiring (Q:Program) (lay:Lay) (z:ℕ→FK) (hlay:lay.Ok Q) (hone:z lay.one=1)
    (h:WiringRel Q lay z) {k r j:ℕ} (hk:k < lay.aux.length) (hj:j < 2 ^ (lay.aux.getD k default).l)
    (hr:r < (lay.aux.getD k default).rows.length) :
    ARowHolds lay z j ((lay.aux.getD k default).rows.getD r default) :=
  lh_auxRow Q lay z hlay hone h hk hj hr
end Lvm.Typed
