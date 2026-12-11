import SmallCapsReadRows
import SmallCapsMachineFacts
import SmallCapsFrontSem

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (denseBase)

theorem fillTab_memo :
    fillTab = reqs.flatMap (fun r => cpOf (fillSources.getD (r.1-3684) default) r.2) := by
  unfold fillTab
  rw [flatMap_getD_drop srcsD default 3684 cpOf reqs reqs_ge, fillSources_eq]

def fillWordOk (e : Bool × Nat × Nat) : Bool :=
  e.1 || (decide (5 ≤ e.2.1) && decide (allowedMsg (8*(e.2.1-5),8)))

def sourceKept : Src → Bool
  | .rd off 16 => decide (allowedMsg (8*(off/8),8) ∧ allowedMsg (8*(off/8+1),8))
  | _ => true

theorem fillSources_checked : fillSources.all sourceKept = true := by decide +kernel

attribute [local irreducible] fillSources reqs fillTab

end Multiproof.SmallCaps
