import G3C24NodeSplit
import Lvm6QAccept

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

namespace Lvm6.Node.T24

open RecursionFast Lvm Lvm.T Lvm6.Q

theorem driverStatic24 :
    sOK (lvOf P17T24) P17T24.levels.length (w06, none) (sched6T24 P17T24) = true ∧ levOK P17T24 = true ∧
      ∀ e ∈ P6T24, e.len ≤ queryCap := by
  have ht : P6T24.all (fun e => decide (e.len ≤ queryCap)) = true := checkedPlan24.2.1.1.1
  exact ⟨by decide +kernel, by decide, fun e he => of_decide_eq_true (List.all_eq_true.mp ht e he)⟩

theorem refs24 : refsOK P6T24 = true := by
  exact checkedPlan24.2.1.1.2.1

theorem planLength24 : P6T24.length ≤ qVlvm := by
  exact checkedPlan24.2.1.1.2.2


end Lvm6.Node.T24
