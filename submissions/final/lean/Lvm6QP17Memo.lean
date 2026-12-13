import Lvm6P17MemoS
import Lvm6QP17
import Lvm6QFormat
import Lvm6AsmProg

-- l59 derives the Q plan directly from P17. Downstream proofs use the same equality.
set_option autoImplicit false

namespace Lvm6

open Q

noncomputable def planP17 : List PE6 :=
  planOf P17

theorem planOf_P17_eq : planOf P17 = planP17 := rfl

end Lvm6

namespace Lvm6.Q

/-- **CA's walk and WP-S's counts agree at `P17`**, and every query fits `queryCap`. -/
theorem planOf_P17 :
    walkOK (lvOf Lvm6.P17) (itsOf Lvm6.P17) = true ∧ refsOK (planOf Lvm6.P17) = true ∧
      (planOf Lvm6.P17).length = qSOf P17 ∧
      bodyBytes (walk (lvOf Lvm6.P17) w06 (itsOf Lvm6.P17)).1 = bodyLen P17 ∧
      (planOf Lvm6.P17).all (fun e => decide (e.len ≤ RecursionFast.queryCap)) = true := by
  have hw : (walk (lvOf Lvm6.P17) w06 (itsOf Lvm6.P17)).1 = planP17.drop 2 := by
    rw [← planOf_P17_eq]
    rfl
  have hb : bodyLen P17 = 247344 := by
    have h1 : Lvm6.hdrLen P17 + bodyLen P17 = 248168 := piLen_P17
    have h2 : Lvm6.hdrLen P17 = 824 := seedLen_P17.2
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show walkOK (lvOf Lvm6.P17) (itsOf Lvm6.P17) = true
    unfold itsOf
    rw [sched6_P17_eq]
    decide +kernel
  · show refsOK (planOf Lvm6.P17) = true
    rw [planOf_P17_eq]
    decide +kernel
  · show (planOf Lvm6.P17).length = qSOf P17
    rw [planOf_P17_eq, qS_P17]
    decide +kernel
  · show bodyBytes (walk (lvOf Lvm6.P17) w06 (itsOf Lvm6.P17)).1 = bodyLen P17
    rw [hw, hb]
    decide +kernel
  · show (planOf Lvm6.P17).all (fun e => decide (e.len ≤ RecursionFast.queryCap)) = true
    rw [planOf_P17_eq]
    decide +kernel

end Lvm6.Q
