import Lvm6VPhiDiag

set_option maxRecDepth 25000

namespace Lvm6.V

def diagGroup3 : DiagGroup := ⟨3, #[]⟩

def diagGroup4 : DiagGroup := ⟨4, #[]⟩

def diagGroup5 : DiagGroup := ⟨5, #[]⟩

def diagGroups6 : List DiagGroup := [diagGroup3,diagGroup4,diagGroup5]

/-- The diagonal groups have at most 20 variables in their middle block (moved here from `Lvm6VPhiP6`, removed in the
swap, in Δ6: it is a fact about the groups, not the tables). -/
theorem diagGroups6_bounds (g : DiagGroup) (h : g ∈ diagGroups6) : g.log ≤ 20 := by
  simp only [diagGroups6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

end Lvm6.V
