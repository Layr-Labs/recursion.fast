import Subfield32Low3

section ScopeSubfield32Low4

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
namespace Lvm6.Subfield32
open LeanVM.Parameters
theorem encK_mem {κ R : Nat} (hin : κ+R ≤ 32) (g : (Fin κ → Bool) → K)
    (hg : ∀ u, g u ∈ low) (v : Fin (2^(κ+R))) : Whir.encK κ R g v ∈ low := by
  unfold Whir.encK
  refine low.sum_mem fun u _ => low.mul_mem (hg u) ?_
  rw [Whir.novelAt_bitsToNat (by omega)]
  refine low.prod_mem fun j _ => ?_
  split
  · apply normVanishingAt_mem (by omega)
    exact point_mem (lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hin))
  · exact low.one_mem


end Lvm6.Subfield32

end ScopeSubfield32Low4

section ScopeSubfield32Low5

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
namespace Lvm6.Subfield32
open LeanVM.Parameters
theorem boolean_encK_mem {κ R : Nat} (hin : κ+R ≤ 32) (g : (Fin κ → Bool) → Bool)
    (v : Fin (2^(κ+R))) : Whir.encK κ R (fun u => if g u then 1 else 0) v ∈ low :=
  encK_mem hin _ (fun u => by split <;> simp) v


end Lvm6.Subfield32

end ScopeSubfield32Low5
