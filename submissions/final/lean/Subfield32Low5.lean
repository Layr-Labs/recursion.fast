import Subfield32Low4
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
namespace Lvm6.Subfield32
open LeanVM.Parameters
theorem boolean_encK_mem {κ R : Nat} (hin : κ+R ≤ 32) (g : (Fin κ → Bool) → Bool)
    (v : Fin (2^(κ+R))) : Whir.encK κ R (fun u => if g u then 1 else 0) v ∈ low :=
  encK_mem hin _ (fun u => by split <;> simp) v


end Lvm6.Subfield32
