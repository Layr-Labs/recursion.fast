import PackedBundle0124
-- Log uniqueness and separation for the packed compiler.
import BipartiteMerkle
import Lvm6WhirST

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Lvm.Bip

open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme

theorem nodup_snd_of_not_fullBad {L : Log} (hb : ¬ FullBad L) : (L.map Prod.snd).Nodup := by
  by_contra h; exact hb (Or.inr (Or.inl h))

theorem not_inWins_of_not_fullBad {L : Log} (hb : ¬ FullBad L) {i j : ℕ} (hij : i ≤ j)
    {e e' : ByteArray × Digest} (hi : L[i]? = some e) (hj : L[j]? = some e') :
    ¬ InWins e'.2 e.1 := by
  intro hw
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact hb (Or.inr (Or.inr ⟨i, j, hij, hj', hw⟩))

end Lvm.Bip
