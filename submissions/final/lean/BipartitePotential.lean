import LvmCompileCert
import BipartiteMerkle
import PackedBundle0181Part1
import Lvm6VEq
section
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
end
section
set_option autoImplicit false
namespace Lvm.Bip
open RecursionFast LeanVM.Parameters Lvm.Replay Lvm6.V
open Lvm.FS hiding PS
open LeanVM.Protocol.Compile hiding Proof Bytes Word
def climbNBip (π : ByteArray) (tree ht : Nat) :
    Nat → Nat → Digest → Nat → Nat → (Digest → Nat → OProg Bool) → OProg Bool
  | _, 0, d, _, off, k => k d off
  | level, n + 1, d, q, off, k =>
    if π.size < off + 32 then .ret false else
    let sib := Lvm.FS.dg ((π.extract off (off + 32)).data.toList)
    .query (pathQueryMchg tree (ht - 1 - level) (q / 2) d sib (q % 2)) fun d' =>
      climbNBip π tree ht (level + 1) n d' (q / 2) (off + 32) k
end Lvm.Bip
end
