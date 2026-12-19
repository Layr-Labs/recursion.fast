import Subfield32Low0
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
namespace Lvm6.Subfield32
open LeanVM.Parameters
theorem gen_fixed : Lvm.FK.frob 32 (coord 1) = coord 1 := by
  rw [Lvm.FK.eq_iff_toNat, Lvm.FK.frob_toNat]
  exact (genTrace 32 (by decide)).trans (by decide : genSquares[32]! = (coord 1).val.toNat)

theorem gen_low : Lvm.FK.toBF64 (coord 1) ∈ low := by
  rw [low, RingHom.mem_eqLocusField, iterateFrobenius_def, RingHom.id_apply]
  exact (Lvm.FK.toBF64_npow (coord 1) (2^32)).symm.trans
    (congrArg Lvm.FK.toBF64 ((Lvm.FK.frob_eq_pow 32 (coord 1)).symm.trans gen_fixed))

theorem coord_recur : ∀ i : Fin 31,
    Lvm.FK.mulN (coord i.val).val.toNat (coord 1).val.toNat = (coord (i.val+1)).val.toNat := by decide
theorem coord_low (i : Nat) (hi : i < 32) : Lvm.FK.toBF64 (coord i) ∈ low := by
  induction i with
  | zero => exact low.one_mem
  | succ i ih =>
    have e : coord (i+1) = coord i * coord 1 := by
      rw [Lvm.FK.eq_iff_toNat, Lvm.FK.mul_toNat]
      exact (coord_recur ⟨i, by omega⟩).symm
    rw [e, Lvm.FK.toBF64_mul]
    exact low.mul_mem (ih (by omega)) gen_low


end Lvm6.Subfield32
