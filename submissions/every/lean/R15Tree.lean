-- Actual H19 tree and two signed-child windows. No zero assumptions about spare physical cells.
import R15Read
import TileProjection
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Lvm6.H19
open RecursionFast RecursionFast.Keccak LeanVM.Parameters R13.Packing Lvm6.Node.R14

def logical (p : Stack) : Stack := project 0 forward p

theorem upper_unused (p : Stack) (r s : ℕ) (hr : r < 2 ^ 18)
    (hk : s < 4 ∨ (s < 8 ∧ r < 2 ^ 17)) :
    slot 17 (logical p) r s = slot 17 p r s := by
  change r < 262144 at hr
  have hd : (r + 262144 * s) / 262144 = s := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hr, zero_add]
  have hm : (r + 262144 * s) % 262144 = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have e : forward (r + 262144 * s) = some (r + 262144 * s) := by
    rw [matches_slot_map]
    simp only [slotMap, hd, hm]
    split
    · rfl
    · rw [ite_eq_left (by omega)]
  unfold slot
  change K.lane (logical p (r + 262144 * s)) = _
  rw [logical, project, e]
  rfl

theorem rowIn_eq (p : Stack) (r : ℕ) (hr : r < 2 ^ 18) :
    rowIn 17 (logical p) r = rowIn 17 p r := by
  unfold rowIn
  split
  · refine nodeLanes_congr (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · exact upper_unused p _ _ hr (.inl hj)
    · exact upper_unused p _ _ hr (.inr ⟨by omega, by assumption⟩)
  · exact itemLanes_congr fun j hj ↦ upper_unused p _ _ hr (.inl hj)

theorem rowOut_eq (p : Stack) (r m : ℕ) (hr : r < 2 ^ 18) :
    rowOut 17 (logical p) r m = rowOut 17 p r m := by
  rw [rowOut, rowIn_eq p r hr]; rfl

theorem tree_iff (p : Stack) (h : Digest) : TreeOk (logical p) h ↔ TreeOk p h := by
  constructor
  · intro t
    constructor
    · intro r h1 hr m hm
      have e := t.left r h1 hr m hm
      rwa [upper_unused p _ _ (by omega) (.inl hm), rowOut_eq p _ _ (by omega)] at e
    · intro r hr m hm
      have e := t.right r hr m hm
      rwa [upper_unused p _ _ (by omega) (.inr ⟨by omega, hr⟩), rowOut_eq p _ _ (by omega)] at e
    · intro m hm
      have e := t.root m hm
      rwa [upper_unused p _ _ (by decide) (.inr ⟨by omega, by decide⟩)] at e
  · intro t
    constructor
    · intro r h1 hr m hm
      rw [upper_unused p _ _ (by omega) (.inl hm), rowOut_eq p _ _ (by omega)]
      exact t.left r h1 hr m hm
    · intro r hr m hm
      rw [upper_unused p _ _ (by omega) (.inr ⟨by omega, hr⟩), rowOut_eq p _ _ (by omega)]
      exact t.right r hr m hm
    · intro m hm
      rw [upper_unused p _ _ (by decide) (.inr ⟨by omega, by decide⟩)]
      exact t.root m hm

theorem blocks_eq (p : Stack) : blocksOf (logical p) = blocksOf p := by
  unfold blocksOf
  refine List.ext_getElem (by simp [length_blocksOfAt]) fun i hi hi' ↦ ?_
  rw [getElem_blocksOfAt, getElem_blocksOfAt]
  rw [length_blocksOfAt] at hi
  refine digest_ext_dLane fun j hj ↦ ?_
  rw [dLane_ofWords _ hj, dLane_ofWords _ hj, upper_unused p _ _ (by omega) (.inl hj)]

theorem trace_word (p : Stack) (i : ℕ) (hi : i < 2^17) :
    logical p (streamIdx24 i) = p (9 * H14 + i) := by
  have e : forward (streamIdx24 i) = some (9 * H14 + i) := by
    rw [matches_slot_map]
    have hd : streamIdx24 i / 262144 = 14 := by
      change (i + 262144 * 14) / 262144 = 14
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (show i < 262144 by omega)]
    have hm : streamIdx24 i % 262144 = i := by
      change (i + 262144 * 14) % 262144 = i
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show i < 262144 by omega)]
    simp only [slotMap, hd, hm, H14]
    norm_num
    omega
  rw [logical, project, e]

theorem signature_word (p : Stack) (i : ℕ) (hi : i < 2048) :
    logical p (streamIdx24 (QD.sB + i)) = p (15 * H14 + i) := by
  have e : forward (streamIdx24 (QD.sB + i)) = some (15 * H14 + i) := by
    rw [matches_slot_map]
    have hd : streamIdx24 (QD.sB + i) / 262144 = 14 := by
      change ((131072 + i) + 262144 * 14) / 262144 = 14
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (show (131072 + i) < 262144 by omega)]
    have hm : streamIdx24 (QD.sB + i) % 262144 = (131072 + i) := by
      change ((131072 + i) + 262144 * 14) % 262144 = (131072 + i)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show (131072 + i) < 262144 by omega)]
    simp only [slotMap, hd, hm, H14]
    norm_num
    omega
  rw [logical, project, e]

theorem both_signatures (p : Stack) (t : ℕ) (ht : t < 597) :
    Cert.sigWord24 (logical p) 0 t = Lvm.FK.ofBF64 (p (15*H14+t)) ∧
    Cert.sigWord24 (logical p) 597 t = Lvm.FK.ofBF64 (p (15*H14+597+t)) := by
  simp only [Cert.sigWord24, Nat.add_zero, Nat.add_assoc]
  rw [signature_word p t (by omega), signature_word p (597+t) (by omega)]
  exact ⟨rfl,rfl⟩

#print axioms tree_iff
#print axioms blocks_eq
#print axioms trace_word
#print axioms both_signatures
end Lvm6.H19
