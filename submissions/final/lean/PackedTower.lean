import PackedAddress
import PackedDual
import PackedBridge
import Lvm6TowerBridge

namespace Packed674
open LeanVM.Parameters Lvm Lvm.E2V Lvm6.Ring Lvm6.Ring32 Lvm6.Tower32

noncomputable section

def sigma : E2 ≃+* E2 where
  toFun := frobE2 32
  invFun := invFrobE2 32
  left_inv := invFrobE2_frobE2 32
  right_inv := frobE2_invFrobE2 32
  map_mul' := frobE2_mul 32
  map_add' := frobE2_add 32

theorem sigma_sq (x : E2) : sigma (sigma x) = frobE2 64 x := by
  change (x ^ 2 ^ 32) ^ 2 ^ 32 = _
  rw [← pow_mul, ← pow_add]
  rfl

theorem sigma_four (x : E2) : sigma (sigma (sigma (sigma x))) = x := by
  rw [sigma_sq, sigma_sq, frobE2, frobE2, ← pow_mul, ← pow_add]
  exact frobE2_128 x

theorem sigma_K (x : K) : sigma (sigma (ofK2 x)) = ofK2 x := by
  rw [sigma_sq, frobE2, ← map_pow]
  have h := FiniteField.pow_card x
  rw [BF64.card_bf64] at h
  rw [h]

theorem sigma_low {x : K} (h : x ∈ Lvm6.Subfield32.low) : sigma (ofK2 x) = ofK2 x := by
  change ofK2 x ^ 2 ^ 32 = _
  rw [← map_pow, (mem_low_iff x).mp h]

theorem sigma_g : ofK2 g ≠ sigma (ofK2 g) := by
  intro h
  apply g_not_mem_low
  rw [mem_low_iff]
  apply (algebraMap K E2).injective
  rw [map_pow]
  exact h.symm

def Y := FE2.toE2 ⟨0,1⟩

set_option maxHeartbeats 4000000 in
theorem sigma_Y : Y ≠ sigma (sigma Y) := by
  rw [sigma_sq, Y, ← toE2_frobFE2]
  intro h
  have he := FE2.toE2_injective h
  revert he
  decide +kernel

abbrev Idx := Fin 524288
abbrev Addr := Fin 2097152

def powers {F : Type} [Field F] (s : F ≃+* F) : Fin 4 → F ≃+* F :=
  ![RingEquiv.refl _, s, s.trans s, (s.trans s).trans s]

abbrev twists := powers sigma

def dual : Fin 4 → E2 :=
  let t := sigma.trans sigma
  ![low sigma (ofK2 g) * low t Y, high sigma (ofK2 g) * low t Y,
    low sigma (ofK2 g) * high t Y, high sigma (ofK2 g) * high t Y]

def pack (q : Addr → K) (j : Idx) : E2 :=
  let a := fun k => ofK2 (q (address (j,k)))
  a 0 + ofK2 g * a 1 + Y * (a 2 + ofK2 g * a 3)

private theorem twists_sum {F : Type} [Field F] (s : F ≃+* F) (x : F) : (∑ k, powers s k x) = tr₄ s x := by
  rw [Fin.sum_univ_four]
  rfl

private theorem recover (a : Fin 4 → E2) (ha : ∀ i, sigma (a i) = a i) (i : Fin 4) :
    a i = tr₄ sigma (dual i * (a 0 + ofK2 g * a 1 + Y * (a 2 + ofK2 g * a 3))) := by
  have ht := tower_reconstruction sigma (ofK2 g) Y (a 0) (a 1) (a 2) (a 3)
    (sigma_K g) (sigma_four Y) sigma_g sigma_Y (ha 0) (ha 1) (ha 2) (ha 3)
  fin_cases i
  · exact ht.1.symm
  · exact ht.2.1.symm
  · exact ht.2.2.1.symm
  · exact ht.2.2.2.symm

theorem unpack (q : Addr → K) (hq : ∀ i, q i ∈ Lvm6.Subfield32.low) (j : Idx) (i : Fin 4) :
    ofK2 (q (address (j,i))) = ∑ k, twists k (dual i * pack q j) := by
  rw [twists, twists_sum]
  exact recover (fun k => ofK2 (q (address (j,k)))) (fun _ => sigma_low (hq _)) i

def column (w : Addr → E2) (j : Idx) (k : Fin 4) : E2 :=
  ∑ i, (twists k).symm (w (address (j,i))) * dual i

theorem packed_functional (q : Addr → K) (hq : ∀ i, q i ∈ Lvm6.Subfield32.low)
    (w : Addr → E2) :
    (∑ i, w i * ofK2 (q i)) = ∑ k, twists k (∑ j, column w j k * pack q j) := by
  rw [address_sum]
  exact packed_claim twists dual (pack q) (fun j i => w (address (j,i)))
    (fun j i => ofK2 (q (address (j,i)))) (unpack q hq)

end
end Packed674
