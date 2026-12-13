import DPackBWeight

namespace Lvm6.Subfield32.Deployed.PackB
open Lvm6.Whir
open Lvm6.Subfield32.Deployed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner Polynomial Finset

noncomputable def Vbar (Φ : List E2 → E2) (x : List E2) : E2 := conjE (V Φ (x.map conjE))

theorem bl_conj {n : ℕ} (u : Fin n → Bool) : (Lvm6.Subfield32.Deployed.bl u).map conjE = Lvm6.Subfield32.Deployed.bl u := by
  simp [Lvm6.Subfield32.Deployed.bl, List.map_ofFn, Function.comp_def, apply_ite]

theorem local_adjoint (Φ : List E2 → E2) (x : List E2) (g f : K) :
    let p := algebraMap K E2 g + Y * algebraMap K E2 f
    Φ (0::x) * algebraMap K E2 f + Φ (1::x) * algebraMap K E2 g =
      U Φ x * p + conjE (conjE (V Φ x) * p) := by
  dsimp only
  rw [map_mul, conj_invol, map_add, map_mul, conj_base, conj_base]
  unfold V U
  have hδ : Y - conjE Y ≠ 0 := delta_ne
  dsimp only [δ]
  field_simp [hδ]
  ring

theorem den_parts {κ m : ℕ} (hk : κ ≤ 64) (Φ : List E2 → E2) (P : Tup E2 m) :
    Lvm6.Subfield32.Deployed.denE κ Φ (unpack P) = Lvm6.Subfield32.Deployed.denE κ (U Φ) P + conjE (Lvm6.Subfield32.Deployed.denE κ (Vbar Φ) P) := by
  rw [unpack, Lvm6.Subfield32.Deployed.denE_join]
  change _ = (∑ u : Fin m → Bool, ∑ c : Fin κ → Bool, U Φ (Lvm6.Subfield32.Deployed.bl u ++ Lvm6.Subfield32.Deployed.bl c) * Lvm6.Subfield32.Deployed.lowMsgF κ (P u) c) +
    conjE (∑ u : Fin m → Bool, ∑ c : Fin κ → Bool, Vbar Φ (Lvm6.Subfield32.Deployed.bl u ++ Lvm6.Subfield32.Deployed.bl c) * Lvm6.Subfield32.Deployed.lowMsgF κ (P u) c)
  rw [map_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Lvm6.Subfield32.Deployed.lowMsgF_map hk,Lvm6.Subfield32.Deployed.lowMsgF_map hk]
  conv_rhs => rw [low_parts (P u) hk c]
  simpa only [Vbar, List.map_append, bl_conj] using
    local_adjoint Φ (Lvm6.Subfield32.Deployed.bl u ++ Lvm6.Subfield32.Deployed.bl c) (Lvm6.Subfield32.Deployed.lowMsgF κ (rePoly (P u)) c) (Lvm6.Subfield32.Deployed.lowMsgF κ (Lvm6.Subfield32.Deployed.imPoly (P u)) c)

theorem den_mix {κ m : ℕ} (Φ : List E2 → E2) (ρ : E2) (P : Tup E2 m) :
    Lvm6.Subfield32.Deployed.denE κ (packedWeight Φ ρ) P = Lvm6.Subfield32.Deployed.denE κ (U Φ) P + ρ*Lvm6.Subfield32.Deployed.denE κ (Vbar Φ) P := by
  simp only [Lvm6.Subfield32.Deployed.denE,LinearMap.coe_mk,AddHom.coe_mk,packedWeight,Vbar,add_mul,
    mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem rejected_except_one {m κ : ℕ} (hk : κ ≤ 64) (P : Tup E2 m) (Φ : List E2 → E2)
    (c t r s : E2) (hne : r ≠ s)
    (hr : Lvm6.Subfield32.Deployed.denE κ (packedWeight Φ r) P = c-conjE t+r*t)
    (hs : Lvm6.Subfield32.Deployed.denE κ (packedWeight Φ s) P = c-conjE t+s*t) :
    Lvm6.Subfield32.Deployed.denE κ Φ (unpack P) = c := by
  rw [den_mix] at hr hs
  rw [den_parts hk]
  have hz : (r-s)*(Lvm6.Subfield32.Deployed.denE κ (Vbar Φ) P-t)=0 := by linear_combination hr-hs
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne))
  rw [ht] at hr ⊢
  linear_combination hr

end Lvm6.Subfield32.Deployed.PackB
