import Lvm6XGlueRep
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open Polynomial Finset LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Whir Lvm.X

theorem rep_sum_novelF {m d : ℕ} {Tc : Lvm6.Subfield32.X.CT E2 m} {T : Tup E2 m} (hR : Lvm6.Subfield32.X.RepT d Tc T) (u : Fin m → Bool)
    (hd : d + 1 ≤ 2 ^ 64) :
    T u = ∑ x ∈ range (d + 1), C (Tc u x) * Lvm6.Subfield32.Deployed.novelF x := by
  have hR' : ∀ u, T u = ∑ x : Fin (d + 1), C (Tc u x) * (Lvm.Nb.novM Lvm6.Subfield32.point x : E2[X]) := hR
  rw [hR' u, Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ C (Tc u x) * (Lvm.Nb.novM Lvm6.Subfield32.point x : E2[X])) (d + 1)]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [Lvm6.Subfield32.X.novM_eq_novelF (F := E2) (lt_of_lt_of_le (mem_range.1 hx) hd)]

theorem lowMsg_rep {m κ' ℓ' : ℕ} {Tc : Lvm6.Subfield32.X.CT E2 m} {U : Tup E2 m} (hκ : κ' < 64) (hℓ : ℓ' ≤ 2 ^ κ')
    (hR : Lvm6.Subfield32.X.RepT (2 ^ κ' - 1 + ℓ') Tc U) (u : Fin m → Bool) (v : Fin κ' → Bool) :
    Lvm6.Subfield32.Deployed.lowMsgF κ' (U u) v = Tc u (bitsToNat v) := by
  have h1 : 1 ≤ 2 ^ κ' := Nat.one_le_two_pow
  have h64 : 2 ^ κ' + ℓ' ≤ 2 ^ 64 := by
    have : 2 ^ κ' ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : (2 : ℕ) ^ 64 = 2 * 2 ^ 63 := by norm_num
    omega
  rw [Lvm6.Subfield32.X.rep_sum_novelF hR u (by omega), show 2 ^ κ' - 1 + ℓ' + 1 = 2 ^ κ' + ℓ' by omega,
    Lvm6.Subfield32.X.lowMsgF_sum_novelF hκ hℓ]

theorem msgPolyF_eq_sum (κ : ℕ) (c : ℕ → E2) :
    Lvm6.Subfield32.Deployed.msgPolyF κ (fun v ↦ c (bitsToNat v)) = ∑ x ∈ range (2 ^ κ), C (c x) * Lvm6.Subfield32.Deployed.novelF x := by
  show ∑ v, c (bitsToNat v) • Lvm6.Subfield32.Deployed.novelF (bitsToNat v) = _
  rw [← Fin.sum_univ_eq_sum_range (fun x ↦ C (c x) * (Lvm6.Subfield32.Deployed.novelF x : E2[X])),
    ← (bitsEquiv κ).sum_comp]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [bitsEquiv_val, Polynomial.smul_eq_C_mul]

theorem highF_eq_sum {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : ℓ ≤ 2 ^ κ) (c : ℕ → E2) :
    Lvm6.Subfield32.Deployed.highF κ ℓ (List.ofFn fun s : Fin ℓ ↦ c (2 ^ κ + s)) =
      ∑ s ∈ range ℓ, C (c (2 ^ κ + s)) * Lvm6.Subfield32.Deployed.novelF (2 ^ κ + s) := by
  rw [Lvm6.Subfield32.Deployed.highF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.1 hs
  have e : (List.ofFn fun s : Fin ℓ ↦ c (2 ^ κ + s)).getD s 0 = c (2 ^ κ + s) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hs'), List.getElem_ofFn]
  rw [e, Lvm6.Subfield32.Deployed.novelF, Lvm6.Subfield32.Deployed.novelF, Lvm6.Subfield32.X.novel_two_pow_add hκ (by omega), Polynomial.map_mul, Lvm6.Subfield32.Deployed.vanNF]
  ring

theorem highF_take (κ ℓ : ℕ) (hi : List E2) :
    Lvm6.Subfield32.Deployed.highF κ ℓ hi = Lvm6.Subfield32.Deployed.highF κ ℓ (List.ofFn fun s : Fin ℓ ↦ hi.getD s 0) := by
  unfold Lvm6.Subfield32.Deployed.highF
  refine congrArg (Lvm6.Subfield32.Deployed.vanNF κ * ·) (Finset.sum_congr rfl fun s hs ↦ ?_)
  have hs' := mem_range.1 hs
  rw [List.getD_eq_getElem (List.ofFn fun s : Fin ℓ ↦ hi.getD s 0) 0 (by simpa using hs'), List.getElem_ofFn]

theorem msg_high_rep {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : ℓ ≤ 2 ^ κ) (c : ℕ → E2) (hi : List E2)
    (hc : ∀ s < ℓ, c (2 ^ κ + s) = hi.getD s 0) :
    Lvm6.Subfield32.Deployed.msgPolyF κ (fun v ↦ c (bitsToNat v)) + Lvm6.Subfield32.Deployed.highF κ ℓ hi =
      ∑ x : Fin (2 ^ κ - 1 + ℓ + 1), C (c x) * (Lvm.Nb.novM Lvm6.Subfield32.point x : E2[X]) := by
  have h1 : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have h64 : 2 ^ κ + ℓ ≤ 2 ^ 64 := by
    have : 2 ^ κ ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : (2 : ℕ) ^ 64 = 2 * 2 ^ 63 := by norm_num
    omega
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ C (c x) * (Lvm.Nb.novM Lvm6.Subfield32.point x : E2[X])) (2 ^ κ - 1 + ℓ + 1),
    show 2 ^ κ - 1 + ℓ + 1 = 2 ^ κ + ℓ by omega, Finset.sum_range_add, Lvm6.Subfield32.X.msgPolyF_eq_sum]
  have hhi : Lvm6.Subfield32.Deployed.highF κ ℓ hi = Lvm6.Subfield32.Deployed.highF κ ℓ (List.ofFn fun s : Fin ℓ ↦ c (2 ^ κ + s)) := by
    rw [Lvm6.Subfield32.X.highF_take]; exact congrArg (Lvm6.Subfield32.Deployed.highF κ ℓ) (List.ofFn_inj.2 (funext fun s ↦ (hc s s.isLt).symm))
  rw [hhi, Lvm6.Subfield32.X.highF_eq_sum hκ hℓ]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun x hx ↦ by
      rw [Lvm6.Subfield32.X.novM_eq_novelF (F := E2) (lt_of_lt_of_le (mem_range.1 hx) (by omega))]
  · exact Finset.sum_congr rfl fun x hx ↦ by
      rw [Lvm6.Subfield32.X.novM_eq_novelF (F := E2) (by have := mem_range.1 hx; omega)]

theorem rep_fpoly {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : ℓ ≤ 2 ^ κ) (s : List E2) :
    Lvm6.Subfield32.X.RepT (2 ^ κ - 1 + ℓ) (fun _ x ↦ s.getD x 0) (Lvm6.Subfield32.Deployed.fpolyE κ ℓ s) := by
  intro u
  show Lvm6.Subfield32.Deployed.msgPolyF κ (fun v ↦ s.getD (bitsToNat v) 0) + Lvm6.Subfield32.Deployed.highF κ ℓ (s.drop (2 ^ κ)) = _
  exact Lvm6.Subfield32.X.msg_high_rep hκ hℓ (fun x ↦ s.getD x 0) _ fun j _ ↦ by simp [List.getD_eq_getElem?_getD]

theorem rep_cand {ko ℓ h κ' ℓ' h' kq t c : ℕ} (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ)
    (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (hℓκ : ℓ ≤ 2 ^ (ko + 1)) (hℓ'κ : ℓ' ≤ 2 ^ κ') {Tc : Lvm6.Subfield32.X.CT E2 (0 + ℓ')} {U : Tup E2 (0 + ℓ')}
    (hR : Lvm6.Subfield32.X.RepT (2 ^ κ' - 1 + ℓ') Tc U) (hi : List E2) :
    Lvm6.Subfield32.X.RepT (2 ^ (ko + 1) - 1 + ℓ) (candC (ko + 1) Tc hi)
      ((Lvm6.Subfield32.Deployed.tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht).cand hi U) := by
  intro u
  show Lvm6.Subfield32.Deployed.msgPolyF (ko + 1) (Lvm6.Subfield32.Deployed.keyE κ' ℓ' ko hκ U) + Lvm6.Subfield32.Deployed.highF (ko + 1) ℓ hi = _
  have hk : Lvm6.Subfield32.Deployed.keyE κ' ℓ' ko hκ U = fun v ↦ candC (ko + 1) Tc hi u (bitsToNat v) := by
    funext w
    have hlt := bitsToNat_lt w
    have hsplit := bitsToNat_split (fun i : Fin (0 + ℓ' + κ') ↦ w (Fin.cast hκ i))
    rw [bitsToNat_cast hκ w] at hsplit
    have hlane : Lvm6.X.laneOf (0 + ℓ') (bitsToNat w) = fun j ↦ w (finCongr hκ (finSumFinEquiv (Sum.inl j))) := by
      funext j
      rw [Lvm6.X.laneOf, finSumFinEquiv_apply_left, finCongr_apply]
      exact testBit_bitsToNat w (Fin.cast hκ (Fin.castAdd κ' j))
    have hlow : bitsToNat w / 2 ^ (0 + ℓ') =
        bitsToNat fun j : Fin κ' ↦ w (finCongr hκ (finSumFinEquiv (Sum.inr j))) := by
      rw [hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (bitsToNat_lt _), zero_add]
      rfl
    simp only [candC, hlt, ↓reduceIte, hlane, hlow]
    exact Lvm6.Subfield32.X.lowMsg_rep (by omega) hℓ'κ hR _ _
  rw [hk]
  exact Lvm6.Subfield32.X.msg_high_rep hko hℓκ (candC (ko + 1) Tc hi u) hi fun s hs ↦ by
    simp only [candC, show ¬ 2 ^ (ko + 1) + s < 2 ^ (ko + 1) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

end Lvm6.Subfield32.X
