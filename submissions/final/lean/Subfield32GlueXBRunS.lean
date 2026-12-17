import Lvm6XBRunS
import Subfield32Good
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Subfield32GlueFXBDesc
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir

open LeanVM.Protocol.Compile (Ev VerifierProgram)

open LeanVM.Parameters (E E2 e2OfE)

theorem length_rounds : ∀ j : ℕ, (List.replicate j roundOps).flatten.length = 7 * j
  | 0 => rfl
  | j + 1 => by
    have hlen : roundOps.length = 7 := rfl
    rw [List.replicate_succ, List.flatten_cons, List.length_append, hlen, length_rounds j]
    omega

theorem roundsPT_run {T : ℕ} : ∀ (j : ℕ) {l : List Ev} {rs : List (Rnd E2)},
    (roundsPT chalE2T T j).after l = some (.ret rs) →
    rs.length = j ∧ ∀ k < j, ∃ c c' : E, l[7 * k + 5]? = some (Ev.sample c) ∧ l[7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c'
  | 0, l, rs, h => by
    obtain ⟨rfl, h2⟩ := after_ret_eq h
    have h3 : rs = [] := VerifierProgram.ret.inj h2
    exact ⟨by simp [h3], fun k hk => absurd hk (by omega)⟩
  | j + 1, l, rs, h => by
    obtain ⟨r, l₁, l₂, rfl, h1, hA⟩ := after_bind_ret h
    obtain ⟨rs', l₃, l₄, rfl, h3, h4⟩ := after_bind_ret hA
    obtain ⟨rfl, h5⟩ := after_ret_eq h4
    have h6 : rs = r :: rs' := VerifierProgram.ret.inj h5
    subst h6
    have hl1 : l₁.length = 7 := after_length _ (Lvm6.Subfield32.Deployed.follows_roundPT T) h1
    obtain ⟨hl, hv⟩ := Lvm6.Subfield32.X.roundsPT_run j h3
    refine ⟨by simp [hl], fun k hk => ?_⟩
    cases k with
    | zero =>
      obtain ⟨c, c', a1, a2, a3, a4⟩ := roundPT_run h1
      exact ⟨c, c', by rw [List.getElem?_append_left (by omega)]; exact a1,
        by rw [List.getElem?_append_left (by omega)]; exact a2, a3, a4⟩
    | succ k =>
      obtain ⟨c, c', a1, a2, a3, a4⟩ := hv k (by omega)
      refine ⟨c, c', ?_, ?_, by simpa using a3, by simpa using a4⟩
      · rw [List.getElem?_append_right (by omega), hl1, show 7 * (k + 1) + 5 - 7 = 7 * k + 5 by omega,
          List.append_nil]
        exact a1
      · rw [List.getElem?_append_right (by omega), hl1, show 7 * (k + 1) + 6 - 7 = 7 * k + 6 by omega,
          List.append_nil]
        exact a2

theorem mid_segS {n ℓ n' ℓ' : ℕ} (M : MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ') {h : List Ev} {N : ℕ} {rs : List (Rnd E2)}
    {o : TailOut2 E2 M.L.ko M.L.t n} {l' : List Ev} (hR : Lvm6.Subfield32.XGB.RunMidS M (h.drop N) rs o l') :
    l' = h.drop (N + 7 * ℓ + (Lvm6.Subfield32.Deployed.tailOps2 M.L.nh M.ht M.wd M.L.ko M.L.kq M.i M.nBind).length) ∧ rs.length = ℓ ∧
    (∀ k < ℓ, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < M.L.nh, ∃ x, h[N + 7 * ℓ + k]? = some (Ev.read x) ∧ o.hi.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 7 * ℓ := (after_length _ (Lvm6.Subfield32.Deployed.follows_roundsPT M.Tf ℓ) h1).trans (length_rounds ℓ)
  have a3 := after_length _ (Lvm6.Subfield32.Deployed.follows_tailP2 M.L M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs)) h3
  obtain ⟨hlen, hr⟩ := Lvm6.Subfield32.X.roundsPT_run ℓ h1
  have hT := tailP2_hi M.L M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs) h3
  have hg : ∀ j, h[N + j]? = (l₁ ++ (l₃ ++ l'))[j]? := fun j => by rw [← hl, List.getElem?_drop]
  refine ⟨?_, hlen, fun k hk => ?_, fun k hk => ?_⟩
  · have e : l' = (h.drop N).drop (l₁.length + l₃.length) := by
      rw [hl, ← List.append_assoc, List.drop_left' (by simp)]
    rw [e, List.drop_drop]
    congr 1
    rw [a1, a3]
    omega
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
    refine ⟨c, c', ?_, ?_, b3, b4⟩
    · rw [show N + 7 * k + 5 = N + (7 * k + 5) by ring, hg, List.getElem?_append_left (by omega)]; exact b1
    · rw [show N + 7 * k + 6 = N + (7 * k + 6) by ring, hg, List.getElem?_append_left (by omega)]; exact b2
  · obtain ⟨x, b1, b2⟩ := hT k hk
    refine ⟨x, ?_, b2⟩
    have hnh : M.L.nh ≤ (Lvm6.Subfield32.Deployed.tailOps2 M.L.nh M.ht M.wd M.L.ko M.L.kq M.i M.nBind).length := by simp [Lvm6.Subfield32.Deployed.tailOps2]
    rw [show N + 7 * ℓ + k = N + (7 * ℓ + k) by ring, hg, List.getElem?_append_right (by omega), a1,
      Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
    exact b1

end Lvm6.Subfield32.X
