import Lvm6XDescBack
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open Polynomial Finset Lvm.Nb Lvm.X Lvm6.FD Lvm6.Whir LeanVM.Protocol.Whir.AffineCombiner

section

variable {F : Type} [Field F] [Algebra BF64 F] {ι : Type} [Fintype ι]
  (b : Module.Basis ι BF64 F) {ℓ : ℕ} {dom : Fin (2 ^ ℓ) ↪ F}

theorem descend6_near {m N d : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hdom : ∀ j, dom j = algebraMap BF64 F (Lvm6.Subfield32.point j)) {Q : Wd F (2 ^ ℓ) (m + 1)} {α β : F} {P : Tup F m}
    {Tc : Lvm6.Subfield32.X.CT F m} (hR : Lvm6.Subfield32.X.RepT d Tc P) (hA : d + 3 ≤ (agree dom P (foldQ dom α β Q)).card) {T : Tup F (m + 1)}
    (hT : NearT dom Q d (agree dom P (foldQ dom α β Q)) T) : Lvm6.Subfield32.X.RepT d (Lvm6.Subfield32.X.stepD b N d dom Q (α, β) Tc) T := by
  classical
  obtain ⟨hnd, hlen, hS⟩ := Lvm6.Subfield32.X.agreeS_spec (k := d + 1) (good := Lvm6.Subfield32.X.goodAt d Tc (foldQ dom α β Q)) (dom := dom)
    (w := foldQ dom α β Q) (T := P) (fun i h ↦ by
      have hR' : ∀ u, P u = _ := hR
      simp only [Lvm6.Subfield32.X.goodAt, mem_agree, hR', Lvm6.Subfield32.X.eval_dom hdom, Lvm6.Subfield32.X.wAtN, h, ↓reduceDIte]) (by omega)
  intro v
  obtain ⟨c, hc⟩ := Lvm6.Subfield32.X.exists_novel (by omega) hd (T v) (hT.1 v)
  have hone : ∃ e, ∀ j ∈ Lvm6.Subfield32.X.agreeS ℓ (d + 1) (Lvm6.Subfield32.X.goodAt d Tc (foldQ dom α β Q)), j ≠ e →
      Lvm6.Subfield32.X.wAtN (Q v) j = encN Lvm6.Subfield32.point c j := by
    have hl : ((agree dom P (foldQ dom α β Q)).filter fun x ↦ ∃ v, (T v).eval (dom x) ≠ Q v x).card ≤ 1 := hT.2
    have tail : ∀ j (h : j < 2 ^ ℓ), (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ agree dom P (foldQ dom α β Q) →
        (⟨j, h⟩ : Fin (2 ^ ℓ)) ∉ ((agree dom P (foldQ dom α β Q)).filter fun x ↦
          ∃ v, (T v).eval (dom x) ≠ Q v x) → Lvm6.Subfield32.X.wAtN (Q v) j = encN Lvm6.Subfield32.point c j := by
      intro j h hA hb
      have hv : (T v).eval (dom ⟨j, h⟩) = Q v ⟨j, h⟩ := by
        by_contra hne
        exact hb (Finset.mem_filter.mpr ⟨hA, v, hne⟩)
      rw [Lvm6.Subfield32.X.wAtN, dite_cond_eq_true (eq_true h), ← hv, hc, Lvm6.Subfield32.X.eval_dom hdom]
    by_cases hne : ((agree dom P (foldQ dom α β Q)).filter fun x ↦ ∃ v, (T v).eval (dom x) ≠ Q v x).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      refine ⟨x0.val, fun j hj hje ↦ ?_⟩
      obtain ⟨h, hA⟩ := hS j hj
      exact tail j h hA fun hm ↦ hje (congrArg Fin.val (Finset.card_le_one.1 hl _ hm _ hx0))
    · refine ⟨0, fun j hj _ ↦ ?_⟩
      obtain ⟨h, hA⟩ := hS j hj
      exact tail j h hA fun hm ↦ hne ⟨_, hm⟩
  have hdec := Lvm6.Subfield32.X.fd1F_correct b hN hN64 hnd hlen (fun j hj ↦ (hS j hj).1) hone
  rw [hc]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := hdec x (by omega)
  simp only [x.2, ↓reduceDIte] at hx
  simp only [Lvm6.Subfield32.X.stepD, hx]

theorem descD_succ_map {m N d j : ℕ} (rs : List (Rnd F)) (Q : Wd F (2 ^ ℓ) (m + (j + 1))) (Tc : Lvm6.Subfield32.X.CT F m) :
    Lvm6.Subfield32.X.descD b N d dom (j + 1) (rs.map fun r ↦ (r.α, r.β)) Q Tc =
      Lvm6.Subfield32.X.stepD b N d dom Q ((rs.headD default).α, (rs.headD default).β)
        (Lvm6.Subfield32.X.descD b N d dom j (rs.tail.map fun r ↦ (r.α, r.β))
          (foldQ dom (rs.headD default).α (rs.headD default).β Q) Tc) := by
  cases rs <;> rfl

theorem roundsBackD [Fintype F] [DecidableEq F] {Ar : ℕ → ℕ} {N d : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hdom : ∀ j, dom j = algebraMap BF64 F (Lvm6.Subfield32.point j)) {m : ℕ} :
    ∀ (j t : ℕ) (rs : List (Rnd F)) (Q : Wd F (2 ^ ℓ) (m + j)) (W : Tup F (m + j) →ₗ[F] F) (σ : F) (a : ℕ),
    GoodRs dom Ar d j t rs Q W σ →
    (∀ s, t ≤ s → s + 1 < t + j → Ar s ≤ Ar (s + 1) - 1) →
    (0 < j → a ≤ Ar t - 1) →
    (∀ s, t ≤ s → s < t + j → d + 3 ≤ Ar s) →
    ∀ (Tc : Lvm6.Subfield32.X.CT F m) (P : Tup F m), Lvm6.Subfield32.X.RepT d Tc P → DegLE d P →
      aOut Ar a t j ≤ (agree dom P (foldsQ dom j rs Q)).card →
      foldsW j rs W P = foldsC j rs σ →
      ∃ T : Tup F (m + j), Lvm6.Subfield32.X.RepT d (Lvm6.Subfield32.X.descD b N d dom j (rs.map fun r ↦ (r.α, r.β)) Q Tc) T ∧ DegLE d T ∧
        a ≤ (agree dom T Q).card ∧ W T = σ
  | 0, _, _, _, _, _, _, _, _, _, _, Tc, P, hR, hP, hA, hW => ⟨P, hR, hP, hA, hW⟩
  | j + 1, t, rs, Q, W, σ, a, hG, hch, ha, h3, Tc, P, hR, hP, hA, hW => by
    obtain ⟨⟨-, hcb⟩, hG'⟩ := hG
    obtain ⟨T₁, hR₁, hT₁, hA₁, hW₁⟩ := Lvm6.Subfield32.X.roundsBackD hN hN64 hd hdom j (t + 1) rs.tail _ _ _ (Ar t) hG'
      (fun s h1 h2 ↦ hch s (by omega) (by omega)) (fun _ ↦ hch t le_rfl (by omega))
      (fun s h1 h2 ↦ h3 s (by omega) (by omega)) Tc P hR hP hA hW
    obtain ⟨T, hN', hWT⟩ := hcb T₁ hT₁ hA₁ hW₁
    have h3t := h3 t le_rfl (by omega)
    refine ⟨T, ?_, hN'.1, ?_, hWT⟩
    · rw [Lvm6.Subfield32.X.descD_succ_map]
      exact Lvm6.Subfield32.X.descend6_near b hN hN64 hd hdom hR₁ (by omega) hN'
    · have h1 := card_le_agree_of_nearT dom hN'
      have h2 := ha (Nat.succ_pos j)
      omega

end

end Lvm6.Subfield32.X

namespace Lvm6.Subfield32.Whir
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir

open scoped ENNReal

section Ladder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {WI : WtIface F} {I : ChalIface F} {εmax : ℝ≥0∞}

end Ladder

end Lvm6.Subfield32.Whir
