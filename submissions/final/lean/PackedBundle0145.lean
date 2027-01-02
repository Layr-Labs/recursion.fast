import PackedBundle0116Part1
import LvmFrontMech
import PackedBundle0041
section ScopeLvm6WhirFinal
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
structure WtIface (F : Type) [Field F] where
  Wt : ℕ → Type
  den : {m : ℕ} → Wt m → (Tup F m →ₗ[F] F)
  wFold : {m : ℕ} → Wt (m + 1) → F → Wt m
  den_wFold : ∀ {m : ℕ} (w : Wt (m + 1)) (α : F), den (wFold w α) = foldFn (den w) α
variable (WI : WtIface F)
def wFolds {m : ℕ} : (j : ℕ) → List (Rnd F) → WI.Wt (m + j) → WI.Wt m
  | 0, _, w => w
  | j + 1, rs, w => wFolds j rs.tail (WI.wFold w (rs.headD default).α)
omit [Fintype F] [DecidableEq F] in
theorem den_wFolds {m : ℕ} : ∀ (j : ℕ) (rs : List (Rnd F)) (w : WI.Wt (m + j)),
    WI.den (wFolds WI j rs w) = foldsW j rs (WI.den w)
  | 0, _, _ => rfl
  | j + 1, rs, w => by
    rw [wFolds, den_wFolds j, WI.den_wFold]
    rfl
omit [Fintype F] [DecidableEq F] in
theorem pulls_true {n m : ℕ} (dom : Fin n ↪ F) (Ar : ℕ → ℕ) (d : ℕ) :
    ∀ (t j : ℕ) (rs : List (Rnd F)) (Q : Wd F n (m + j)) (B : Tup F (m + j) → Prop),
      (∀ U, B U) → ∀ U, pulls dom Ar d t j rs Q B U
  | _, 0, _, _, _, hB, U => hB U
  | t, j + 1, rs, _, _, hB, U => pulls_true dom Ar d (t + 1) j rs.tail _ _ (fun _ _ T _ ↦ hB T) U
structure FinIface (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) where
  dom : Fin n ↪ F
  d : ℕ
  nf : ℕ
  fpoly : List F → Tup F 0
  fdeg : ∀ s, DegLE d (fpoly s)
  kq : ℕ
  t : ℕ
  pos : (Fin (kq + 1) → F) → Fin t → Fin n
  card_pos : ∀ S : Finset (Fin n), ((univ.filter fun v ↦ ∀ k, pos v k ∈ S).card : ℝ≥0∞) ≤
    (Fintype.card F : ℝ≥0∞) ^ (kq + 1) * ((S.card : ℝ≥0∞) / n) ^ t
variable (I : ChalIface F) {n : ℕ} (Fv : FinIface F n)
def fPos (qv : List F) : Fin Fv.t → Fin n := Fv.pos (gv qv)
def PosOK (A : ℕ) (P : Tup F 0) (f : Wd F n 0) (u : Fin (Fv.kq + 1) → F) : Prop :=
  (agree Fv.dom P f).card < A → ∃ k, Fv.pos u k ∉ agree Fv.dom P f
open Classical in
theorem card_posBad_le (A : ℕ) (P : Tup F 0) (f : Wd F n 0) :
    ((univ.filter fun u ↦ ¬ PosOK Fv A P f u).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ Fv.t := by
  set S := agree Fv.dom P f
  by_cases hS : S.card < A
  · refine le_trans (Nat.cast_le.mpr (Finset.card_le_card
      (t := univ.filter fun v ↦ ∀ k, Fv.pos v k ∈ S) fun u hu ↦ ?_)) ((Fv.card_pos S).trans ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, PosOK, not_imp, not_exists,
        not_not] at hu ⊢
      exact hu.2
    · gcongr
      exact_mod_cast (by omega : S.card ≤ A - 1)
  · have : (univ.filter fun u ↦ ¬ PosOK Fv A P f u) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun u _ hu ↦ hu fun h ↦ absurd h hS
    rw [this]
    simp
variable {εmax : ℝ≥0∞}
end Lvm6.Whir
end ScopeLvm6WhirFinal
section ScopeLvm6WhirLadder
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {WI : WtIface F}
namespace Lad
variable {n ℓ : ℕ}
end Lad
variable (I : ChalIface F)
variable (εmax : ℝ≥0∞)
variable {I εmax}
end Lvm6.Whir
end ScopeLvm6WhirLadder
section ScopeLvm6WhirExc
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open scoped ENNReal
section Price
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ρ]
omit [DecidableEq F] [DecidableEq ι] in
open Classical in
theorem foldBadR_mono (dom : ι ↪ F) (f g : ρ → ι → F) (A d : ℕ) (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F)
    (c u₀ v c₀ c₁ : F) {Bp Bp' : (ρ → F[X]) × (ρ → F[X]) → Prop} (h : ∀ p, Bp p → Bp' p) :
    foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ⊆ foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp' := by
  intro t ht
  rw [foldBadR, mem_filter] at ht ⊢
  obtain ⟨hu, P, hP, hn, hc⟩ := ht
  exact ⟨hu, P, hP, fun p hp ↦ h p (hn p hp), hc⟩
theorem card_foldBadR_exc_le (dom : ι ↪ F) (f g : ρ → ι → F) {A d : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F) (Bp : (ρ → F[X]) × (ρ → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList dom f g (A - 1) d, Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c) (u₀ v c₀ c₁ : F) :
    (foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ∪ excSet dom g f d A).card ≤
      (excSet dom g f d A).card + 2 * jl (Fintype.card ι) (A - 1) d * Fintype.card F := by
  classical
  set pairs := (pairList dom f g (A - 1) d).filter Bp
  let B2 : (ρ → F[X]) × (ρ → F[X]) → Finset (F × F) := fun p ↦ univ.filter fun t ↦
    ClaimHolds Λ₀ Λ₁ t.1 t.2 c u₀ v c₀ c₁ fun r ↦ p.2 r + lin t.1 t.2 * p.1 r
  have hB2 : ∀ p ∈ pairs, (B2 p).card ≤ 2 * Fintype.card F := by
    intro p hp
    obtain ⟨hp, hBp⟩ := mem_filter.mp hp
    refine le_trans (card_le_card ?_) (card_quad_zero_le (Λ₀ p.2 - u₀)
      ((Λ₀ p.1 + Λ₁ p.2 - Λ₀ p.2) - (c - u₀)) ((Λ₁ p.1 - Λ₀ p.1) - v)
      (Λ₀ (fun r ↦ X * p.1 r) - c₀)
      ((Λ₁ (fun r ↦ X * p.1 r) - Λ₀ (fun r ↦ X * p.1 r)) - (c₁ - c₀)) ?_)
    · intro t ht
      have ht := (mem_filter.mp ht).2
      simp only [ClaimHolds, map_fold] at ht
      exact mem_filter.mpr ⟨mem_univ _, by linear_combination ht⟩
    · rintro ⟨ha₀, ha₁, -, -, -⟩
      apply hviol p hp hBp
      linear_combination ha₁ + ha₀
  have hsub : foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ∪ excSet dom g f d A ⊆
      excSet dom g f d A ∪ pairs.biUnion B2 := by
    intro t ht'
    rcases mem_union.mp ht' with ht | ht
    swap
    · exact mem_union_left _ ht
    obtain ⟨P, hP, hpull, hclaim⟩ := (mem_filter.mp ht).2
    rw [mem_tupleList] at hP
    by_cases hE : IsExceptional dom g f d A t.1 t.2
    · exact mem_union_left _ ((mem_excSet _ _ _ _ _ _).mpr hE)
    obtain ⟨U, V, hU, hV, hPUV, hloss⟩ : ∃ U V, IsWitness dom g f d t.1 t.2 P U V := by
      by_contra hw
      exact hE ⟨P, hP.1, hP.2, hw⟩
    let p : (ρ → F[X]) × (ρ → F[X]) := (V, U)
    set S := agree dom P (comb dom g f t.1 t.2) with hS
    have hagr : S.filter (fun x ↦ ¬ ∃ r, (U r).eval (dom x) ≠ g r x ∨
        (V r).eval (dom x) ≠ f r x) ⊆ agree dom p.1 f ∩ agree dom p.2 g := by
      intro x hx
      obtain ⟨-, hx⟩ := mem_filter.mp hx
      simp only [not_exists, not_or, not_not] at hx
      exact mem_inter.mpr ⟨(mem_agree _ _ _ _).mpr fun r ↦ (hx r).2,
        (mem_agree _ _ _ _).mpr fun r ↦ (hx r).1⟩
    have hcardS : A ≤ S.card := hP.2
    have hsplit := card_filter_add_card_filter_not (s := S) (fun x ↦ ∃ r,
      (U r).eval (dom x) ≠ g r x ∨ (V r).eval (dom x) ≠ f r x)
    have hloss' : (S.filter fun x ↦ ∃ r, (U r).eval (dom x) ≠ g r x ∨
        (V r).eval (dom x) ≠ f r x).card ≤ 1 := by
      convert hloss
    have hA1 : A - 1 ≤ (agree dom p.1 f ∩ agree dom p.2 g).card :=
      le_trans (by omega) (card_le_card hagr)
    have hdV : DegLE d V := fun r ↦ (hV r).trans (Nat.sub_le _ _)
    have hnear : NearPair dom f g d (agree dom P (foldW dom f g t.1 t.2)) p := by
      refine ⟨hdV, hU, le_trans (le_of_eq (congrArg Finset.card ?_)) hloss'⟩
      ext x
      simp only [mem_filter, hS, foldW]
      exact and_congr_right fun _ ↦ exists_congr fun r ↦ or_comm
    have hp : p ∈ pairs :=
      mem_filter.mpr ⟨(mem_pairList _ _ _ _ _ _).mpr ⟨hdV, hU, hA1⟩, hpull p hnear⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
    have hPeq : (fun r ↦ p.2 r + lin t.1 t.2 * p.1 r) = P := by
      funext r; exact (hPUV r).symm
    rw [hPeq]
    exact hclaim
  calc (foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ∪ excSet dom g f d A).card
      ≤ (excSet dom g f d A).card + (pairs.biUnion B2).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ (excSet dom g f d A).card + pairs.card * (2 * Fintype.card F) := by
        gcongr
        exact card_biUnion_le_card_mul _ _ _ hB2
    _ ≤ (excSet dom g f d A).card + jl (Fintype.card ι) (A - 1) d * (2 * Fintype.card F) := by
        gcongr
        exact (card_filter_le _ _).trans (card_pairList_le_jl dom f g (A - 1) d hgap)
    _ = _ := by ring
end Price
section Facts
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ} (dom : Fin n ↪ F)
def NoExc (Q : Wd F n (m + 1)) (d A : ℕ) (α β : F) : Prop :=
  (α, β) ∉ excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d A
def ClaimBack (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (A d : ℕ) (α β u₀ w c₀ c₁ : F) :
    Prop :=
  ∀ P : Tup F m, DegLE d P → A ≤ (agree dom P (foldQ dom α β Q)).card →
    foldFn W α P = foldClaim σ α β u₀ w c₀ c₁ →
    ∃ T, NearT dom Q d (agree dom P (foldQ dom α β Q)) T ∧ W T = σ
abbrev RGood (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (A d : ℕ) (r : Rnd F) : Prop :=
  NoExc dom Q d A r.α r.β ∧ ClaimBack dom Q W σ A d r.α r.β r.u₀ r.w r.c₀ r.c₁
def violP (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (p : Tup F m × Tup F m) : Prop :=
  (W ∘ₗ inlT) p.1 + (W ∘ₗ inrT) p.2 ≠ σ
omit [DecidableEq F] in
theorem claimBack_of_not_mem (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (A d : ℕ)
    (u₀ w c₀ c₁ : F) (t : F × F)
    (ht : t ∉ foldBadR dom (fun u ↦ Q (Fin.cons false u)) (fun u ↦ Q (Fin.cons true u)) A d (W ∘ₗ inlT)
      (W ∘ₗ inrT) σ u₀ w c₀ c₁ (violP W σ)) :
    ClaimBack dom Q W σ A d t.1 t.2 u₀ w c₀ c₁ := by
  classical
  intro P hP hag hc
  by_contra hno
  apply ht
  rw [foldBadR, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, P, ?_, fun p hnear heq ↦ ?_, ?_⟩
  · rw [mem_tupleList]
    exact ⟨hP, hag⟩
  · refine hno ⟨joinT p.1 p.2, nearT_joinT dom (P := p.1) (G := p.2) hnear, ?_⟩
    rw [map_joinT]
    simpa only [LinearMap.coe_comp, Function.comp_apply] using heq
  · rw [ClaimHolds, ← foldClaim, ← hc, foldFn_apply]
    simp only [LinearMap.coe_comp, Function.comp_apply]
omit [DecidableEq F] in
theorem foldEsc_sub_foldBadR (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (A d : ℕ)
    (B : Tup F (m + 1) → Prop) (u₀ w c₀ c₁ : F) :
    foldEsc dom Q W σ A d B u₀ w c₀ c₁ ⊆ foldBadR dom (fun u ↦ Q (Fin.cons false u))
      (fun u ↦ Q (Fin.cons true u)) A d (W ∘ₗ inlT) (W ∘ₗ inrT) σ u₀ w c₀ c₁ (fun p ↦ B (joinT p.1 p.2)) := by
  classical
  intro t ht
  rw [foldEsc, Finset.mem_filter] at ht
  simp only [TViol, not_forall, not_not, exists_prop] at ht
  obtain ⟨P, hP, hag, hpull, hc⟩ := ht.2
  rw [foldBadR, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, P, ?_, fun p hnear ↦ ?_, ?_⟩
  · rw [mem_tupleList]
    exact ⟨hP, hag⟩
  · exact hpull hag _ (nearT_joinT dom (P := p.1) (G := p.2) hnear)
  · rw [ClaimHolds, ← foldClaim, ← hc, foldFn_apply]
    simp only [LinearMap.coe_comp, Function.comp_apply]
open Classical in
theorem card_rbad_le {d : ℕ} {p : RoundPar} (hp : RoundOK (Fintype.card F) n d p) (b : Bool)
    (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (B : Tup F (m + 1) → Prop)
    (hv : b = true → TViol dom Q W σ (p.A - 1) d B) (u₀ w c₀ c₁ : F) :
    (univ.filter fun u : Fin 2 → F ↦ ¬ ((b = true → TViol dom (foldQ dom (u 0) (u 1) Q) (foldFn W (u 0))
        (foldClaim σ (u 0) (u 1) u₀ w c₀ c₁) p.A d (pullT dom Q p.A d (u 0) (u 1) B)) ∧
        RGood dom Q W σ p.A d ⟨u₀, w, c₀, c₁, u 0, u 1⟩)).card ≤ p.N := by
  have hn : Fintype.card (Fin n) = n := Fintype.card_fin n
  set Bp : Tup F m × Tup F m → Prop := fun q ↦ (b = true ∧ B (joinT q.1 q.2)) ∨ violP W σ q
  set S := foldBadR dom (fun u ↦ Q (Fin.cons false u)) (fun u ↦ Q (Fin.cons true u)) p.A d (W ∘ₗ inlT)
      (W ∘ₗ inrT) σ u₀ w c₀ c₁ Bp ∪
    excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d p.A
  have hS : (S.card : ℚ) ≤ p.N := by
    have h := card_foldBadR_exc_le dom (fun u ↦ Q (Fin.cons false u)) (fun u ↦ Q (Fin.cons true u))
      (d := d) (A := p.A) (by rw [hn]; exact hp.1) (W ∘ₗ inlT) (W ∘ₗ inrT) σ Bp
      (fun q hq hb ↦ by
        rcases hb with ⟨hb, hB⟩ | hb
        · rw [mem_pairList] at hq
          have := hv hb (joinT q.1 q.2) (degLE_joinT hq.1 hq.2.1) (by rw [agree_joinT]; exact hq.2.2) hB
          rwa [map_joinT] at this
        · exact hb) u₀ w c₀ c₁
    have hmca := Lvm6.Aff.card_excSet_le_nAff dom (by rw [hn]; exact hp.2.1)
      (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u))
    rw [hn] at h hmca
    have h' : S.card ≤ (excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d
        p.A).card + 2 * jl n (p.A - 1) d * Fintype.card F := h
    calc (S.card : ℚ) ≤ ((excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d
            p.A).card : ℚ) + 2 * jl n (p.A - 1) d * (Fintype.card F : ℚ) := by exact_mod_cast h'
      _ ≤ nAff (Fintype.card F) n d p.A p.mm p.D p.Bb + 2 * jl n (p.A - 1) d * (Fintype.card F : ℚ) := by
          gcongr
      _ ≤ p.N := hp.2.2
  have hinj : (univ.filter fun u : Fin 2 → F ↦ ¬ ((b = true → TViol dom (foldQ dom (u 0) (u 1) Q)
        (foldFn W (u 0)) (foldClaim σ (u 0) (u 1) u₀ w c₀ c₁) p.A d (pullT dom Q p.A d (u 0) (u 1) B)) ∧
        RGood dom Q W σ p.A d ⟨u₀, w, c₀, c₁, u 0, u 1⟩)).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun u ↦ (u 0, u 1)) (fun u hu ↦ ?_) (fun u _ v _ huv ↦ ?_)
    · have hu' := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      refine Finset.mem_coe.mpr ?_
      by_cases hx : (u 0, u 1) ∈ excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d p.A
      · exact Finset.mem_union_right _ hx
      refine Finset.mem_union_left _ ?_
      by_cases hc : ClaimBack dom Q W σ p.A d (u 0) (u 1) u₀ w c₀ c₁
      · have hb : b = true ∧ ¬ TViol dom (foldQ dom (u 0) (u 1) Q) (foldFn W (u 0))
            (foldClaim σ (u 0) (u 1) u₀ w c₀ c₁) p.A d (pullT dom Q p.A d (u 0) (u 1) B) := by
          by_contra hno
          refine hu' ⟨fun hb ↦ ?_, hx, hc⟩
          by_contra ht
          exact hno ⟨hb, ht⟩
        have hm : (u 0, u 1) ∈ foldEsc dom Q W σ p.A d B u₀ w c₀ c₁ := by
          rw [foldEsc, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hb.2⟩
        exact foldBadR_mono dom _ _ _ _ _ _ _ _ _ _ _ (Bp := fun q ↦ B (joinT q.1 q.2)) (Bp' := Bp)
          (fun q hq ↦ Or.inl ⟨hb.1, hq⟩)
          (foldEsc_sub_foldBadR dom Q W σ p.A d B u₀ w c₀ c₁ hm)
      · by_contra hno
        refine hc (claimBack_of_not_mem dom Q W σ p.A d u₀ w c₀ c₁ (u 0, u 1) fun hm ↦ hno ?_)
        exact foldBadR_mono dom _ _ _ _ _ _ _ _ _ _ _ (Bp := violP W σ) (Bp' := Bp) (fun q hq ↦ Or.inr hq) hm
    · simp only [Prod.mk.injEq] at huv
      funext i
      fin_cases i
      · exact huv.1
      · exact huv.2
  exact_mod_cast (Nat.cast_le.mpr hinj).trans hS
end Facts
section Rounds
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (I : ChalIface F) {n m : ℕ} (dom : Fin n ↪ F)
  {εmax : ℝ≥0∞}
def GoodRs (Ar : ℕ → ℕ) (d : ℕ) : (j t : ℕ) → List (Rnd F) → Wd F n (m + j) → (Tup F (m + j) →ₗ[F] F) →
    F → Prop
  | 0, _, _, _, _, _ => True
  | j + 1, t, rs, Q, W, σ =>
    RGood dom Q W σ (Ar t) d (rs.headD default) ∧
      GoodRs Ar d j (t + 1) rs.tail (foldQ dom (rs.headD default).α (rs.headD default).β Q)
        (foldFn W (rs.headD default).α)
        (foldClaim σ (rs.headD default).α (rs.headD default).β (rs.headD default).u₀ (rs.headD default).w
          (rs.headD default).c₀ (rs.headD default).c₁)
omit [DecidableEq F] in
theorem goodRs_succ (Ar : ℕ → ℕ) (d j t : ℕ) (rs : List (Rnd F)) (Q : Wd F n (m + (j + 1)))
    (W : Tup F (m + (j + 1)) →ₗ[F] F) (σ : F) :
    GoodRs dom Ar d (j + 1) t rs Q W σ ↔ RGood dom Q W σ (Ar t) d (rs.headD default) ∧
      GoodRs dom Ar d j (t + 1) rs.tail (foldQ dom (rs.headD default).α (rs.headD default).β Q)
        (foldFn W (rs.headD default).α)
        (foldClaim σ (rs.headD default).α (rs.headD default).β (rs.headD default).u₀ (rs.headD default).w
          (rs.headD default).c₀ (rs.headD default).c₁) := Iff.rfl
end Rounds
section Trans
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n n' m' : ℕ} (L : TailIface F n n' m')
theorem agree_of_posOK {Fv : FinIface F n} {A : ℕ} {P : Tup F 0}
    {f : Wd F n 0} {u : Fin (Fv.kq + 1) → F} (h : PosOK Fv A P f u)
    (hin : ∀ k, Fv.pos u k ∈ agree Fv.dom P f) : A ≤ (agree Fv.dom P f).card := by
  by_contra hlt
  obtain ⟨k, hk⟩ := h (by omega)
  exact hk (hin k)
end Trans
end Lvm6.Whir
end ScopeLvm6WhirExc
section ScopeLvm6WhirNum
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal
abbrev PLv : Type := List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ))
def lvOf (pl : PLv) (i : ℕ) : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) := pl.getD i (0, 0, 0, 0, [])
def wOf (pl : PLv) (i s : ℕ) : ℕ × ℕ × ℕ := (lvOf pl i).2.2.2.2.getD (s - 1) (0, 0, 0)
theorem two_pow_mul_inv_pow (m : ℕ) : (2 : ℝ≥0∞) ^ m * 2⁻¹ ^ m = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
theorem aOut_pos (Ar : ℕ → ℕ) : ∀ (j a t : ℕ), 0 < j → aOut Ar a t j = Ar (t + j - 1)
  | 0, _, _, h => absurd h (lt_irrefl 0)
  | 1, a, t, _ => by simp [aOut]
  | j + 2, a, t, _ => by
    rw [aOut, aOut_pos Ar (j + 1) (Ar t) (t + 1) (by omega)]
    congr 1
    omega
end Lvm6.Whir
end ScopeLvm6WhirNum
