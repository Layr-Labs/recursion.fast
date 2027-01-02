import Lvm6AffPolyResSpec
import Lvm6FDCost
import PackedBundle0046
section ScopeLvm6WhirTuple
namespace Lvm6.Whir
open Finset Polynomial LeanVM.Protocol.Whir.AffineCombiner
section
variable {F : Type*} [Field F] {n m : ℕ}
abbrev Tup (F : Type*) [Field F] (m : ℕ) : Type _ := (Fin m → Bool) → F[X]
abbrev Wd (F : Type*) (n m : ℕ) : Type _ := (Fin m → Bool) → Fin n → F
def TViol (dom : Fin n ↪ F) (Q : Wd F n m) (W : Tup F m → F) (σ : F) (a d : ℕ)
    (B : Tup F m → Prop) : Prop :=
  ∀ U : Tup F m, DegLE d U → a ≤ (agree dom U Q).card → B U → W U ≠ σ
theorem TViol.mono {dom : Fin n ↪ F} {Q : Wd F n m} {W : Tup F m → F} {σ : F} {a a' d d' : ℕ}
    {B B' : Tup F m → Prop} (h : TViol dom Q W σ a d B) (ha : a ≤ a') (hd : d' ≤ d)
    (hB : ∀ U, B' U → B U) : TViol dom Q W σ a' d' B' :=
  fun U hU hag hb ↦ h U (fun r ↦ (hU r).trans hd) (ha.trans hag) (hB U hb)
def foldQ (dom : Fin n ↪ F) (α β : F) (Q : Wd F n (m + 1)) : Wd F n m :=
  fun u x ↦ Q (Fin.cons true u) x + (α + β * dom x) * Q (Fin.cons false u) x
def foldClaim (σ α β u₀ w c₀ c₁ : F) : F :=
  u₀ + α * (σ - u₀) + α ^ 2 * w + β * c₀ + α * β * (c₁ - c₀)
noncomputable def joinT (P G : Tup F m) : Tup F (m + 1) :=
  fun v ↦ if v 0 then G (Fin.tail v) else P (Fin.tail v)
@[simp] theorem joinT_false (P G : Tup F m) (u : Fin m → Bool) :
    joinT P G (Fin.cons false u) = P u := by simp [joinT]
@[simp] theorem joinT_true (P G : Tup F m) (u : Fin m → Bool) :
    joinT P G (Fin.cons true u) = G u := by simp [joinT]
theorem joinT_add (P G P' G' : Tup F m) : joinT (P + P') (G + G') = joinT P G + joinT P' G' := by
  funext v; simp only [joinT, Pi.add_apply]; split <;> rfl
theorem joinT_smul (c : F) (P G : Tup F m) : joinT (c • P) (c • G) = c • joinT P G := by
  funext v; simp only [joinT, Pi.smul_apply]; split <;> rfl
noncomputable def inlT : Tup F m →ₗ[F] Tup F (m + 1) where
  toFun P := joinT P 0
  map_add' P P' := by rw [← joinT_add, add_zero]
  map_smul' c P := by rw [RingHom.id_apply, ← joinT_smul, smul_zero]
noncomputable def inrT : Tup F m →ₗ[F] Tup F (m + 1) where
  toFun G := joinT 0 G
  map_add' G G' := by rw [← joinT_add, add_zero]
  map_smul' c G := by rw [RingHom.id_apply, ← joinT_smul, smul_zero]
theorem joinT_eq (P G : Tup F m) : joinT P G = inlT P + inrT G := by
  simp only [inlT, inrT, LinearMap.coe_mk, AddHom.coe_mk, ← joinT_add, add_zero, zero_add]
noncomputable def foldFn (W : Tup F (m + 1) →ₗ[F] F) (α : F) : Tup F m →ₗ[F] F :=
  (1 - α) • (W ∘ₗ inlT) + α • (W ∘ₗ inrT)
theorem foldFn_apply (W : Tup F (m + 1) →ₗ[F] F) (α : F) (P : Tup F m) :
    foldFn W α P = (1 - α) * W (inlT P) + α * W (inrT P) := by
  simp [foldFn]
theorem map_joinT (W : Tup F (m + 1) →ₗ[F] F) (P G : Tup F m) :
    W (joinT P G) = W (inlT P) + W (inrT G) := by
  rw [joinT_eq, map_add]
section Near
variable (dom : Fin n ↪ F)
theorem degLE_joinT {P G : Tup F m} {d : ℕ} (hF : DegLE d P) (hG : DegLE d G) :
    DegLE d (joinT P G) := fun v ↦ by
  unfold joinT
  split
  · exact hG _
  · exact hF _
theorem forall_cube_succ {P : (Fin (m + 1) → Bool) → Prop} :
    (∀ v, P v) ↔ (∀ u, P (Fin.cons false u)) ∧ ∀ u, P (Fin.cons true u) := by
  refine ⟨fun h ↦ ⟨fun u ↦ h _, fun u ↦ h _⟩, fun h v ↦ ?_⟩
  rw [← Fin.cons_self_tail v]
  cases v 0
  · exact h.1 _
  · exact h.2 _
theorem exists_cube_succ {P : (Fin (m + 1) → Bool) → Prop} :
    (∃ v, P v) ↔ ∃ u, P (Fin.cons false u) ∨ P (Fin.cons true u) := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ hu.elim (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨_, h⟩⟩
  rw [← Fin.cons_self_tail v] at hv
  cases h0 : v 0
  · exact ⟨Fin.tail v, Or.inl (by rwa [h0] at hv)⟩
  · exact ⟨Fin.tail v, Or.inr (by rwa [h0] at hv)⟩
theorem agree_joinT (P G : Tup F m) (Q : Wd F n (m + 1)) :
    agree dom (joinT P G) Q =
      agree dom P (fun u ↦ Q (Fin.cons false u)) ∩ agree dom G (fun u ↦ Q (Fin.cons true u)) := by
  ext x
  simp only [mem_agree, Finset.mem_inter]
  rw [forall_cube_succ]
  simp
open Classical in
def NearT (Q : Wd F n (m + 1)) (d : ℕ) (S : Finset (Fin n)) (T : Tup F (m + 1)) : Prop :=
  DegLE d T ∧ (S.filter fun x ↦ ∃ v, (T v).eval (dom x) ≠ Q v x).card ≤ 1
def pullT (Q : Wd F n (m + 1)) (A d : ℕ) (α β : F) (B : Tup F (m + 1) → Prop) :
    Tup F m → Prop :=
  fun U ↦ A ≤ (agree dom U (foldQ dom α β Q)).card →
    ∀ T, NearT dom Q d (agree dom U (foldQ dom α β Q)) T → B T
theorem nearT_joinT {Q : Wd F n (m + 1)} {d : ℕ} {S : Finset (Fin n)} {P G : Tup F m}
    (h : NearPair dom (fun u ↦ Q (Fin.cons false u)) (fun u ↦ Q (Fin.cons true u)) d S (P, G)) :
    NearT dom Q d S (joinT P G) := by
  classical
  obtain ⟨hF, hG, hloss⟩ := h
  refine ⟨degLE_joinT hF hG, le_trans (le_of_eq (congrArg Finset.card ?_)) hloss⟩
  ext x
  simp only [Finset.mem_filter, exists_cube_succ, joinT_false, joinT_true]
end Near
section Round
variable [Fintype F] [DecidableEq F] (dom : Fin n ↪ F)
open Classical in
noncomputable def foldEsc (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (A d : ℕ)
    (B : Tup F (m + 1) → Prop) (u₀ w c₀ c₁ : F) : Finset (F × F) :=
  univ.filter fun t ↦ ¬ TViol dom (foldQ dom t.1 t.2 Q) (foldFn W t.1)
    (foldClaim σ t.1 t.2 u₀ w c₀ c₁) A d (pullT dom Q A d t.1 t.2 B)
theorem card_foldEsc_le (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F)
    {A d mm D Bb : ℕ} (hgap : n * d < (A - 1) * (A - 1)) (hadm : Admissible n d A mm D Bb)
    {B : Tup F (m + 1) → Prop} (hv : TViol dom Q W σ (A - 1) d B) (u₀ w c₀ c₁ : F) :
    ((foldEsc dom Q W σ A d B u₀ w c₀ c₁).card : ℚ) ≤
      nAff (Fintype.card F) n d A mm D Bb + 2 * jl n (A - 1) d * (Fintype.card F : ℚ) := by
  classical
  have hn : Fintype.card (Fin n) = n := Fintype.card_fin n
  have h := Lvm6.Aff.card_foldBadR_le_nAff dom (fun u ↦ Q (Fin.cons false u))
    (fun u ↦ Q (Fin.cons true u)) (d := d) (A := A) (m := mm) (D := D) (B := Bb)
    (by rwa [hn]) (by rwa [hn]) (W ∘ₗ inlT) (W ∘ₗ inrT) σ (fun p ↦ B (joinT p.1 p.2))
    (fun p hp hb ↦ by
      rw [mem_pairList] at hp
      have := hv (joinT p.1 p.2) (degLE_joinT hp.1 hp.2.1) (by rw [agree_joinT]; exact hp.2.2) hb
      rwa [map_joinT] at this) u₀ w c₀ c₁
  rw [hn] at h
  refine le_trans ?_ h
  refine Nat.cast_le.mpr (Finset.card_le_card fun t ht ↦ ?_)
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
end Round
section Lists
variable [Fintype F] (dom : Fin n ↪ F)
omit [Fintype F] in
theorem card_agree_inter_le {d : ℕ} {U V : Tup F m} (hU : DegLE d U) (hV : DegLE d V)
    (hne : U ≠ V) (Q : Wd F n m) : (agree dom U Q ∩ agree dom V Q).card ≤ d := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, U r ≠ V r := by
    by_contra h
    exact hne (funext fun r ↦ not_not.mp ((not_exists.mp h) r))
  have hD : U r - V r ≠ 0 := sub_ne_zero.mpr hr
  calc (agree dom U Q ∩ agree dom V Q).card
      ≤ (U r - V r).roots.toFinset.card :=
        Finset.card_le_card_of_injOn dom (fun x hx ↦ by
          rw [Finset.mem_coe, Finset.mem_inter, mem_agree, mem_agree] at hx
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hD, IsRoot, eval_sub,
            hx.1 r, hx.2 r, sub_self]) dom.injective.injOn
    _ ≤ (U r - V r).roots.card := Multiset.toFinset_card_le _
    _ ≤ (U r - V r).natDegree := card_roots' _
    _ ≤ d := (natDegree_sub_le _ _).trans (max_le (hU r) (hV r))
theorem card_tupleList_le_jl (Q : Wd F n m) (a d : ℕ) (hgap : n * d < a * a) :
    (tupleList dom Q a d).card ≤ jl n a d := by
  classical
  have h := card_le_jl (tupleList dom Q a d) (fun U ↦ agree dom U Q) a d
    (fun U hU ↦ ((mem_tupleList dom Q a d U).mp hU).2)
    (fun U hU V hV hne ↦ card_agree_inter_le dom ((mem_tupleList dom Q a d U).mp hU).1
      ((mem_tupleList dom Q a d V).mp hV).1 hne Q) (by simpa using hgap)
  simpa using h
end Lists
end
end Lvm6.Whir
end ScopeLvm6WhirTuple
section ScopeLvm6XDesc
set_option autoImplicit false
namespace Lvm6.X
open Polynomial Finset Lvm.Nb Lvm.X Lvm6.FD Lvm6.Whir LeanVM.Protocol.Whir.AffineCombiner
section
variable {F : Type} [Field F] [Algebra BF64 F] {ι : Type} [Fintype ι] (b : Module.Basis ι BF64 F)
theorem encN_coord (i : ι) {k : ℕ} (c : Fin k → F) (j : ℕ) :
    b.coord i (encN ptK c j) = encN ptK (fun x ↦ b.coord i (c x)) j := by
  have h : ∀ (w : BF64) (z : F), z * algebraMap BF64 F w = w • z := fun w z ↦ by
    rw [Algebra.smul_def, mul_comm]
  simp only [encN, map_sum, h, LinearMap.map_smul, smul_eq_mul, Algebra.algebraMap_self_apply]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
noncomputable def fd1F (N ℓ : ℕ) (S : List ℕ) (v : ℕ → F) (x : ℕ) : F :=
  ∑ i, fd1 N ℓ S (fun j ↦ b.coord i (v j)) x • b i
theorem fd1F_correct {N ℓ k : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) {S : List ℕ} {v : ℕ → F}
    {c : Fin k → F} (hnd : S.Nodup) (hlen : S.length = k + 2) (hS : ∀ j ∈ S, j < 2 ^ ℓ)
    (he : ∃ e, ∀ j ∈ S, j ≠ e → v j = encN ptK c j) :
    ∀ x < 2 ^ ℓ, fd1F b N ℓ S v x = if hx : x < k then c ⟨x, hx⟩ else 0 := by
  obtain ⟨e, he⟩ := he
  intro x hx
  have h1 : ∀ i, fd1 N ℓ S (fun j ↦ b.coord i (v j)) x =
      if hx : x < k then b.coord i (c ⟨x, hx⟩) else 0 := fun i ↦
    fd1_correct (c := fun x ↦ b.coord i (c x)) hN hN64 ⟨hnd, hlen, hS, e, fun j hj hje ↦ by
      show b.coord i (v j) = _
      rw [he j hj hje, encN_coord]⟩ x hx
  simp only [fd1F, h1]
  split_ifs with hk
  · simp only [Module.Basis.coord_apply]
    exact b.sum_repr _
  · simp
theorem exists_novel {ℓ d : ℕ} (hℓ : ℓ ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ) (P : F[X]) (hP : P.natDegree ≤ d) :
    ∃ c : Fin (d + 1) → F, P = ∑ x : Fin (d + 1), C (c x) * novM ptK x :=
  novel_expand (ptK_injOn hℓ) (d + 1) hd P (by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    have : d + 1 ≤ j := by exact_mod_cast hj
    exact coeff_eq_zero_of_natDegree_lt (by omega))
def wAtN {n : ℕ} (w : Fin n → F) (j : ℕ) : F := if h : j < n then w ⟨j, h⟩ else 0
variable {ℓ : ℕ} {dom : Fin (2 ^ ℓ) ↪ F}
theorem eval_dom (hdom : ∀ j, dom j = algebraMap BF64 F (ptK j)) {k : ℕ} (c : Fin k → F)
    (j : Fin (2 ^ ℓ)) : (∑ x : Fin k, C (c x) * novM ptK x).eval (dom j) = encN ptK c j := by
  rw [hdom, encN_eq_eval]
open Classical in
noncomputable def agreeS (ℓ k : ℕ) (good : ℕ → Prop) : List ℕ :=
  ((List.range (2 ^ ℓ)).filter fun j ↦ decide (good j)).take (k + 2)
theorem agreeS_spec {k m : ℕ} {good : ℕ → Prop} {T : Tup F m} {w : Wd F (2 ^ ℓ) m}
    (hg : ∀ j (h : j < 2 ^ ℓ), good j ↔ (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ agree dom T w)
    (hA : k + 2 ≤ (agree dom T w).card) :
    (agreeS ℓ k good).Nodup ∧ (agreeS ℓ k good).length = k + 2 ∧
      ∀ j ∈ agreeS ℓ k good, ∃ h : j < 2 ^ ℓ, (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ agree dom T w := by
  classical
  have hmem : ∀ j, j ∈ (List.range (2 ^ ℓ)).filter (fun j ↦ decide (good j)) ↔
      ∃ h : j < 2 ^ ℓ, (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ agree dom T w := by
    intro j
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (hg j h1).1 h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, (hg j h1).2 h2⟩⟩
  have hcard : (agree dom T w).card ≤ ((List.range (2 ^ ℓ)).filter (fun j ↦ decide (good j))).length := by
    rw [← Finset.card_map Fin.valEmbedding]
    refine (Finset.card_le_card fun x hx ↦ ?_).trans (List.toFinset_card_le _)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    exact List.mem_toFinset.2 ((hmem a).2 ⟨a.2, ha⟩)
  refine ⟨((List.nodup_range).filter _).sublist (List.take_sublist _ _), ?_,
    fun j hj ↦ (hmem j).1 (List.mem_of_mem_take hj)⟩
  rw [agreeS, List.length_take]
  convert min_eq_left (hA.trans hcard)
abbrev CT (F : Type) (m : ℕ) : Type := (Fin m → Bool) → ℕ → F
def RepT {m : ℕ} (d : ℕ) (Tc : CT F m) (T : Tup F m) : Prop :=
  ∀ u, T u = ∑ x : Fin (d + 1), C (Tc u x) * novM ptK x
def goodAt {m : ℕ} (d : ℕ) (Tc : CT F m) (w : Wd F (2 ^ ℓ) m) (j : ℕ) : Prop :=
  ∀ u, encN ptK (fun x : Fin (d + 1) ↦ Tc u x) j = wAtN (w u) j
noncomputable def stepD {m : ℕ} (N d : ℕ) (dom : Fin (2 ^ ℓ) ↪ F) (Q : Wd F (2 ^ ℓ) (m + 1))
    (ch : F × F) (Tc : CT F m) : CT F (m + 1) :=
  fun v x ↦ fd1F b N ℓ (agreeS ℓ (d + 1) (goodAt d Tc (foldQ dom ch.1 ch.2 Q))) (wAtN (Q v)) x
noncomputable def descD {m : ℕ} (N d : ℕ) (dom : Fin (2 ^ ℓ) ↪ F) :
    (j : ℕ) → List (F × F) → Wd F (2 ^ ℓ) (m + j) → CT F m → CT F (m + j)
  | 0, _, _, Tc => Tc
  | j + 1, ch, Q, Tc => stepD b N d dom Q (ch.headD (0, 0))
      (descD N d dom j ch.tail (foldQ dom (ch.headD (0, 0)).1 (ch.headD (0, 0)).2 Q) Tc)
end
end Lvm6.X
end ScopeLvm6XDesc
