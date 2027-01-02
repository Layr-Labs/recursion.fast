import JointPrice2L
import PackedDigest
import PackedBundle0323
import PackedBundle0301

/-! ## S2SharedDomain: 2-layer (`Fin 2`) DomainLog completion & uniform projection.
Connects `JointPrice2L.excluded_2L` (`33 / 2^264 <= 124 / 2^264`) and `JointPrice2L.joint_lists32_2L`
to the random-oracle completion over `Fin 2` (`16,777,216` L0 sites, `2,097,152` L1 sites). -/
namespace Packed674.S2.JointDomain2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.V Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open Adaptive.DensePruning Table
open LatePoint (Coordinate lanes lanes_injective)
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
noncomputable section

abbrev domainSize := JointPrice2L.points
abbrev Position (l : Fin 2) := Fin (domainSize l)
abbrev Hidden (l : Fin 2) (log : Log) :=
  {i : Fin (domainSize l) // DomainLog.lookup log l.val (i.val / 4) = none}

/-- Missing digest queries at a level, indexed by the 4-point group in the last 8 bytes of the request. -/
abbrev HiddenGroup (l : Fin 2) (log : Log) :=
  {g : Fin (domainSize l / 4) // DomainLog.lookup log l.val g.val = none}

theorem domain_groups (l : Fin 2) : 4 * (domainSize l / 4) = domainSize l := by
  fin_cases l <;> decide

def hiddenKey {l : Fin 2} {log : Log} (g : HiddenGroup l log) : ByteArray :=
  DomainLog.request l.val g.val.val

theorem hiddenKey_missing {l : Fin 2} {log : Log} (g : HiddenGroup l log) :
    hiddenKey g ∉ log.map Prod.fst := by
  intro h
  obtain ⟨e, he, hq⟩ := List.mem_map.mp h
  exact List.find?_eq_none.mp g.property e he (decide_eq_true hq)

theorem hiddenKey_injective {l : Fin 2} {log : Log} :
    Function.Injective (hiddenKey (l := l) (log := log)) := by
  intro g h e
  have eq := congrArg (fun q : ByteArray => (packBytes q.data.toList).getD 1 0) e
  unfold hiddenKey at eq
  rw [(DomainLog.request_words _ _).2, (DomainLog.request_words _ _).2] at eq
  have bound : domainSize l / 4 ≤ 2^64 := by fin_cases l <;> decide
  have he := congrArg BitVec.toNat eq
  rw [toNat_toWord (lt_of_lt_of_le g.val.isLt bound),
    toNat_toWord (lt_of_lt_of_le h.val.isLt bound)] at he
  exact Subtype.ext (Fin.ext he)

def hiddenSplit (l : Fin 2) (log : Log) :
    Hidden l log ≃ HiddenGroup l log × Fin 4 where
  toFun i := (⟨⟨i.val.val / 4, by have := domain_groups l; omega⟩, i.property⟩,
    ⟨i.val.val % 4, by omega⟩)
  invFun x := ⟨⟨4 * x.1.val.val + x.2.val, by have := domain_groups l; omega⟩, by
    dsimp only
    rw [show (4 * x.1.val.val + x.2.val) / 4 = x.1.val.val by omega]
    exact x.1.property⟩
  left_inv i := by apply Subtype.ext; apply Fin.ext; dsimp only; omega
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext; apply Fin.ext; dsimp only; omega
    · apply Fin.ext; dsimp only; omega

private theorem lane_card : Fintype.card Digest = Fintype.card (Fin 4 → Coordinate) := by
  calc
    _ = 2^256 := fintype_card_digest
    _ = (2^64)^4 := by rw [← pow_mul]
    _ = Fintype.card Coordinate ^ Fintype.card (Fin 4) :=
      congrArg₂ (fun x y : Nat => x^y) (Fintype.card_fin (2^64)).symm (Fintype.card_fin 4).symm
    _ = _ := Fintype.card_fun.symm

def digestLanes : Digest ≃ (Fin 4 → Coordinate) :=
  Equiv.ofBijective LatePoint.lanes ((Fintype.bijective_iff_injective_and_card LatePoint.lanes).mpr
    ⟨lanes_injective, lane_card⟩)

def digestCompletion (l : Fin 2) (log : Log) :
    (HiddenGroup l log → Digest) ≃ (Hidden l log → Coordinate) :=
  ((Equiv.refl (HiddenGroup l log)).arrowCongr digestLanes).trans
    ((Equiv.curry _ _ _).symm.trans ((hiddenSplit l log).symm.arrowCongr (Equiv.refl _)))

theorem digestCompletion_apply {l : Fin 2} {log : Log}
    (a : HiddenGroup l log → Digest) (i : Hidden l log) :
    (digestCompletion l log a i).val =
      Wire.le (Wire.bytes (a (hiddenSplit l log i).1)) (8 * (i.val.val % 4)) 8 :=
  DomainLog.answer_word _ _ (by omega)

def positions (l : Fin 2) : Hidden l [] ≃ Position l where
  toFun i := i.val
  invFun i := ⟨i, rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

def iid (l : Fin 2) : (HiddenGroup l [] → Digest) ≃ (Position l → Word) :=
  (digestCompletion l []).trans ((positions l).arrowCongr wordEquiv.symm)

theorem iid_apply (l : Fin 2) (a : HiddenGroup l [] → Digest) (i : Position l) :
    (iid l a i).toNat =
    Packed674.Layer.little ⟨(a (hiddenSplit l [] ((positions l).symm i)).1).toArray⟩
      (8 * (i.val % 4)) 8 := by
  rw [Packed674.Layer.little_eq _ _ (by omega)]
  exact digestCompletion_apply a ((positions l).symm i)

abbrev Block (l : Fin 2) (L : Log) := HiddenGroup l L → Digest
abbrev Completion (L : Log) := Block 0 L × Block 1 L

def two (L : Log) (a : Finset (Block 0 L)) (b : Finset (Block 1 L)) : Finset (Completion L) :=
  (a ×ˢ univ) ∪ (univ ×ˢ b)

def keys : Finset ByteArray :=
  univ.biUnion fun l : Fin 2 =>
    (range (domainSize l / 4)).image (DomainLog.request l.val)

theorem mem_keys (l : Fin 2) (g : Nat) (hg : g < domainSize l / 4) :
    DomainLog.request l.val g ∈ keys :=
  mem_biUnion.mpr ⟨l, mem_univ _, mem_image.mpr ⟨g, mem_range.mpr hg, rfl⟩⟩

abbrev Missing (L : Log) := HiddenGroup 0 L ⊕ HiddenGroup 1 L

def groupKey {l : Fin 2} {L : Log} (g : HiddenGroup l L) : ↥keys :=
  ⟨hiddenKey g, mem_keys l _ g.val.isLt⟩

theorem group_level {l m : Fin 2} {L : Log} {g : HiddenGroup l L} {h : HiddenGroup m L}
    (e : groupKey g = groupKey h) : l = m := by
  have t := congrArg (fun q : ↥keys => (packBytes q.val.data.toList).getD 0 0) e
  dsimp only [groupKey, hiddenKey] at t
  rw [(DomainLog.request_words _ _).1, (DomainLog.request_words _ _).1] at t
  fin_cases l <;> fin_cases m <;> first | rfl | exact absurd t (by decide)

def missingKey (L : Log) : Missing L → ↥keys :=
  Sum.elim groupKey groupKey

theorem missing_inj (L : Log) : Function.Injective (missingKey L) := by
  rintro (a | a) (b | b) h <;> dsimp only [missingKey, Sum.elim] at h
  all_goals first
    | exact absurd (group_level h) (by decide)
    | have he := hiddenKey_injective (congrArg Subtype.val h)
      subst b
      rfl

theorem complete_group {l : Fin 2} {L : Log} (g : HiddenGroup l L) (u : Assignment keys) :
    Table.complete L u (groupKey g) = u (groupKey g) := by
  have e : answer L (groupKey g).val = none := by
    apply List.find?_eq_none.mpr
    intro x hx h
    exact hiddenKey_missing g (List.mem_map.mpr ⟨x, hx, of_decide_eq_true h⟩)
  simp [Table.complete, e]

def takeMissing (L : Log) (u : Assignment keys) : Missing L → Digest := u ∘ missingKey L

theorem take_complete (L : Log) (u : Assignment keys) :
    takeMissing L (Table.complete L u) = takeMissing L u := by
  funext i
  rcases i with a | a <;> exact complete_group a u

def toBlocks (L : Log) : (Missing L → Digest) ≃ Completion L where
  toFun v := (fun i => v (.inl i), fun i => v (.inr i))
  invFun z := Sum.elim z.1 z.2
  left_inv v := by funext i; rcases i with a | a <;> rfl
  right_inv _ := rfl

def overlay {I K : Type} (e : I → K) (u : K → Digest) (v : I → Digest) (k : K) :=
  if h : ∃ i, e i = k then v h.choose else u k

theorem overlay_apply {I K : Type} (e : I → K) (he : Function.Injective e)
    (u : K → Digest) (v : I → Digest) : (overlay e u v) ∘ e = v := by
  funext i
  have h : ∃ j, e j = e i := ⟨i, rfl⟩
  simp only [Function.comp_apply, overlay, dite_eq_left h]
  exact congrArg v (he h.choose_spec)

def replaceMissing (L : Log) (u : Assignment keys) (v : Missing L → Digest) :
    Assignment keys := overlay (missingKey L) u v

theorem restrict_replace (L : Log) (u : Assignment keys) (v : Missing L → Digest) :
    takeMissing L (replaceMissing L u v) = v :=
  overlay_apply _ (missing_inj L) u v

theorem replace_twice (L : Log) (u : Assignment keys) (v : Missing L → Digest) :
    replaceMissing L (replaceMissing L u v) (takeMissing L u) = u := by
  funext k
  by_cases h : ∃ i, missingKey L i = k
  · simp only [replaceMissing, overlay, dite_eq_left h, takeMissing, Function.comp_apply, h.choose_spec]
  · simp only [replaceMissing, overlay, dite_eq_right h]

abbrev Pairing (L : Log) := Assignment keys × (Missing L → Digest)

def swapMissing (L : Log) : Pairing L ≃ Pairing L where
  toFun x := (replaceMissing L x.1 x.2, takeMissing L x.1)
  invFun x := (replaceMissing L x.1 x.2, takeMissing L x.1)
  left_inv x := by simp [replace_twice, restrict_replace]
  right_inv x := by simp [replace_twice, restrict_replace]

def projected (L : Log) (u : Assignment keys) : Completion L :=
  toBlocks L (takeMissing L (complete L u))

theorem uniform_projection (L : Log) (f : Completion L → ℝ≥0) :
    (∑ u : Assignment keys, f (projected L u)) / Fintype.card (Assignment keys) =
    (∑ z, f z) / Fintype.card (Completion L) := by
  have hs := Fintype.sum_equiv (swapMissing L) (fun x => f (toBlocks L x.2))
    (fun x => f (projected L x.1)) (by
      intro x
      simp only [projected, take_complete, swapMissing, Equiv.coe_fn_mk, restrict_replace])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
  have ht := Fintype.sum_equiv (toBlocks L) (fun z => f (toBlocks L z)) f (fun _ => rfl)
  simp only [ht, sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Fintype.card_congr (toBlocks L)] at hs
  rw [div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero), mul_comm, mul_comm (∑ z, f z)]
  exact hs.symm

attribute [local instance] ShortLayer0_2LBound.word64Fintype
attribute [local irreducible] Finset.univ Fintype.card Finset.card JointPrice2L.excluded_2L JointPrice2L.badProduct2L JointPrice2L.exceptional

def embed64 : BitVec 64 ↪ E2 := embed
def words : Completion [] ≃ ((Fin 27262976 → BitVec 64) × (Fin 10485760 → BitVec 64)) :=
  Equiv.prodCongr (iid 0) (iid 1)

private theorem liftEvent {X Y : Type} [Fintype X] {instY : Fintype Y}
    (e : X ≃ Y) (s : Finset Y) (h : s.card * 2^264 ≤ (42 + 1 + (19 + 1)) * @Fintype.card Y instY) :
    ∃ S : Finset X, S.card * 2^264 ≤ 63 * Fintype.card X ∧ ∀ x, e x ∈ s → x ∈ S := by
  refine ⟨s.map e.symm.toEmbedding, ?_, fun x hx => mem_map.mpr ⟨e x, hx, e.symm_apply_apply _⟩⟩
  rw [card_map, @Fintype.card_congr X Y _ instY e]
  exact h

private theorem event :
    ∃ S : Finset (Completion []), S.card * 2^264 ≤ 63 * Fintype.card (Completion []) ∧
      ∀ x, words x ∈ JointPrice2L.excluded_2L embed64 → x ∈ S :=
  liftEvent (instY := _) words (JointPrice2L.excluded_2L embed64) (JointPrice2L.joint_2L embed64)

def excluded := event.choose

theorem joint : excluded.card * 2^264 ≤ 63 * Fintype.card (Completion []) :=
  event.choose_spec.1

/-- 32-lane (`f = 32`, `C0 <= 32`) list bounds for both S2 layers from a single good domain draw. -/
theorem lists32 {z : Completion []} (hz : z ∉ excluded) :
    JointPrice2L.ListLimit32 embed64 (words z).1 11182 62000 18 77 ∧
    JointPrice2L.ListLimit32 embed64 (words z).2 354 3000 15 77 :=
  JointPrice2L.joint_lists32_2L embed64 (fun h => hz (event.choose_spec.2 z h))

theorem few {z : Completion []} (hz : z ∉ excluded) :
    ¬ JointPrice2L.Repeats 19 (words z).1 ∧ ¬ JointPrice2L.Repeats 16 (words z).2 := by
  have h : words z ∉ JointPrice2L.excluded_2L embed64 :=
    fun h => hz (event.choose_spec.2 z h)
  unfold JointPrice2L.excluded_2L JointPrice2L.badProduct2L JointPrice2L.exceptional at h
  simp only [mem_union, mem_product, mem_univ, mem_filter, true_and, and_true, not_or] at h
  exact ⟨h.1.2, h.2.2⟩

private theorem initial_aux {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] (s : Finset α)
    (h : s.card * 2^264 ≤ 63 * Fintype.card α) :
    (∑ z, if z ∈ s then (1 : ℝ≥0) else 0) / Fintype.card α ≤ (63 : ℝ≥0) / 2^264 := by
  have hp : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter,
    div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast h

def risk2L (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys,
    if projected [] (Table.complete L u) ∈ excluded then (1 : ℝ≥0) else 0) /
    Fintype.card (Assignment keys)

theorem initial : risk2L [] ≤ (63 : ℝ≥0) / 2^264 := by
  have eq (u : Assignment keys) : Table.complete [] u = u := by funext i; rfl
  simp only [risk2L, eq]
  rw [uniform_projection [] (fun z => if z ∈ excluded then 1 else 0)]
  exact initial_aux excluded joint

theorem step (L : Log) (q : ByteArray) (hf : q ∉ L.map Prod.fst) :
    (2^256 : ℝ≥0)⁻¹ * ∑ d : Digest, risk2L (L ++ [(q, d)]) = risk2L L := by
  unfold risk2L
  rw [← Finset.sum_div, ← mul_div_assoc]
  by_cases h : q ∈ keys
  · have fresh : answer L q = none := by
      apply List.find?_eq_none.mpr
      intro e he hm
      exact hf (List.mem_map.mpr ⟨e, he, of_decide_eq_true hm⟩)
    have eq (d : Digest) (u : Assignment keys) :
        Table.complete (L ++ [(q, d)]) u = Table.complete L (Function.update u ⟨q, h⟩ d) :=
      complete_fresh L u ⟨q, h⟩ d fresh
    simp only [eq]
    rw [swap_average (D := keys) ⟨q, h⟩ (fun u =>
      if projected [] (Table.complete L u) ∈ excluded then 1 else 0)]
  · simp only [complete_other L _ _ h, avg_const]

end
end Packed674.S2.JointDomain2L
