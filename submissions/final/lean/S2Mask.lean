import S2SharedDomain
import S2Layer
import PackedBundle0333

/-! ## S2Mask: 2-layer (`H0 = 25`, `H1 = 23`) repeat-mask bound (`maskRate2L`, `mask_initial2L`,
`mask_martingale2L`, `mask_min2L`). Uses 3-tier `maskLimit2L` (`multi 3 -> 2^18`, `multi 2 -> 4`,
`multi 1 -> 2`, else `1`) so `H0 = 25` (`n ≤ 2^25`, `15*r` scale) stays within `1 + 2^-13`,
preserving `maskRate2L [] ≤ (1895 + 1/4) / 2^139` with massive `packed_rate` margin. -/
namespace Packed674.S2.JointDomain2L
open RecursionFast Lvm Lvm6 Lvm6.Balanced Table Adaptive.DensePruning Finset
open LatePoint (Coordinate)
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
set_option linter.constructorNameAsVariable false

def block (l : Fin 2) (z : Completion []) : Block l [] :=
  match l with
  | 0 => z.1
  | 1 => z.2

theorem block_projected (l : Fin 2) (u : Assignment keys) (g : HiddenGroup l []) :
    block l (projected [] u) g = u (groupKey g) := by
  fin_cases l <;> rfl

theorem logged_coordinate (l : Packed674.S2.Layer2L) (k : Fin 2) (hk : k.val = l.idx)
    (L : Log) (u : Assignment keys) (i : Position k) (v : Nat)
    (h : ((OProg.query (DomainLog.request l.idx (i.val / 4)) fun d =>
            .ret (Packed674.Layer.little ⟨d.toArray⟩ (8 * (i.val % 4)) 8)).runLog L) = some v) :
    (iid k (block k (projected [] (Table.complete L u))) i).toNat = v := by
  rw [iid_apply, block_projected]
  rw [OProg.runLog] at h
  let g := (hiddenSplit k [] ((positions k).symm i)).1
  have eq : (groupKey g).val = DomainLog.request l.idx (i.val / 4) := by
    change DomainLog.request k.val (i.val / 4) = _
    rw [hk]
  unfold Table.complete
  change Packed674.Layer.little ⟨(((answer L (groupKey g).val).map Prod.snd).getD (u (groupKey g))).toArray⟩ _ _ = _
  rw [eq, answer]
  cases e : L.find? (fun x => decide (x.1 = DomainLog.request l.idx (i.val / 4))) with
  | none => simp [e] at h
  | some x => simpa [e, OProg.runLog] using h

private theorem outside (z : Completion []) (s : ∀ l, Finset (Block l []))
    (h : z ∉ two [] (s 0) (s 1)) (l : Fin 2) : block l z ∉ s l := by
  have hm : z.1 ∉ s 0 ∧ z.2 ∉ s 1 := by
    simpa only [two, mem_union, mem_product, mem_univ, and_true, true_and, not_or] using h
  fin_cases l
  · exact hm.1
  · exact hm.2

def coordinates (u : Assignment keys) (k : Fin 2) : Position k → Word :=
  iid k (block k (projected [] u))

attribute [local irreducible] two projected keys

variable {n r : ℕ}

def mateOrder (x y : Fin n) (d : Bool) :=
  if d then (x, y) else (y, x)

theorem mateOrder_inj {x y u v : Fin n} {a b : Bool}
    (hxy : y < x) (huv : v < u)
    (e : mateOrder x y a = mateOrder u v b) : x = u ∧ y = v ∧ a = b := by
  cases a <;> cases b <;> simp [mateOrder] at e ⊢ <;> omega

theorem ordered_count (n r : ℕ) (S : Type) [Fintype S] :
    Fintype.card {w : Fin n → S // Lvm6.Balanced.Repeats r w} * Fintype.card S ^ r * 2^r ≤
      (n * n) ^ r * Fintype.card S ^ n := by
  let Bad := {w : Fin n → S // Lvm6.Balanced.Repeats r w}
  have hw (w : Bad) := w.property
  unfold Lvm6.Balanced.Repeats at hw
  choose a b hi he using hw
  let enc : (Bad × (Fin r → S)) × (Fin r → Bool) →
      (Fin r → Fin n × Fin n) × (Fin n → S) :=
    fun p ↦ (fun i => mateOrder (a p.1.1 i) (b p.1.1 i) (p.2 i),
      overwrite (a p.1.1) p.1.1.val p.1.2)
  have hinj : Function.Injective enc := by
    rintro ⟨⟨w, v⟩, d⟩ ⟨⟨w', v'⟩, d'⟩ h
    simp only [enc, Prod.mk.injEq] at h
    have e (i : Fin r) := mateOrder_inj (he w i).1 (he w' i).1 (congrFun h.1 i)
    have ha := funext fun i => (e i).1
    have hb := funext fun i => (e i).2.1
    have hd := funext fun i => (e i).2.2
    have h' := he w'
    have eq := h.2
    rw [← ha, ← hb] at h'
    rw [← ha] at eq
    obtain ⟨e₁, e₂⟩ := Lvm6.Balanced.recover (hi w) (he w) h' eq
    exact Prod.ext (Prod.ext (Subtype.ext e₁) e₂) hd
  simpa only [Bad, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
    Fintype.card_le_of_injective enc hinj

/-- Scale bound for `n ≤ 2^25` (`H0 = 25`): `n^2 ≤ 2^50`, yielding `64 - 50 + 1 = 15` bits per repeat! -/
theorem ordered_scale25 (n r : Nat) (hn : n ≤ 2^25) (S : Type) [Fintype S]
    (hs : Fintype.card S = 2^64) :
    Fintype.card {w : Fin n → S // Lvm6.Balanced.Repeats r w} * 2^(15 * r) ≤ Fintype.card S ^ n := by
  have hn' : n * n ≤ 2^50 :=
    (Nat.mul_le_mul hn hn).trans (by decide)
  have ex : (2 : Nat)^(15 * r) * 2^(50 * r) = Fintype.card S ^ r * 2^r := by
    rw [hs, ← pow_add, ← pow_mul, ← pow_add, show 15 * r + 50 * r = 64 * r + r by omega]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2 : Nat)^(50 * r) by positivity)
  rw [Nat.mul_assoc, ex, ← Nat.mul_assoc]
  apply (ordered_count n r S).trans
  rw [Nat.mul_comm (Fintype.card S ^ n), pow_mul 2 50]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn' r)

theorem repeat_scale25 (n r : Nat) (hn : n ≤ 2^25) (S : Type) [Fintype S]
    (hs : Fintype.card S = 2^64) :
    (univ.filter fun w : Fin n → S => Lvm6.Balanced.Repeats r w).card * 2^(15 * r) ≤
      Fintype.card (Fin n → S) := by
  simpa only [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] using
    ordered_scale25 n r hn S hs

def multiSetAt (r : Nat) (l : Fin 2) : Finset (Block l []) :=
  univ.filter fun a => Lvm6.Balanced.Repeats r (iid l a)

theorem multi_count (r : Nat) (l : Fin 2) :
    (multiSetAt r l).card * 2^(15 * r) ≤ Fintype.card (Block l []) := by
  let eqv : Word ≃ Coordinate := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
  let _ : Fintype Word := Fintype.ofEquiv Coordinate eqv.symm
  have hw : Fintype.card Word = 2^64 := (Fintype.card_congr eqv).trans (Fintype.card_fin _)
  have h := ordered_scale25 (domainSize l) r (by fin_cases l <;> decide) Word hw
  have e := Equiv.subtypeEquiv (iid l)
    (p := fun z => Lvm6.Balanced.Repeats r (iid l z)) (q := fun w => Lvm6.Balanced.Repeats r w) (fun _ => Iff.rfl)
  rw [multiSetAt, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_congr (iid l),
    Fintype.card_fun, Fintype.card_fin]
  exact h

theorem two_scale (r : Nat) (L : Log) (a : Finset (Block 0 L)) (b : Finset (Block 1 L))
    (ha : a.card * 2^(15 * r) ≤ Fintype.card (Block 0 L))
    (hb : b.card * 2^(15 * r) ≤ Fintype.card (Block 1 L)) :
    (two L a b).card * 2^(15 * r) ≤ 2 * Fintype.card (Completion L) := by
  unfold two
  refine le_trans (Nat.mul_le_mul_right _ (card_union_le _ _)) ?_
  simp only [card_product, card_univ, Fintype.card_prod, Nat.add_mul]
  have z := Nat.mul_le_mul_right (Fintype.card (Block 1 L)) ha
  have o := Nat.mul_le_mul_left (Fintype.card (Block 0 L)) hb
  have h1 : a.card * Fintype.card (Block 1 L) * 2^(15 * r) ≤
      Fintype.card (Block 0 L) * Fintype.card (Block 1 L) := by
    calc a.card * Fintype.card (Block 1 L) * 2^(15 * r)
        = a.card * 2^(15 * r) * Fintype.card (Block 1 L) := by ring
      _ ≤ Fintype.card (Block 0 L) * Fintype.card (Block 1 L) := z
  have h2 : Fintype.card (Block 0 L) * b.card * 2^(15 * r) ≤
      Fintype.card (Block 0 L) * Fintype.card (Block 1 L) := by
    calc Fintype.card (Block 0 L) * b.card * 2^(15 * r)
        = Fintype.card (Block 0 L) * (b.card * 2^(15 * r)) := by ring
      _ ≤ Fintype.card (Block 0 L) * Fintype.card (Block 1 L) := o
  have hsum := Nat.add_le_add h1 h2
  linarith

theorem rare_scale (r : Nat) {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] (s : Finset α)
    (h : s.card * 2^(15 * r) ≤ 2 * Fintype.card α) :
    (∑ z, if z ∈ s then (1 : ℝ≥0) else 0) / Fintype.card α ≤ (2 / 2^(15 * r)) := by
  have hq : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter,
    div_le_div_iff₀ hq (by positivity)]
  exact_mod_cast h

theorem projected_scale (r : Nat) (L : Log) (s : Finset (Completion L))
    (h : s.card * 2^(15 * r) ≤ 2 * Fintype.card (Completion L)) :
    (∑ u : Assignment keys, if projected L u ∈ s then (1 : ℝ≥0) else 0) ≤
      Fintype.card (Assignment keys) * (2 / 2^(15 * r)) := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [mul_comm, ← div_le_iff₀ hp]
  have hh := uniform_projection L (fun z => if z ∈ s then 1 else 0)
  exact hh.le.trans (rare_scale r s h)

def multi (r : Nat) (u : Assignment keys) : Prop :=
  projected [] u ∈ two [] (multiSetAt r 0) (multiSetAt r 1)

theorem fewer (r : Nat) {u : Assignment keys} (h : ¬ multi r u) (l : Fin 2) :
    ¬ Lvm6.Balanced.Repeats r (coordinates u l) := by
  intro hr
  exact outside (projected [] u) (multiSetAt r) h l
    (mem_filter.mpr ⟨mem_univ _, hr⟩)

theorem multi_bound (r : Nat) :
    (∑ u : Assignment keys, if multi r u then (1 : ℝ≥0) else 0) ≤
      Fintype.card (Assignment keys) * (2 / 2^(15 * r)) := by
  have h := two_scale r [] (multiSetAt r 0) (multiSetAt r 1)
    (multi_count r 0) (multi_count r 1)
  refine le_trans ?_ (projected_scale r [] _ h)
  apply sum_le_sum
  intro u _
  by_cases hu : multi r u
  · rw [ite_eq_left hu, ite_eq_left (show projected [] u ∈ _ from hu)]
  · rw [ite_eq_right hu, ite_eq_right (show projected [] u ∉ _ from hu)]

theorem few_redundant {n r : Nat} {S : Type} (x : Fin n → S) (h : ¬ Lvm6.Balanced.Repeats r x) :
    (redundant x).card < r := by
  by_contra! hlarge
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card ↥(redundant x) by
      simpa only [Fintype.card_fin, Fintype.card_coe] using hlarge)
  have ex (i : Fin r) := (mem_filter.mp (a i).property).2
  choose b hb using ex
  exact h ⟨fun i => (a i).val, b, fun _ _ he => a.injective (Subtype.ext he), hb⟩

theorem fewer_card (r : Nat) {u : Assignment keys} (h : ¬ multi r u) (l : Fin 2) :
    (redundant (coordinates u l)).card < r :=
  few_redundant _ (fewer r h l)

/-- 3-tier mask limit supporting `Repeats 19` (`2^18 = 262,144`) at `H0 = 25` (`15*r` scale):
    `E[maskLimit] ≤ 1 + 2/2^15 + 2*(2/2^30) + 262144*(2/2^45) ≤ 1 + 2^-13`! -/
def maskLimit (u : Assignment keys) : Nat :=
  if multi 3 u then 262144 else if multi 2 u then 4 else if multi 1 u then 2 else 1

theorem choices_le {u : Assignment keys} (l : Fin 2)
    (hr : ¬ Lvm6.Balanced.Repeats 19 (coordinates u l)) :
    (Machine.Charts.choices (coordinates u l)).card ≤ maskLimit u := by
  unfold maskLimit
  rw [Machine.Charts.choices, card_powerset]
  split
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (few_redundant _ hr))
  next h3 =>
    split
    · exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (fewer_card 3 h3 l))
    next h2 =>
      split
      · exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (fewer_card 2 h2 l))
      next h1 =>
        rw [show (redundant (coordinates u l)).card = 0 by
          exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (fewer_card 1 h1 l)), pow_zero]

attribute [local irreducible] multi

theorem mask_pos (u : Assignment keys) : 1 ≤ maskLimit u := by
  unfold maskLimit
  split_ifs <;> decide

theorem mask_mean :
    (∑ u : Assignment keys, (maskLimit u : ℝ≥0)) ≤
      Fintype.card (Assignment keys) *
        (1 + 2 / 2^15 + (2 / 2^30) * 4 + (2 / 2^45) * 262144 : ℝ≥0) := by
  have h (u : Assignment keys) : (maskLimit u : ℝ≥0) ≤
      1 + (if multi 1 u then (1 : ℝ≥0) else 0) +
        (if multi 2 u then (1 : ℝ≥0) else 0) * 4 +
        (if multi 3 u then (1 : ℝ≥0) else 0) * 262144 := by
    unfold maskLimit
    split_ifs <;> norm_num
  apply (sum_le_sum (fun u _ => h u)).trans
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← sum_mul, ← sum_mul, mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc]
  exact add_le_add (add_le_add (add_le_add le_rfl (multi_bound 1))
    (mul_le_mul_of_nonneg_right (multi_bound 2) zero_le))
    (mul_le_mul_of_nonneg_right (multi_bound 3) zero_le)

def maskRate (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys, (maskLimit (Table.complete L u) : ℝ≥0) * ε4_nn) /
    Fintype.card (Assignment keys)

theorem mask_initial : maskRate [] ≤ (1895 + 1 / 4 : ℝ≥0) / 2^139 := by
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  have e (u : Assignment keys) : Table.complete [] u = u := by funext i; rfl
  unfold maskRate
  simp only [e]
  rw [← sum_mul, div_le_iff₀ pos, mul_comm _ (Fintype.card (Assignment keys) : ℝ≥0)]
  apply (mul_le_mul_of_nonneg_right mask_mean zero_le).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [← NNReal.coe_le_coe]
  unfold ε4_nn
  push_cast
  norm_num [epsIBNum4_120]

theorem mask_martingale (L : Log) (q : ByteArray) (hf : q ∉ L.map Prod.fst) :
    (2^256 : ℝ≥0)⁻¹ * ∑ d : Digest, maskRate (L ++ [(q, d)]) = maskRate L := by
  unfold maskRate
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
    rw [swap_average (D := keys) ⟨q, h⟩ (fun u => (maskLimit (Table.complete L u) : ℝ≥0) * ε4_nn)]
  · simp only [complete_other L _ _ h, avg_const]

theorem mask_min (L : Log) : ε4_nn ≤ maskRate L := by
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [maskRate, le_div_iff₀ pos, mul_comm]
  apply le_trans (b := ∑ _u : Assignment keys, ε4_nn)
  · rw [sum_const, card_univ, nsmul_eq_mul]
  · exact sum_le_sum fun u _ => le_mul_of_one_le_left zero_le (by exact_mod_cast mask_pos _)

end
end Packed674.S2.JointDomain2L
