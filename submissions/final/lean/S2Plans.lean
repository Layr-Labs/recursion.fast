import S2Law
import S2SharedLate
import PackedBundle0356

/-! ## S2Plans: 2-layer (`Fin 2`, `drawAt2L = ![220, 249]`, `seedRootAt2L = ![2, 183]`)
Fiat-Shamir plans, draw tests, and retrospective Merkle pool (`privateRetro2L`, `budget2L`,
`priced2L`). Direct 2-layer port of `PrivateLate.lean` + `PrivatePlans.lean`. -/
namespace Packed674.S2.JointDomain2L
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced Lvm6.Balanced.Table Finset
open Packed674.S2 Packed674.S2.Layer2L Packed674.S2.JointBinding2L Packed674.S2.JointLedger2L
open Packed674.S2.JointLate2L Packed674.S2.TrialDraw2L
open Packed674.Machine (Future Quiet Test Demand Dispatch schedule selectTest chooseTest merkle_plan Chain history)
open Packed674.Machine.Future (Plan capital advance track track_add risk totalRisk)
open Packed674.Machine.Chain (queryAt)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false

attribute [local irreducible] keys maskLimit

/-! ### 1. Exact 2-layer chain positions & retrospective root obligation -/

def drawAt2L : Fin 2 → Nat := ![220, 249]

theorem drawAt2L_injective : Function.Injective drawAt2L := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

def drawPast2L (k : Fin 2) (t : Log) : Log := if k = 1 then t.tail else t
def drawSpan2L (k : Fin 2) : Nat := if k = 1 then 248 else drawAt2L k

def seedRootAt2L : Fin 2 → Nat := ![2, 183]

def privateChargedRoot2L (k : Fin 2) (t : Log) : Digest :=
  let q := queryAt (drawPast2L k t) (seedRootAt2L k)
  win q (q.size - 40)

def privateRootOf2L (k : Fin 2) (L : Log) (j : Nat) : Digest :=
  if hj : j < L.length then
    privateChargedRoot2L k (history L L[j].1)
  else Lvm.zeroDigest

def privateRetro2L : Log → Prop := retro2L privateRootOf2L

theorem privateRetro2L_law : JointLedger2L.RetroLaw privateRetro2L :=
  retro2L_law privateRootOf2L

/-! ### 2. Domain-key separation (`Separate`, `Away`, `Plans`) -/

def Separate (p : Plan) : Prop :=
  ∀ L q a, q ∈ keys → capital p (L ++ [(q, a)]) ≤ capital p L

def Away : Future → Prop
  | .done _ => True
  | .ask q f => q ∉ keys ∧ ∀ a, Away (f a)

theorem key_length {q : ByteArray} (hq : q ∈ keys) : q.size = 16 := by
  unfold keys at hq
  obtain ⟨l, _, hl⟩ := mem_biUnion.mp hq
  obtain ⟨g, _, rfl⟩ := mem_image.mp hl
  exact DomainLog.length_request _ _

theorem digest_away (d : Digest) : digestBytes d ∉ keys := by
  intro h
  have e := key_length h
  rw [show (digestBytes d).size = 32 from d.size_toArray] at e
  exact (by decide : (32 : Nat) ≠ 16) e

theorem advance_away (q : ByteArray) (a : Digest) {x : Future} (h : Away x) :
    Away (advance q a x) := by
  cases x with
  | done => exact h
  | ask k f =>
    rw [advance]
    split
    · rw [Away] at h; exact h.2 a
    · exact h

theorem track_away (p : Plan) (ok : ∀ L q a, Away (p.issue L q a)) (L : Log) :
    ∀ x ∈ track p L, Away x := by
  induction L using List.reverseRecOn with
  | nil => simp [track, List.reverseRecOn]
  | append_singleton L e ih =>
    obtain ⟨q, a⟩ := e
    rw [track_add]
    split
    · simp
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ok ..
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    exact advance_away _ _ (ih _ hy)

theorem separate_of_away (p : Plan) (ok : ∀ L q a, Away (p.issue L q a))
    (skip : ∀ L q a, q ∈ keys → p.issue L q a = .done false) : Separate p := by
  intro L q a hq
  have stay : (track p L).map (advance q a) = track p L := by
    refine (List.map_congr_left (f := advance q a) (g := id) (l := track p L) ?_).trans (List.map_id _)
    intro x hx
    have away := track_away p ok L x hx
    cases x with
    | done => rfl
    | ask k f =>
      rw [Away] at away
      rw [advance, ite_eq_right (show q ≠ k from fun e => away.1 (e ▸ hq))]
      rfl
  unfold capital
  rw [track_add]
  split
  · simp [totalRisk]
  · simp [stay, skip _ _ _ hq, totalRisk, risk]

abbrev Plans := ∀ u : Assignment keys, Fin (maskLimit u) → Future.Plan

namespace Plans

def funds (p : Plans) (u : Assignment keys) (L : Log) : ℝ≥0 :=
  ∑ i, Future.capital (p u i) L

def value (p : Plans) (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys, funds p (complete L u) L) / Fintype.card (Assignment keys)

theorem funds_live (p : Plans) (u : Assignment keys) (L : Log) (h : funds p u L < 1)
    (i : Fin (maskLimit u)) : (Future.book (p u i) L).failed = false := by
  apply Future.total_live
  exact lt_of_le_of_lt (single_le_sum (f := fun i => Future.capital (p u i) L)
    (fun _ _ => zero_le) (mem_univ i)) h

theorem funds_step_with (p : Plans) (u : Assignment keys) {L : Log} {q : ByteArray}
    {E : ℝ≥0} (hE : ∑ i, (p u i).excess L q ≤ E)
    (ne : L ≠ []) (cleanL : ¬ FullBad L) :
    ∑ d : Digest, funds p u (L ++ [(q, d)]) ≤
      (funds p u L + if Quiet L q then (maskLimit u : ℝ≥0) * ε4_nn + E else 0) * 2^256 := by
  unfold funds
  rw [sum_comm]
  apply (sum_le_sum (fun i _ => Future.capital_step (p u i) q ne cleanL)).trans
  rw [← sum_mul, sum_add_distrib]
  refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) zero_le
  by_cases hq : Quiet L q
  · simp only [ite_eq_left hq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add le_rfl hE
  · simp [ite_eq_right hq]

theorem reveal (p : Plans) (sep : ∀ u i, Separate (p u i)) (L : Log) (q : ByteArray)
    (fresh : q ∉ L.map Prod.fst) (hq : q ∈ keys) :
    ∑ d : Digest, value p (L ++ [(q, d)]) ≤ value p L * 2^256 := by
  have none : answer L q = none := by
    apply List.find?_eq_none.mpr
    intro e he hm
    exact fresh (List.mem_map.mpr ⟨e, he, of_decide_eq_true hm⟩)
  let f := fun u : Assignment keys => funds p (complete L u) L
  have swap : (∑ d : Digest, ∑ u, f (Function.update u ⟨q, hq⟩ d)) =
      (∑ u, f u) * 2^256 := by
    rw [← swap_average ⟨q, hq⟩ f, mul_comm _ ((2 : ℝ≥0)^256), mul_inv_cancel_left₀ (by positivity)]
  have step (d : Digest) (u : Assignment keys) :
      funds p (complete (L ++ [(q, d)]) u) (L ++ [(q, d)]) ≤ f (Function.update u ⟨q, hq⟩ d) := by
    rw [complete_fresh L u ⟨q, hq⟩ d none]
    exact sum_le_sum fun i _ => sep _ i L q d hq
  unfold value
  rw [← sum_div, ← mul_div_right_comm]
  exact div_le_div_of_nonneg_right
    ((sum_le_sum fun d _ => sum_le_sum fun u _ => step d u).trans swap.le) zero_le

theorem outside_with (p : Plans) {L : Log} {q : ByteArray} {E : ℝ≥0}
    (hE : ∀ u, ∑ i, (p u i).excess L q ≤ E)
    (ne : L ≠ []) (valid : ¬ FullBad L) (hq : q ∉ keys) :
    ∑ d : Digest, value p (L ++ [(q, d)]) ≤
      (value p L + if Quiet L q then maskRate L + E else 0) * 2^256 := by
  let N := Fintype.card (Assignment keys)
  have hn : (N : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold value
  simp only [complete_other L _ _ hq]
  rw [← sum_div, sum_comm]
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun u _ =>
    funds_step_with p (complete L u) (q := q) (hE _) ne valid)) zero_le)
  rw [← sum_mul, sum_add_distrib, mul_div_right_comm, add_div]
  by_cases h : Quiet L q
  · have hn' : ((Fintype.card (Assignment keys) : ℕ) : ℝ≥0) ≠ 0 := hn
    simp only [ite_eq_left h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ _ hn', maskRate, le_refl]
  · simp only [ite_eq_right h, sum_const_zero, zero_div, le_refl]

theorem zero (p : Plans) (L : Log) (short : L.length ≤ 1) : value p L = 0 := by
  have empty (b : Future.Plan) : Future.track b L = [] := by
    cases L with
    | nil => simp [Future.track, List.reverseRecOn]
    | cons hd tl =>
      cases tl with
      | nil => simpa using Future.track_add b [] hd.1 hd.2
      | cons => simp at short
  unfold value
  rw [sum_eq_zero, zero_div]
  intro u _
  unfold funds
  exact sum_eq_zero fun i _ => by simp only [Future.capital, empty, Future.totalRisk, List.map_nil, List.sum_nil]

end Plans

/-! ### 3. 2-layer draw tests, events, and `priced2L : MaskLaw2L` -/

def primary (u : Assignment keys) : Fin (maskLimit u) := ⟨0, mask_pos u⟩

structure Events2L where
  ordinary : ∀ u : Assignment keys, Fin (maskLimit u) → Log → ByteArray → Log →
    {t : Test // t.excess = 0 ∧ ∀ a, Away (t.run a)}
  sites : Assignment keys → Fin 2 → Log → ByteArray → Log → Finset Nat

def drawTest2L (k : Fin 2) (pre : Log) (S : Finset Nat) : Test :=
  TrialDraw2L.pricedDraw (layerOf k) pre S

theorem draw_excess2L (k : Fin 2) (pre : Log) (S : Finset Nat) :
    (drawTest2L k pre S).excess ≤ logExcess pre :=
  TrialDraw2L.pricedDraw_excess (layerOf k) pre S

theorem more_away2L (l : Layer2L) (bad : List Nat → Prop) (n : Nat) (d : Digest) (ps : List Nat) :
    Away (TrialDraw2L.more l bad n d ps) := by
  induction n generalizing d ps with
  | zero => rw [TrialDraw2L.more, Away]; trivial
  | succ n ih =>
    rw [TrialDraw2L.more, Away]
    exact ⟨digest_away d, fun a => ih _ _⟩

variable (e : Events2L)

def issue2L (u : Assignment keys) (i : Fin (maskLimit u)) : Dispatch := fun pre q t =>
  if h : ∃ k, drawAt2L k = t.length then
    if i = primary u then drawTest2L h.choose pre (e.sites u h.choose pre q t) else Test.skip
  else (e.ordinary u i pre q t).val

theorem draw_hit2L (u : Assignment keys) (k : Fin 2) (pre t : Log) (q : ByteArray)
    (len : t.length = drawAt2L k) :
    issue2L e u (primary u) pre q t = drawTest2L k pre (e.sites u k pre q t) := by
  have h : ∃ j, drawAt2L j = t.length := ⟨k, len.symm⟩
  rw [issue2L, dite_eq_left h, ite_eq_left rfl, drawAt2L_injective (h.choose_spec.trans len)]

/-- 2-layer demand filter using `Layer2L.IsMerkleSize` (`{69, 501, 517}`). -/
def demands2L (f : Dispatch) : Demand := fun pre q t =>
  t = if Layer2L.IsMerkleSize q.size then Test.skip
      else if Chain pre q then f pre q (history pre q) else Test.skip

theorem schedule_demands2L_excess_le (f : Dispatch) (L : Log) (q : ByteArray) {E : ℝ≥0}
    (hf : ∀ t, (f L q t).excess ≤ E) :
    (Packed674.Machine.schedule (demands2L f)).excess L q ≤ E := by
  change (selectTest (demands2L f) L q).excess ≤ E
  unfold selectTest
  split
  · next =>
    set t₀ : Test :=
      if Layer2L.IsMerkleSize q.size then Test.skip
      else if Chain L q then f L q (history L q) else Test.skip
    have hex : ∃ t, demands2L f L q t := ⟨t₀, rfl⟩
    rw [chooseTest, dite_eq_left hex]
    have hspec : hex.choose = t₀ := hex.choose_spec
    rw [hspec]
    dsimp only [t₀]
    split
    · exact zero_le
    · split
      · exact hf _
      · exact zero_le
  · next => exact zero_le

def plans2L : Plans := fun u i => Packed674.Machine.schedule (demands2L (issue2L e u i))

theorem issue_away2L (u : Assignment keys) (i : Fin (maskLimit u)) (L : Log)
    (q : ByteArray) (t : Log) (a : Digest) : Away ((issue2L e u i L q t).run a) := by
  unfold issue2L
  split
  · split
    · change Away (TrialDraw2L.drawFuture _ _ a)
      rw [TrialDraw2L.drawFuture]
      split
      · exact more_away2L ..
      · rw [Away]; trivial
    · exact True.intro
  · exact (e.ordinary u i L q t).property.2 a

theorem plans_separate2L (u : Assignment keys) (i : Fin (maskLimit u)) : Separate (plans2L e u i) := by
  apply separate_of_away
  · intro L q a
    change Away ((selectTest (demands2L (issue2L e u i)) L q).run a)
    unfold selectTest chooseTest
    split_ifs with h ex
    · have eq := ex.choose_spec
      unfold demands2L at eq
      erw [eq]
      split
      · exact True.intro
      split
      · exact issue_away2L ..
      · exact True.intro
    · exact True.intro
    · exact True.intro
  intro L q a hq
  have short : ¬ (Quiet L q ∧ 32 ≤ q.size) := by rw [key_length hq]; omega
  simp only [plans2L, Packed674.Machine.schedule, selectTest, ite_eq_right short, Test.skip]

theorem excess_le2L (u : Assignment keys) (L : Log) (q : ByteArray) :
    ∑ i, (plans2L e u i).excess L q ≤ logExcess L := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (primary u))]
  have other : ∀ i ∈ (Finset.univ : Finset (Fin (maskLimit u))).erase (primary u),
      (plans2L e u i).excess L q = 0 := by
    intro i hi
    have _ne := Finset.ne_of_mem_erase hi
    refine le_antisymm (schedule_demands2L_excess_le (issue2L e u i) L q fun t => ?_) zero_le
    unfold issue2L
    split
    · exact le_rfl
    · exact (e.ordinary u i L q t).property.1.le
  rw [Finset.sum_eq_zero other, add_zero]
  refine schedule_demands2L_excess_le (issue2L e u (primary u)) L q fun t => ?_
  unfold issue2L
  split
  · rw [ite_eq_left rfl]; exact draw_excess2L ..
  · rw [(e.ordinary u (primary u) L q t).property.1]; exact zero_le

variable {L : Log} {q : ByteArray}

theorem merkle_skip2L (f : Dispatch) (L : Log) (h : classify q ≠ none) (a : Digest) :
    (Packed674.Machine.schedule (demands2L f)).issue L q a = .done false := by
  change (selectTest (demands2L f) L q).run a = _
  unfold selectTest chooseTest
  split_ifs with hq ex
  · have eq := ex.choose_spec
    rw [demands2L, ite_eq_left (merkle_size2L h)] at eq
    rw [eq]; rfl
  · rfl
  · rfl

theorem merkle_plans2L (ne : L ≠ []) (h : classify q ≠ none) :
    ∑ d : Digest, Plans.value (plans2L e) (L ++ [(q, d)]) = Plans.value (plans2L e) L * 2^256 := by
  have hk : q ∉ keys := by
    intro hk
    have := key_length hk
    have := (merkle_size2L h).gt_request
    omega
  have step (u : Assignment keys) : ∑ d : Digest, Plans.funds (plans2L e) u (L ++ [(q, d)]) =
      Plans.funds (plans2L e) u L * 2^256 := by
    unfold Plans.funds
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro i _
    exact merkle_plan _ (merkle_skip2L (issue2L e u i) L h) ne
  unfold Plans.value
  simp only [complete_other L _ _ hk]
  rw [← sum_div, sum_comm]
  simp only [step, ← sum_mul, mul_div_right_comm]

theorem plans_step_mc2L
    (hb : ¬ FullBad L) (hf : q ∉ L.map Prod.fst) :
    ∑ d : Digest, Plans.value (plans2L e) (L ++ [(q, d)]) ≤
      (Plans.value (plans2L e) L + planDebitMc2L L q) * 2^256 := by
  by_cases ne : L = []
  · subst L
    simp only [List.nil_append, Plans.zero _ [(q, _)] (by simp), sum_const_zero]
    exact zero_le
  rw [planDebitMc2L, ite_eq_right ne]
  by_cases eq : classify q = none
  · rw [ite_eq_left eq]
    by_cases hq : q ∈ keys
    · have sep : ∀ u i, Separate (plans2L e u i) := plans_separate2L e
      exact (Plans.reveal _ sep L q hf hq).trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
    · exact Plans.outside_with _ (fun u => excess_le2L e u L q) ne hb hq
  · rw [ite_eq_right eq, add_zero, merkle_plans2L e ne eq]

theorem budget2L : Budget2L (Plans.value (plans2L e)) where
  empty := Plans.zero _ _ (by simp)
  step hb hf := plans_step_mc2L e hb hf

theorem priced2L : MaskLaw2L (potential2L (Plans.value (plans2L e)) (bindingCost privateRetro2L)) :=
  jointLaw2L _ (budget2L e) privateRetro2L privateRetro2L_law

theorem unchained_skip2L (f : Dispatch) {L : Log} {q : ByteArray} (h : ¬ Chain L q) (a : Digest) :
    (Packed674.Machine.schedule (demands2L f)).issue L q a = .done false := by
  change (selectTest (demands2L f) L q).run a = _
  unfold selectTest chooseTest
  split_ifs with hq ex
  · have eq := ex.choose_spec
    rw [demands2L, ite_eq_right h] at eq
    split at eq <;> (rw [eq]; rfl)
  · rfl
  · rfl

end
end Packed674.S2.JointDomain2L
