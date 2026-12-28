import PrivateLate
import SharedLaw
import Batteries.Tactic.OpenPrivate
open private Packed674.Machine.schedule_demands_excess_le from PackedBundle0361
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced Lvm6.Balanced.Table Finset JointBinding JointLedger
open Machine (Future Quiet Test Dispatch demands schedule selectTest chooseTest tree merkle_plan)
open Machine.Future (Plan capital advance track track_add risk totalRisk)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit
def Separate (p : Plan) : Prop :=
  ∀ L q a, q ∈ keys → capital p (L ++ [(q,a)]) ≤ capital p L

def Away : Future → Prop
  | .done _ => True
  | .ask q f => q ∉ keys ∧ ∀ a, Away (f a)

theorem key_length {q : ByteArray} (hq : q ∈ keys) : q.size = 16 := by
  unfold keys at hq
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp hq
  obtain ⟨g,_,rfl⟩ := mem_image.mp hl
  exact DomainLog.length_request _ _

theorem digest_away (d : Digest) : digestBytes d ∉ keys := by
  intro h
  have e := key_length h
  rw [show (digestBytes d).size = 32 from d.size_toArray] at e
  exact (by decide : (32:Nat) ≠ 16) e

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
  | nil => simp [track,List.reverseRecOn]
  | append_singleton L e ih =>
    obtain ⟨q,a⟩ := e
    rw [track_add]
    split
    · simp
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · exact ok ..
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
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
      rw [advance,ite_eq_right (show q ≠ k from fun e => away.1 (e ▸ hq))]
      rfl
  unfold capital
  rw [track_add]
  split
  · simp [totalRisk]
  · simp [stay,skip _ _ _ hq,totalRisk,risk]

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
    (ne : L ≠ []) (cleanL : ¬FullBad L) :
    ∑ d : Digest, funds p u (L ++ [(q,d)]) ≤
      (funds p u L + if Quiet L q then (maskLimit u : ℝ≥0) * ε4_nn + E else 0) * 2^256 := by
  unfold funds
  rw [sum_comm]
  apply (sum_le_sum (fun i _ => Future.capital_step (p u i) q ne cleanL)).trans
  rw [← sum_mul,sum_add_distrib]
  refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) zero_le
  by_cases hq : Quiet L q
  · simp only [ite_eq_left hq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add le_rfl hE
  · simp [ite_eq_right hq]

theorem reveal (p : Plans) (sep : ∀ u i, Separate (p u i)) (L : Log) (q : ByteArray)
    (fresh : q ∉ L.map Prod.fst) (hq : q ∈ keys) :
    ∑ d : Digest, value p (L ++ [(q,d)]) ≤ value p L * 2^256 := by
  have none : answer L q = none := by
    apply List.find?_eq_none.mpr
    intro e he hm
    exact fresh (List.mem_map.mpr ⟨e,he,of_decide_eq_true hm⟩)
  let f := fun u : Assignment keys => funds p (complete L u) L
  have swap : (∑ d : Digest, ∑ u, f (Function.update u ⟨q,hq⟩ d)) =
      (∑ u, f u) * 2^256 := by
    rw [← swap_average ⟨q,hq⟩ f,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
  unfold value
  rw [← sum_div,div_mul_eq_mul_div,← swap]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine sum_le_sum fun d _ => sum_le_sum fun u _ => ?_
  rw [show complete (L ++ [(q,d)]) u = complete L (Function.update u ⟨q,hq⟩ d) from
    complete_fresh L u ⟨q,hq⟩ d none]
  exact sum_le_sum fun i _ => sep _ i L q d hq

theorem outside_with (p : Plans) {L : Log} {q : ByteArray} {E : ℝ≥0}
    (hE : ∀ u, ∑ i, (p u i).excess L q ≤ E) (ne : L ≠ [])
    (valid : ¬FullBad L) (hq : q ∉ keys) :
    ∑ d : Digest, value p (L ++ [(q,d)]) ≤
      (value p L + if Quiet L q then maskRate L + E else 0) * 2^256 := by
  let N := Fintype.card (Assignment keys)
  have hn : (N : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold value
  simp only [complete_other L _ _ hq]
  rw [← sum_div,sum_comm]
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun u _ =>
    funds_step_with p (complete L u) (q := q) (hE _) ne valid)) zero_le)
  rw [← sum_mul,sum_add_distrib,mul_div_right_comm,add_div]
  by_cases h : Quiet L q
  · have hn' : ((Fintype.card (Assignment keys) : ℕ) : ℝ≥0) ≠ 0 := hn
    simp only [ite_eq_left h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ _ hn', maskRate, le_refl]
  · simp only [ite_eq_right h,sum_const_zero,zero_div,le_refl]

end Plans
theorem Plans.zero (p : Plans) (L : Log) (short : L.length ≤ 1) : Plans.value p L = 0 := by
  have empty (b : Future.Plan) : Future.track b L = [] := by
    cases L with
    | nil => simp [Future.track,List.reverseRecOn]
    | cons hd tl =>
      cases tl with
      | nil => simpa using Future.track_add b [] hd.1 hd.2
      | cons => simp at short
  unfold Plans.value
  rw [sum_eq_zero,zero_div]
  intro u _
  unfold Plans.funds
  exact sum_eq_zero fun i _ => by simp only [Future.capital,empty,Future.totalRisk,List.map_nil,List.sum_nil]

def primary (u : Assignment keys) : Fin (maskLimit u) :=
  ⟨0,mask_pos u⟩

def drawAt : Fin 3 → Nat := ![201,253,275]

theorem drawAt_injective : Function.Injective drawAt := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- Non-draw tests consume the ordinary field budget. Only the primary
plan pays the additional price for collisions at truncated nodes. -/
structure Events where
  ordinary : ∀ u : Assignment keys, Fin (maskLimit u) → Log → ByteArray → Log →
    {t : Test // t.excess = 0 ∧ ∀ a, Away (t.run a)}
  sites : Assignment keys → Fin 3 → Log → ByteArray → Log → Finset Nat


def drawTest (k : Fin 3) (pre : Log) (S : Finset Nat) : Test :=
  Trial.pricedDraw (tree k) pre S

theorem draw_excess (k : Fin 3) (pre : Log) (S : Finset Nat) :
    (drawTest k pre S).excess ≤ logExcess pre := Trial.pricedDraw_excess ..

open Trial (more)
theorem more_away (l : Layer) (bad : List Nat → Prop) (n : Nat) (d : Digest) (ps : List Nat) :
    Away (more l bad n d ps) := by
  induction n generalizing d ps with
  | zero => rw [more,Away]; trivial
  | succ n ih =>
    rw [more,Away]
    exact ⟨digest_away d,fun a => ih _ _⟩

variable (e : Events)
def issue (u : Assignment keys) (i : Fin (maskLimit u)) : Dispatch := fun pre q t =>
  if h : ∃ k, drawAt k = t.length then
    if i = primary u then drawTest h.choose pre (e.sites u h.choose pre q t) else Test.skip
  else (e.ordinary u i pre q t).val

theorem draw_hit (u : Assignment keys) (k : Fin 3) (pre t : Log) (q : ByteArray)
    (len : t.length = drawAt k) :
    issue e u (primary u) pre q t = drawTest k pre (e.sites u k pre q t) := by
  have h : ∃ j, drawAt j = t.length := ⟨k,len.symm⟩
  rw [issue,dite_eq_left h,ite_eq_left rfl,drawAt_injective (h.choose_spec.trans len)]


def plans : Plans := fun u i => Machine.schedule (demands (issue e u i))

theorem issue_away (u : Assignment keys) (i : Fin (maskLimit u)) (L : Log)
    (q : ByteArray) (t : Log) (a : Digest) : Away ((issue e u i L q t).run a) := by
  unfold issue
  split
  · split
    · change Away (Trial.drawFuture _ _ a)
      rw [Trial.drawFuture]
      split
      · exact more_away ..
      · rw [Away]; trivial
    · exact True.intro
  · exact (e.ordinary u i L q t).property.2 a

theorem plans_separate (u : Assignment keys) (i : Fin (maskLimit u)) : Separate (plans e u i) := by
  apply separate_of_away
  · intro L q a
    change Away ((selectTest (demands (issue e u i)) L q).run a)
    unfold selectTest chooseTest
    split_ifs with h ex
    · have eq := ex.choose_spec
      unfold demands at eq
      erw [eq]
      split
      · exact True.intro
      split
      · exact issue_away ..
      · exact True.intro
    · exact True.intro
    · exact True.intro
  intro L q a hq
  have short : ¬ (Quiet L q ∧ 32 ≤ q.size) := by rw [key_length hq]; omega
  simp only [plans,Machine.schedule,selectTest,ite_eq_right short,Test.skip]

theorem excess_le (u : Assignment keys) (L : Log) (q : ByteArray) :
    ∑ i, (plans e u i).excess L q ≤ logExcess L := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (primary u))]
  have other : ∀ i ∈ (Finset.univ : Finset (Fin (maskLimit u))).erase (primary u),
      (plans e u i).excess L q = 0 := by
    intro i hi
    have _ne := Finset.ne_of_mem_erase hi
    refine le_antisymm (Packed674.Machine.schedule_demands_excess_le (issue e u i) L q fun t => ?_) zero_le
    unfold issue
    split
    · exact le_rfl
    · exact (e.ordinary u i L q t).property.1.le
  rw [Finset.sum_eq_zero other,add_zero]
  refine Packed674.Machine.schedule_demands_excess_le (issue e u (primary u)) L q fun t => ?_
  unfold issue
  split
  · rw [ite_eq_left rfl]; exact draw_excess ..
  · rw [(e.ordinary u (primary u) L q t).property.1]; exact zero_le

variable {L : Log} {q : ByteArray}
theorem merkle_skip (f : Dispatch) (L : Log) (h : classify q ≠ none) (a : Digest) :
    (Machine.schedule (demands f)).issue L q a = .done false := by
  change (selectTest (demands f) L q).run a = _
  unfold selectTest chooseTest
  split_ifs with hq ex
  · have eq := ex.choose_spec
    rw [demands,ite_eq_left (merkle_size h)] at eq
    rw [eq]; rfl
  · rfl
  · rfl

theorem merkle_plans (ne : L ≠ []) (h : classify q ≠ none) :
    ∑ d : Digest, Plans.value (plans e) (L ++ [(q,d)]) = Plans.value (plans e) L * 2^256 := by
  have hk : q ∉ keys := by
    intro hk
    have := key_length hk
    have := (merkle_size h).gt_request
    omega
  have step (u : Assignment keys) : ∑ d : Digest, Plans.funds (plans e) u (L ++ [(q,d)]) =
      Plans.funds (plans e) u L * 2^256 := by
    unfold Plans.funds
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    exact merkle_plan _ (merkle_skip (issue e u i) L h) ne
  unfold Plans.value
  simp only [complete_other L _ _ hk]
  rw [← sum_div,sum_comm]
  simp only [step,← sum_mul,mul_div_right_comm]

theorem plans_step_mc
    (hb : ¬FullBad L) (hf : q ∉ L.map Prod.fst) :
    ∑ d : Digest, Plans.value (plans e) (L ++ [(q,d)]) ≤
      (Plans.value (plans e) L + planDebitMc L q) * 2^256 := by
  by_cases ne : L = []
  · subst L
    simp only [List.nil_append,Plans.zero _ [(q,_)] (by simp),sum_const_zero]
    exact zero_le
  rw [planDebitMc,ite_eq_right ne]
  by_cases eq : classify q = none
  · rw [ite_eq_left eq]
    by_cases hq : q ∈ keys
    · have sep : ∀ u i, Separate (plans e u i) :=
        plans_separate e
      exact (Plans.reveal _ sep L q hf hq).trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
    · exact Plans.outside_with _ (fun u => excess_le e u L q) ne hb hq
  · rw [ite_eq_right eq,add_zero,merkle_plans e ne eq]

theorem budget : Budget (Plans.value (plans e)) where
  empty := Plans.zero _ _ (by simp)
  step hb hf := plans_step_mc e hb hf

theorem priced : MaskLaw (potential (Plans.value (plans e)) (bindingCost privateRetro)) :=
  jointLaw _ (budget e) privateRetro privateRetro_law
end
end Packed674.Columns14.JointDomain
