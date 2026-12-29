import Batteries.Tactic.OpenPrivate
import ColumnBound
import ColumnTerminal
import ColumnReader
import PackedBundle0345
import UnifiedSecurity
import PackedBundle0361

/-! ## Accounting -/

section
namespace Packed674.Columns14
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset Lvm6 Lvm6.Balanced
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Adaptive.DensePruning LatePoint
open PackedTable Columns14Bound
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 900000
set_option exponentiation.threshold 2048

/-- Specialize PackedTable.packed_list to the shorter marked family. -/
theorem packed_list {x : Site → Word} (hm : ¬ Bad 65 100068 x)
    (hr : ¬ Repeats 16 x) (rows : Site → ByteArray)
    (C : Finset (Fin 16 → E2[X]))
    (good : ∀ P ∈ C, DegLE 24837 P ∧
      100068 + 15 ≤ (matchesAt (k:=0) x rows P).card) :
    C.card ≤ 2^65 := by
  by_contra! h
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Candidate 65) ≤ Fintype.card ↥C by
      rw [Fintype.card_coe,Fintype.card_fin]; exact h)
  let P : Candidate 65 ↪ Tup E2 4 :=
    ⟨fun t b => (pick t).val (laneIndex b),by
      intro i j e
      apply pick.injective
      apply Subtype.ext
      funext a
      obtain ⟨b,rfl⟩ := laneIndex.surjective a
      exact congrFun e b⟩
  let A (t : Candidate 65) := matchesAt (k:=0) x rows (pick t).val
  have large (t : Candidate 65) : 100068 ≤ (A t \ redundant x).card := by
    have hu := agreement_allowance x hr (A t)
    have hl : 100068 + 15 ≤ (A t).card := (good _ (pick t).property).2
    exact Nat.le_of_add_le_add_right (hl.trans hu)
  choose S sub count using fun t => exists_subset_card_eq (large t)
  apply hm
  refine ⟨4,by decide,P,fun b i => Recovery.values rows (laneIndex b) i,
    univ \ redundant x,S,?_,?_⟩
  · intro i hi j hj
    exact representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2
  · intro t
    refine ⟨fun b => (good _ (pick t).property).1 (laneIndex b),?_,count t,?_⟩
    · exact (sub t).trans (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    · intro i hi b
      exact (mem_filter.mp (mem_sdiff.mp (sub t hi)).1).2 (laneIndex b)


attribute [local instance] Columns14Bound.wordFintype

def Excess (x : Site → Word) : Prop :=
  ¬ Repeats 16 x ∧ ∃ (rows : Site → ByteArray) (C : Finset (Fin 16 → E2[X])),
    (∀ P ∈ C, DegLE 24837 P ∧ 100083 ≤ (matchesAt (k:=0) x rows P).card) ∧
    2^65 < C.card

theorem excess_subset (D : Finset (Site → Word)) :
    D.filter Excess ⊆ D.filter (Bad 65 100068) := by
  intro x hx
  obtain ⟨hr,rows,C,good,large⟩ := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by
    by_contra no
    exact (not_lt_of_ge (packed_list no hr rows C good)) large⟩

theorem excess_bound :
    (univ.filter Excess).card * 2^264 ≤ 176 * Fintype.card (Site → Word) := by
  refine Nat.le_trans ?_ Columns14Bound.list_bound_exact
  apply Nat.mul_le_mul_right
  exact card_le_card (excess_subset _)

/-- First four positions beside the ticket, followed by two groups of six.
Each 40-bit draw has exactly 2^17 preimages per position. -/
def drawMass (m ticket : Nat) :=
  (m*2^17)^4 * ticket * 256^4 * ((m*2^17)^6 * 256^2)^2

theorem draw_limit :
    drawMass (100068+20+658) 267764471396 * 2^139 ≤ 1895 * (2^256)^3 ∧
    1895 * (2^256)^3 < drawMass (100068+20+658) 267764471397 * 2^139 := by
  decide

theorem draw_excess (m H : Nat) (size : m ≤ 100088 + H) :
    drawMass m 267764471396 * 2^139 * 100088^16 ≤
      1895 * (2^256)^3 * (100088+H)^16 := by
  have limit : drawMass 100088 267764471396 * 2^139 ≤ 1895 * (2^256)^3 := by decide
  calc
    _ = drawMass 100088 267764471396 * 2^139 * m^16 := by unfold drawMass; ring
    _ ≤ _ := Nat.mul_le_mul limit (Nat.pow_le_pow_left size _)

theorem recovery_quota :
    24837 + 2 * 4 + 1 + 15 + Machine.Future.slack .first ≤ 100068 + 21 := by decide

end
end Packed674.Columns14

end

/-! ## Draw -/

section
namespace Packed674.Columns14.Draw
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm6 Lvm6.Balanced
open Machine Machine.Future Layer Adaptive.DensePruning
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

/-- Four positions share the ticket digest. The following two digests
supply six each, so the common expansion never reaches its 17th slot. -/
def trial (bad : List Nat → Prop) (d : Digest) : Future :=
  if Packed674.Wire.ticket d < 267764471396 then
    more .first bad 2 d (Layer.first.positions (firstBytes d) 4)
  else .done false

theorem mass (S : Finset Nat) :
    (∑ a : Digest, (trial (inside S) a).risk) * (2^256)^2 ≤ (drawMass S.card 267764471396 : ℝ≥0) := by
  rw [sum_mul]
  let C : ℝ≥0 := capacity .first S.card 2 4
  apply le_trans (b := ((Layer.first.firstBlockAt 267764471396 S).card : ℝ≥0)*C)
  · apply supported_sum
    intro a
    unfold trial
    split
    next paid =>
      apply (more_mass .first S 2 a (Layer.first.positions (firstBytes a) 4)).trans
      split
      next h =>
        have r : min 4 Layer.first.draws = 4 := by decide
        have h₄ := position_mem h
        rw [r] at h₄
        have ha : a ∈ Layer.first.firstBlockAt 267764471396 S := mem_filter.mpr ⟨mem_univ _,paid,h₄⟩
        rw [ite_eq_left ha]
        simp [positions,C]
      next => exact zero_le
    next => simp [risk]
  · have eq : drawMass S.card 267764471396 =
        (S.card*Layer.first.bucket)^4 * 267764471396 * 256^4 * capacity .first S.card 2 4 := by
      simp only [drawMass,capacity,Layer.draws,show Layer.first.bucket = 2^17 by decide,
        show min 6 (17-4) = 6 by decide,show min 6 (17-(4+6)) = 6 by decide,
        show 32-5*6 = 2 by decide]
      ring
    rw [eq,Nat.cast_mul]
    exact mul_le_mul_left (by exact_mod_cast first_card_at .first 267764471396 S :
      ((Layer.first.firstBlockAt 267764471396 S).card : ℝ≥0) ≤ ((S.card*Layer.first.bucket)^4*267764471396*256^4 : Nat)) C


theorem price (H : Nat) (S : Finset Nat) (size : S.card ≤ 100088 + H) :
    ∑ a : Digest, (trial (inside S) a).risk ≤
      (Binding.εDraw * Binding.bankMult 0 H) * 2^256 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bank_covers .first H 100088 16 (by decide) (by decide)) zero_le) zero_le)
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < (2^256 : ℝ≥0)^2 by positivity)
  refine (mass S).trans ?_
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < 2^139 * (100088 : ℝ≥0)^16 by positivity)
  have h : (drawMass S.card 267764471396 : ℝ≥0) * 2^139 * 100088^16 ≤
      1895 * (2^256)^3 * (((100088 + H : Nat) : ℝ≥0))^16 := by
    exact_mod_cast draw_excess S.card H size
  rw [← mul_assoc]
  refine h.trans (le_of_eq ?_)
  unfold Binding.εDraw
  rw [div_pow, inv_pow]
  field_simp
  ring

def cap (H : Nat) (S : Finset Nat) := if S.card ≤ 100088 + H then S else ∅

def test (H : Nat) (S : Finset Nat) := trial (inside (cap H S))

theorem risk_le (L : Log) (S : Finset Nat) :
    ∑ a : Digest, (test (Binding.truncHitWeight 0 L) S a).risk ≤
      (Lvm6.Inner4Ary.Whir4Ext.ε4_nn + Binding.logExcess L) * 2^256 := by
  have hsize : (cap (Binding.truncHitWeight 0 L) S).card ≤
      100088 + Binding.truncHitWeight 0 L := by
    unfold cap; split <;> [assumption; simp]
  have hp := price (Binding.truncHitWeight 0 L) _ hsize
  refine hp.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
  have h1 : Binding.εDraw * Binding.bankMult 0 (Binding.truncHitWeight 0 L) =
      Binding.εDraw + Binding.treeExcess 0 L := by
    unfold Binding.treeExcess
    have hge := Binding.one_le_bankMult 0 (Binding.truncHitWeight 0 L)
    rw [mul_tsub, mul_one, add_tsub_cancel_of_le (le_mul_of_one_le_right zero_le hge)]
  rw [h1]
  have hε : Binding.εDraw ≤ Lvm6.Inner4Ary.Whir4Ext.ε4_nn := by
    unfold Binding.εDraw Lvm6.Inner4Ary.Whir4Ext.ε4_nn
    rw [← NNReal.coe_le_coe]; push_cast; norm_num [Lvm6.Inner4Ary.epsIBNum4_120]
  have hlt : 0 < 3 := by decide
  exact add_le_add hε (Binding.treeExcess_le_logExcess hlt L)


def positions (L : Log) (S : Finset Nat) : Test where
  run := test (Binding.truncHitWeight 0 L) S
  excess := Binding.logExcess L
  cost _ _ _ _ := risk_le L S
  away d := by
    unfold test trial
    split
    · exact more_away ..
    · rw [Away]; trivial

variable {pre tail : Log} {q : ByteArray} {a : Digest}

theorem trial_run (bad : List Nat → Prop) {out : List Nat} {last state : Digest} {nonce : ByteArray}
    (clean : ¬FullBad ((pre ++ [(q,a)]) ++ tail))
    (hq : q = digestBytes state ++ nonce)
    (h : (Reader.draw .first state nonce).runLog ((pre ++ [(q,a)]) ++ tail) = some (some (out,last))) :
    run (trial bad a) tail = .done (decide (bad out)) := by
  subst q
  simp only [Reader.draw,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at h
  split at h
  next =>
    obtain ⟨b,mem,hb⟩ := Layer.query_inv h
    have equal : a = b := by
      have uniq : (((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail).map Prod.fst).Nodup :=
        Classical.byContradiction fun e => clean (.inl e)
      have m : (digestBytes state ++ nonce,a) ∈ (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail := by simp
      obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp m
      obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp mem
      let log := (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail
      have same : (log.map Prod.fst)[i]'(by simpa [log] using hi) =
          (log.map Prod.fst)[j]'(by simpa [log] using hj) := by
        unfold log
        rw [List.getElem_map,List.getElem_map,ei,ej]; rfl
      have ij := uniq.getElem_inj_iff.mp same
      subst j
      rw [ei] at ej
      exact (Prod.mk.inj ej).2
    subst b

    split at hb
    next paid =>
      obtain ⟨v,hv,ret⟩ := Packed674.Wire.bind_inv hb
      change some (some v) = some (some (out,last)) at ret
      cases ret
      unfold trial
      rw [ite_eq_left (show Packed674.Wire.ticket a < 267764471396 from paid)]
      exact more_run bad _ _ clean hv
    next => cases hb
  next => cases h
theorem escape {p : Plan} {pre tail : Log} {a state last : Digest} {nonce : ByteArray}
    {ps : List Nat} (S : Finset Nat) (ne : pre ≠ [])
    (clean : ¬FullBad ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail))
    (live : (book p ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)).failed = false)
    (runDraw : (Reader.draw .first state nonce).runLog ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)
      = some (some (ps,last)))
    (selected : p.issue pre (digestBytes state ++ nonce) = trial (inside S)) :
    ∃ j ∈ ps, j ∉ S := by
  have good := safe ne live
  rw [selected,trial_run _ clean rfl runDraw,hit] at good
  by_contra! h
  exact of_decide_eq_false good h

theorem draw_quota {p : Plan} {pre tail : Log} {a state last : Digest} {nonce : ByteArray}
    {ps : List Nat} (S : Finset (Position 0)) (exceptions : Finset Nat)
    (H : Nat) (small : exceptions.card ≤ H) (ok : Position 0 → Bool)
    (miss : (S \ ((List.finRange _).filter ok).toFinset).card ≤ slack .first)
    (ne : pre ≠ []) (clean : ¬FullBad ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail))
    (live : (book p ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)).failed = false)
    (runDraw : (Reader.draw .first state nonce).runLog ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)
      = some (some (ps,last)))
    (selected : p.issue pre (digestBytes state ++ nonce) =
      test H (S.image Fin.val ∪ exceptions))
    (covered : ∀ j ∈ ps, j ∈ S.image Fin.val ∪ exceptions) :
    100089 ≤ S.card ∧
    24837 + 2 * 4 + 1 + 15 + (S \ ((List.finRange _).filter ok).toFinset).card ≤ S.card := by
  have large : 100089 ≤ S.card := by
    by_contra! h
    have low : (S.image Fin.val ∪ exceptions).card ≤ 100088 + H := by
      have b := card_union_le (S.image Fin.val) exceptions
      have c : (S.image Fin.val).card ≤ S.card := card_image_le
      omega
    unfold test cap at selected
    rw [ite_eq_left low] at selected
    obtain ⟨j,hj,bad⟩ := escape _ ne clean live runDraw selected
    exact bad (covered j hj)
  exact ⟨large,(Nat.add_le_add_left miss _).trans (recovery_quota.trans large)⟩

end
end Packed674.Columns14.Draw

end

/-! ## Policies -/

section

open private Packed674.Machine.schedule_demands_excess_le from PackedBundle0361

namespace Packed674.Columns14.Policy
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table Finset Binding Machine
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit

/-- History lengths before each draw. L0 no longer needs a third
continuation, so both later draws move one query earlier. -/
def drawAt : Fin 3 → Nat := ![252,304,326]

theorem drawAt_injective : Function.Injective drawAt := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- Non-draw tests consume the ordinary field budget. Only the primary
plan pays the additional price for collisions at truncated nodes. -/
structure Events where
  ordinary : ∀ u : Assignment keys, Fin (maskLimit u) → Log → ByteArray → Log →
    {t : Test // t.excess = 0}
  sites : Assignment keys → Fin 3 → Log → ByteArray → Log → Finset Nat

def drawTest (k : Fin 3) (pre : Log) (S : Finset Nat) : Test :=
  if k = 0 then Draw.positions pre S else Test.positionsMc (tree k) pre S

theorem draw_excess (k : Fin 3) (pre : Log) (S : Finset Nat) :
    (drawTest k pre S).excess = logExcess pre := by
  unfold drawTest
  split <;> rfl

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

def plans : Plans := plansOf (fun u i => demands (issue e u i))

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
    · exact (e.ordinary u i L q t).property.le
  rw [Finset.sum_eq_zero other,add_zero]
  refine Packed674.Machine.schedule_demands_excess_le (issue e u (primary u)) L q fun t => ?_
  unfold issue
  split
  · rw [ite_eq_left rfl,draw_excess]
  · rw [(e.ordinary u (primary u) L q t).property]; exact zero_le

variable {L : Log} {q : ByteArray}
theorem merkle_plans (ne : L ≠ []) (h : classify q ≠ none) :
    ∑ d : Digest, Plans.value (plans e) (L ++ [(q,d)]) = Plans.value (plans e) L * 2^256 := by
  have hk : q ∉ keys := by
    intro hk
    have := Future.key_length hk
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
    · have sep : ∀ u i, Future.Separate (plans e u i) :=
        plans_separate (fun u i => demands (issue e u i))
      exact (Plans.reveal _ sep L q hf hq).trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
    · exact Plans.outside_with _ (fun u => excess_le e u L q) ne hb hq
  · rw [ite_eq_right eq,add_zero,merkle_plans e ne eq]
theorem unchained_plans (ne : L ≠ []) (h : ¬ Chain L q) (long : 32 ≤ q.size) :
    ∑ d : Digest, Plans.value (plans e) (L ++ [(q,d)]) = Plans.value (plans e) L * 2^256 := by
  have hk : q ∉ keys := fun hk => by have := Future.key_length hk; omega
  have step (u : Assignment keys) : ∑ d : Digest, Plans.funds (plans e) u (L ++ [(q,d)]) =
      Plans.funds (plans e) u L * 2^256 := by
    unfold Plans.funds
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    exact merkle_plan _ (unchained_skip (issue e u i) h) ne
  unfold Plans.value
  simp only [complete_other L _ _ hk]
  rw [← sum_div,sum_comm]
  simp only [step,← sum_mul,mul_div_right_comm]

end
end Packed674.Columns14.Policy

end

/-! ## Risk -/

section

open private Lvm6.Balanced.LatePoint.combine from PackedJoint
open private Lvm6.Balanced.PackedTable.initial_aux from PackedRisk
open private Lvm6.Balanced.PackedTable.outside from PackedCompletion

namespace Packed674.Columns14.Domain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.Balanced PackedTable Table
open Adaptive.DensePruning LatePoint Finset Machine
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 600
set_option maxHeartbeats 850000
set_option linter.constructorNameAsVariable false

private theorem transfer {A B : Type} [Fintype A] [Fintype B] (E : A ≃ B)
    (P : B → Prop) [DecidablePred P]
    (h : (univ.filter P).card * 2^256 ≤ Fintype.card B) :
    (univ.filter fun a => P (E a)).card * 2^256 ≤ Fintype.card A := by
  let e := Equiv.subtypeEquiv E (p := fun a => P (E a)) (q := P) (fun _ => Iff.rfl)
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_congr E]
  simpa only [Fintype.card_subtype] using h

attribute [local instance] Columns14Bound.wordFintype
attribute [local irreducible] Finset.univ

private theorem liftEvent {A B : Type} [Fintype A] [Fintype B] (E : A ≃ B)
    (P : B → Prop) [DecidablePred P]
    (h : (univ.filter P).card * 2^256 ≤ Fintype.card B) :
    ∃ S : Finset A, S.card * 2^256 ≤ Fintype.card A ∧ ∀ x, P (E x) → x ∈ S :=
  ⟨_,transfer E P h,fun _ hx => mem_filter.mpr ⟨mem_univ _,hx⟩⟩

private theorem firstEvent :
    ∃ S : Finset (LatePoint.Block 0 []), S.card * 2^256 ≤ Fintype.card (LatePoint.Block 0 []) ∧
      ∀ x, Columns14Bound.Bad 65 100068 (iid 0 x) → x ∈ S :=
  liftEvent (A := LatePoint.Block 0 []) (B := Columns14Bound.Site → Word)
    (iid 0) (Columns14Bound.Bad 65 100068) Columns14Bound.list_bound_100068

def firstSet := firstEvent.choose

theorem first_count : firstSet.card * 2^256 ≤ Fintype.card (LatePoint.Block 0 []) :=
  firstEvent.choose_spec.1

theorem first_mem (x : LatePoint.Block 0 []) (h : Columns14Bound.Bad 65 100068 (iid 0 x)) :
    x ∈ firstSet := firstEvent.choose_spec.2 x h

def excluded := three [] firstSet (markedSet 1) (markedSet 2) ∪
  three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2)

attribute [local irreducible] three firstSet
private theorem joint_for (s : Finset (LatePoint.Block 0 []))
    (h : s.card * 2^256 ≤ Fintype.card (LatePoint.Block 0 [])) :
    (three [] s (markedSet 1) (markedSet 2) ∪
      three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2)).card * 2^288 ≤
        (3 * 2^32 + 3) * Fintype.card (Completion []) :=
  Lvm6.Balanced.LatePoint.combine [] _ _
    (triple_count 256 [] s (markedSet 1) (markedSet 2) h (markedSet_bound 1) (markedSet_bound 2))
    (triple_count 288 [] _ _ _ (repeatedSet_bound 0) (repeatedSet_bound 1) (repeatedSet_bound 2))

theorem joint : excluded.card * 2^288 ≤ (3 * 2^32 + 3) * Fintype.card (Completion []) := by
  unfold excluded
  exact joint_for firstSet first_count

def risk14 (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys,
    if projected [] (Table.complete L u) ∈ excluded then (1:ℝ≥0) else 0) /
    Fintype.card (Assignment keys)

theorem initial : risk14 [] ≤ (3 * 2^32 + 3 : ℝ≥0) / 2^288 := by
  have eq (u : Assignment keys) : Table.complete [] u = u := by funext i; rfl
  simp only [risk14,eq]
  rw [uniform_projection [] (fun z => if z ∈ excluded then 1 else 0)]
  exact Lvm6.Balanced.PackedTable.initial_aux excluded joint

theorem step (L : Log) (q : ByteArray) (hf : q ∉ L.map Prod.fst) :
    (2^256 : ℝ≥0)⁻¹ * ∑ d : Digest, risk14 (L ++ [(q,d)]) = risk14 L := by
  unfold risk14
  rw [← Finset.sum_div,← mul_div_assoc]
  by_cases h : q ∈ keys
  · have fresh : answer L q = none := by
      apply List.find?_eq_none.mpr
      intro e he hm
      exact hf (List.mem_map.mpr ⟨e,he,of_decide_eq_true hm⟩)
    have eq (d : Digest) (u : Assignment keys) :
        Table.complete (L ++ [(q,d)]) u = Table.complete L (Function.update u ⟨q,h⟩ d) :=
      complete_fresh L u ⟨q,h⟩ d fresh
    simp only [eq]
    rw [swap_average (D := keys) ⟨q,h⟩ (fun u =>
      if projected [] (Table.complete L u) ∈ excluded then 1 else 0)]
  · simp only [complete_other L _ _ h,avg_const]

attribute [local irreducible] projected
def Good (u : Assignment keys) : Prop :=
  ¬ Columns14Bound.Bad 65 100068 (coordinates u 0) ∧
  ¬ MarkedFamily (coordinates u 1) ∧ ¬ MarkedFamily (coordinates u 2) ∧
  ∀ k, ¬ Repeats 16 (coordinates u k)

theorem unmarked_table (u : Assignment keys) (hu : projected [] u ∉ excluded) : Good u := by
  let z := projected [] u
  have hc : z ∉ three [] firstSet (markedSet 1) (markedSet 2) :=
    fun h => hu (mem_union_left _ h)
  rw [three,mem_union,mem_union,mem_product,mem_product,mem_product,mem_product,
    mem_product,mem_product] at hc
  simp only [mem_univ,and_true,true_and,not_or] at hc
  refine ⟨?_,?_,?_,?_⟩
  · intro hm
    apply hc.1.1
    exact first_mem _ hm
  · exact fun hm => hc.1.2 (mem_filter.mpr ⟨mem_univ _,hm⟩)
  · exact fun hm => hc.2 (mem_filter.mpr ⟨mem_univ _,hm⟩)
  · intro k hr
    exact Lvm6.Balanced.PackedTable.outside z repeatedSet (fun e => hu (mem_union_right _ e)) k
      (mem_filter.mpr ⟨mem_univ _,hr⟩)

attribute [local irreducible] keys Table.complete Plans.value

theorem plans_outside (p : Plans) (L : Log) (bad : Finset (Assignment keys))
    (h : Plans.value p L + risk14 L + lossOf bad < 1) :
    ∃ u : Assignment keys, u ∉ bad ∧ (∀ i, (Future.book (p (Table.complete L u) i) L).failed = false) ∧
      Good (Table.complete L u) := by
  rw [loss_sum] at h
  unfold Plans.value risk14 at h
  by_contra fail
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib,div_lt_iff₀ pos,one_mul] at h
  apply (not_le_of_gt h)
  have e : (∑ _ : Assignment keys, (1:ℝ≥0)) = Fintype.card (Assignment keys) := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
  refine e.ge.trans (sum_le_sum ?_)
  intro u _
  by_cases mem : u ∈ bad
  · rw [ite_eq_left mem]
    exact le_add_self
  rw [ite_eq_right mem,add_zero]
  split
  · exact le_add_self
  next hu =>
    rw [add_zero]
    apply le_of_not_gt
    intro hf
    apply fail
    exact ⟨u,mem,Plans.funds_live p _ _ hf,unmarked_table _ hu⟩

end
end Packed674.Columns14.Domain

end

/-! ## Law -/

section
namespace Packed674.Columns14.Policy
open Machine Domain
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table Finset Binding
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false

attribute [local irreducible] keys maskLimit risk14 plans Plans.value bindingCost

/-- Domain sampling, hidden coordinates, transcript tests and Merkle
binding are charged together, with the bank released once per query. -/
def potential (e : Events) (additional : Log → ℝ≥0) (L : Log) : ℝ≥0 :=
  withDomain risk14 (Plans.value (plans e)) L +
    (if L = [] then 0 else 3 / 2^528) + additional L

theorem debit (L : Log) (q : ByteArray) :
    planDebit L q + risk14 L + 3 / 2^528 + (jointUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 ≤
      (if L = [] then 0 else risk14 L) + (if L = [] then 0 else 3 / 2^528) +
      (if Quiet L q then maskRate L else 0) := by
  have cap := jointUnits_le L q
  by_cases ne : L = []
  · subst L
    rw [ite_eq_left rfl] at cap
    simp only [planDebit,ite_true,quiet_first,zero_add]
    apply le_trans _ (mask_min [])
    apply le_trans (add_le_add (add_le_add Domain.initial le_rfl)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) zero_le))
    rw [← NNReal.coe_le_coe]
    unfold ε4_nn
    norm_num [Inner4Ary.epsIBNum4_120]
  rw [ite_eq_right ne] at cap
  simp only [planDebit,ite_eq_right ne]
  by_cases eq : classify q = none
  · rw [ite_eq_left eq,jointUnits_none L eq,Nat.cast_zero,zero_mul,add_zero]
    exact le_of_eq (by ac_rfl)
  · rw [ite_eq_right eq,zero_add,ite_eq_left (merkle_quiet L eq)]
    refine add_le_add le_rfl (le_trans ?_ (mask_min L))
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) zero_le)
    rw [← NNReal.coe_le_coe]
    unfold ε4_nn
    norm_num [Inner4Ary.epsIBNum4_120]

theorem jointLaw (e : Events) (retro : Log → Prop) (hr : RetroLaw retro) :
    MaskLaw (potential e (bindingCost retro)) where
  empty := by
    rw [potential,withDomain,Plans.zero _ _ (by simp),bindingCost]
    simp [ragNot_badTop28_nil,hr.empty,bankMchg_nil]
  step := by
    intro L q hl hb hs hf
    have hc : bindingCost retro L < 1 := lt_of_le_of_lt le_add_self hs
    have mean : ∑ d : Digest, risk14 (L ++ [(q,d)]) = risk14 L * 2^256 := by
      rw [← Domain.step L q hf,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
    have flat : ∑ _ : Digest, (3 / 2^528 : ℝ≥0) = (3 / 2^528 : ℝ≥0) * 2^256 := by
      rw [sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    apply le_trans (b := ∑ d : Digest, (Plans.value (plans e) (L ++ [(q,d)]) +
      risk14 (L ++ [(q,d)]) + 3 / 2^528 + bindingCost retro (L ++ [(q,d)])))
    · apply sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [potential,withDomain]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,mean,flat]
    have hp := Policy.plans_step_mc e hb hf
    by_cases hne : L = []
    · have hdm : planDebitMc L q = planDebit L q := by simp [planDebitMc, planDebit, hne]
      rw [hdm] at hp
      apply le_trans (add_le_add (add_le_add (add_le_add hp le_rfl) le_rfl)
        (binding_step hr hl hb hc hf))
      exact joint_arithmetic _ _ _ _ _ _ _ _ _ _ (debit L q)
    · by_cases heq : classify q = none
      · have hrel := binding_step_release hr hl hb hc hf heq
        have hdeb : planDebitMc L q ≤ (if Quiet L q then maskRate L else 0) + logExcess L := by
          simp only [planDebitMc, ite_eq_right hne, ite_eq_left heq]
          split_ifs <;> [exact le_rfl; exact zero_le]
        have hp' : ∑ d : Digest, Plans.value (plans e) (L ++ [(q,d)]) ≤
            (Plans.value (plans e) L + (if Quiet L q then maskRate L else 0) + logExcess L) * 2^256 := by
          refine hp.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
          rw [add_assoc]; exact add_le_add le_rfl hdeb
        have hj := joint_release_arithmetic
          (∑ d : Digest, Plans.value (plans e) (L ++ [(q,d)]))
          (Plans.value (plans e) L)
          (if Quiet L q then maskRate L else 0)
          (logExcess L)
          (risk14 L)
          (3 / 2^528 : ℝ≥0)
          ((2 : ℝ≥0) ^ 256)
          (∑ d : Digest, bindingCost retro (L ++ [(q,d)]))
          (bindingCost retro L)
          hp' hrel
        simpa only [potential, withDomain, ite_eq_right hne] using hj
      · have hdm : planDebitMc L q = planDebit L q := by simp [planDebitMc, planDebit, hne, heq]
        rw [hdm] at hp
        apply le_trans (add_le_add (add_le_add (add_le_add hp le_rfl) le_rfl)
          (binding_step hr hl hb hc hf))
        exact joint_arithmetic _ _ _ _ _ _ _ _ _ _ (debit L q)

theorem terminal_separate (e : Events) {retro : Log → Prop} (hr : RetroLaw retro) :
    FiatShamir.TerminalSeparate (potential e (bindingCost retro)) := by
    intro L q hl hb hs hf active
    have ne : L ≠ [] := by rintro rfl; exact active (FiatShamir.quiet_first q)
    have long : 32 ≤ q.size := le_of_not_gt (fun h => active (FiatShamir.quiet_short L q h))
    have noChain : ¬ Chain L q := fun h => active (FiatShamir.quiet_terminal hb h)
    have none : classify q = none := by
      by_contra h
      exact active (FiatShamir.quiet_odd L q (merkle_size h).odd)
    have hc : bindingCost retro L < 1 := lt_of_le_of_lt le_add_self hs
    have mean : ∑ d : Digest, risk14 (L ++ [(q,d)]) = risk14 L * 2^256 := by
      rw [← Domain.step L q hf,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
    have flat : ∑ _ : Digest, (3 / 2^528 : ℝ≥0) = (3 / 2^528 : ℝ≥0) * 2^256 := by
      rw [sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    apply le_trans (b := ∑ d : Digest, (Plans.value (plans e) (L ++ [(q,d)]) +
      risk14 (L ++ [(q,d)]) + 3 / 2^528 + bindingCost retro (L ++ [(q,d)])))
    · apply sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [potential,withDomain]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,mean,flat]
    rw [Policy.unchained_plans e ne noChain long]
    have cost := binding_step hr hl hb hc hf
    rw [jointUnits_none L none,Nat.cast_zero,zero_mul,add_zero] at cost
    rw [potential,withDomain,ite_eq_right ne,ite_eq_right ne,add_mul,add_mul,add_mul]
    exact add_le_add le_rfl cost

theorem unifiedLaw (e : Events) {retro : Log → Prop} (hr : RetroLaw retro) :
    MaskLaw (FiatShamir.combined (potential e (bindingCost retro))) :=
  FiatShamir.combine (Policy.jointLaw e retro hr) (Policy.terminal_separate e hr)

theorem law (e : Events) :
    MaskLaw (FiatShamir.combined (potential e (bindingCost Binding.retro))) :=
  unifiedLaw e Binding.retro_law

open Lvm6.Balanced

/-- After reserving the hidden-coordinate loss, choose a single completion
that simultaneously satisfies all transcript plans and all three list bounds. -/
theorem choose {e : Events} {L : Log} (ne : L ≠ [])
    (budget : potential e (bindingCost Binding.retro) L < 1)
    (bad : Finset (Assignment keys)) (loss : lossOf bad ≤ 3 / 2^528) :
    bindingCost Binding.retro L < 1 ∧
    ∃ u : Assignment keys, u ∉ bad ∧
      (∀ i, (Future.book (plans e (Table.complete L u) i) L).failed = false) ∧
      Good (Table.complete L u) := by
  rw [potential,withDomain,ite_eq_right ne,ite_eq_right ne] at budget
  refine ⟨lt_of_le_of_lt le_add_self budget,Domain.plans_outside _ _ _ ?_⟩
  exact lt_of_le_of_lt (add_le_add le_rfl loss) (lt_of_le_of_lt le_self_add budget)

end
end Packed674.Columns14.Policy

end
