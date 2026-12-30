import TrialReader
import RepeatSet
import PackedBundle0341
import ShortLayer0
import ShortLayer1
import ShortLayer2

/- Joint initial-domain bound for the shortened 13/12/9 candidate.
The three word functions are sampled uniformly. All marks and sublists
inside each Bad predicate may be chosen after observing the function. -/
namespace Packed674.Columns14.JointPrice
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced Finset
open Adaptive.DensePruning
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
attribute [local instance] Columns14Bound.wordFintype
attribute [local irreducible] Finset.univ Fintype.card Finset.card

private theorem repeats (n w : Nat) (hw : n.choose 16 * n^16 ≤ w * 2^760) :
    (univ.filter (Repeats 16 : (Fin n → Word) → Prop)).card * 2^264 ≤
      w * Fintype.card (Fin n → Word) := by
  have hs : Fintype.card Word = 2^64 :=
    (Fintype.card_congr Columns14Bound.wordEquiv).trans (Fintype.card_fin _)
  rw [← Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_right _ (show (0:Nat) < 2^760 by positivity)
  rw [Nat.mul_assoc, show (2:Nat)^264 * 2^760 = Fintype.card Word ^ 16 by rw [hs]; decide]
  refine (subset_repeat_count n 16 Word).trans ?_
  rw [Nat.mul_right_comm w]
  exact Nat.mul_le_mul_right _ hw

def exceptional {n : Nat} (bad : (Fin n → Word) → Prop) [DecidablePred bad] :=
  univ.filter bad ∪ univ.filter (Repeats 16 : (Fin n → Word) → Prop)

private theorem add {n a b : Nat} (P : (Fin n → Word) → Prop) [DecidablePred P]
    (h : (univ.filter P).card * 2^264 ≤ a * Fintype.card (Fin n → Word))
    (hw : n.choose 16 * n^16 ≤ b * 2^760) :
    (exceptional P).card * 2^264 ≤ (a+b) * Fintype.card (Fin n → Word) := by
  unfold exceptional
  refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add h (repeats n b hw)

local notation "A" => (Fin 33554432 → Word)
local notation "B" => (Fin 3801088 → Word)
local notation "C" => (Fin 2752512 → Word)

def badProduct {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (x : Finset X) (y : Finset Y) (z : Finset Z) :=
  (x ×ˢ (univ ×ˢ univ)) ∪ (univ ×ˢ (y ×ˢ univ)) ∪ (univ ×ˢ (univ ×ˢ z))

local notation "excluded" => (badProduct
  (exceptional (ShortLayer0Bound.Bad 77 138000))
  (exceptional (ShortLayer1Bound.Bad 77 8100))
  (exceptional (ShortLayer2Bound.Bad 76 750)))

private theorem union_bound {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (x : Finset X) (y : Finset Y) (z : Finset Z) {a b c : Nat}
    (hx : x.card * 2^264 ≤ a * Fintype.card X)
    (hy : y.card * 2^264 ≤ b * Fintype.card Y)
    (hz : z.card * 2^264 ≤ c * Fintype.card Z) :
    (badProduct x y z).card * 2^264 ≤ (a+b+c) * Fintype.card (X × Y × Z) := by
  unfold badProduct
  refine (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))).trans ?_
  simp only [card_product,card_univ,Fintype.card_prod,Nat.add_mul]
  have h0 := Nat.mul_le_mul_right (Fintype.card Y * Fintype.card Z) hx
  have h1 := Nat.mul_le_mul_right (Fintype.card X * Fintype.card Z) hy
  have h2 := Nat.mul_le_mul_right (Fintype.card X * Fintype.card Y) hz
  convert Nat.add_le_add (Nat.add_le_add h0 h1) h2 using 1 <;> ring

/-- 114 band charges and 10 charges for sixteen or more duplicate points.
The larger first domain does not meet the old 2^23 repeat lemma. -/
theorem joint : (excluded).card * 2^264 ≤ (40+8+(43+1)+(31+1)) * Fintype.card (A × B × C) :=
  union_bound (X := A) (Y := B) (Z := C) (a := 40+8) (b := 43+1) (c := 31+1)
    (exceptional (ShortLayer0Bound.Bad 77 138000))
    (exceptional (ShortLayer1Bound.Bad 77 8100))
    (exceptional (ShortLayer2Bound.Bad 76 750))
    (add (n := 33554432) (a := 40) (b := 8) (ShortLayer0Bound.Bad 77 138000)
      ShortLayer0Bound.list_bound_exact (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel))
    (add (n := 3801088) (a := 43) (b := 1) (ShortLayer1Bound.Bad 77 8100)
      ShortLayer1Bound.list_bound_exact (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel))
    (add (n := 2752512) (a := 31) (b := 1) (ShortLayer2Bound.Bad 76 750)
      ShortLayer2Bound.list_bound_exact (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel))

open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Polynomial
open PackedTable LatePoint

/-- After observing the sampled points the entire table may be chosen
adaptively. The candidate list need not be maximal. -/
def ListLimit {n : Nat} (x : Fin n → Word) (degree marks bits : Nat) : Prop :=
  ∀ (rows : Fin 16 → Fin n → E2) (candidates : Finset (Fin 16 → E2[X])),
    (∀ P ∈ candidates, DegLE degree P ∧ marks + 15 ≤
      (univ.filter fun i => ∀ b, (P b).eval (embed (x i)) = rows b i).card) →
    candidates.card ≤ 2^bits

private theorem listLimit {n degree marks bits : Nat} {x : Fin n → Word}
    (hr : ¬ Repeats 16 x)
    (hm : ¬ ∃ m ≤ 6, ∃ P : Fin (2^bits+1) ↪ Tup E2 m, ∃ W : Wd E2 n m,
      ∃ D : Finset (Fin n), ∃ S : Fin (2^bits+1) → Finset (Fin n),
        Set.InjOn x ↑D ∧ ∀ t, DegLE degree (P t) ∧ S t ⊆ D ∧ (S t).card = marks ∧
          ∀ i ∈ S t, ∀ b, (P t b).eval (embed (x i)) = W b i) :
    ListLimit x degree marks bits := by
  intro rows candidates good
  by_contra! h
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^bits+1)) ≤ Fintype.card ↥candidates by
      rw [Fintype.card_coe,Fintype.card_fin]; exact h)
  let P : Fin (2^bits+1) ↪ Tup E2 4 :=
    ⟨fun t b => (pick t).val (laneIndex b),by
      intro i j e
      apply pick.injective
      apply Subtype.ext
      funext a
      obtain ⟨b,rfl⟩ := laneIndex.surjective a
      exact congrFun e b⟩
  let hits (t : Fin (2^bits+1)) := univ.filter fun i => ∀ b, ((pick t).val b).eval (embed (x i)) = rows b i
  have large (t : Fin (2^bits+1)) : marks ≤ (hits t \ redundant x).card := by
    have hu := agreement_allowance x hr (hits t)
    have hl : marks + 15 ≤ (hits t).card := (good _ (pick t).property).2
    exact Nat.le_of_add_le_add_right (hl.trans hu)
  choose S sub count using fun t => exists_subset_card_eq (large t)
  apply hm
  refine ⟨4,by decide,P,fun b i => rows (laneIndex b) i,
    univ \ redundant x,S,?_,?_⟩
  · intro i hi j hj
    exact representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2
  · intro t
    refine ⟨fun b => (good _ (pick t).property).1 (laneIndex b),?_,count t,?_⟩
    · exact (sub t).trans (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    · intro i hi b
      exact (mem_filter.mp (mem_sdiff.mp (sub t hi)).1).2 (laneIndex b)

/-- A single good draw works simultaneously for every choice of rows
and sublist in all three layers. -/
theorem joint_lists {x : A} {y : B} {z : C} (h : (x,y,z) ∉ excluded) :
    ListLimit x 24837 138000 77 ∧ ListLimit y 1555 8100 77 ∧ ListLimit z 100 750 76 := by
  simp only [badProduct, exceptional, mem_union, mem_product, mem_univ, mem_filter,
    true_and, and_true, not_or] at h
  exact ⟨listLimit h.1.1.2 h.1.1.1, listLimit h.1.2.2 h.1.2.1, listLimit h.2.2 h.2.1⟩

end
end Packed674.Columns14.JointPrice

namespace Packed674.Columns14.JointPrice
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Packed674.Machine ProbePath
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048

def degree : Fin 3 → Nat := ![24837,1555,100]
def bits : Fin 3 → Nat := ![77,77,76]
def seed : Fin 3 → Nat := ![47485,1144,20]
def cuts : Fin 3 → Fin 4 → Nat
  | 0 => ![77761,66127,56233,47818]
  | 1 => ![1188,1282,1384,1493]
  | 2 => ![11,17,26,38]

def probes (k : Fin 3) : ProbePath 3 6 :=
  .step 1 (cuts k 0) (seed k)
    (.step 1 (cuts k 1) (seed k)
      (.step 1 (cuts k 2) (seed k) (.last (cuts k 3))))

theorem valid_probes (k : Fin 3) : ProbePath.valid (probes k) := by
  fin_cases k <;> simp [probes,ProbePath.valid,cuts,seed]

/-- Seed reserve, with the same conflict allowance as the full-length verifier. -/
theorem spare (k : Fin 3) :
    mass (degree k) (2^bits k) (probes k) + 1 / 2^256 ≤ ProbePath.reserve (seed k) := by
  fin_cases k <;>
    norm_num [mass,probes,cuts,seed,degree,bits,
      seedRate,tripleCount,tripleFloor,ProbePath.reserve,ProbePath.cutoff,card_E2] <;>
    rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> norm_num

def points : Fin 3 → Nat := ![33554432,3801088,2752512]
def agree : Fin 3 → Nat := ![138000,8100,750]
def draws : Fin 3 → Nat := ![13,12,9]
def ticket : Fin 3 → Nat := ![519830587532,5553547296460,4780808441939]
def preimages (k : Fin 3) := (2^40 + points k - 1) / points k
def width (k : Fin 3) (r : Nat) := BitGrade.grade k r

theorem draw_bound (k : Fin 3) :
    ticket k * ((agree k + 20) * preimages k)^draws k * 2^139 ≤
      1895 * 2^(64 + 40*draws k) := by fin_cases k <;> decide

theorem excess (k : Fin 3) (m H : Nat) (size : m ≤ agree k + 20 + H) :
    ticket k * (m * preimages k)^draws k * 2^139 * (agree k + 20)^draws k ≤
      1895 * 2^(64 + 40*draws k) * (agree k + 20 + H)^draws k := by
  refine le_trans ?_ (Nat.mul_le_mul (draw_bound k) (Nat.pow_le_pow_left size _))
  rw [Nat.mul_pow, Nat.mul_pow]
  exact le_of_eq (by ring)

theorem short_labels (k : Fin 3) (r : Nat) (short : width k r < 31) :
    1895 * 2^238 * ((agree k + 20 + 2^r)^draws k - (agree k + 20)^draws k) ≤
      1600 * 2^(Lvm.Bip.mchgBitWidth (width k r)) * (agree k + 20)^draws k := by
  have h : r < 16 := by
    by_contra! h
    simp [width,BitGrade.grade,not_lt.mpr h] at short
  revert short; fin_cases k <;> interval_cases r <;> decide +kernel

theorem ticket_reserve (k : Fin 3) :
    33 * 2^51 * ticket k + 4440 ≤ 295 * 2^(![90,91,93] k : Nat) := by fin_cases k <;> decide

/-- Relate the executable layer selector to the indexing used in the bounds. -/
def index : Layer → Fin 3 | .first => 0 | .middle => 1 | .last => 2

theorem reader_prices (l : Layer) :
    Trial.sites l = points (index l) ∧ Trial.queries l = draws (index l) ∧
    Trial.ticket l = ticket (index l) ∧ Trial.seedPrice l = seed (index l) ∧
    Trial.trialPrices l = Array.ofFn (fun j : Fin 4 =>
      cuts (index l) j + 2 + if j.val < 3 then seed (index l) else 0) := by
  cases l <;> decide

theorem reader_width (l : Layer) (id : Nat) :
    Trial.width l id = if id.log2 = 0 then 32 else
      width (index l) (Trial.depth l - id.log2) := by
  by_cases root : id.log2 = 0
  · simp [Trial.width,root]
  generalize h : Trial.depth l - id.log2 = r
  unfold Trial.width
  simp only [h,root,↓reduceIte]
  cases l <;> rfl

theorem reader_draw_bound (l : Layer) :
    Trial.ticket l * ((agree (index l) + 20) *
      ((2^40 + Trial.sites l - 1) / Trial.sites l))^Trial.queries l * 2^139 ≤
      1895 * 2^(64 + 40*Trial.queries l) := by
  obtain ⟨n,q,t,_⟩ := reader_prices l
  rw [n,q,t]
  exact draw_bound (index l)

end
end Packed674.Columns14.JointPrice
