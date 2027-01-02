import PackedBundle0345
import S2Layer
import JointPrice2L
import PackedBundle0343
import PackedBundle0304

/-! ## S2TrialDraw: 2-layer (`Layer2L`, `q0 = 12`, `q1 = 10`) PoW draw probability & `Machine.Test` bound.
Connects `JointPrice2L.draw_bound_2L` and `JointPrice2L.excess_2L` to `Layer2L` executable draws (`extra = 2` for L0, `1` for L1). -/
namespace Packed674.S2.TrialDraw2L
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Packed674.Machine
open Packed674.Layer (firstBytes digitAt digit40 digits_inj first_get first_tail little little_inj)
open Packed674.Machine.Future (inside risk supported_sum run run_answer run_done Away digest_away)
open Lvm6.Balanced.Adaptive.DensePruning
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def finIdx : Layer2L → Fin 2 | .first => 0 | .last => 1
def extra : Layer2L → Nat | .first => 2 | .last => 1
def bucket (l : Layer2L) : Nat := (2^40 + l.sites - 1) / l.sites

def positions (l : Layer2L) (a : ByteArray) (n : Nat) : List Nat :=
  (List.range n).map fun j => (little a (5 * j) 5 % 2^40) * l.sites / 2^40

def morePositions (l : Layer2L) : Nat → Digest → List Nat → OProg (List Nat × Digest)
  | 0, d, ps => .ret (ps.take l.draws, d)
  | n + 1, d, ps => .query ⟨d.toArray⟩ fun h =>
      morePositions l n h (ps ++ positions l ⟨h.toArray⟩ 6)

def trialDraw (l : Layer2L) (st : Digest) (nonce : ByteArray) : OProg (Option (List Nat × Digest)) :=
  if nonce.size = 8 then
    .query (ByteArray.mk st.toArray ++ nonce) fun d =>
      let a := ByteArray.mk d.toArray
      if little a 16 8 < l.ticket then
        let first := a.extract 0 16 ++ a.extract 24 32
        (morePositions l (extra l) d (positions l first 4)).bind fun r => .ret (some r)
      else .ret none
  else .ret none

noncomputable section

def digits (l : Layer2L) (S : Finset Nat) :=
  univ.filter fun k : Fin (2^40) => k.val * l.sites / 2^40 ∈ S

theorem digits_card (l : Layer2L) (S : Finset Nat) : (digits l S).card ≤ S.card * bucket l := by
  have pos : 0 < bucket l := by cases l <;> decide
  let f : ↥(digits l S) → ↥S × Fin (bucket l) := fun x =>
    (⟨x.val.val * l.sites / 2^40, (mem_filter.mp x.property).2⟩,
      ⟨x.val.val % bucket l, Nat.mod_lt _ pos⟩)
  have inj : Function.Injective f := by
    intro x y he
    have same := congrArg (fun p => p.1.val) he
    have low := congrArg (fun p => p.2.val) he
    simp only [f] at same low
    apply Subtype.ext
    apply Fin.ext
    generalize x.val.val = a at same low ⊢
    generalize y.val.val = b at same low ⊢
    cases l <;> norm_num [bucket, Layer2L.sites] at same low <;> omega
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f inj

def block (l : Layer2L) (S : Finset Nat) (n : Nat) :=
  univ.filter fun d : Digest => ∀ j < n, digit40 ⟨d.toArray⟩ j * l.sites / 2^40 ∈ S

theorem block_card (l : Layer2L) (S : Finset Nat) (n : Nat) (fit : 5 * n ≤ 32) :
    (block l S n).card ≤ (S.card * bucket l)^n * 256^(32 - 5 * n) := by
  let f : ↥(block l S n) → (Fin n → ↥(digits l S)) × (Fin (32 - 5 * n) → Fin 256) := fun d =>
    (fun j => ⟨digitAt ⟨d.val.toArray⟩ j.val, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp d.property).2 _ j.isLt⟩⟩,
      fun j => (d.val[5 * n + j.val]'(by omega)).toFin)
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Vector.ext
    intro k hk
    by_cases small : k < 5 * n
    · have eq : ∀ j < n, digit40 ⟨x.val.toArray⟩ j = digit40 ⟨y.val.toArray⟩ j :=
        fun j hj => congrArg (fun p => (p.1 ⟨j, hj⟩).val.val) he
      have hw := digits_inj eq k small
      rw [getElem!_pos _ _ (by simpa [ByteArray.size] using hk),
          getElem!_pos _ _ (by simpa [ByteArray.size] using hk)] at hw
      exact hw
    · have hw := congrArg (fun p => p.2 ⟨k - 5 * n, by omega⟩) he
      apply UInt8.toFin_inj.mp
      simpa only [f, Nat.add_sub_of_le (Nat.le_of_not_gt small)] using hw
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (digits_card l S) n))

def firstBlockAt (l : Layer2L) (limit : Nat) (S : Finset Nat) :=
  univ.filter fun d : Digest => Packed674.Wire.ticket d < limit ∧
    ∀ j < 4, digit40 (firstBytes d) j * l.sites / 2^40 ∈ S

theorem first_card_at (l : Layer2L) (limit : Nat) (S : Finset Nat) :
    (firstBlockAt l limit S).card ≤ (S.card * bucket l)^4 * limit * 256^4 := by
  let f : ↥(firstBlockAt l limit S) → ((Fin 4 → ↥(digits l S)) × Fin limit) × (Fin 4 → Fin 256) :=
    fun d => ((fun j => ⟨digitAt (firstBytes d.val) j.val,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp d.property).2.2 _ j.isLt⟩⟩,
      ⟨Packed674.Wire.ticket d.val, (mem_filter.mp d.property).2.1⟩),
      fun j => (d.val[28 + j.val]'(by omega)).toFin)
  have inj : Function.Injective f := by
    intro x y he
    have eq : ∀ j < 4, digit40 (firstBytes x.val) j = digit40 (firstBytes y.val) j :=
      fun j hj => congrArg (fun p => (p.1.1 ⟨j, hj⟩).val.val) he
    have ticket : Packed674.Wire.ticket x.val = Packed674.Wire.ticket y.val :=
      congrArg (fun p => p.1.2.val) he
    apply Subtype.ext
    apply Vector.ext
    intro k hk
    by_cases small : k < 16
    · simpa only [first_get _ _ small] using digits_inj eq k (by omega)
    by_cases fee : k < 24
    · have hw := little_inj _ _ 16 8 ticket (k - 16) (by omega)
      rw [show 16 + (k - 16) = k by omega,
          getElem!_pos _ _ (by simpa [ByteArray.size] using hk),
          getElem!_pos _ _ (by simpa [ByteArray.size] using hk)] at hw
      exact hw
    by_cases tail : k < 28
    · simpa only [first_tail _ _ (by omega : 24 ≤ k) tail] using digits_inj eq (k - 8) (by omega)
    have hw := congrArg (fun p => p.2 ⟨k - 28, by omega⟩) he
    apply UInt8.toFin_inj.mp
    simpa only [f, show 28 + (k - 28) = k by omega] using hw
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (digits_card l S) 4)))

def more (l : Layer2L) (bad : List Nat → Prop) : Nat → Digest → List Nat → Future
  | 0, _, ps => .done (decide (bad (ps.take l.draws)))
  | n + 1, d, ps => .ask (digestBytes d) fun b =>
      more l bad n b (ps ++ positions l ⟨b.toArray⟩ 6)

def capacity (l : Layer2L) (m : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, k =>
    let used := min 6 (l.draws - k)
    (m * bucket l)^used * 256^(32 - 5 * used) * capacity l m n (k + 6)

theorem position_mem {l : Layer2L} {S : Finset Nat} {b : ByteArray} {n k : Nat}
    (h : inside S ((positions l b n).take k)) :
    ∀ j < min n k, digit40 b j * l.sites / 2^40 ∈ S := by
  intro j hj
  apply h
  have len : (positions l b n).length = n := by simp [positions]
  refine List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take, len]; omega, ?_⟩
  simp [List.getElem_take, positions, digit40]

theorem more_mass (l : Layer2L) (S : Finset Nat) (n : Nat) (d : Digest) (ps : List Nat) :
    (more l (inside S) n d ps).risk * (2^256)^n ≤
      if inside S (ps.take l.draws) then (capacity l S.card n ps.length : ℝ≥0) else 0 := by
  induction n generalizing d ps with
  | zero => simp only [more, risk, decide_eq_true_eq, pow_zero, mul_one, capacity, Nat.cast_one, le_refl]
  | succ n ih =>
    rw [more, risk, pow_succ _ n, mul_comm ((2^256 : ℝ≥0)^n), ← mul_assoc,
        div_mul_cancel₀ _ (by norm_num), sum_mul]
    let r := min 6 (l.draws - ps.length)
    let T := block l S r
    let C : ℝ≥0 := capacity l S.card n (ps.length + 6)
    have step (b : Digest) :
        (more l (inside S) n b (ps ++ positions l ⟨b.toArray⟩ 6)).risk * (2^256)^n ≤
        if inside S (ps.take l.draws) ∧ b ∈ T then C else 0 := by
      apply (ih b _).trans
      rw [List.take_append]
      split
      next h =>
        have left : inside S (ps.take l.draws) := fun p hp => h _ (List.mem_append_left _ hp)
        have right : inside S ((positions l ⟨b.toArray⟩ 6).take (l.draws - ps.length)) :=
          fun p hp => h _ (List.mem_append_right _ hp)
        have hb : b ∈ T := mem_filter.mpr ⟨mem_univ _, position_mem right⟩
        rw [ite_eq_left (And.intro left hb)]
        simp [C, positions]
      next => exact zero_le
    split
    next yes =>
      apply (supported_sum T _ C (by simpa only [yes, true_and] using step)).trans
      have card := block_card l S r (by unfold r; omega)
      rw [capacity, Nat.cast_mul]
      exact mul_le_mul_left (by exact_mod_cast card : (T.card : ℝ≥0) ≤
        ((S.card * bucket l)^r * 256^(32 - 5 * r) : Nat)) C
    next no =>
      apply (sum_le_sum (s := univ) (fun b _ => step b)).trans
      simp [no]

def drawFuture (l : Layer2L) (S : Finset Nat) (d : Digest) : Future :=
  if Packed674.Wire.ticket d < l.ticket then
    more l (inside S) (extra l) d (positions l (firstBytes d) 4)
  else .done false

def massBound (l : Layer2L) (m : Nat) : Nat :=
  (m * bucket l)^4 * l.ticket * 256^4 * capacity l m (extra l) 4

theorem draw_mass (l : Layer2L) (S : Finset Nat) :
    (∑ a : Digest, (drawFuture l S a).risk) * (2^256)^(extra l) ≤
      (massBound l S.card : ℝ≥0) := by
  rw [sum_mul]
  let C : ℝ≥0 := capacity l S.card (extra l) 4
  apply le_trans (b := ((firstBlockAt l l.ticket S).card : ℝ≥0) * C)
  · apply supported_sum
    intro a
    unfold drawFuture
    split
    next paid =>
      apply (more_mass l S (extra l) a (positions l (firstBytes a) 4)).trans
      split
      next h =>
        have r : min 4 l.draws = 4 := by cases l <;> decide
        have h₄ := position_mem h
        rw [r] at h₄
        have ha : a ∈ firstBlockAt l l.ticket S := mem_filter.mpr ⟨mem_univ _, paid, h₄⟩
        rw [ite_eq_left ha]
        simp [positions, C]
      next => exact zero_le
    next => simp [risk]
  · rw [massBound, Nat.cast_mul]
    exact mul_le_mul_left (by exact_mod_cast first_card_at l l.ticket S :
      ((firstBlockAt l l.ticket S).card : ℝ≥0) ≤ ((S.card * bucket l)^4 * l.ticket * 256^4 : Nat)) C

/-- Exact bit-budget cancellation: L0 (`4+6+2 = 12`, `extra=2`) and L1 (`4+6 = 10`, `extra=1`). -/
theorem mass_eq (l : Layer2L) (m : Nat) :
    massBound l m * 2^(64 + 40 * l.draws) =
      l.ticket * (m * bucket l)^l.draws * (2^256)^(extra l + 1) := by
  cases l <;> norm_num [massBound, capacity, Layer2L.draws, extra] <;> ring

def allowance (l : Layer2L) : Nat :=
  JointPrice2L.agree (finIdx l) + JointPrice2L.pad (finIdx l)

theorem mass_price (l : Layer2L) (m H : Nat)
    (size : m ≤ allowance l + H) :
    massBound l m * 2^139 * (allowance l)^l.draws ≤
      1895 * (2^256)^(extra l + 1) * (allowance l + H)^l.draws := by
  have h := JointPrice2L.excess_2L (finIdx l) m H size
  have hs : l.sites = JointPrice2L.points (finIdx l) := by cases l <;> decide
  have hq : l.draws = JointPrice2L.draws (finIdx l) := by cases l <;> decide
  have ht : l.ticket = JointPrice2L.ticket (finIdx l) := by cases l <;> decide
  have hb : bucket l = JointPrice2L.preimages (finIdx l) := by
    unfold bucket JointPrice2L.preimages; rw [hs]
  rw [← ht, ← hb, ← hq] at h
  change l.ticket * (m * bucket l)^l.draws * 2^139 * (allowance l)^l.draws ≤
    1895 * 2^(64 + 40 * l.draws) * (allowance l + H)^l.draws at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(64 + 40 * l.draws) by positivity)
  have he := mass_eq l m
  calc
    _ = massBound l m * 2^(64 + 40 * l.draws) * 2^139 * (allowance l)^l.draws := by ring
    _ = l.ticket * (m * bucket l)^l.draws * 2^139 * (allowance l)^l.draws *
          (2^256)^(extra l + 1) := by rw [he]; ring
    _ ≤ _ := (Nat.mul_le_mul_right ((2^256)^(extra l + 1)) h).trans (le_of_eq (by ring))

def multiplier (l : Layer2L) (H : Nat) : ℝ≥0 :=
  (((allowance l + H : Nat) : ℝ≥0) / allowance l) ^ l.draws

theorem draw_price (l : Layer2L) (H : Nat) (S : Finset Nat) (size : S.card ≤ allowance l + H) :
    ∑ a : Digest, (drawFuture l S a).risk ≤
      Packed674.Binding.εDraw * multiplier l H * 2^256 := by
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < (2^256 : ℝ≥0)^(extra l) by positivity)
  refine (draw_mass l S).trans ?_
  have pos : (0 : ℝ≥0) < allowance l := by
    exact_mod_cast (show 0 < allowance l by cases l <;> decide)
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < 2^139 * (allowance l : ℝ≥0)^l.draws by positivity)
  have h : (massBound l S.card : ℝ≥0) * 2^139 * (allowance l : ℝ≥0)^l.draws ≤
      1895 * (2^256)^(extra l + 1) * (((allowance l + H : Nat) : ℝ≥0))^l.draws := by
    exact_mod_cast mass_price l S.card H size
  rw [← mul_assoc]
  refine h.trans (le_of_eq ?_)
  unfold Packed674.Binding.εDraw multiplier
  rw [div_pow, inv_pow, pow_succ _ (extra l)]
  field_simp

theorem more_away (l : Layer2L) (bad : List Nat → Prop) (n : Nat) (d : Digest) (ps : List Nat) :
    Away (more l bad n d ps) := by
  induction n generalizing d ps with
  | zero => rw [more, Away]; trivial
  | succ n ih =>
    rw [more, Away]
    exact ⟨digest_away d, fun a => ih _ _⟩

def charge (l : Layer2L) (H : Nat) := Packed674.Binding.εDraw * (multiplier l H - 1)

theorem cost_split (l : Layer2L) (H : Nat) :
    Packed674.Binding.εDraw * multiplier l H =
      Packed674.Binding.εDraw + charge l H := by
  have pos : (0 : ℝ≥0) < allowance l := by
    exact_mod_cast (show 0 < allowance l by cases l <;> decide)
  have ge : 1 ≤ multiplier l H := by
    unfold multiplier
    refine one_le_pow₀ ((one_le_div pos).mpr ?_)
    exact_mod_cast Nat.le_add_right (allowance l) H
  unfold charge
  rw [mul_tsub, mul_one, add_tsub_cancel_of_le (le_mul_of_one_le_right zero_le ge)]

def drawTest (l : Layer2L) (H : Nat) (S : Finset Nat) (size : S.card ≤ allowance l + H) :
    Packed674.Machine.Test where
  run := drawFuture l S
  excess := charge l H
  cost _ _ _ _ := by
    refine (draw_price l H S size).trans ?_
    rw [cost_split]
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) zero_le
    unfold Packed674.Binding.εDraw Lvm6.Inner4Ary.Whir4Ext.ε4_nn
    rw [← NNReal.coe_le_coe]; push_cast; norm_num [Lvm6.Inner4Ary.epsIBNum4_120]
  away d := by
    unfold drawFuture
    split
    · exact more_away l (inside S) (extra l) d _
    · simp [Away]

end
end Packed674.S2.TrialDraw2L
