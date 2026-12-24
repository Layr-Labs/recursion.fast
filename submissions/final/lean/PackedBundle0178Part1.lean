import LvmE2VFastK
import PackedBundle0149
import PackedBundle0138Part1
import PackedBundle0152
import PackedBundle0144Part1

section ScopeLvmE2VWireKer
-- New for lvm2 S1 (E2-F, E2F-V): the wiring kernels' closed forms over a field `F` (`LvmWireKernel`'s
-- `sum_msK_zero`, `thrEval_eq`, `sum_range_iota_succ`), for `LvmE2VProg`'s `msEvalF`/`thrEvalF` at `E2`.



/-!
# The wiring kernels over `F`

`LvmWireKernel`'s automata, read over a field `F` (the evaluators `msEvalF`, `thrEvalF` of
`LvmE2VProg`):
* `msTailF_get`, `thrTailF_get`: what the automata compute (`msSemF`, `thrSemF`);
* **`sum_msKF_zero`**: `Σ_{x<2^w} eq(σ, x)·ι(x + 1)·[x + 1 ≤ t] = msEvalF ρ μ σ 0 t`;
* **`thrEvalF_eq`**, **`sum_range_iotaF_succ`**: `Σ_{i ≤ t} ι(i) = thrEvalF ρ μ t`.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters Finset
open Lvm.WK (nextS le_iff_nextS)

section

variable {F : Type} [Field F]

/-- `a·b` indices, the high one outside. -/
theorem sum_range_mulB {M : Type*} [AddCommMonoid M] (a b : ℕ) (G : ℕ → M) :
    ∑ p ∈ range (a * b), G p = ∑ i ∈ range a, ∑ k ∈ range b, G (b * i + k) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.mul_comm a b]

/-- `MS`'s kernel on the cube: `ι(base + x + 1)·[x + 1 ≤ t]`. -/
def msKF (ρ μ : List F) (base t x : ℕ) : F := if x + 1 ≤ t then iotaF ρ μ (base + x + 1) else 0

/-- What `msTailF σ ρ t` computes in state `(c, s)`. -/
def msSemF (σ ρ : List F) (c s : Bool) (t : ℕ) : F :=
  ∑ x ∈ range (2 ^ σ.length),
    if x + c.toNat < 2 ^ σ.length ∧ x + c.toNat + s.toNat ≤ t then eqAtF σ x * eqAtF ρ (x + c.toNat)
    else 0

/-- What `thrTailF ρ t` computes in state `s`. -/
def thrSemF (ρ : List F) (s : Bool) (t : ℕ) : F :=
  ∑ y ∈ range (2 ^ ρ.length), if y + s.toNat ≤ t then eqAtF ρ y else 0

theorem eqAtF_cons_bit (r : F) (ρ : List F) (y : ℕ) (b : Bool) :
    eqAtF (r :: ρ) (2 * y + b.toNat) = eqBitF r b * eqAtF ρ y := by
  cases b
  · rw [Bool.toNat_false, add_zero, eqAtF_succ, if_neg (by (clear * - y; omega)), show 2 * y / 2 = y by (clear * - y; omega)]; rfl
  · rw [Bool.toNat_true, eqAtF_succ, if_pos (by (clear * - y; omega)), show (2 * y + 1) / 2 = y by (clear * - y; omega)]; rfl

theorem ite_mul_congrF {P Q : Prop} [Decidable P] [Decidable Q] (hPQ : P ↔ Q) (X Y k : F)
    (hXY : X = k * Y) : (if P then X else 0) = k * (if Q then Y else 0) := by
  by_cases hq : Q
  · rw [if_pos (hPQ.2 hq), if_pos hq, hXY]
  · rw [if_neg (fun hp ↦ hq (hPQ.1 hp)), if_neg hq, mul_zero]

theorem msStepF_get (a r : F) (tb : Bool) (q : MS4F F) (c s : Bool) :
    (msStepF a r tb q).get c s = eqBitF a false * eqBitF r c * q.get false (nextS c s tb) +
      eqBitF a true * eqBitF r (!c) * q.get c (nextS (!c) s tb) := by
  cases c <;> cases s <;> rfl

theorem msSemF_term (a r : F) (σ ρ : List F) (n y t : ℕ) (b c s : Bool) :
    (if 2 * y + b.toNat + c.toNat < 2 ^ (n + 1) ∧ 2 * y + b.toNat + c.toNat + s.toNat ≤ t then
        eqAtF (a :: σ) (2 * y + b.toNat) * eqAtF (r :: ρ) (2 * y + b.toNat + c.toNat) else 0) =
      eqBitF a b * eqBitF r (b ^^ c) *
        (if y + (b && c).toNat < 2 ^ n ∧
            y + (b && c).toNat + (nextS (b ^^ c) s (t % 2 == 1)).toNat ≤ t / 2 then
          eqAtF σ y * eqAtF ρ (y + (b && c).toNat) else 0) := by
  have hsplit : 2 * y + b.toNat + c.toNat = 2 * (y + (b && c).toNat) + (b ^^ c).toNat := by
    cases b <;> cases c <;> simp <;> (clear * - y; omega)
  refine ite_mul_congrF ?_ _ _ _ ?_
  · rw [hsplit, add_assoc, ← le_iff_nextS, pow_succ]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨by cases b <;> cases c <;> simp at h1 ⊢ <;> (clear * - y n t s h1; omega), by (clear * - y b c s t n h2; omega)⟩
    · rintro ⟨h1, h2⟩; refine ⟨by cases b <;> cases c <;> simp at h1 ⊢ <;> (clear * - y n t s h1; omega), by (clear * - y b c s t n h2; omega)⟩
  · rw [hsplit, eqAtF_cons_bit, eqAtF_cons_bit]
    ring

theorem msTailF_get : ∀ (σ ρ : List F), σ.length = ρ.length → ∀ (t : ℕ) (c s : Bool),
    (msTailF σ ρ t).get c s = msSemF σ ρ c s t
  | [], [], _, t, c, s => by
    cases c <;> cases s <;>
      simp only [msTailF, MS4F.get, msSemF, List.length_nil, pow_zero, Finset.sum_range_one,
        eqAtF_nil, mul_one, Bool.toNat_false, Bool.toNat_true, zero_add, add_zero] <;>
      split_ifs <;> first | rfl | (exfalso; omega)
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: σ, r :: ρ, h, t, c, s => by
    have h' : σ.length = ρ.length := by simpa using h
    rw [msTailF, msStepF_get, msTailF_get σ ρ h' (t / 2), msTailF_get σ ρ h' (t / 2), msSemF, msSemF,
      msSemF, List.length_cons, sum_cube_succW, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ ↦ ?_) (Finset.sum_congr rfl fun y _ ↦ ?_)
    · have := msSemF_term a r σ ρ σ.length y t false c s
      simp only [Bool.toNat_false, add_zero, Bool.false_xor, Bool.false_and] at this
      rw [this]; simp only [Bool.toNat_false, add_zero]
    · have := msSemF_term a r σ ρ σ.length y t true c s
      simp only [Bool.toNat_true, Bool.true_xor, Bool.true_and] at this
      rw [this]

theorem thrTailF_get : ∀ (ρ : List F) (t : ℕ) (s : Bool),
    (if s then (thrTailF ρ t).2 else (thrTailF ρ t).1) = thrSemF ρ s t
  | [], t, s => by
    cases s <;>
      simp only [thrTailF, thrSemF, List.length_nil, pow_zero, Finset.sum_range_one, eqAtF_nil,
        Bool.toNat_false, Bool.toNat_true, zero_add, add_zero, ite_true, ite_false] <;>
      split_ifs <;> first | rfl | (exfalso; omega)
  | r :: ρ, t, s => by
    have ih := thrTailF_get ρ (t / 2)
    have hterm : ∀ (y : ℕ) (y0 : Bool), (if 2 * y + y0.toNat + s.toNat ≤ t then
        eqAtF (r :: ρ) (2 * y + y0.toNat) else 0) =
        eqBitF r y0 * (if y + (nextS y0 s (t % 2 == 1)).toNat ≤ t / 2 then eqAtF ρ y else 0) :=
      fun y y0 ↦ ite_mul_congrF (le_iff_nextS y0 s y t) _ _ _ (eqAtF_cons_bit r ρ y y0)
    have e0 := ih (nextS false s (t % 2 == 1))
    have e1 := ih (nextS true s (t % 2 == 1))
    rw [thrSemF, List.length_cons, sum_cube_succW, Finset.sum_add_distrib]
    have h0 : ∀ y, (if 2 * y + s.toNat ≤ t then eqAtF (r :: ρ) (2 * y) else 0) =
        eqBitF r false * (if y + (nextS false s (t % 2 == 1)).toNat ≤ t / 2 then eqAtF ρ y else 0) := by
      intro y; have := hterm y false; simpa using this
    have h1 : ∀ y, (if 2 * y + 1 + s.toNat ≤ t then eqAtF (r :: ρ) (2 * y + 1) else 0) =
        eqBitF r true * (if y + (nextS true s (t % 2 == 1)).toNat ≤ t / 2 then eqAtF ρ y else 0) := by
      intro y; have := hterm y true; simpa using this
    simp only [h0, h1, ← Finset.mul_sum]
    rw [← thrSemF, ← thrSemF, ← e0, ← e1]
    cases s <;> simp only [thrTailF, eqBitF] <;> simp

/-- `ι` at a row of an aligned block. -/
theorem iotaF_block (ρ μ : List F) (w base y : ℕ) (h4 : 4 ≤ w) (hρ : w - 4 ≤ ρ.length)
    (hb : 2 ^ w ∣ base) (hy : y < 2 ^ w) :
    iotaF ρ μ (base + y) =
      eqAtF (ρ.take (w - 4)) (y / 16) * μ.getD (y % 16) 0 * eqAtF (ρ.drop (w - 4)) (base / 2 ^ w) := by
  obtain ⟨k, rfl⟩ := hb
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 4 := ⟨w - 4, by (clear * - w F ρ y h4; omega)⟩
  rw [Nat.add_sub_cancel] at hρ ⊢
  have hP : 0 < 2 ^ v := Nat.two_pow_pos v
  have h16 : 2 ^ (v + 4) = 16 * 2 ^ v := by rw [pow_add]; ring
  have hz : y / 16 < 2 ^ v := by (clear * - y v F ρ hy h16; omega)
  have hlen : (ρ.take v).length = v := by simp; (clear * - hρ; omega)
  have hsplit : 2 ^ (v + 4) * k + y = 16 * (2 ^ v * k) + y := by rw [h16]; ring
  have e1 : (2 ^ (v + 4) * k + y) / 16 = 2 ^ v * k + y / 16 := by rw [hsplit]; (clear * - v k y F ρ; omega)
  have e3 : (2 ^ (v + 4) * k + y) % 16 = y % 16 := by rw [hsplit]; (clear * - v k y F ρ e1; omega)
  have e2 : (2 ^ v * k + y / 16) % 2 ^ v = y / 16 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
  have e4 : (2 ^ v * k + y / 16) / 2 ^ v = k := by
    rw [Nat.mul_add_div hP, Nat.div_eq_of_lt hz, add_zero]
  have e5 : 2 ^ (v + 4) * k / 2 ^ (v + 4) = k := Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)
  rw [iotaF, e1, e3, e5]
  conv_lhs => rw [← List.take_append_drop v ρ]
  rw [eqAtF_append, hlen, eqAtF_mod (ρ.take v), hlen, e2, e4]
  ring

/-- **`MS`'s extension is the automaton.** -/
theorem sum_msKF (ρ μ σ : List F) (base t : ℕ) (h4 : 4 ≤ σ.length) (hρ : σ.length - 4 ≤ ρ.length)
    (hb : 2 ^ σ.length ∣ base) (ht : t < 2 ^ σ.length) :
    ∑ x ∈ range (2 ^ σ.length), eqAtF σ x * msKF ρ μ base t x = msEvalF ρ μ σ base t := by
  obtain ⟨v, hv⟩ : ∃ v, σ.length = v + 4 := ⟨σ.length - 4, by (clear * - F σ ρ base t h4; omega)⟩
  have hσh : (σ.drop 4).length = v := by simp; (clear * - F σ v ρ base t h4 hv; omega)
  have hσ4 : (σ.take 4).length = 4 := by simp; (clear * - h4; omega)
  have hρh : (ρ.take (σ.length - 4)).length = v := by simp; (clear * - F σ ρ v base t h4 hρ hv hσh; omega)
  have hpow : 2 ^ σ.length = 2 ^ v * 16 := by rw [hv, pow_add]; norm_num
  have key : ∀ d ∈ range 16, ∀ x' ∈ range (2 ^ v),
      eqAtF σ (16 * x' + d) * msKF ρ μ base t (16 * x' + d) =
        eqAtF (ρ.drop (σ.length - 4)) (base / 2 ^ σ.length) *
          (eqAtF (σ.take 4) d * μ.getD ((d + 1) % 16) 0 *
            (if x' + (d == 15).toNat < 2 ^ v ∧
                x' + (d == 15).toNat + (decide (t % 16 < (d + 1) % 16)).toNat ≤ t / 16 then
              eqAtF (σ.drop 4) x' * eqAtF (ρ.take (σ.length - 4)) (x' + (d == 15).toNat) else 0)) := by
    intro d hd x' hx'
    have hd' := Finset.mem_range.1 hd
    have hx'' := Finset.mem_range.1 hx'
    have hes : eqAtF σ (16 * x' + d) = eqAtF (σ.take 4) d * eqAtF (σ.drop 4) x' := by
      conv_lhs => rw [← List.take_append_drop 4 σ]
      rw [eqAtF_append, hσ4, eqAtF_mod (σ.take 4), hσ4,
        show (16 * x' + d) % 2 ^ 4 = d by norm_num; (clear * - hd'; omega),
        show (16 * x' + d) / 2 ^ 4 = x' by norm_num; (clear * - x' d F ρ σ base t v hd'; omega)]
    have hcv : ((16 * x' + d + 1 ≤ t) ↔ (x' + (d == 15).toNat < 2 ^ v ∧
        x' + (d == 15).toNat + (decide (t % 16 < (d + 1) % 16)).toNat ≤ t / 16)) ∧
        (16 * x' + d + 1) / 16 = x' + (d == 15).toNat ∧ (16 * x' + d + 1) % 16 = (d + 1) % 16 := by
      rcases (show d = 15 ∨ d < 15 by (clear * - d F ρ σ base t v x' hd'; omega)) with h | h
      · subst h; simp; (clear * - x' t v F ρ σ base ht hpow hx''; omega)
      · have h15 : (d == 15) = false := by simp; (clear * - d F ρ σ base t v x' hd' h; omega)
        rw [h15, Nat.mod_eq_of_lt (show d + 1 < 16 by (clear * - d F ρ σ base t v x' hd' h; omega))]
        by_cases hs : t % 16 < d + 1 <;> simp [hs] <;> (clear * - x' d t v F ρ σ base hd' hx'' h hs; omega)
    rw [msKF]
    by_cases hc' : 16 * x' + d + 1 ≤ t
    · rw [if_pos hc', if_pos (hcv.1.1 hc'),
        show base + (16 * x' + d) + 1 = base + (16 * x' + d + 1) by ring,
        iotaF_block ρ μ σ.length base _ h4 hρ hb (by (clear * - x' d F σ ρ base t ht v hpow hcv hc'; omega)), hcv.2.1, hcv.2.2, hes]
      ring
    · rw [if_neg hc', if_neg (fun h ↦ hc' (hcv.1.2 h))]
      ring
  have hq : ∀ c s, (msTailF (σ.drop 4) (ρ.take (σ.length - 4)) (t / 16)).get c s =
      msSemF (σ.drop 4) (ρ.take (σ.length - 4)) c s (t / 16) :=
    msTailF_get _ _ (by rw [hσh, hρh]) _
  simp only [msEvalF]
  rw [sumF_map_range]
  conv_lhs => rw [hpow, sum_range_mulB]
  simp only [hq, msSemF, hσh, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun x' hx' ↦ key d hd x' hx'

/-- `sum_msKF` at `base = 0` (`K̃_ch(σ)`). -/
theorem sum_msKF_zero (ρ μ σ : List F) (t : ℕ) (h4 : 4 ≤ σ.length) (hρ : σ.length - 4 ≤ ρ.length)
    (ht : t < 2 ^ σ.length) :
    ∑ x ∈ range (2 ^ σ.length), eqAtF σ x * msKF ρ μ 0 t x = msEvalF ρ μ σ 0 t :=
  sum_msKF ρ μ σ 0 t h4 hρ (dvd_zero _) ht

/-- **The threshold sum** `Σ_{i ≤ t} ι(i)` is the two-state automaton. -/
theorem thrEvalF_eq (ρ μ : List F) (t : ℕ) (ht : t < 2 ^ (ρ.length + 4)) :
    ∑ i ∈ range (t + 1), iotaF ρ μ i = thrEvalF ρ μ t := by
  have hpow : 2 ^ (ρ.length + 4) = 2 ^ ρ.length * 16 := by rw [pow_add]; norm_num
  have hsub : range (t + 1) ⊆ range (2 ^ (ρ.length + 4)) := Finset.range_subset_range.2 (by (clear * - t F ρ ht hpow; omega))
  have h1 : ∑ i ∈ range (t + 1), iotaF ρ μ i =
      ∑ i ∈ range (2 ^ (ρ.length + 4)), if i ≤ t then iotaF ρ μ i else 0 := by
    rw [← Finset.sum_subset hsub (fun x _ hx ↦ by rw [if_neg (by simp at hx; (clear * - x t F ρ hx; omega))])]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [if_pos (by simp at hi; (clear * - hi; omega))]
  rw [h1, hpow, sum_range_mulB, Finset.sum_comm]
  simp only [thrEvalF]
  rw [sumF_map_range]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd' := Finset.mem_range.1 hd
  have hq : (if t % 16 < d then (thrTailF ρ (t / 16)).2 else (thrTailF ρ (t / 16)).1) =
      thrSemF ρ (decide (t % 16 < d)) (t / 16) := by
    rw [← thrTailF_get ρ (t / 16) (decide (t % 16 < d))]
    simp
  rw [hq, thrSemF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [iotaF, show (16 * y + d) / 16 = y by (clear * - y d F ρ t hd'; omega), show (16 * y + d) % 16 = d by (clear * - y d F ρ t hd'; omega), mul_ite,
    mul_zero]
  by_cases hs : t % 16 < d
  · simp only [hs, decide_true, Bool.toNat_true]
    split_ifs <;> first | (exfalso; omega) | ring
  · simp only [hs, decide_false, Bool.toNat_false, add_zero]
    split_ifs <;> first | (exfalso; omega) | ring

/-- `Σ_{i=1}^{t} ι(i) = thrEvalF − ι(0)`. -/
theorem sum_range_iotaF_succ (ρ μ : List F) (t : ℕ) (ht : t < 2 ^ (ρ.length + 4)) :
    ∑ i ∈ range t, iotaF ρ μ (i + 1) = thrEvalF ρ μ t - iotaF ρ μ 0 := by
  rw [← thrEvalF_eq ρ μ t ht, Finset.sum_range_succ']
  ring

end

end Lvm.E2V

end ScopeLvmE2VWireKer

section ScopeLvmE2VProgKS
-- New for lvm2 S1 (E2-F, E2F-V): the `KS` phase's and the `KS` link's programs at `E2` (split from LvmE2VKS so that the
-- middle phases and V_S import the programs without the specifications).


/-!
# `KS` and its link at `E2`: the programs

`verifyKeccakE2` (`verifyKeccak`, `12 × 2`), `callerProgE2` (`callerProg`), `ksLinkProgE2` (`ksLinkProg`); the
specifications are in `LvmE2VKS`.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The programs -/

/-- A column claim at `E2` (`ColumnClaim`): column, point, value. -/
structure ColClaimE2 where
  /-- The column. -/
  column : ℕ
  /-- The point. -/
  point : List E2
  /-- The value. -/
  value : E2

/-- `open` at `E2` (`keccakOpen`): slot rounds (`c = 2`), the folded weights, the last claim. -/
def keccakOpenE2 (logSteps : ℕ) (claim : KClaim E2) (first count : ℕ) (value : E2) :
    VerifierProgram (List E2 × List E2 × E2) :=
  sumcheckE2 gC2 value 3 (List.replicate qkeccakSlotBits none) >>= fun sv ↦
  pure (sv.1, foldRowsF sv.1 (slotWeightsF logSteps claim first count), sv.2)

/-- **`verify_keccak` at `E2`** (`verifyKeccak`, `12 × 2`). -/
def verifyKeccakE2 (logSteps : ℕ) (inst output : List E2) :
    VerifierProgram (List ColClaimE2 × List E2 × List E2) :=
  let packBits := logSteps - 4
  let rLow := inst.take 4
  e2Samples gC1 keccakSegmentBits >>= fun segment ↦
  e2Samples gC1 keccakLaneBits >>= fun lanePoint ↦
  (if 1 < keccakSegments then e2Read else pure 0) >>= fun committed ↦
  let first := firstClaimSF LeanVM.Protocol.KeccakGkr.Shape.v1 inst segment lanePoint output committed
  keccakLayersE2 LeanVM.Protocol.KeccakGkr.Shape.v1 logSteps (List.range keccakDepth) first >>= fun claim ↦
  (if 1 < keccakSegments then
      keccakOpenE2 logSteps first 1 (keccakSegments - 1) committed >>= fun o ↦
      e2Read >>= fun word ↦
      VerifierProgram.require (o.2.1.headD 0 * word = o.2.2) >>= fun _ ↦
      pure [(⟨qkeccak, rLow ++ inst.drop 4 ++ o.1, word⟩ : ColClaimE2)]
    else pure []) >>= fun outputs ↦
  sumcheckE2 gC2 claim.value 3 (List.replicate 4 none) >>= fun lv ↦
  keccakOpenE2 logSteps claim 0 keccakSegments lv.2 >>= fun o ↦
  e2Reads kBits >>= fun slices ↦
  VerifierProgram.require (multilinearEvalF claim.mu lv.1 * dotF o.2.1 slices = o.2.2) >>= fun _ ↦
  pure (outputs, lv.1 ++ claim.point.take packBits ++ o.1, slices)

/-- What the `KS` caller returns: `r`, the 25 scalars, the reduction's output, the row switch. -/
abbrev CallerOutE2 : Type := List E2 × List E2 × (List ColClaimE2 × List E2 × List E2) × (E × (List E → E))

/-- **The Keccak phase with caller claims at `E2`** (`callerProg`). -/
def callerProgE2 (h : ℕ) : VerifierProgram CallerOutE2 :=
  e2Samples gC1 h >>= fun r ↦
  e2Reads 25 >>= fun v ↦
  verifyKeccakE2 h r v >>= fun res ↦
  rowSwitch res.2.1 res.2.2 >>= fun row ↦
  pure (r, v, res, row)

/-- `Sc(ρ, ρ') = Σ_{i ∈ rows} eq(ρ, i)·eq(ρ', i − 1)` (`contShiftE`). -/
def contShiftF {F : Type} [Field F] (rows : List ℕ) (rho rho' : List F) : F :=
  sumF (rows.map fun i ↦ eqAtF rho i * eqAtF rho' (i - 1))

/-- The selector of the rows from the split, `Π_{j ≥ xl} ρ'_j` (`selX`). -/
def selXF {F : Type} [Field F] (xl : ℕ) (pt : List F) : F := prodF (pt.drop xl)

/-- **The `KS` link at `E2`** (`ksLinkProg`). -/
def ksLinkProgE2 (hk xl : ℕ) (rows : List ℕ) : VerifierProgram (List E2 × (List E2 × E2) × List E2) :=
  e2Samples gC1 (hk + 5) >>= fun kchal ↦
  sumcheckE2 gC2 0 3 (List.replicate hk none) >>= fun kshift ↦
  e2Reads 4 >>= fun vals ↦
  VerifierProgram.require (kshift.2 =
    contShiftF rows (kchal.take hk) kshift.1 * vals.getD 0 0 +
      eqEvalF (kchal.take hk) kshift.1 * (vals.getD 1 0 + vals.getD 2 0 +
        selXF xl kshift.1 * vals.getD 3 0)) >>= fun _ ↦
  pure (kchal, kshift, vals)

end Lvm.E2V

end ScopeLvmE2VProgKS

section ScopeLvmE2QLSem
-- New for lvm2 E2F (slice S1, E2F-QH2): the `KS` link at `E2` is sound: the interval shift sums (`LvmQLinkArith`'s
-- `preCF`, here over any field of characteristic 2 with V's `eqAtF`) give V's `contShiftF contRowsF`; the gadget's
-- cells are the stream's values and its assertion is V's check.





/-!
# The `KS` link's soundness

* **`preCFF_eq`** (generic `F`): the low-bit recursion `preCFF x y H` is `(pre(H), E(H), eq(y,H)·eq(x,H))`,
  `pre(H) = Σ_{k<H} eq(y, k)·eq(x, k + 1)`, for `H < 2^|x|`; **`contShiftF_pre`**: `contShiftF` on
  `[1, B) ∪ [K + 1, K + 32)` is `pre(B − 1) + pre(K + 31) + pre(K)`.
-/

set_option autoImplicit false

namespace Lvm.Q2

open Lvm Lvm.E2V Finset

section Gen

variable {F : Type} [Field F] [CharP F 2]

/-- `pre(H) = Σ_{k<H} eq(y, k)·eq(x, k + 1)`. -/
def preSumF (x y : List F) (H : ℕ) : F := ∑ k ∈ range H, E2V.eqAtF y k * E2V.eqAtF x (k + 1)

/-- `E(H) = Σ_{k<H} eq(y, k)·eq(x, k)`. -/
def eSumF (x y : List F) (H : ℕ) : F := ∑ k ∈ range H, E2V.eqAtF y k * E2V.eqAtF x k

/-- One level of the recursion (`LvmQLinkArith.preStep`). -/
def preStepF (x0 y0 : F) (h : Bool) (r : F × F × F) : F × F × F :=
  let E1 := if h then r.2.1 + r.2.2 else r.2.1
  ((1 + y0) * x0 * E1 + y0 * (1 + x0) * r.1,
   (1 + y0) * (1 + x0) * E1 + y0 * x0 * r.2.1,
   (if h then y0 * x0 else (1 + y0) * (1 + x0)) * r.2.2)

/-- **The recursion**, base `(0, 0, 1)`. -/
def preCFF : List F → List F → ℕ → F × F × F
  | x0 :: x, y0 :: y, H => preStepF x0 y0 (H % 2 = 1) (preCFF x y (H / 2))
  | _, _, _ => (0, 0, 1)

theorem eqAtF_even' (r : F) (rs : List F) (w : ℕ) : E2V.eqAtF (r :: rs) (2 * w) = (1 + r) * E2V.eqAtF rs w := by
  show (if 2 * w % 2 = 1 then r else 1 + r) * E2V.eqAtF rs (2 * w / 2) = _
  rw [if_neg (by omega), show 2 * w / 2 = w by omega]

theorem eqAtF_odd' (r : F) (rs : List F) (w : ℕ) : E2V.eqAtF (r :: rs) (2 * w + 1) = r * E2V.eqAtF rs w := by
  show (if (2 * w + 1) % 2 = 1 then r else 1 + r) * E2V.eqAtF rs ((2 * w + 1) / 2) = _
  rw [if_pos (by omega), show (2 * w + 1) / 2 = w by omega]

theorem sum_range_two_mulF (g : ℕ → F) : ∀ N : ℕ,
    ∑ x ∈ range (2 * N), g x = ∑ x ∈ range N, (g (2 * x) + g (2 * x + 1))
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_two_mulF g N,
      sum_range_succ]
    ring

theorem sum_range_parityF (f : ℕ → F) (H : ℕ) :
    ∑ k ∈ range H, f k = ∑ k ∈ range (H / 2 + H % 2), f (2 * k) + ∑ k ∈ range (H / 2), f (2 * k + 1) := by
  rcases Nat.mod_two_eq_zero_or_one H with h0 | h1
  · have hH : H = 2 * (H / 2) := by omega
    rw [h0, Nat.add_zero]
    conv_lhs => rw [hH]
    rw [sum_range_two_mulF, sum_add_distrib]
  · have hH : H = 2 * (H / 2) + 1 := by omega
    rw [h1]
    conv_lhs => rw [hH]
    rw [sum_range_succ, sum_range_two_mulF, sum_add_distrib, sum_range_succ]
    ring

theorem preSumF_cons (x0 y0 : F) (x y : List F) (H : ℕ) :
    preSumF (x0 :: x) (y0 :: y) H =
      (1 + y0) * x0 * eSumF x y (H / 2 + H % 2) + y0 * (1 + x0) * preSumF x y (H / 2) := by
  unfold preSumF eSumF
  rw [sum_range_parityF (fun k => E2V.eqAtF (y0 :: y) k * E2V.eqAtF (x0 :: x) (k + 1)) H, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun k _ => ?_) (sum_congr rfl fun k _ => ?_)
  · rw [eqAtF_even', eqAtF_odd']; ring
  · rw [eqAtF_odd', show 2 * k + 1 + 1 = 2 * (k + 1) by ring, eqAtF_even']; ring

theorem eSumF_cons (x0 y0 : F) (x y : List F) (H : ℕ) :
    eSumF (x0 :: x) (y0 :: y) H =
      (1 + y0) * (1 + x0) * eSumF x y (H / 2 + H % 2) + y0 * x0 * eSumF x y (H / 2) := by
  unfold eSumF
  rw [sum_range_parityF (fun k => E2V.eqAtF (y0 :: y) k * E2V.eqAtF (x0 :: x) k) H, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun k _ => ?_) (sum_congr rfl fun k _ => ?_)
  · rw [eqAtF_even', eqAtF_even']; ring
  · rw [eqAtF_odd', eqAtF_odd']; ring

theorem ptF_cons (x0 y0 : F) (x y : List F) (H : ℕ) :
    E2V.eqAtF (y0 :: y) H * E2V.eqAtF (x0 :: x) H =
      (if H % 2 = 1 then y0 * x0 else (1 + y0) * (1 + x0)) * (E2V.eqAtF y (H / 2) * E2V.eqAtF x (H / 2)) := by
  show (if H % 2 = 1 then y0 else 1 + y0) * E2V.eqAtF y (H / 2) *
    ((if H % 2 = 1 then x0 else 1 + x0) * E2V.eqAtF x (H / 2)) = _
  split <;> ring

theorem eSumF_succ_bit (x y : List F) (H : ℕ) :
    (if H % 2 = 1 then eSumF x y (H / 2) + E2V.eqAtF y (H / 2) * E2V.eqAtF x (H / 2) else eSumF x y (H / 2)) =
      eSumF x y (H / 2 + H % 2) := by
  rcases Nat.mod_two_eq_zero_or_one H with h0 | h1
  · rw [h0]; simp
  · rw [h1, if_pos rfl, eSumF, eSumF, sum_range_succ]

/-- **The recursion's closed form** (`H < 2^|x|`). -/
theorem preCFF_eq : ∀ (x y : List F) (H : ℕ), x.length = y.length → H < 2 ^ x.length →
    preCFF x y H = (preSumF x y H, eSumF x y H, E2V.eqAtF y H * E2V.eqAtF x H)
  | [], [], H, _, hH => by
    obtain rfl : H = 0 := by simpa using hH
    simp [preCFF, preSumF, eSumF, show E2V.eqAtF ([] : List F) 0 = 1 from rfl]
  | x0 :: x, y0 :: y, H, h, hH => by
    have ih := preCFF_eq x y (H / 2) (by simpa using h) (by
      simp only [List.length_cons, pow_succ] at hH; omega)
    rw [show preCFF (x0 :: x) (y0 :: y) H = preStepF x0 y0 (H % 2 = 1) (preCFF x y (H / 2)) from rfl, ih,
      preSumF_cons, eSumF_cons, ptF_cons, ← eSumF_succ_bit]
    unfold preStepF
    by_cases hb : H % 2 = 1 <;> simp [hb]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h

/-- The rows `[1, B) ∪ [K + 1, K + 32)` (V's `contRowsF` with `B = spongeBlocksF`, `K = ksSplit + 399`). -/
def rowsBK (B K : ℕ) : List ℕ := (List.range (B - 1)).map (· + 1) ++ (List.range 31).map (K + 1 + ·)

theorem lsum_range (f : ℕ → F) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, lsum_range f n, sum_range_succ]; simp

/-- **`contShiftF` on the two intervals** is `pre(B − 1) + pre(K + 31) + pre(K)`. -/
theorem contShiftF_pre (B K : ℕ) (rho rho' : List F) :
    contShiftF (rowsBK B K) rho rho' = preSumF rho rho' (B - 1) + preSumF rho rho' (K + 31) + preSumF rho rho' K := by
  rw [contShiftF, sumF_eq_sum, rowsBK, List.map_append, List.sum_append, List.map_map, List.map_map, lsum_range,
    lsum_range]
  have e1 : ∑ i ∈ range (B - 1), ((fun i => E2V.eqAtF rho i * E2V.eqAtF rho' (i - 1)) ∘ (· + 1)) i =
      preSumF rho rho' (B - 1) := by
    unfold preSumF
    refine sum_congr rfl fun k _ => ?_
    simp only [Function.comp_apply, Nat.add_sub_cancel]; ring
  have e2 : preSumF rho rho' (K + 31) = preSumF rho rho' K +
      ∑ i ∈ range 31, ((fun i => E2V.eqAtF rho i * E2V.eqAtF rho' (i - 1)) ∘ (K + 1 + ·)) i := by
    unfold preSumF
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [Function.comp_apply, show K + 1 + k - 1 = K + k by omega, show K + k + 1 = K + 1 + k by omega]; ring
  rw [e1, e2]
  linear_combination (-preSumF rho rho' K) * CharTwo.two_eq_zero (R := F)

end Gen

/-! ## The gadget -/

instance charP_FE2 : CharP FE2 2 :=
  charP_of_injective_algebraMap (fun a b h => by
    have := congrArg FE2.re h
    rw [FE2.algebraMap_eq_ofK, FE2.algebraMap_eq_ofK] at this
    exact this) 2

open Lvm.Loop Lvm.Loop.Build Lvm.Har

variable {c : Ctx} {M : Mem}

/-- **Holds and asserts**: on a memory where the gadget's segments hold and its assertions hold, `P` of its output. -/
def HsA {α : Type} (c : Ctx) (M : Mem) (m : BM α) (P : α → Prop) : Prop :=
  ∀ p : Ptr, SegsHold c M p (m p).2 → SegsAssert M p (m p).2 → P (m p).1

theorem hsA_of_hs {α : Type} {m : BM α} {P : α → Prop} (h : Hs c M m P) : HsA c M m P := fun p hh _ => h p hh

theorem hsA_bind {α β : Type} {m : BM α} {f : α → BM β} {P : α → Prop} {Q : β → Prop}
    (hm : HsA c M m P) (hf : ∀ a, P a → HsA c M (f a) Q) : HsA c M (m >>= f) Q := by
  intro p hh ha
  rw [hold_bind] at hh; rw [assert_bind] at ha
  have := hf _ (hm p hh.1 ha.1) _ hh.2 ha.2
  rwa [bind_apply] at *

theorem hsA_pure {α : Type} {a : α} {P : α → Prop} (h : P a) : HsA c M (pure a) P := fun _ _ _ => h

theorem hsA_mono {α : Type} {m : BM α} {P Q : α → Prop} (h : HsA c M m P) (hPQ : ∀ a, P a → Q a) : HsA c M m Q :=
  fun p hh ha => hPQ _ (h p hh ha)

/-- **An `E2` assertion with gate `1`** makes the value `0`. -/
theorem hsA_g2Assert (a : C2) (gate : Cell) (hg : gate.val M = 1) : HsA c M (g2Assert a gate) (fun _ => a.val M = 0) := by
  intro p _ ha
  simp only [g2Assert] at ha
  rw [assert_bind] at ha
  have h0 := assert0_spec ha.1
  have h1 := assert0_spec ha.2
  rw [hg, one_mul] at h0 h1
  apply FE2.ext_coord
  · show (a.re.val M).c₀ = (0 : FE2).re
    rw [h0]; rfl
  · show (a.im.val M).c₀ = (0 : FE2).im
    rw [h1]; rfl

/-- One level's values. -/
theorem hs_g2PreLevel {z : C2} (hz : z.val M = 0) (h : Bool) (x0 y0 : C2) (r : C2 × C2 × C2) :
    Hs c M (g2PreLevel z h x0 y0 r) (fun o => (o.1.val M, o.2.1.val M, o.2.2.val M) =
      preStepF (x0.val M) (y0.val M) h (r.1.val M, r.2.1.val M, r.2.2.val M)) := by
  unfold g2PreLevel
  refine hs_bind (hs_g2One _) fun l0 h0 => hs_bind (hs_g2One _) fun l1 h1 =>
    hs_bind (hs_g2Mul _ _ _) fun l2 h2 => hs_bind (hs_g2Mul _ _ _) fun l3 h3 =>
    hs_bind (hs_g2Mul _ _ _) fun l4 h4 => hs_bind (hs_g2Mul _ _ _) fun l5 h5 =>
    hs_bind (hs_g2Add _ _) fun l6 h6 => hs_bind (hs_g2Mul _ _ _) fun l7 h7 =>
    hs_bind (hs_g2Mul _ _ _) fun np hnp => hs_bind (hs_g2Mul _ _ _) fun l9 h9 =>
    hs_bind (hs_g2Mul _ _ _) fun nE hnE => hs_bind (hs_g2Mul _ _ _) fun nPt hnPt => hs_pure ?_
  simp only [preStepF]
  cases h
  · simp only [Bool.false_eq_true, if_false] at h6 hnPt ⊢
    rw [hnp, hnE, hnPt, h7, h9, h6, h2, h3, h4, h5, h0, h1, hz]
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  · simp only [if_true] at h6 hnPt ⊢
    rw [hnp, hnE, hnPt, h7, h9, h6, h2, h3, h4, h5, h0, h1, hz]
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

/-- **The recursion's values** are `preCFF`'s (base `(0, 0, 1)`). -/
theorem hs_g2PreRec {z one : C2} (hz : z.val M = 0) (ho : one.val M = 1) : ∀ (x y : List C2) (H : ℕ),
    Hs c M (g2PreRec z x y H (z, z, one)) (fun o => (o.1.val M, o.2.1.val M, o.2.2.val M) =
      preCFF (x.map (C2.val M)) (y.map (C2.val M)) H)
  | x0 :: x, y0 :: y, H => hs_bind (hs_g2PreRec hz ho x y (H / 2)) fun r hr =>
    hs_mono (hs_g2PreLevel hz _ x0 y0 r) fun o ho' => by
      rw [ho', List.map_cons, List.map_cons, preCFF, ← hr]
  | [], _, H => hs_pure (by simp [preCFF, hz, ho])
  | _ :: _, [], H => hs_pure (by simp [preCFF, hz, ho])

theorem eqEvalF_cons' (a b : FE2) (x y : List FE2) :
    E2V.eqEvalF (a :: x) (b :: y) = (1 + a + b) * E2V.eqEvalF x y := by
  unfold E2V.eqEvalF
  rw [List.zipWith_cons_cons, ← List.prod_eq_foldl, ← List.prod_eq_foldl, List.prod_cons]

theorem hs_g2EqEval {z : C2} (hz : z.val M = 0) : ∀ (acc : C2) (xs ys : List C2), xs.length = ys.length →
    Hs c M (g2EqEval z acc xs ys) (fun r => r.val M = acc.val M * E2V.eqEvalF (xs.map (C2.val M)) (ys.map (C2.val M)))
  | acc, x :: xs, y :: ys, h => hs_bind (hs_g2Lin 1 1 x y) fun f hf => hs_bind (hs_g2Mul acc f z) fun a ha =>
    hs_mono (hs_g2EqEval hz a xs ys (by simpa using h)) fun r hr => by
      rw [hr, ha, hf, hz, List.map_cons, List.map_cons, eqEvalF_cons', show FE2.ofK 1 = (1 : FE2) from rfl]
      ring
  | acc, [], [], _ => hs_pure (by simp [E2V.eqEvalF])
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h

theorem prodF_eq (l : List FE2) : E2V.prodF l = l.prod := by
  unfold E2V.prodF; rw [← List.prod_eq_foldl]

theorem sc2Ans_length (R q : ℕ) : (sc2Ans R q).length = R := by simp [sc2Ans]

/-- **The `KS` link gadget is sound**: with the gate on, where its rows hold and its assertion holds, its outputs
are the stream's values and V's `ksLinkD` check holds on them (`contShiftF` on `[1, B) ∪ [K + 1, K + 32)`). -/
theorem ksLinkG2_sound {hk xl B K qa : ℕ} {gate : Cell} (hg : gate.val M = 1) (hB : B - 1 < 2 ^ hk)
    (hK : K + 31 < 2 ^ hk) :
    HsA c M (ksLinkG2 hk xl B K qa gate) (fun o =>
      o.kchal = (List.range (hk + 5)).map (fun i => ld2 (qa + 10 * i)) ∧
      o.shift = (sc2Ans hk (ksLinkQ1 hk qa)).map ld2 ∧
      o.vals = (List.range 4).map (fun k => ld2 (ksLinkQV hk qa + 2 * k)) ∧
      o.final.val M = scFold2 (fun k => (ld2 k).val M) hk (ksLinkQ1 hk qa) 0 ∧
      o.om.map (C2.val M) = E2V.eqKernelF ((o.kchal.drop hk).map (C2.val M)) ∧
      o.sel.val M = E2V.selXF xl (o.shift.map (C2.val M)) ∧
      o.final.val M = contShiftF (rowsBK B K) ((o.kchal.take hk).map (C2.val M)) (o.shift.map (C2.val M)) *
          (o.vals.getD 0 default).val M +
        E2V.eqEvalF ((o.kchal.take hk).map (C2.val M)) (o.shift.map (C2.val M)) *
          ((o.vals.getD 1 default).val M + (o.vals.getD 2 default).val M +
            E2V.selXF xl (o.shift.map (C2.val M)) * (o.vals.getD 3 default).val M)) := by
  unfold ksLinkG2
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz => hsA_bind (hsA_of_hs (hs_g2One z)) fun one ho => ?_
  rw [hz, add_zero] at ho
  refine hsA_bind (hsA_of_hs (hs_sc2 hk (ksLinkQ1 hk qa) z)) fun sh ⟨hs1, hs2⟩ => ?_
  have hlr : (((List.range (hk + 5)).map fun i => ld2 (qa + 10 * i)).take hk).length = hk := by simp
  have hl' : sh.1.length = hk := by rw [hs1, List.length_map, sc2Ans_length]
  have hlv : ((((List.range (hk + 5)).map fun i => ld2 (qa + 10 * i)).take hk).map (C2.val M)).length = hk := by
    simp
  have hl'v : (sh.1.map (C2.val M)).length = hk := by simp [hl']
  refine hsA_bind (hsA_of_hs (hs_g2PreRec hz ho _ _ (B - 1))) fun p1 hp1 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2PreRec hz ho _ _ (K + 31))) fun p2 hp2 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2PreRec hz ho _ _ K)) fun p3 hp3 => ?_
  rw [preCFF_eq _ _ _ (by rw [hlv, hl'v]) (by rw [hlv]; exact hB)] at hp1
  rw [preCFF_eq _ _ _ (by rw [hlv, hl'v]) (by rw [hlv]; exact hK)] at hp2
  rw [preCFF_eq _ _ _ (by rw [hlv, hl'v]) (by rw [hlv]; omega)] at hp3
  simp only [Prod.mk.injEq] at hp1 hp2 hp3
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun s12 h12 => hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun cs hcs => ?_
  refine hsA_bind (hsA_of_hs (hs_g2EqEval hz one _ _ (by rw [hlr, hl']))) fun ee hee => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Prod hz one _)) fun sel hsel => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun im him => hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun inner hin => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun t1 ht1 => hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun rhs hrhs => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e he => hsA_bind (hsA_g2Assert e gate hg) fun _ hE => ?_
  refine hsA_of_hs (hs_bind (hs_g2EqTab hz [one] _) fun om hom => hs_pure ?_)
  have hsel' : sel.val M = E2V.selXF xl (sh.1.map (C2.val M)) := by
    rw [hsel, ho, one_mul, E2V.selXF, prodF_eq, List.map_drop]
  refine ⟨rfl, hs1, rfl, by rw [hs2, hz], by rw [hom, List.map_cons, ho]; rfl, hsel', ?_⟩
  have hfin : sh.2.val M = rhs.val M := by
    rw [he] at hE
    linear_combination hE - (rhs.val M) * CharTwo.two_eq_zero (R := FE2)
  simp only
  rw [hfin, hrhs, ht1, hin, him, hsel', hee, ho, one_mul, hz, add_zero, hcs, h12, contShiftF_pre, ← hp1.1, ← hp2.1,
    ← hp3.1]
  ring

end Lvm.Q2

end ScopeLvmE2QLSem
