-- New for lvm6 C11 (U1): one Keccak GKR layer's sumcheck algebra without RMFE packing, generic in a
-- field `F` of characteristic two: the claim's whole point (instance, then segment) is bound by
-- equality rounds, the positions as in the packed layer at `κ = 1`.
import LvmE2VGkrLayer

/-!
# The unpacked layer's algebra

An unpacked claim carries the whole point: the `P' + 5` coordinates of a claim read with `P'` pack
bits, the four instance coordinates first. Its meaning is the packed predicate on its packed reading
`toPackedU` (the low four coordinates become the sixteen instance weights `eq(point[0..4])`), so
`ClaimTrueF`, `claimTrue_roundK` and the head's lemmas apply to it unchanged.

* `toPackedU`, `ClaimShapeU`, `toPackedU_shape`; `stF` (the states on the flat index);
  **`claimSum_flat`**: the packed reading's sum is the flat sum over all `P' + 5` coordinates;
* the instance and segment rounds' family `FPU` (`FPU_eqFamily`, `FPU_nil`, `FPU_full`): the
  packed `FPF` with the sixteen-instance sum dropped and `κ = 1`;
* the position rounds' family `FXU` (`FXU_plainFamily`, `FXU_nil`, `FXU_full`), `final_checkU`;
* **`batch_eqU`**: the batched claim is the packed reading's sum on the states before the round.
-/

set_option autoImplicit false

namespace Lvm6.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
  (States stAt Lb chiB keccakAlong_zero keccakAlong_along keccakAlong_lt)
open Lvm.E2V
open Finset

local notation "kAlong" => LeanVM.Protocol.Verifier.keccakAlong

section

variable {F : Type} [Field F] [CharP F 2]

/-! ## Claims -/

/-- **An unpacked claim read as a packed one**: its low four coordinates become the sixteen
instance weights `eq(point[0..4])`, the rest is the packed point. -/
def toPackedU (c : KClaim F) : KClaim F :=
  ⟨c.value, eqKernelF (c.point.take 4), c.point.drop 4, c.weights⟩

/-- An unpacked claim's shape: `n` point coordinates (instance, then segment) and 1600 weights.
The instance weights are not read. -/
def ClaimShapeU (n : ℕ) (c : KClaim F) : Prop := c.point.length = n ∧ c.weights.length = 1600

/-- The states read with `P'` pack bits on the flat index `x` of `P' + 5` bits: instance `x mod 16`
of pack `x / 16`. -/
def stF (T : States) (P' x : ℕ) : ℕ → Bool := stAt T P' (x / 16) (x % 16)

omit [CharP F 2] in
/-- The packed reading of an unpacked claim of `P' + 5` coordinates has the packed shape at `P'`. -/
theorem toPackedU_shape {P' : ℕ} {c : KClaim F} (h : ClaimShapeU (P' + 5) c) :
    ClaimShapeF P' (toPackedU c) :=
  ⟨by simp [toPackedU, eqKernelF_length, h.1], by simp [toPackedU, h.1], h.2⟩

omit [CharP F 2] in
/-- **The packed reading's sum is the flat sum**: with the instance weights `eq(pt[0..4])`, the
claim's sum over (pack, segment) and instance is one sum over all `P' + 5` coordinates. -/
theorem claimSum_flat (T : States) (P' : ℕ) (pt w : List F) (hpt : pt.length = P' + 5) :
    claimSumF T P' (pt.drop 4) (eqKernelF (pt.take 4)) w =
      ∑ x ∈ range (2 ^ (P' + 5)), eqAtF pt x *
        ∑ j ∈ range 1600, w.getD j 0 * bitF (stF T P' x j) := by
  have ha : (pt.take 4).length = 4 := by simp [hpt]
  rw [show 2 ^ (P' + 5) = 2 ^ (P' + 1) * 16 by ring, sum_range_mulB, claimSumF]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  have e1 : (16 * z + i) / 2 ^ 4 = z := by omega
  have e2 : (16 * z + i) % 2 ^ 4 = i := by omega
  have e3 : (16 * z + i) / 16 = z := by omega
  have e4 : (16 * z + i) % 16 = i := by omega
  rw [eqKernelF_getD, ha, ite_eq_left (by norm_num; omega)]
  conv_rhs => rw [← List.take_append_drop 4 pt]
  rw [eqAtF_append, ha, e1, eqAtF_mod (pt.take 4) (16 * z + i), ha, e2]
  simp only [stF, e3, e4]
  ring

/-! ## The instance and segment rounds -/

variable (T : States) (P' : ℕ) (w : List F)

/-- The states entering χ at position `j`, extended multilinearly in the whole point. -/
noncomputable def ShatU (j : ℕ) (c : List F) : F :=
  ∑ x ∈ range (2 ^ (P' + 5)), eqAtF c x * bitF (Lb (stF T P' x) j)

/-- χ of the states at the point `c`, weighted by `w` (the packed `gtF` at `κ = 1`). -/
noncomputable def gtU (c : List F) : F :=
  ∑ j ∈ range 1600, w.getD j 0 *
    (ShatU T P' j c + (1 + ShatU T P' (kAlong j 1) c) * ShatU T P' (kAlong j 2) c)

/-- The instance and segment rounds' family at the claim's point `r`. -/
noncomputable def FPU (r acc : List F) : F :=
  ∑ z ∈ range (2 ^ (P' + 5 - acc.length)), eqAtF (r.drop acc.length) z *
    gtU T P' w (acc ++ bitsF z (P' + 5 - acc.length))

theorem Shat_bitsU (j : ℕ) {x : ℕ} (hx : x < 2 ^ (P' + 5)) :
    ShatU T P' j (bitsF x (P' + 5) : List F) = bitF (Lb (stF T P' x) j) :=
  sum_eqAtF_bitsF hx _

/-- The family at no challenge: χ of the states after the linear layer, on the flat sum. -/
theorem FPU_nil (r : List F) :
    FPU T P' w r [] =
      ∑ x ∈ range (2 ^ (P' + 5)), eqAtF r x *
        ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (stF T P' x)) j) := by
  rw [FPU]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, gtU,
    Shat_bitsU T P' _ (Finset.mem_range.1 hx), chiB, bitF_xor, bitF_and, bitF_not]

omit [CharP F 2] in
theorem FPU_full (r acc : List F) (hr : r.length = P' + 5) (h : acc.length = P' + 5) :
    FPU T P' w r acc = gtU T P' w acc := by
  rw [FPU, h, Nat.sub_self, List.drop_eq_nil_of_le (by omega)]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_ShatU (pre post : List F) (j : ℕ) :
    PolyLEF 1 fun x ↦ ShatU T P' j (pre ++ x :: post) :=
  polyLEF_mle pre post _ _

omit [CharP F 2] in
theorem polyLEF_gtU (pre post : List F) : PolyLEF 2 fun x ↦ gtU T P' w (pre ++ x :: post) := by
  refine PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ?_ _
  refine PolyLEF.add ((polyLEF_ShatU T P' pre post j).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_ShatU T P' pre post _))
    (polyLEF_ShatU T P' pre post _)

omit [CharP F 2] in
/-- **The instance and segment rounds' family**: degree two, split by the equality weights. -/
theorem FPU_eqFamily {β : Type} (Tq : β → States) (r : List F) (hr : r.length = P' + 5) :
    EqFamilyF (fun q acc ↦ FPU (Tq q) P' w r acc) r 2 := by
  intro q acc hacc
  have hm : P' + 5 - acc.length = (P' + 5 - (acc.length + 1)) + 1 := by omega
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · simp only [FPU, List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append]
    exact PolyLEF.sum _ fun z _ ↦ PolyLEF.const_mul (polyLEF_gtU (Tq q) P' w acc _) _
  · simp only [FPU, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, hdrop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [eqAtF_succ, eqAtF_succ, bitsF_two_mul, bitsF_two_mul_add_one]
    have h1 : 2 * z % 2 = 0 := by omega
    have h2 : (2 * z + 1) % 2 = 1 := by omega
    have h3 : 2 * z / 2 = z := by omega
    have h4 : (2 * z + 1) / 2 = z := by omega
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false, List.append_assoc,
      List.singleton_append]
    ring

/-! ## The position rounds -/

/-- The states at `c`, `k` columns along, extended over the position bits. -/
noncomputable def TkU (c : List F) (k : ℕ) (p : List F) : F :=
  ∑ j ∈ range 1600, eqAtF p j * ShatU T P' (kAlong j k) c

/-- The position rounds' summand (the packed `phiF` at `κ = 1`). -/
noncomputable def phiU (c p : List F) : F :=
  WtF w p * (TkU T P' c 0 p + (1 + TkU T P' c 1 p) * TkU T P' c 2 p)

/-- The position rounds' family. -/
noncomputable def FXU (c acc : List F) : F :=
  ∑ u ∈ range (2 ^ (11 - acc.length)), phiU T P' w c (acc ++ bitsF u (11 - acc.length))

/-- The family at no challenge is `gtU` at the instance and segment rounds' challenges. -/
theorem FXU_nil (c : List F) : FXU T P' w c [] = gtU T P' w c := by
  unfold FXU
  simp only [List.length_nil, Nat.sub_zero, List.nil_append]
  rw [show 2 ^ 11 = 1600 + 448 from rfl, Finset.sum_range_add]
  have hrest : ∑ x ∈ range 448, phiU T P' w c (bitsF (1600 + x) 11) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [phiU, WtF, sum1600_bitsF (by omega), ite_eq_right (by omega), zero_mul]
  rw [hrest, add_zero, gtU]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [phiU, WtF, TkU, TkU, TkU, sum1600_bitsF (by omega), sum1600_bitsF (by omega),
    sum1600_bitsF (by omega), sum1600_bitsF (by omega), ite_eq_left hu', ite_eq_left hu',
    ite_eq_left hu', ite_eq_left hu', keccakAlong_zero hu']

omit [CharP F 2] in
theorem FXU_full (c acc : List F) (h : acc.length = 11) : FXU T P' w c acc = phiU T P' w c acc := by
  rw [FXU, h, Nat.sub_self]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_phiU (c pre post : List F) :
    PolyLEF 3 fun x ↦ phiU T P' w c (pre ++ x :: post) := by
  unfold phiU WtF TkU
  refine PolyLEF.mul (d := 1) (d' := 2) (polyLEF_mle pre post _ _) ?_
  refine PolyLEF.add ((polyLEF_mle pre post _ _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_mle pre post _ _))
    (polyLEF_mle pre post _ _)

omit [CharP F 2] in
/-- **The position rounds' family**: degree three, plain. -/
theorem FXU_plainFamily {β : Type} (Tq : β → States) (c : List F) :
    PlainFamilyF (fun q acc ↦ FXU (Tq q) P' w c acc) 3 11 := by
  intro q acc hacc
  have hm : 11 - acc.length = (11 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · simp only [FXU, List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append]
    exact PolyLEF.sum _ fun u _ ↦ polyLEF_phiU (Tq q) P' w c acc _
  · simp only [FXU, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsF_two_mul, bitsF_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

omit [CharP F 2] in
/-- **The final check** at `κ = 1`: `dot(eq(L)[:1600], w)·(t₀ + (1 + t₁)·t₂)` is the position
rounds' summand at `L` when `t` is the three column values. -/
theorem final_checkU (c L t : List F) (value : F) (hL : L.length = 11) (hw : w.length = 1600)
    (ht : t.getD 0 0 = TkU T P' c 0 L ∧ t.getD 1 0 = TkU T P' c 1 L ∧ t.getD 2 0 = TkU T P' c 2 L)
    (hc : dotF ((eqKernelF L).take keccakBits) w * (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) =
      value) :
    value = phiU T P' w c L := by
  have hd : dotF ((eqKernelF L).take keccakBits) w = WtF w L := dot_weightsF w L hL hw
  rw [← hc, hd, ht.1, ht.2.1, ht.2.2, phiU]

/-! ## The batched claim -/

omit [CharP F 2] in
theorem Tk_shiftU (c p : List F) {k k' : ℕ} (hk : k + k' = 5) :
    TkU T P' c k p = ∑ j ∈ range 1600, eqAtF p (kAlong j k') * ShatU T P' j c := by
  unfold TkU
  calc ∑ j ∈ range 1600, eqAtF p j * ShatU T P' (kAlong j k) c
      = ∑ j ∈ range 1600, eqAtF p (kAlong (kAlong j k) k') * ShatU T P' (kAlong j k) c :=
        Finset.sum_congr rfl fun j _ ↦ by rw [keccakAlong_along hk]
    _ = _ := sum_permF 1600 (fun j ↦ kAlong j k) (fun j ↦ kAlong j k')
        (fun j hj ↦ keccakAlong_lt k hj) (fun j hj ↦ keccakAlong_lt k' hj)
        (fun j _ ↦ keccakAlong_along (by omega)) (fun j _ ↦ keccakAlong_along hk)
        (fun j ↦ eqAtF p (kAlong j k') * ShatU T P' j c)

/-- **The batched claim**: `T₀ + β(T₁ + βT₂)` at the position point is the packed reading's sum on
the states before the round, with the transposed batched weights. -/
theorem batch_eqU (c p : List F) (hc : c.length = P' + 5) (hp : p.length = 11) (beta : F) :
    TkU T P' c 0 p + beta * (TkU T P' c 1 p + beta * TkU T P' c 2 p) =
      claimSumF T P' (c.drop 4) (eqKernelF (c.take 4)) (linearTransposeF (batchWF p beta)) := by
  have h0 : TkU T P' c 0 p = ∑ j ∈ range 1600, eqAtF p j * ShatU T P' j c :=
    Finset.sum_congr rfl fun j hj ↦ by rw [keccakAlong_zero (Finset.mem_range.1 hj)]
  have hcomb : TkU T P' c 0 p + beta * (TkU T P' c 1 p + beta * TkU T P' c 2 p) =
      ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * ShatU T P' j c := by
    rw [h0, Tk_shiftU T P' c p (show 1 + 4 = 5 from rfl),
      Tk_shiftU T P' c p (show 2 + 3 = 5 from rfl)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [batchWF_getD p hp beta (Finset.mem_range.1 hj)]
    ring
  have step1 : ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * ShatU T P' j c =
      ∑ x ∈ range (2 ^ (P' + 5)), eqAtF c x *
        ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * bitF (Lb (stF T P' x) j) := by
    simp only [ShatU, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomb, step1, claimSum_flat T P' c _ hc]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [transpose_bitsF]

end

end Lvm6.KG
