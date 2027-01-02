import RecursionFast.Library.KeccakFast
import RecursionFast.Library.Keccak
import PackedBundle0112
import PackedBundle0102
import LvmCpAmbientStacking
import LvmFieldE2
import LvmFrontMech
import LvmWhirWeights
import PackedBundle0041
import LvmLog
import RecursionFast.Library.Fast
import LvmNovelBasis
import PackedBundle0059
import LvmRS
import LvmXLayout
section
namespace Lvm6
open RecursionFast RecursionFast.Keccak
def dLane (d : Digest) (j : ℕ) : UInt64 := blockLane d.toArray j
def outDigest (a : State) : Digest :=
  ⟨((a.toList.flatMap fun w => (List.range 8).map fun k => (w >>> (8 * k).toUInt64).toUInt8).take
    32).toArray, by simp [List.map_const']⟩
def itemLanes (w : ℕ → UInt64) : State :=
  #v[(0x48 : UInt64) ^^^ w 0 <<< 8, w 0 >>> 56 ^^^ w 1 <<< 8, w 1 >>> 56 ^^^ w 2 <<< 8,
    w 2 >>> 56 ^^^ w 3 <<< 8, w 3 >>> 56 ^^^ 0x100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0]
def nodeLanes (l r : ℕ → UInt64) : State :=
  #v[(0x44 : UInt64) ^^^ l 0 <<< 8, l 0 >>> 56 ^^^ l 1 <<< 8, l 1 >>> 56 ^^^ l 2 <<< 8,
    l 2 >>> 56 ^^^ l 3 <<< 8, l 3 >>> 56 ^^^ r 0 <<< 8, r 0 >>> 56 ^^^ r 1 <<< 8,
    r 1 >>> 56 ^^^ r 2 <<< 8, r 2 >>> 56 ^^^ r 3 <<< 8, r 3 >>> 56 ^^^ 0x100, 0, 0, 0, 0, 0, 0,
    0, 0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0]
def byteOf (w : UInt64) (k : ℕ) : UInt8 := (w >>> (8 * k).toUInt64).toUInt8
theorem byteOf_bit (w : UInt64) {k r : ℕ} (hk : k < 8) (hr : r < 8) :
    (byteOf w k).toBitVec.getLsbD r = w.toBitVec.getLsbD (8 * k + r) := by
  interval_cases k <;> simp [byteOf] <;> omega
theorem word_ext {a b : UInt64} (h : ∀ k < 8, byteOf a k = byteOf b k) : a = b := by
  refine UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun t ht => ?_)
  have e : t = 8 * (t / 8) + t % 8 := (Nat.div_add_mod t 8).symm
  rw [e, ← byteOf_bit a (by omega) (Nat.mod_lt _ (by decide)),
    ← byteOf_bit b (by omega) (Nat.mod_lt _ (by decide)), h _ (by omega)]
theorem byte_ext {a b : UInt8} (h : ∀ r < 8, a.toBitVec.getLsbD r = b.toBitVec.getLsbD r) :
    a = b :=
  UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq h)
theorem byteOf_xor (a b : UInt64) {k : ℕ} (hk : k < 8) :
    byteOf (a ^^^ b) k = byteOf a k ^^^ byteOf b k :=
  byte_ext fun r hr => by
    rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor, byteOf_bit _ hk hr, byteOf_bit _ hk hr,
      byteOf_bit _ hk hr, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
theorem byteOf_shl8 (a : UInt64) {k : ℕ} (hk : k < 8) :
    byteOf (a <<< 8) k = if k = 0 then 0 else byteOf a (k - 1) := by
  refine byte_ext fun r hr => ?_
  rw [byteOf_bit _ hk hr]
  split
  · subst_vars; simp; omega
  · rw [byteOf_bit _ (by omega) hr, show 8 * (k - 1) + r = 8 * k + r - 8 by omega]
    simp [show 8 * k + r < 64 by omega, show ¬ 8 * k + r < 8 by omega]
    rw [BitVec.getLsbD_eq_getElem (by omega)]
theorem byteOf_shr56 (a : UInt64) {k : ℕ} (hk : k < 8) :
    byteOf (a >>> 56) k = if k = 0 then byteOf a 7 else 0 := by
  refine byte_ext fun r hr => ?_
  rw [byteOf_bit _ hk hr]
  split
  · subst_vars; rw [byteOf_bit _ (by omega) hr]; simp
  · simp
    exact BitVec.getLsbD_of_ge _ _ (by omega)
theorem blockLane_bit (a : Array UInt8) (i t : ℕ) (ht : t < 64) :
    (blockLane a i).toBitVec.getLsbD t = (a.getD (8 * i + t / 8) 0).toBitVec.getLsbD (t % 8) := by
  rw [blockLane_unfold]
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    BitVec.getLsbD_or, BitVec.getLsbD_zero, BitVec.ofNat_eq_ofNat,
    BitVec.zero_umod, BitVec.shiftLeft_eq', BitVec.toNat_ofNat, Nat.reducePow, Nat.zero_mod,
    BitVec.shiftLeft_zero, UInt64.toBitVec_ofNat, BitVec.reduceMod, Bool.false_or]
  interval_cases t <;> simp only [Nat.reduceLT, BitVec.getLsbD_eq_getElem,
    BitVec.getElem_setWidth, Nat.reduceLeDiff, BitVec.getLsbD_of_ge, Bool.or_self,
    Nat.reduceMod, BitVec.getElem_shiftLeft, decide_false, Bool.not_false, Nat.reduceSub,
    Bool.true_and, Bool.false_or, decide_true, Bool.not_true, Nat.sub_eq_zero_of_le, Nat.ofNat_pos,
    Bool.false_and, Bool.or_false, Nat.reduceDiv, Nat.add_zero]
theorem byteOf_blockLane (a : Array UInt8) (i : ℕ) {k : ℕ} (hk : k < 8) :
    byteOf (blockLane a i) k = a.getD (8 * i + k) 0 :=
  byte_ext fun r hr => by
    rw [byteOf_bit _ hk hr, blockLane_bit _ _ _ (by omega), show (8 * k + r) / 8 = k by omega,
      show (8 * k + r) % 8 = r by omega]
theorem byteOf_zero (k : ℕ) : byteOf 0 k = 0 := by simp [byteOf]
theorem byteOf_0x48 {k : ℕ} (hk : k < 8) : byteOf 0x48 k = if k = 0 then 0x48 else 0 := by
  interval_cases k <;> rfl
theorem byteOf_0x44 {k : ℕ} (hk : k < 8) : byteOf 0x44 k = if k = 0 then 0x44 else 0 := by
  interval_cases k <;> rfl
theorem byteOf_0x100 {k : ℕ} (hk : k < 8) : byteOf 0x100 k = if k = 1 then 1 else 0 := by
  interval_cases k <;> rfl
theorem byteOf_0x80 {k : ℕ} (hk : k < 8) :
    byteOf 0x8000000000000000 k = if k = 7 then 0x80 else 0 := by
  interval_cases k <;> rfl
theorem pad_getD (msg : List UInt8) (h : msg.length + 1 < rate) (q : ℕ) :
    (pad msg).toArray.getD q 0 =
      if q < msg.length then msg.getD q 0 else if q = msg.length then 1
      else if q = rate - 1 then 0x80 else 0 := by
  have r : rate = 136 := rfl
  have hp : pad msg = msg ++ (0x01 :: List.replicate (134 - msg.length) 0 ++ [0x80]) := by
    simp only [pad, r] at h ⊢
    rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega), show 136 - msg.length - 2 =
      134 - msg.length by omega]
  rw [hp, r]
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge q msg.length with h1 | h1
  · rw [ite_eq_left h1, List.getElem?_append_left h1]
  · rw [ite_eq_right (by omega), List.getElem?_append_right h1]
    rcases Nat.eq_or_lt_of_le h1 with h2 | h2
    · subst h2; simp
    · rw [ite_eq_right (by omega), List.cons_append, List.getElem?_cons, ite_eq_right (by omega)]
      simp only [List.getElem?_append, List.length_replicate, List.getElem?_replicate]
      by_cases h3 : q < 135
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; rfl
      · rw [ite_eq_right (by omega)]
        by_cases h4 : q = 135
        · subst h4
          rw [ite_eq_left rfl, show 135 - msg.length - 1 - (134 - msg.length) = 0 by omega]
          rfl
        · rw [ite_eq_right (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
theorem keccakDigest_one (msg : List UInt8) (h : msg.length < rate) :
    keccakDigest msg =
      outDigest (keccakF (Vector.ofFn fun i => blockLane (pad msg).toArray i)) := by
  have hp : (pad msg).length = rate := by
    have := pad_length msg
    simp only [rate] at this h ⊢
    omega
  have hst : absorb (Vector.replicate 25 0) (pad msg) ((pad msg).length / rate) =
      keccakF (Vector.ofFn fun i => blockLane (pad msg).toArray i) := by
    rw [hp, Nat.div_self (by decide), show (1 : ℕ) = 0 + 1 from rfl, absorb, absorb,
      List.take_of_length_le hp.le]
    refine congrArg keccakF (Vector.ext fun i hi => ?_)
    simp
  have e : keccakDigest msg =
      outDigest (absorb (Vector.replicate 25 0) (pad msg) ((pad msg).length / rate)) := rfl
  rw [e, hst]
theorem byteOf_dLane (d : Digest) (j : ℕ) {k : ℕ} (hk : k < 8) :
    byteOf (dLane d j) k = d.toArray.getD (8 * j + k) 0 :=
  byteOf_blockLane _ _ hk
theorem itemLanes_eq (x : Digest) :
    (Vector.ofFn fun i => blockLane (pad (tagItem :: x.toList)).toArray i) =
      itemLanes (dLane x) := by
  refine Vector.ext fun i hi => ?_
  rw [Vector.getElem_ofFn]
  refine word_ext fun k hk => ?_
  rw [byteOf_blockLane _ _ hk, pad_getD _ (by simp [rate])]
  interval_cases i <;> interval_cases k <;>
    simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem_cons_succ,
      List.getElem_cons_zero, List.getElem_toArray, List.length_cons, Nat.add_one_sub_one, Nat.lt_add_one,
      Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceMul,
      Nat.succ_ne_self, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat,
      Option.getD_some, UInt8.xor_self, UInt8.xor_zero, UInt8.zero_xor, Vector.getElem_mk,
      Vector.getElem_toArray, Vector.getElem_toList, Vector.length_toList, Vector.size_toArray, add_zero,
      byteOf_0x100, byteOf_0x48, byteOf_0x80, byteOf_dLane, byteOf_shl8, byteOf_shr56, byteOf_xor,
      byteOf_zero, getElem?_pos, itemLanes, lt_self_iff_false, mul_one, mul_zero, one_ne_zero, rate,
      tagItem, tsub_self, zero_add, zero_ne_one, ↓reduceIte]
theorem leafItem_block (x : Digest) : leafItem x = outDigest (keccakF (itemLanes (dLane x))) := by
  rw [leafItem, keccakDigest_one _ (by simp [rate]), itemLanes_eq]
theorem nodeLanes_eq (l r : Digest) :
    (Vector.ofFn fun i => blockLane (pad (tagData :: l.toList ++ r.toList)).toArray i) =
      nodeLanes (dLane l) (dLane r) := by
  refine Vector.ext fun i hi => ?_
  rw [Vector.getElem_ofFn]
  refine word_ext fun k hk => ?_
  rw [byteOf_blockLane _ _ hk, pad_getD _ (by simp [rate])]
  interval_cases i <;> interval_cases k <;>
    simp only [Array.getD_eq_getD_getElem?, List.cons_append, List.getD_eq_getElem?_getD,
      List.getElem_append_left, List.getElem_append_right, List.getElem_cons_succ, List.getElem_cons_zero,
      List.getElem_toArray, List.length_append, List.length_cons, Nat.add_one_sub_one, Nat.lt_add_one,
      Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceLeDiff,
      Nat.reduceMul, Nat.reduceSub, Nat.succ_ne_self, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero,
      OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat, Option.getD_some, Std.le_refl, UInt8.xor_self,
      UInt8.xor_zero, UInt8.zero_xor, Vector.getElem_mk, Vector.getElem_toArray, Vector.getElem_toList,
      Vector.length_toList, Vector.size_toArray, add_zero, byteOf_0x100, byteOf_0x44, byteOf_0x80,
      byteOf_dLane, byteOf_shl8, byteOf_shr56, byteOf_xor, byteOf_zero, getElem?_pos, lt_self_iff_false,
      mul_one, mul_zero, nodeLanes, one_ne_zero, rate, tagData, tsub_self, zero_add, zero_ne_one,
      ↓reduceIte]
theorem dataNode_block (l r : Digest) :
    dataNode l r = outDigest (keccakF (nodeLanes (dLane l) (dLane r))) := by
  rw [dataNode, keccakDigest_one _ (by simp [rate]), nodeLanes_eq]
theorem outDigest_eq_outBytes (a : State) : outDigest a = outBytes (S25.ofVec a) := by
  rw [outBytes_eq, S25.toVec_ofVec]; rfl
theorem dLane_outDigest (a : State) {j : ℕ} (hj : j < 4) : dLane (outDigest a) j = a[j] := by
  refine word_ext fun k hk => ?_
  rw [byteOf_dLane _ _ hk, outDigest_eq_outBytes]
  interval_cases j <;> interval_cases k <;> rfl
theorem digest_ext_dLane {a b : Digest} (h : ∀ j < 4, dLane a j = dLane b j) : a = b := by
  refine Vector.ext fun q hq => ?_
  have e : ∀ d : Digest, d[q] = byteOf (dLane d (q / 8)) (q % 8) := fun d => by
    rw [byteOf_dLane _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
    simp [Array.getD_eq_getD_getElem?, hq]
  rw [e, e, h _ (by omega)]
def ofWords (w : ℕ → UInt64) : Digest := outDigest (Vector.ofFn fun i => w i)
theorem dLane_ofWords (w : ℕ → UInt64) {j : ℕ} (hj : j < 4) : dLane (ofWords w) j = w j := by
  rw [ofWords, dLane_outDigest _ hj, Vector.getElem_ofFn]
end Lvm6
end
section
section BroadPackedBundle0125
section ScopeLvmE2Grind
set_option autoImplicit false
namespace LeanVM.Parameters
open Finset LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
def e2OfE (c : E) : E2 := ⟨c.limb 0, c.limb 1⟩
def eSplit : E ≃ E2 × K where
  toFun c := (e2OfE c, c.limb 2)
  invFun p := E.ofLimbs p.1.re p.1.im p.2
  left_inv c := E.ext fun i ↦ by fin_cases i <;> simp [e2OfE]
  right_inv p := by
    obtain ⟨⟨a, b⟩, c⟩ := p
    simp [e2OfE]
theorem kToNat_lt (a : K) : kToNat a < 2 ^ 64 := a.toBitVec.isLt
theorem powOK_iff_lane2 {g : ℕ} (hg : g ≤ 64) (c : E) :
    powOK g c ↔ kToNat (c.limb 2) < 2 ^ (64 - g) := by
  have hlow : kToNat (c.limb 0) + 2 ^ 64 * kToNat (c.limb 1) < 2 ^ 128 := by
    have h0 := kToNat_lt (c.limb 0)
    have h1 := kToNat_lt (c.limb 1)
    have : 2 ^ 64 * kToNat (c.limb 1) ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by (clear * - c g h1; omega))
    (clear * - c g h0 h1; omega)
  have hsplit : 2 ^ (192 - g) = 2 ^ 128 * 2 ^ (64 - g) := by
    rw [← pow_add]
    congr 1
    (clear * - g hg c; omega)
  rw [powOK, eToNat, hsplit]
  set L := kToNat (c.limb 0) + 2 ^ 64 * kToNat (c.limb 1)
  set h := kToNat (c.limb 2)
  constructor
  · intro hl
    by_contra hh
    have : 2 ^ 128 * 2 ^ (64 - g) ≤ 2 ^ 128 * h := Nat.mul_le_mul_left _ (not_lt.mp hh)
    (clear * - g c hlow hl hh; omega)
  · intro hh
    have : 2 ^ 128 * (h + 1) ≤ 2 ^ 128 * 2 ^ (64 - g) := Nat.mul_le_mul_left _ hh
    rw [Nat.mul_succ] at this
    (clear * - L h g c hlow hh; omega)
theorem card_kToNat_lt {k : ℕ} (hk : k ≤ 64) :
    (univ.filter fun a : K ↦ kToNat a < 2 ^ k).card = 2 ^ k := by
  have h1 : (univ.filter fun a : K ↦ kToNat a < 2 ^ k).card =
      (univ.filter fun x : Fin (2 ^ 64) ↦ (x : ℕ) < 2 ^ k).card := by
    rw [← Finset.card_map BF64.equivFin.toEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [h1, Fin.card_filter_val_lt]
  exact min_eq_right (Nat.pow_le_pow_right (by norm_num) hk)
theorem card_powOK_prod {g : ℕ} (hg : g ≤ 64) (P : E2 → Prop) [DecidablePred P] :
    (univ.filter fun c : E ↦ powOK g c ∧ P (e2OfE c)).card =
      (univ.filter P).card * 2 ^ (64 - g) := by
  rw [← card_kToNat_lt (k := 64 - g) (by (clear * - g hg; omega)), ← Finset.card_product, ← Finset.card_map eSplit.toEmbedding]
  congr 1
  ext ⟨y, a⟩
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  rw [powOK_iff_lane2 hg]
  simp only [eSplit, Equiv.coe_fn_symm_mk]
  have h0 : (E.ofLimbs y.re y.im a).limb 2 = a := by simp
  have h1 : e2OfE (E.ofLimbs y.re y.im a) = y := by
    simp only [e2OfE, limb_ofLimbs]
    rfl
  rw [h0, h1, and_comm]
theorem avgE_powOK_prod {g : ℕ} (hg : g ≤ 64) (P : E2 → Prop) [DecidablePred P] :
    avgE (fun c ↦ indE (powOK g c ∧ P (e2OfE c))) =
      (2 : ℝ≥0∞)⁻¹ ^ g * ((univ.filter P).card * ((2 : ℝ≥0∞) ^ 128)⁻¹) := by
  have h : (2 : ℝ≥0∞) ^ 192 = 2 ^ g * 2 ^ 128 * 2 ^ (64 - g) := by
    rw [← pow_add, ← pow_add]
    congr 1
    (clear * - g hg; omega)
  rw [← card_filter_eq_avgE, card_powOK_prod hg, card_E, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, h, ENNReal.mul_inv (by simp) (by simp), ENNReal.mul_inv (by simp) (by simp),
    ENNReal.inv_pow]
  have h2 : ((2 : ℝ≥0∞) ^ (64 - g))⁻¹ * 2 ^ (64 - g) = 1 :=
    ENNReal.inv_mul_cancel (by simp) (by simp)
  calc (2 : ℝ≥0∞)⁻¹ ^ g * (2 ^ 128)⁻¹ * (2 ^ (64 - g))⁻¹ * ((univ.filter P).card * 2 ^ (64 - g))
      = (2 : ℝ≥0∞)⁻¹ ^ g * (2 ^ 128)⁻¹ * (univ.filter P).card *
          ((2 ^ (64 - g))⁻¹ * 2 ^ (64 - g)) := by ring
    _ = _ := by rw [h2]; ring
open Polynomial in
theorem sz_escape_grind {g : ℕ} (hg : g ≤ 64) {p : E2[X]} (hp : p ≠ 0) {d : ℕ}
    (hd : p.natDegree ≤ d) :
    avgE (fun c ↦ indE (powOK g c ∧ p.eval (e2OfE c) = 0)) ≤
      (2 : ℝ≥0∞)⁻¹ ^ g * (d * ((2 : ℝ≥0∞) ^ 128)⁻¹) := by
  classical
  rw [avgE_powOK_prod hg (fun y ↦ p.eval y = 0)]
  gcongr
  have hsub : (univ.filter fun y : E2 ↦ p.eval y = 0) ⊆ p.roots.toFinset := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hy)
  exact_mod_cast ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
    ((card_roots' p).trans hd)
def grpEps (L₀ c g : ℕ) : ℚ := L₀ * c / 2 ^ (128 + g)
def epsS : ℚ := 25 / 2 ^ 133
theorem table_min :
    (grpEps 1 1 1 ≤ epsS ∧ grpEps 1 2 2 ≤ epsS ∧ grpEps 1 3 3 ≤ epsS ∧ grpEps 1 46 7 ≤ epsS) ∧
    (grpEps 1 1 1 ≤ epsS ∧ grpEps 1 2 2 ≤ epsS ∧ grpEps 1 3 2 ≤ epsS ∧ grpEps 1 46 6 ≤ epsS) ∧
    (¬ grpEps 1 3 2 ≤ 1 / 2 ^ 129 ∧ ¬ grpEps 1 46 6 ≤ 1 / 2 ^ 129) := by
  unfold grpEps epsS
  norm_num
noncomputable def grpEpsE (L₀ c g : ℕ) : ℝ≥0∞ := L₀ * ((2 : ℝ≥0∞)⁻¹ ^ g * (c * ((2 : ℝ≥0∞) ^ 128)⁻¹))
theorem grpEpsE_eq (L₀ c g : ℕ) :
    grpEpsE L₀ c g = ENNReal.ofReal (grpEps L₀ c g) := by
  rw [grpEpsE, grpEps]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, pow_add, div_eq_mul_inv,
    ENNReal.mul_inv (by simp) (by simp), ENNReal.inv_pow, ENNReal.inv_pow]
  ring
theorem epsS_eq : (25 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 133 = ENNReal.ofReal epsS := by
  rw [epsS]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
end LeanVM.Parameters
end ScopeLvmE2Grind
section ScopeLvmWhirLevelFinal
section
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset
section
variable (ℓ₀ : ℕ) (w : List E → E) (s : WhirStateT) (res : List E)
variable {ℓ₀ w s res}
variable (ℓ₀ w s res)
end
end LeanVM.Protocol.Whir.Sound
end
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset
section
section Program
variable (μ ℓ₀ per c₀ n₀ g : ℕ) (dir : Bool) (w : List E → E) (i : ℕ) (level : Whir.Level)
end Program
section Doom
variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P : LevelCode) (ℓ pre : ℕ)
end Doom
section Lemmas
variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P : LevelCode} {ℓ pre : ℕ}
end Lemmas
variable {μ ℓ₀ per c₀ n₀ g : ℕ} {dir : Bool} {w : List E → E} {i : ℕ} {P : LevelCode} {level : Whir.Level}
  {pre : ℕ} {εmax : ENNReal}
end
end LeanVM.Protocol.Whir.Sound
end ScopeLvmWhirLevelFinal
section ScopeLvm6Format
set_option autoImplicit false
namespace Lvm6
open RecursionFast LeanVM.Parameters
abbrev Bytes : Type := List UInt8
def rdU64 (p : Bytes) (o : ℕ) : UInt64 := K.lane (Lvm.FS.kOfBytes (p.drop o))
def rdE (p : Bytes) (o : ℕ) : E2 := ⟨Lvm.FS.kOfBytes (p.drop o), Lvm.FS.kOfBytes (p.drop (o + 8))⟩
def rdD (p : Bytes) (o : ℕ) : Digest := Lvm.FS.dg (p.drop o)
def zeroD : Digest := Vector.replicate 32 0
structure Hdr where
  b : UInt64
  n : UInt64
  h : Digest
  c' : Digest
  vk : Digest
  accIn : List E2 × E2
def stmtOf (x : Hdr) : Digest :=
  if x.b = 0 then leafStmtF x.h x.n.toNat else nodeStmtF x.c' (leafStmtF x.h x.n.toNat)
def stmtOk (c : Digest) (x : Hdr) : Bool := decide (c = stmtOf x)
def powLane (a : Digest) : UInt64 := rdU64 a.toList 16
structure Level where
  ht : ℕ
  lv : ℕ
  leafB : ℕ
  nOpen : ℕ
  fold : ℕ
  gFold : ℕ
  gOod : ℕ
  gQuery : ℕ
deriving Inhabited, DecidableEq, Repr
structure Grinds where
  rho : ℕ
  u : ℕ
  seg : ℕ
  layer : ℕ
  eqR : ℕ
  posR : ℕ
  beta : ℕ
  outR : ℕ
  inR : ℕ
  tail : ℕ
deriving Inhabited, DecidableEq, Repr
abbrev Item : Type := V.Item
structure SubT where
  spCaller : List Item
  spLink : List Item
  typed : List Item
  bus : List Item
structure Shape where
  logN : ℕ
  κ : ℕ
  κs : ℕ
  M : ℕ
  lanes : ℕ
  phiVars : ℕ
  layers : ℕ
  prodLen : ℕ
  posRounds : ℕ
  levels : List Level
  finalLen : ℕ
  tail : ℕ
  gRing : ℕ
  J₀ : ℕ
  L₀ : ℕ
  gr : Grinds
  subT : SubT
  qS : ℕ
  piLen : ℕ
  spMulti : Bool := false
  treeTape : Bool := false
def rep (n : ℕ) (l : List Item) : List Item := (List.replicate n l).flatten
def rnd (n g : ℕ) : List Item := [.E n, .G g]
namespace Shape
variable (sh : Shape)
def lvl (i : ℕ) : Level := sh.levels.getD i default
def nu (i : ℕ) : ℕ := sh.M - ((sh.levels.take i).map (·.fold)).sum
def rowW (i : ℕ) : ℕ := if i = 0 then 2 ^ (sh.lvl 0).fold else 2 * 2 ^ (sh.lvl i).fold
def lev (i : ℕ) : V.Lev :=
  ⟨(sh.lvl i).ht, (sh.lvl i).lv, sh.rowW i, if i = 0 then sh.lanes else sh.rowW i, (sh.lvl i).nOpen⟩
def levs : List V.Lev := (List.range sh.levels.length).map sh.lev
def layer (κ : ℕ) : List Item :=
  [.E sh.prodLen, .G sh.gr.layer] ++ rep (κ - 3) (rnd 2 sh.gr.eqR) ++
    rep sh.posRounds (rnd 3 sh.gr.posR) ++ [.E 3, .G sh.gr.beta]
def keccakCore (κ : ℕ) (top : Bool) : List Item :=
  [.G sh.gr.seg, .D 5, .E 1] ++ rep sh.layers (sh.layer κ) ++ rep 6 (rnd 2 sh.gr.outR) ++
    [.E 1] ++ rep (if top then 11 else 10) (rnd 2 sh.gr.inR) ++ [.E 64]
def spLayerMulti (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 sh.gr.eqR) ++ rep sh.posRounds (rnd 3 sh.gr.posR) ++ [.E 3, .G sh.gr.beta]
def spongeCoreMulti (κ : ℕ) : List Item :=
  [.G 4, .D 7, .E 1] ++ rep 3 (sh.spLayerMulti κ) ++ rep 8 (rnd 2 sh.gr.outR) ++
    [.E 1] ++ rep 8 (rnd 2 sh.gr.inR) ++ [.E 64]
def layerTape (κ : ℕ) : List Item :=
  [.E sh.prodLen, .G sh.gr.layer] ++ rep (κ - 4) (rnd 2 sh.gr.eqR) ++
    rep sh.posRounds (rnd 3 sh.gr.posR) ++ [.E 3, .G sh.gr.beta]
def keccakCoreTape (κ : ℕ) (top : Bool) : List Item :=
  [.G sh.gr.seg, .D 4] ++ rep sh.layers (sh.layerTape κ) ++
    rep (if top then 8 else 7) (rnd 2 sh.gr.inR) ++ [.E 64]
def spongeCore : List Item :=
  if sh.spMulti then sh.spongeCoreMulti sh.κs else sh.keccakCore sh.κs false
def commitPart : List Item := [.cap 0, .B, .G (sh.lvl 0).gOod, .D (sh.M - 1), .E 1]
def treePart : List Item :=
  [.K 4, .G sh.gr.rho, .D (sh.logN - 1), .E 8, .G sh.gr.u, .E 21] ++
    if sh.treeTape then sh.keccakCoreTape sh.κ true else sh.keccakCore sh.κ true
def spongePart : List Item := sh.subT.spCaller ++ sh.spongeCore ++ sh.subT.spLink
def ringPart : List Item := [.B, .G sh.gRing, .D 32]
def levelPart (i : ℕ) : List Item :=
  rep (sh.lvl i).fold [.E 4, .G (sh.lvl i).gFold, .D 1] ++
    if i + 1 < sh.levels.length then
      [.E (sh.lvl i).fold, .B, .cap (i + 1), .B, .G (sh.lvl (i + 1)).gOod, .D (sh.nu (i + 1) - 1), .E 1,
        .pos i (sh.lvl i).gQuery, .D 1, .open i]
    else
      [.E sh.finalLen, .B, .pos i (sh.lvl i).gQuery, .open i] ++
        rep sh.tail (rnd 2 sh.gr.tail)
def openPart : List Item := (List.range sh.levels.length).flatMap sh.levelPart
end Shape
def sched6 (sh : Shape) : List Item :=
  sh.commitPart ++ sh.treePart ++ sh.spongePart ++ sh.subT.typed ++ sh.subT.bus ++ sh.ringPart ++
    sh.openPart
def hdrLen (sh : Shape) : ℕ := 136 + 16 * sh.phiVars
def seedLen (sh : Shape) : ℕ := 32 + hdrLen sh
def toV (sh : Shape) : V.VShape := ⟨2 ^ sh.logN, sh.phiVars, sh.levs, sched6 sh⟩
def subT18 : SubT where
  spCaller := rep 13 [.G 1] ++ [.E 25]
  spLink := rep 18 [.G 1] ++ rep 13 (rnd 2 2) ++ [.E 4]
  typed := rep 20 [.G 1] ++ rep 20 (rnd 2 2) ++ rnd 3 2 ++ rep 21 (rnd 2 2) ++ [.E 4, .E 4] ++
    rep 19 (rnd 2 2) ++ [.E 1] ++ rep 2 [.G 1] ++ rnd 44 6
  bus := [.G 16, .D 4, .E 2] ++ (List.range 6).flatMap fun k =>
    [.G 2] ++ rep (2 * k) (rnd 4 3) ++ [.E 4, .E 4, .E 4, .G (if k = 5 then 3 else 2), .D 1]
def grinds18 : Grinds := ⟨5, 1, 3, 6, 2, 2, 2, 2, 2, 2⟩
def P18 : Shape where
  logN := 18
  κ := 19
  κs := 13
  M := 25
  lanes := 46
  phiVars := 43
  layers := 12
  prodLen := 47
  posRounds := 11
  levels := [⟨21, 7, 368, 110, 6, 10, 18, 19⟩, ⟨20, 6, 256, 45, 4, 10, 18, 17⟩,
    ⟨19, 5, 256, 28, 4, 10, 18, 18⟩, ⟨18, 5, 256, 21, 4, 10, 18, 17⟩,
    ⟨17, 5, 256, 18, 4, 10, 18, 13⟩]
  finalLen := 12
  tail := 3
  gRing := 17
  J₀ := 1024
  L₀ := 111
  gr := grinds18
  subT := subT18
  qS := 4349
  piLen := 238152
def hdrView (sh : Shape) (p : Bytes) : Hdr :=
  ⟨rdU64 p 8, rdU64 p 16, rdD p 24, rdD p 56, rdD p 88,
    ((List.range sh.phiVars).map fun i => rdE p (120 + 16 * i), rdE p (120 + 16 * sh.phiVars))⟩
structure HdrWF (sh : Shape) (x : Hdr) : Prop where
  b_le : x.b = 0 ∨ x.b = 1
  n_eq : x.n.toNat = 2 ^ sh.logN
  c'_zero : x.b = 0 → x.c' = zeroD
  pt_len : x.accIn.1.length = sh.phiVars
theorem chalOf_limb (a : Digest) (j : Fin 3) :
    (Lvm.FS.chalOf a).limb j = Lvm.FS.kOfBytes (a.toList.drop (8 * j)) := by
  simp only [Lvm.FS.chalOf, Lvm.FS.eOfBytes, E.limb]
  exact congrFun ((CompPoly.Extension.Ext.equivFn BF64.ext3Params).apply_symm_apply _) j
theorem lane2_chalOf (a : Digest) : K.lane ((Lvm.FS.chalOf a).limb 2) = powLane a := by
  simp [powLane, rdU64, chalOf_limb]
end Lvm6
end ScopeLvm6Format
section ScopeLvmE2VBase
set_option autoImplicit false
namespace Lvm.E2V
open Polynomial
section
variable {F : Type} [Field F]
def sumF (values : List F) : F := values.foldl (· + ·) 0
def prodF (values : List F) : F := values.foldl (· * ·) 1
def dotF (left right : List F) : F := (List.zipWith (· * ·) left right).foldl (· + ·) 0
def powersFromF (acc base : F) : ℕ → List F
  | 0 => []
  | count + 1 => acc :: powersFromF (acc * base) base count
def powersF (base : F) (count : ℕ) : List F := powersFromF 1 base count
def polyEvalF (coefficients : List F) (point : F) : F :=
  coefficients.foldr (fun c acc ↦ acc * point + c) 0
def eqKernelF (point : List F) : List F :=
  point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) [1]
def foldPairsF (r : F) : List F → List F
  | a :: b :: rest => (a * (1 + r) + b * r) :: foldPairsF r rest
  | _ => []
def multilinearEvalF (mle point : List F) : F :=
  (point.foldl (fun cur r ↦ foldPairsF r cur) mle).headD 0
def eqEvalF (left right : List F) : F :=
  (List.zipWith (fun x z ↦ 1 + x + z) left right).foldl (· * ·) 1
def eqAtF : List F → ℕ → F
  | [], _ => 1
  | r :: rs, w => (if w % 2 = 1 then r else 1 + r) * eqAtF rs (w / 2)
def selPtF (selector length : ℕ) : List F :=
  (List.range length).map fun bit ↦ if (selector >>> bit) % 2 = 1 then 1 else 0
def PolyLEF (d : ℕ) (f : F → F) : Prop :=
  ∃ P : F[X], P.natDegree ≤ d ∧ ∀ x, f x = P.eval x
def RoundSplitF (mode : Option F) (claim v0 v1 : F) : Prop :=
  match mode with
  | none => v0 + v1 = claim
  | some r => (1 + r) * v0 + r * v1 = claim
def PlainFamilyF {β : Type} (Fm : β → List F → F) (d N : ℕ) : Prop :=
  ∀ q acc, acc.length < N →
    PolyLEF d (fun x ↦ Fm q (acc ++ [x])) ∧ Fm q acc = Fm q (acc ++ [0]) + Fm q (acc ++ [1])
def EqFamilyF {β : Type} (Fm : β → List F → F) (r : List F) (d : ℕ) : Prop :=
  ∀ q acc, (h : acc.length < r.length) →
    PolyLEF d (fun x ↦ Fm q (acc ++ [x])) ∧
      Fm q acc = (1 + r[acc.length]) * Fm q (acc ++ [0]) + r[acc.length] * Fm q (acc ++ [1])
end
end Lvm.E2V
end ScopeLvmE2VBase
end BroadPackedBundle0125
section BroadPackedBundle0131Part1
section ScopeLvmWhirStart
section
namespace LeanVM.Protocol.EndToEnd
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir
section
end
end LeanVM.Protocol.EndToEnd
end
section
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir
  LeanVM.Protocol.EndToEnd
section
section Limbs
variable {κ R : ℕ}
end Limbs
section Stack
variable {μ : ℕ}
end Stack
variable {μ R A : ℕ}
end
end LeanVM.Protocol.Whir.Sound
end
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset
section
end
end LeanVM.Protocol.Whir.Sound
end ScopeLvmWhirStart
section ScopeLvm6FormatP17
set_option autoImplicit false
namespace Lvm6
open RecursionFast LeanVM.Parameters
def subT17 : SubT where
  spCaller := rep 12 [.G 1] ++ [.E 25]
  spLink := rep 17 [.G 1] ++ rep 12 (rnd 2 2) ++ [.E 4]
  typed := rep 20 [.G 1] ++ rep 20 (rnd 2 2) ++ rnd 3 2 ++ rep 21 (rnd 2 2) ++ [.E 4, .E 4] ++
    rep 2 [.G 1] ++ rnd 44 6
  bus := []
def P17 : Shape where
  logN := 17
  κ := 18
  κs := 12
  M := 22
  lanes := 32
  phiVars := 43
  layers := 24
  prodLen := 47
  posRounds := 11
  levels := [⟨21, 2, 256, 56, 5, 9, 17, 18⟩, ⟨19, 2, 256, 38, 4, 9, 16, 17⟩,
    ⟨17, 2, 512, 26, 5, 9, 16, 17⟩]
  finalLen := 261
  tail := 8
  gRing := 13
  J₀ := 64
  L₀ := 95
  gr := grinds18
  subT := subT17
  qS := 3263
  piLen := 170616
  spMulti := true
  treeTape := true
end Lvm6
end ScopeLvm6FormatP17
section ScopeLvm6QFormat
set_option autoImplicit false
namespace Lvm6.Q
def lvOf (sh : Lvm6.Shape) (i : ℕ) : Lv :=
  let L := sh.levels.getD i default
  ⟨L.ht, L.lv, L.leafB, L.nOpen, if i + 1 < sh.levels.length then 1 else 0⟩
def itOfs (lv : ℕ → Lv) : Lvm6.Item → List It
  | .E k => [.E k]
  | .K k => [.K k]
  | .cap i => [.cap i]
  | .G g => [.G g]
  | .D k => [.D k]
  | .B => [.B]
  | .pos i g => [.G g, .D ((lv i).d - 1)]
  | .open i => [.open i]
def itsOf (sh : Lvm6.Shape) : List It := (Lvm6.sched6 sh).flatMap (itOfs (lvOf sh))
def planOf (sh : Lvm6.Shape) : List PE6 :=
  ⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen sh⟩ :: (walk (lvOf sh) w06 (itsOf sh)).1
end Lvm6.Q
end ScopeLvm6QFormat
end BroadPackedBundle0131Part1
section BroadLvmWhirPathR
end BroadLvmWhirPathR
end
