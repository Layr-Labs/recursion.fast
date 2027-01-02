import S2Verifier
import PackedBundle0307
import PackedBundle0346
import PackedBundle0349

/-! ## S2Terminal: Complete 2-layer (`m = 5`, `32` lanes, `C0 = 31`, `numBands = 349`, `colLen = 11168`, `d1 = 354`)
algebraic soundness: `overflow349` exact novel-basis split (`split349`), `evalTree`/`evaluate9` exactness,
`lowRecode2L` + 5-round `projected2L`, `lower_unbatch2L` switch soundness, `terminal_projection2L`,
`recover2L` (`IsLowB (recover2L T)`), `value_iff2L`, and `recovery_bound2L` (`≤ 3` bad `lambda`).
Zero 3-layer PCS imports. -/
namespace Packed674.S2.Terminal2L
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Ring32 Lvm6.Balanced
open Lvm6.Balanced.Adaptive Lvm6.Tower32 Lvm6.Subfield32.Fast
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Packed674.BEEP Packed674.S2 Packed674.S2.Recover10 Packed674.S2.Projection2L
open Packed674.S2.Verifier2L Machine Basis Polynomial Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

/-! ### 1. Exact 5-coefficient `overflow349` novel-basis split (`349 * 32 = 11168`) -/

def splitInput2L (n : Nat) (lo hi : Nat → E2) (i : Nat) : E2 :=
  if i < n then lo i else hi (i - n)

theorem overflow5_spec (z : FE2) (v : Array FE2) :
    (overflow5 (factors z) v).toE2 =
      (Basis.message 5 (fun j => v[j]!.toE2)).eval z.toE2 := by
  have a1 : atom z.toE2 1 = factorVal z.toE2 0 := by
    simpa only [atom_zero, one_mul, Nat.reducePow, Nat.add_zero] using
      atom_add z.toE2 (v := 0) (i := 0) (by decide) (by decide)
  have a2 : atom z.toE2 2 = factorVal z.toE2 1 := by
    simpa only [atom_zero, one_mul, Nat.reducePow, Nat.add_zero] using
      atom_add z.toE2 (v := 1) (i := 0) (by decide) (by decide)
  have a3 : atom z.toE2 3 = factorVal z.toE2 0 * factorVal z.toE2 1 :=
    (atom_add z.toE2 (v := 1) (i := 1) (by decide) (by decide)).trans (congrArg (· * _) a1)
  have a4 : atom z.toE2 4 = factorVal z.toE2 2 := by
    simpa only [atom_zero, one_mul, Nat.reducePow, Nat.add_zero] using
      atom_add z.toE2 (v := 2) (i := 0) (by decide) (by decide)
  simp only [overflow5, FE2.toE2_add, FE2.fe2_mul_eq,
    factors_spec z 0 (by decide), factors_spec z 1 (by decide), factors_spec z 2 (by decide),
    message_at, Finset.sum_range_succ, Finset.sum_range_zero, atom_zero, a1, a2, a3, a4]
  ring

theorem overflow349_spec (z : FE2) (tail : Array FE2) :
    (overflow349 (factors z) tail).toE2 =
      factorVal z.toE2 5 * factorVal z.toE2 7 * factorVal z.toE2 8 *
      factorVal z.toE2 9 * factorVal z.toE2 11 * factorVal z.toE2 13 *
      (Basis.message 5 (fun j => tail[j]!.toE2)).eval z.toE2 := by
  simp only [overflow349, FE2.fe2_mul_eq, overflow5_spec,
    factors_spec z 5 (by decide), factors_spec z 7 (by decide),
    factors_spec z 8 (by decide), factors_spec z 9 (by decide),
    factors_spec z 11 (by decide), factors_spec z 13 (by decide)]

theorem split349 (z : FE2) (lo : Nat → E2) (tail : Array FE2) :
    (Basis.message (11168 + 5) (splitInput2L 11168 lo (highE tail))).eval z.toE2 =
      (Basis.message 11168 lo).eval z.toE2 + (overflow349 (factors z) tail).toE2 := by
  rw [overflow349_spec, message_at, message_at, message_at, sum_range_add, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
  · simp [splitInput2L, mem_range.mp hi]
  · have hi' := mem_range.mp hi
    have e : 11168 + i = 2^13 + (2^11 + (2^9 + (2^8 + (2^7 + (2^5 + i))))) := by omega
    rw [splitInput2L, ite_eq_right (by omega), Nat.add_sub_cancel_left, highE, e,
      atom_add _ (by decide) (by omega),
      atom_add _ (by decide) (by omega),
      atom_add _ (by decide) (by omega),
      atom_add _ (by decide) (by omega),
      atom_add _ (by decide) (by omega),
      atom_add _ (by decide) (by omega)]
    ring

theorem guarded2L {n : Nat} (hn : 5 < n) (hb : n + 5 ≤ 2^64) (lo hi : Nat → E2)
    (guard : ∃ j < 5, hi j ≠ 0) :
    5 < (Basis.message (n + 5) (splitInput2L n lo hi)).natDegree ∧
    (Basis.message (n + 5) (splitInput2L n lo hi)).natDegree ≤ n + 4 := by
  obtain ⟨j, hj, h⟩ := guard
  refine ⟨lt_of_lt_of_le (show 5 < n + j by omega)
    (message_lower _ _ _ hb (by omega) ?_), Nat.le_of_lt_succ (message_lt (by omega) hb _)⟩
  simpa [splitInput2L] using h

/-! ### 2. Exact `evalTree` & `evaluate9` novel-basis evaluation (`d1 = 354 < 512 = 2^9`) -/

private theorem basisMul_toE2 (f a : FE2) : (basisMul f a).toE2 = f.toE2 * a.toE2 := by
  unfold basisMul
  split
  · next h =>
    have hf : f = FE2.ofK f.re := by cases f; simp_all [FE2.ofK]
    rw [FE2.toE2_mulK, congrArg FE2.toE2 hf, FE2.toE2_ofK, mul_comm]
  · exact FE2.fe2_mul_eq f a

private theorem testBit_add_pow2_lt {a n b : Nat} (hb : b < n) :
    (a + 2^n).testBit b = a.testBit b := by
  have hd : 2^b ∣ 2^n := Nat.pow_dvd_pow 2 hb.le
  obtain ⟨k, hk⟩ := hd
  have hk_even : 2 ∣ k := by
    have h2 : 2^(b + 1) ∣ 2^n := Nat.pow_dvd_pow 2 hb
    rw [pow_succ, hk] at h2
    exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos b)).mp h2
  obtain ⟨m, rfl⟩ := hk_even
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hk,
    show 2^b * (2 * m) = (2 * m) * 2^b by ring,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos b),
    Nat.add_mul_mod_self_left]

private theorem testBit_add_pow2_self {a n : Nat} (ha : a < 2^n) :
    (2^n + a).testBit n = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hd : (2^n + a) / 2^n = 1 := by
    rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt ha]
  simp [hd]

theorem atom_mul_pow2 (z : E2) (skip n i : Nat) (hsn : skip + n ≤ 64) (hi : i < 2^n) :
    atom z (i * 2^skip) = ∏ b : Fin n, if i.testBit b.val then factorVal z (skip + b.val) else 1 := by
  induction n generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [atom_zero]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    have hbit : i.testBit n = decide (2^n ≤ i) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hlt : i < 2 * 2^n := by rw [← pow_succ']; exact hi
      by_cases h : 2^n ≤ i
      · have hd : i / 2^n = 1 := by
          apply Nat.le_antisymm
          · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr (by omega))
          · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr (by omega)
        simp [h, hd]
      · have hd : i / 2^n = 0 := Nat.div_eq_of_lt (by omega)
        simp [h, hd]
    by_cases h : 2^n ≤ i
    · have hi' : i - 2^n < 2^n := by rw [pow_succ'] at hi; omega
      have heq : i * 2^skip = 2^(skip + n) + (i - 2^n) * 2^skip := by
        rw [pow_add, mul_comm (2^skip) (2^n), ← Nat.add_mul, Nat.add_sub_of_le h]
      have hlt_pow : (i - 2^n) * 2^skip < 2^(skip + n) := by
        rw [pow_add, mul_comm (2^skip) (2^n)]
        exact Nat.mul_lt_mul_of_pos_right hi' (Nat.two_pow_pos skip)
      rw [heq, atom_add z (by omega) hlt_pow, ih (i - 2^n) (by omega) hi']
      have htb : ∀ b : Fin n, i.testBit b.val = (i - 2^n).testBit b.val := by
        intro b
        have hi_eq : i = (i - 2^n) + 2^n := (Nat.sub_add_cancel h).symm
        exact (congrArg (fun x => x.testBit b.val) hi_eq).trans (testBit_add_pow2_lt b.isLt)
      simp only [Fin.val_last, Fin.val_castSucc, hbit, decide_eq_true h, ↓reduceIte]
      congr 1
      exact Finset.prod_congr rfl fun b _ => by rw [htb b]
    · have hi' : i < 2^n := by omega
      rw [ih i (by omega) hi']
      simp [Fin.val_last, Fin.val_castSucc, hbit, decide_eq_false h]

theorem evalTree_spec (z : FE2) (skip n j : Nat) (hsn : skip + n ≤ 16) (poly : Array FE2) :
    (evalTree (factors z) skip poly n j (2^n)).toE2 =
      ∑ i ∈ range (2^n), poly[j + i]!.toE2 * atom z.toE2 (i * 2^skip) := by
  induction n generalizing j with
  | zero =>
    simp [evalTree, atom_zero]
  | succ n ih =>
    rw [evalTree, show (2^(n + 1)) / 2 = 2^n by rw [pow_succ]; omega,
      FE2.toE2_add, basisMul_toE2, factors_spec z (skip + n) (by omega),
      ih j (by omega), ih (j + 2^n) (by omega), pow_succ', two_mul, sum_range_add, mul_sum]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i hi => ?_)
    have hi' := mem_range.mp hi
    have heq : (2^n + i) * 2^skip = 2^(skip + n) + i * 2^skip := by
      rw [pow_add, mul_comm (2^skip) (2^n), Nat.add_mul]
    have hlt : i * 2^skip < 2^(skip + n) := by
      rw [pow_add, mul_comm (2^skip) (2^n)]
      exact Nat.mul_lt_mul_of_pos_right hi' (Nat.two_pow_pos skip)
    rw [Nat.add_assoc, heq, atom_add z.toE2 (by omega) hlt]
    ring

theorem evaluate9_spec (z : FE2) (skip : Nat) (hs : skip + 9 ≤ 16) (poly : Array FE2)
    (hp : poly.size ≤ 512) :
    (evaluate9 (factors z) skip poly).toE2 =
      ∑ i ∈ range poly.size, poly[i]!.toE2 * atom z.toE2 (i * 2^skip) := by
  unfold evaluate9
  rw [show (512 : Nat) = 2^9 by decide, evalTree_spec z skip 9 0 hs]
  have hsub : range poly.size ⊆ range (2^9) := range_mono (by simpa using hp)
  symm
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [Nat.zero_add]
    have hpad : (terminalPad512 poly)[i]! = poly[i]! := by
      unfold terminalPad512
      rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i hi', Array.getElem_append_left hi']
    rw [hpad]
  · intro i hi hni
    have hi' := mem_range.mp hi
    have hge : poly.size ≤ i := by
      by_contra hlt; exact hni (mem_range.mpr (by omega))
    rw [Nat.zero_add]
    have hpad : (terminalPad512 poly)[i]! = 0 := by
      unfold terminalPad512
      rw [getElem!_pos _ i (by simp; omega), Array.getElem_append_right hge]
      simp
    rw [hpad, FE2.toE2_zero, zero_mul]

theorem evaluate9_zero_spec (z : FE2) (poly : Array FE2) (hp : poly.size = terminalSize) :
    (evaluate9 (factors z) 0 poly).toE2 = (Basis.message terminalSize (highE poly)).eval z.toE2 := by
  have hp512 : poly.size ≤ 512 := by rw [hp]; decide
  rw [evaluate9_spec z 0 (by decide) poly hp512, hp, message_at]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.pow_zero, Nat.mul_one, highE]

/-! ### 3. 2-layer `m = 5` (`32` lanes) `lowRecode2L`, `interleaved2L`, `Block2L`, `projected2L`, `lower_unbatch2L` -/

def lowRecode2L (n count : Nat) : Tup E2 5 →ₗ[E2] E2[X] where
  toFun P := Basis.message count (fun j => laneCoefficient 5 n (j % 32) (j / 32) P)
  map_add' P Q := by
    simp only [Basis.message, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a P := by
    simp only [Basis.message, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_C_mul,
      map_mul, Finset.mul_sum, mul_assoc]

def interleaved2L (b : Nat) (T : Tup E2 5) (i : Nat) : E2 :=
  laneCoefficient 5 b (i % 32) (i / 32) T

theorem lowRecode2L_eq (b count : Nat) (T : Tup E2 5) :
    lowRecode2L b count T = Basis.message count (interleaved2L b T) := rfl

theorem lane_exact2L (n : Nat) (hn : n ≤ 16) (v : Nat → E2)
    (w : (Fin 5 → Bool) → E2) (r j : Nat) (hj : j < 2^n) :
    laneCoefficient 5 n r j (fun x => w x • Basis.message (2^n) v) =
      w (laneBits 5 r) * v j := by
  simp only [laneCoefficient, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_C_mul, eval_mul, eval_C]
  rw [inverse_scale, inverse_message_tail n hn v (Basis.message (2^n) v) (by simp) j hj]

attribute [local irreducible] laneCoefficient

theorem short_read2L {n b : Nat} (hb : b ≤ 16) (hn : n ≤ 2^b)
    (v : Nat → E2) (w : (Fin 5 → Bool) → E2) (r j : Nat) (hj : j < n) :
    laneCoefficient 5 b r j (fun x => w x • Basis.message n v) = w (laneBits 5 r) * v j := by
  rw [← message_pad hn, lane_exact2L b hb _ _ _ _ (hj.trans_le hn), Basis.pad, ite_eq_left hj]

def IgnoresTail2L (n : Nat) (W : Tup E2 5 →ₗ[E2] E2) : Prop :=
  ∀ (lo hi : Nat → E2) (w : (Fin 5 → Bool) → E2),
    W (fun u => w u • Basis.message (n + 5) (splitInput2L n lo hi)) =
    W (fun u => w u • Basis.message n lo)

theorem low_read2L {n b : Nat} (hb : b ≤ 16) (hn : n + 5 ≤ 2^b)
    (lo hi : Nat → E2) (w : (Fin 5 → Bool) → E2) (r j : Nat) (hj : j < n) :
    laneCoefficient 5 b r j (fun u => w u • Basis.message (n + 5) (splitInput2L n lo hi)) =
    laneCoefficient 5 b r j (fun u => w u • Basis.message n lo) := by
  rw [short_read2L hb hn _ _ _ _ (by omega), short_read2L hb (by omega) _ _ _ _ hj,
    splitInput2L, ite_eq_left hj]

def full2L (lo : Nat → E2) (tail : Array FE2) : E2[X] :=
  Basis.message (11168 + 5) (splitInput2L 11168 lo (highE tail))

def Block2L := Fin 5 → FE2

def Block2L.alphas (b : Block2L) : List FE2 := [b 0, b 1, b 2, b 3, b 4]

def projected2L (b : Block2L) (W : Tup E2 5 →ₗ[E2] E2) : E2[X] →ₗ[E2] E2 :=
  (foldFn (foldFn (foldFn (foldFn (foldFn W (b 0).toE2) (b 1).toE2) (b 2).toE2)
    (b 3).toE2) (b 4).toE2).comp constantTuple

theorem projected2L_expand (b : Block2L) (W : Tup E2 5 →ₗ[E2] E2) (T : E2[X]) :
    projected2L b W T = W (fun v => laneProduct b.alphas v • T) := by
  simp only [projected2L, LinearMap.comp_apply, constantTuple, LinearMap.coe_mk, AddHom.coe_mk,
    fold_weight_expand]
  apply congrArg W
  funext v
  rw [Block2L.alphas, lane_product_cons, lane_product_cons, lane_product_cons,
    lane_product_cons, lane_product_cons]
  simp [laneProduct, mul_smul]

theorem project_low2L {n : Nat} {W : Tup E2 5 →ₗ[E2] E2} (hw : IgnoresTail2L n W)
    (a : Block2L) (lo hi : Nat → E2) :
    projected2L a W (Basis.message (n + 5) (splitInput2L n lo hi)) =
      projected2L a W (Basis.message n lo) := by
  rw [projected2L_expand, projected2L_expand, hw]

def transfer2L (enc : Tup E2 5 →ₗ[E2] E2[X]) (W : E2[X] →ₗ[E2] E2) (lam : E2) (cs : List Sample) :
    Tup E2 5 →ₗ[E2] E2 :=
  (W + lam • powerChecks lam cs).comp enc

theorem transfer2L_eval (enc : Tup E2 5 →ₗ[E2] E2[X]) (W : E2[X] →ₗ[E2] E2) (lam : E2)
    (cs : List Sample) (P : Tup E2 5) :
    transfer2L enc W lam cs P =
      (batchWith (W (enc P)) (fun c => (enc P).eval c.z.toE2) cs).eval lam := by
  simp only [transfer2L, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, power_eval, batchWith, eval_add, eval_C, eval_mul, eval_X]

def transmit2L (a : Block2L) (W : Tup E2 5 →ₗ[E2] E2) (r : FE2) (cs : List Sample) :
    Tup E2 5 →ₗ[E2] E2 :=
  transfer2L (lowRecode2L 9 11168) (projected2L a W) r.toE2 cs

def valueTerm2L (tail : Array FE2) (s : Sample) : E2 :=
  s.target.toE2 + (overflow349 (factors s.z) tail).toE2

theorem mix2L_read (r : FE2) (tail : Array FE2) (ss : List Sample)
    (st : FE2 × Array Term × FE2) :
    (ss.foldl (mixStep2L r tail) st).1.toE2 =
      st.1.toE2 + st.2.2.toE2 * (batchPoly (valueTerm2L tail) ss).eval r.toE2 := by
  induction ss generalizing st with
  | nil => simp [batchPoly]
  | cons s ss ih =>
    rw [List.foldl_cons, ih]
    simp only [mixStep2L, valueTerm2L, FE2.toE2_add, FE2.fe2_mul_eq,
      batchPoly, eval_add, eval_C, eval_mul, eval_X]
    ring

theorem unbatch2L (r t : FE2) (tail : Array FE2) (terms : Array Term)
    (ss rows : Array Sample) (lo : Nat → E2) (x : E2)
    (safe : (fun _ => r.toE2) ∉ switchEvent (x - t.toE2) (full2L lo tail) (ss ++ rows).toList)
    (eq : (batchWith x (fun s => (Basis.message 11168 lo).eval s.z.toE2) (ss ++ rows).toList).eval r.toE2 =
      (mix2L r tail t terms (ss ++ rows).toList).1.toE2) :
    x = t.toE2 ∧
    Lvm6.Balanced.Adaptive.passes ss.toList (m := 0) (fun _ => full2L lo tail) ∧
    ∀ s ∈ rows.toList, s.target.toE2 = (full2L lo tail).eval s.z.toE2 := by
  have v := mix2L_read r tail (ss ++ rows).toList (t, terms, r)
  have he : (mix2L r tail t terms (ss ++ rows).toList).1.toE2 =
      (batchWith t.toE2 (valueTerm2L tail) (ss ++ rows).toList).eval r.toE2 := by
    simpa only [mix2L, batchWith, eval_add, eval_C, eval_mul, eval_X] using v
  rw [he] at eq
  have zero := sub_eq_zero.mpr eq
  rw [← eval_sub, ← batch_sub] at zero
  have ee : (fun s : Sample => (Basis.message 11168 lo).eval s.z.toE2 - valueTerm2L tail s) =
      fun s => (full2L lo tail).eval s.z.toE2 - s.target.toE2 := by
    funext s
    rw [full2L, split349, valueTerm2L]
    simp only [CharTwo.sub_eq_add]
    ring
  rw [ee] at zero
  obtain ⟨hx, h⟩ := switch_clear safe zero
  refine ⟨sub_eq_zero.mp hx, fun s hs => (h s (by simp [hs])).symm, fun s hs => h s (by simp [hs])⟩

theorem lower_unbatch2L (a : Block2L) (W : Tup E2 5 →ₗ[E2] E2) (hw : IgnoresTail2L 11168 W)
    (T : Tup E2 5) (r t : FE2) (tail : Array FE2) (terms : Array Term)
    (ss rows : Array Sample)
    (safe : (fun _ => r.toE2) ∉ switchEvent
      (projected2L a W (full2L (interleaved2L 9 T) tail) - t.toE2)
      (full2L (interleaved2L 9 T) tail) (ss ++ rows).toList)
    (eq : transmit2L a W r (ss ++ rows).toList T =
      (mix2L r tail t terms (ss ++ rows).toList).1.toE2) :
    projected2L a W (full2L (interleaved2L 9 T) tail) = t.toE2 ∧
    Lvm6.Balanced.Adaptive.passes ss.toList (m := 0) (fun _ => full2L (interleaved2L 9 T) tail) ∧
    ∀ u ∈ rows.toList, u.target.toE2 = (full2L (interleaved2L 9 T) tail).eval u.z.toE2 := by
  rw [transmit2L, transfer2L_eval, lowRecode2L_eq, ← project_low2L hw a _ (highE tail)] at eq
  have eq' : (batchWith (projected2L a W (full2L (interleaved2L 9 T) tail))
      (fun s => (Basis.message 11168 (interleaved2L 9 T)).eval s.z.toE2) (ss ++ rows).toList).eval r.toE2 =
      (mix2L r tail t terms (ss ++ rows).toList).1.toE2 := eq
  exact unbatch2L r t tail terms ss rows (interleaved2L 9 T)
    (projected2L a W (full2L (interleaved2L 9 T) tail)) safe eq'

/-! ### 4. Direct 2-layer witness recovery `recover2L : Tup E2 5 → Stack` + `recovery_bound2L` -/

-- Keep the linear-map laws generic over `{ι : Type} [Fintype ι]` so kernel reduction never
-- enumerates the `357,376`-element `Fin totalSlots` base grid!
def weightedLanes2L {ι : Type} [Fintype ι] (g : ι → (Tup E2 5 →ₗ[E2] E2)) (f : ι → E2) :
    Tup E2 5 →ₗ[E2] E2 where
  toFun T := ∑ i : ι, f i * g i T
  map_add' x y := by
    simp only [map_add, mul_add, sum_add_distrib]
  map_smul' r x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem weightedLanes2L_apply {ι : Type} [Fintype ι] (g : ι → (Tup E2 5 →ₗ[E2] E2))
    (f : ι → E2) (T : Tup E2 5) :
    weightedLanes2L g f T = ∑ i : ι, f i * g i T := rfl

private theorem weightedLanes2L_ite {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (g : ι → (Tup E2 5 →ₗ[E2] E2)) (f : ι → E2) (T : Tup E2 5) :
    weightedLanes2L g (fun i => if p i then f i else 0) T =
      ∑ i : ι, if p i then f i * g i T else 0 := by
  rw [weightedLanes2L_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : p i <;> simp [h]

def front2L (f : Fin totalSlots → E2) : Tup E2 5 →ₗ[E2] E2 :=
  weightedLanes2L (fun idx : Fin totalSlots => laneCoefficient 5 14 (idx.val % 32) (idx.val / 32))
    (fun idx => if usedSlot idx.val then f idx else 0)

theorem front2L_apply (f : Fin totalSlots → E2) (T : Tup E2 5) :
    front2L f T = ∑ idx : Fin totalSlots, if usedSlot idx.val then f idx * interleaved2L 14 T idx.val else 0 :=
  weightedLanes2L_ite (fun idx : Fin totalSlots => usedSlot idx.val)
    (fun idx => laneCoefficient 5 14 (idx.val % 32) (idx.val / 32)) f T

private theorem sum_range_congr {M : Type} [AddCommMonoid M] (n : Nat) {f g : Nat → M}
    (h : ∀ i < n, f i = g i) : ∑ i ∈ range n, f i = ∑ i ∈ range n, g i :=
  Finset.sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem front2L_ignores (f : Fin totalSlots → E2) : IgnoresTail2L 11168 (front2L f) := by
  intro lo hi w
  rw [front2L_apply, front2L_apply]
  refine Fintype.sum_congr _ _ fun idx => ?_
  by_cases hu : usedSlot idx.val
  · rw [ite_eq_left hu, ite_eq_left hu]
    have hlt : idx.val / 32 < 11168 := by have := idx.isLt; unfold totalSlots at this; omega
    exact congrArg (f idx * ·)
      (low_read2L (b := 14) (n := 11168) (by omega) (by omega) lo hi w (idx.val % 32) (idx.val / 32) hlt)
  · rw [ite_eq_right hu, ite_eq_right hu]

def initialWeight2L (cl : FClaim) (r : E2) : Tup E2 5 →ₗ[E2] E2 :=
  front2L (fun idx => ∑ k : Fin 4, r ^ k.val * column2L (dualWord2L cl) idx k)

def recover2L (T : Tup E2 5) : Lvm6.Stack := fun i =>
  if live2L i then Packed674.limbs (interleaved2L 14 T (toSlot i)) ⟨i % 4, Nat.mod_lt _ (by decide)⟩
  else 0

theorem recover2L_low (T : Tup E2 5) : Lvm6.Subfield32.Snd.IsLowB (recover2L T) := by
  intro i _
  unfold recover2L
  split
  · exact Packed674.limbs_low _ _
  · exact zero_mem _

private theorem ofK2_limbs (v : E2) (u : Fin 4) :
    ofK2 (Packed674.limbs v u) = ∑ k : Fin 4, twists k (dual u * v) := by
  have h := Packed674.unpack (Packed674.decode (fun _ => v)) (Packed674.decode_low _) 0 u
  simpa only [Packed674.pack_decode, Packed674.decode, Equiv.symm_apply_apply] using h

-- Keep `{ι : Type} [Fintype ι]` generic and specialized to `E2` in this environment so the
-- `AddCommMonoid E2` instance matches `∑ idx : Fin totalSlots` syntactically with zero kernel reduction.
private theorem packed_claim_E2 {ι : Type} [Fintype ι] (σ : Fin 4 → E2 ≃+* E2) (d : Fin 4 → E2)
    (z : ι → E2) (w : ι → Fin 4 → E2) (a : ι → Fin 4 → E2)
    (trace : ∀ j i, a j i = ∑ k, σ k (d i * z j)) :
    (∑ j : ι, ∑ i : Fin 4, w j i * a j i) =
      ∑ k : Fin 4, σ k (∑ j : ι, (∑ i : Fin 4, d i * (σ k).symm (w j i)) * z j) := by
  have hcomm : ∀ j k, (∑ i : Fin 4, d i * (σ k).symm (w j i)) = ∑ i : Fin 4, (σ k).symm (w j i) * d i :=
    fun j k => Fintype.sum_congr _ _ fun i => mul_comm _ _
  simp_rw [hcomm, trace, mul_sum, sum_mul, map_sum, map_mul, RingEquiv.apply_symm_apply, mul_assoc]
  rw [sum_comm (f := fun k j => ∑ i, w j i * (σ k (d i) * σ k (z j)))]
  exact sum_congr rfl fun j _ => sum_comm

theorem stack_functional2L (cl : FClaim) (T : Tup E2 5) :
    (∑ i : Fin (2^21), cl.dec.1 (boolPt 21 i.val) * ofK2 (recover2L T i.val)) =
    ∑ k : Fin 4, twists k (∑ idx : Fin totalSlots,
      column2L (dualWord2L cl) idx k * (if usedSlot idx.val then interleaved2L 14 T idx.val else 0)) := by
  have h1 : (∑ i : Fin (2^21), cl.dec.1 (boolPt 21 i.val) * ofK2 (recover2L T i.val)) =
      ∑ i ∈ range (2^21), if live2L i then
        cubeWeight cl i * ofK2 (Packed674.limbs (interleaved2L 14 T (toSlot i)) ⟨i % 4, Nat.mod_lt _ (by decide)⟩)
      else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => cl.dec.1 (boolPt 21 i) * ofK2 (recover2L T i)) (2^21)]
    refine sum_range_congr (2^21) fun i _ => ?_
    unfold recover2L cubeWeight
    by_cases hl : live2L i
    · rw [ite_eq_left hl, ite_eq_left hl]
    · rw [ite_eq_right hl, ite_eq_right hl, ofK2, map_zero, mul_zero]
  rw [h1, sum_live_eq_sum_slots]
  have h2 : (∑ idx : Fin totalSlots, ∑ u : Fin 4,
        if usedSlot idx.val then
          cubeWeight cl (fromSlot idx.val u.val) *
            ofK2 (Packed674.limbs (interleaved2L 14 T (toSlot (fromSlot idx.val u.val)))
              ⟨fromSlot idx.val u.val % 4, Nat.mod_lt _ (by decide)⟩)
        else 0) =
      ∑ idx : Fin totalSlots, ∑ u : Fin 4,
        dualWord2L cl idx u * (if usedSlot idx.val then ofK2 (Packed674.limbs (interleaved2L 14 T idx.val) u) else 0) := by
    refine Fintype.sum_congr _ _ fun idx => Fintype.sum_congr _ _ fun u => ?_
    by_cases hu : usedSlot idx.val
    · have hf := fromSlot_spec idx.isLt hu u.isLt
      have hmod : (⟨fromSlot idx.val u.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = u := Fin.ext hf.2.2.2
      rw [ite_eq_left hu, dualWord2L, ite_eq_left hu, ite_eq_left hu, hf.2.2.1, hmod]
    · rw [ite_eq_right hu, dualWord2L, ite_eq_right hu, zero_mul]
  rw [h2]
  have hunpack : ∀ (idx : Fin totalSlots) (u : Fin 4),
      (if usedSlot idx.val then ofK2 (Packed674.limbs (interleaved2L 14 T idx.val) u) else 0) =
      ∑ k : Fin 4, twists k (dual u * (if usedSlot idx.val then interleaved2L 14 T idx.val else 0)) := by
    intro idx u
    by_cases hu : usedSlot idx.val
    · have hval : (if usedSlot idx.val then interleaved2L 14 T idx.val else 0) =
          interleaved2L 14 T idx.val := ite_eq_left hu
      rw [ite_eq_left hu, ofK2_limbs]
      exact Fintype.sum_congr _ _ fun k => by rw [hval]
    · have hzero : (if usedSlot idx.val then interleaved2L 14 T idx.val else 0) = 0 := ite_eq_right hu
      rw [ite_eq_right hu]
      symm
      exact Finset.sum_eq_zero fun k _ => by rw [hzero, mul_zero, map_zero]
  unfold column2L
  exact packed_claim_E2 twists dual
    (fun idx : Fin totalSlots => if usedSlot idx.val then interleaved2L 14 T idx.val else 0)
    (dualWord2L cl)
    (fun (idx : Fin totalSlots) (u : Fin 4) => if usedSlot idx.val then ofK2 (Packed674.limbs (interleaved2L 14 T idx.val) u) else 0)
    hunpack

-- Keep `{ι : Type} [Fintype ι]` and `(s : E2 ≃+* E2)` generic so kernel reduction never unfolds
-- `sigma = x ^ (2^32)` or `Fin totalSlots`!
private theorem batch_bound_of_ne2L {ι : Type} [Fintype ι]
    (s : E2 ≃+* E2) (p : ι → Prop) [DecidablePred p]
    (w : ι → Fin 4 → E2) (z : ι → E2)
    (t a b c : E2) (h : t ≠ ∑ k, powers s k (∑ j, w j k * (if p j then z j else 0))) :
    (univ.filter fun r : E2 =>
      (∑ k, inferred s t a b c k * r ^ k.val) =
      ∑ j : ι, if p j then (∑ k : Fin 4, r ^ k.val * w j k) * z j else 0).card ≤ 3 := by
  let v := fun k => ∑ j : ι, w j k * (if p j then z j else 0)
  have hn : inferred s t a b c ≠ v := by
    intro he
    apply h
    exact (reconstruct s t a b c).symm.trans (by rw [he])
  have hc := LeanVM.Protocol.Whir.card_polyEval_eq_le (d := 3) _ _ hn
  have hbatch (r : E2) :
      (∑ j : ι, if p j then (∑ k : Fin 4, r ^ k.val * w j k) * z j else 0) =
      ∑ k : Fin 4, v k * r ^ k.val := by
    have h1 : (∑ j : ι, if p j then (∑ k : Fin 4, r ^ k.val * w j k) * z j else 0) =
        ∑ j : ι, ∑ k : Fin 4, (w j k * (if p j then z j else 0)) * r ^ k.val := by
      refine Fintype.sum_congr _ _ fun j => ?_
      by_cases hu : p j
      · rw [ite_eq_left hu, ite_eq_left hu, sum_mul]
        exact Fintype.sum_congr _ _ fun k => by ring
      · simp [hu]
    rw [h1, sum_comm]
    exact Fintype.sum_congr _ _ fun k => (sum_mul _ _ _).symm
  have hfilter : (univ.filter fun r : E2 =>
      (∑ k : Fin 4, inferred s t a b c k * r ^ k.val) =
      ∑ j : ι, if p j then (∑ k : Fin 4, r ^ k.val * w j k) * z j else 0) =
    (univ.filter fun r : E2 =>
      (∑ k : Fin 4, inferred s t a b c k * r ^ k.val) =
      ∑ k : Fin 4, v k * r ^ k.val) :=
    Finset.filter_congr fun r _ => by rw [hbatch r]
  rw [hfilter]
  exact hc

theorem recovery_bound2L (cl : FClaim) (T : Tup E2 5) (a b c : FE2)
    (bad : ¬ cl.dec.Holds 21 (recover2L T)) :
    (univ.filter fun r : E2 =>
      (∑ k : Fin 4, inferred sigma cl.dec.2 a.toE2 b.toE2 c.toE2 k * r ^ k.val) =
      initialWeight2L cl r T).card ≤ 3 := by
  have hne : cl.dec.2 ≠ ∑ k : Fin 4, powers sigma k (∑ idx : Fin totalSlots,
      column2L (dualWord2L cl) idx k * (if usedSlot idx.val then interleaved2L 14 T idx.val else 0)) := by
    intro he
    apply bad
    unfold StackClaim6.Holds
    exact (stack_functional2L cl T).trans he.symm
  have hEq (r : E2) : initialWeight2L cl r T =
      ∑ idx : Fin totalSlots, if usedSlot idx.val then
        (∑ k : Fin 4, r ^ k.val * column2L (dualWord2L cl) idx k) * interleaved2L 14 T idx.val
      else 0 := front2L_apply _ T
  simp_rw [hEq]
  exact batch_bound_of_ne2L sigma (fun idx : Fin totalSlots => usedSlot idx.val)
    (column2L (dualWord2L cl)) (fun idx => interleaved2L 14 T idx.val)
    cl.dec.2 a.toE2 b.toE2 c.toE2 hne

/-! ### 5. Exact 2-layer terminal projection (`terminal_projection2L` + `project2LSpec_eq`) -/

def woven2L (ws : List FE2) (v : Nat → E2) (i : Nat) : E2 :=
  laneProduct ws (laneBits 5 (i % 32)) * v (i / 32)

def baseView2L (b : Block2L) (poly : Array FE2) : E2[X] :=
  Basis.message 11168 (woven2L b.alphas (highE poly))

private theorem message_eq_of (n : Nat) {f g : Nat → E2} (h : ∀ i < n, f i = g i) :
    Basis.message n f = Basis.message n g := by
  rw [Basis.message, Basis.message]
  exact sum_range_congr n fun i hi => by rw [h i hi]

theorem base_short2L (b : Block2L) (poly : Array FE2) :
    lowRecode2L 9 11168 (fun u => laneProduct b.alphas u • Basis.message terminalSize (highE poly)) =
      baseView2L b (poly.extract 0 numBands) := by
  rw [lowRecode2L_eq, baseView2L]
  refine message_eq_of 11168 fun i hi' => ?_
  have hdiv : i / 32 < numBands := by unfold numBands; omega
  have hlt_ts : i / 32 < terminalSize := by unfold terminalSize numBands at *; omega
  rw [interleaved2L, short_read2L (b := 9) (n := terminalSize) (by omega) (by unfold terminalSize; omega) _ _ _ _ hlt_ts]
  unfold woven2L highE
  apply congrArg (laneProduct b.alphas (BEEP.laneBits 5 (i % 32)) * ·)
  by_cases hsz : i / 32 < poly.size
  · have hext : (poly.extract 0 numBands)[i / 32]! = poly[i / 32]! := by
      have hsz' : i / 32 < (poly.extract 0 numBands).size := by simp [Array.size_extract]; omega
      rw [getElem!_pos (poly.extract 0 numBands) (i / 32) hsz',
        getElem!_pos poly (i / 32) hsz, Array.getElem_extract]
      simp
    rw [hext]
  · have hsz' : ¬ i / 32 < (poly.extract 0 numBands).size := by simp [Array.size_extract]; omega
    rw [getElem!_neg (poly.extract 0 numBands) (i / 32) hsz', getElem!_neg poly (i / 32) hsz]

private theorem laneBits5_at (r : Nat) :
    BEEP.laneBits 5 r 0 = decide (r % 2 = 1) ∧
    BEEP.laneBits 5 r 1 = decide (r / 2 % 2 = 1) ∧
    BEEP.laneBits 5 r 2 = decide (r / 2 / 2 % 2 = 1) ∧
    BEEP.laneBits 5 r 3 = decide (r / 2 / 2 / 2 % 2 = 1) ∧
    BEEP.laneBits 5 r 4 = decide (r / 2 / 2 / 2 / 2 % 2 = 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem laneBits5_testBit (r : Nat) (_hr : r < 32) (i : Fin 5) :
    BEEP.laneBits 5 r i = r.testBit i.val := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := laneBits5_at r
  fin_cases i <;> dsimp only
  · rw [show (⟨0, by decide⟩ : Fin 5) = 0 from rfl, c0, Nat.testBit_eq_decide_div_mod_eq]; simp
  · rw [show (⟨1, by decide⟩ : Fin 5) = 1 from rfl, c1, Nat.testBit_eq_decide_div_mod_eq]
  · rw [show (⟨2, by decide⟩ : Fin 5) = 2 from rfl, c2, Nat.testBit_eq_decide_div_mod_eq]
    simp only [Nat.div_div_eq_div_mul]
  · rw [show (⟨3, by decide⟩ : Fin 5) = 3 from rfl, c3, Nat.testBit_eq_decide_div_mod_eq]
    simp only [Nat.div_div_eq_div_mul]
  · rw [show (⟨4, by decide⟩ : Fin 5) = 4 from rfl, c4, Nat.testBit_eq_decide_div_mod_eq]
    simp only [Nat.div_div_eq_div_mul]

private theorem kernel_append (xs ys : List FE2) (n : Nat) :
    kernel (xs ++ ys) n = kernel xs n * kernel ys (n / 2 ^ xs.length) := by
  induction xs generalizing n with
  | nil => simp [kernel_empty]
  | cons a xs ih =>
    rw [List.cons_append, kernel_cons, kernel_cons, ih, List.length_cons, pow_succ',
      ← Nat.div_div_eq_div_mul, mul_assoc]

private theorem kernel5_eq_laneProduct (b : Block2L) (n : Nat) :
    kernel b.alphas n = laneProduct b.alphas (BEEP.laneBits 5 (n % 32)) := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := laneBits5_at (n % 32)
  have h0 : n % 2 = 1 ↔ (n % 32) % 2 = 1 := by omega
  have h1 : (n / 2) % 2 = 1 ↔ (n % 32) / 2 % 2 = 1 := by omega
  have h2 : (n / 2 / 2) % 2 = 1 ↔ (n % 32) / 2 / 2 % 2 = 1 := by omega
  have h3 : (n / 2 / 2 / 2) % 2 = 1 ↔ (n % 32) / 2 / 2 / 2 % 2 = 1 := by omega
  have h4 : (n / 2 / 2 / 2 / 2) % 2 = 1 ↔ (n % 32) / 2 / 2 / 2 / 2 % 2 = 1 := by omega
  simp only [Block2L.alphas, kernel_cons, kernel_empty, mul_one,
    laneProduct, Fin.prod_univ_five, CharTwo.sub_eq_add,
    c0, c1, c2, c3, c4, decide_eq_true_eq, h0, h1, h2, h3, h4]
  simp only [List.getD, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, mul_assoc]

theorem laneProduct_eq_kernel5 (ws : List FE2) (r : Nat) (hr : r < 32) :
    laneProduct ws (BEEP.laneBits 5 r) =
      ∏ i : Fin 5, if r.testBit i.val then (ws.getD i.val 0).toE2 else 1 + (ws.getD i.val 0).toE2 := by
  unfold laneProduct
  refine prod_congr rfl fun i _ => ?_
  rw [laneBits5_testBit r hr i, CharTwo.sub_eq_add]

theorem kernel10_split (a b : Block2L) (idx : Nat) (_hidx : idx < totalSlots) :
    kernel (a.alphas ++ b.alphas) idx =
      laneProduct a.alphas (BEEP.laneBits 5 (idx % 32)) *
      laneProduct b.alphas (BEEP.laneBits 5 ((idx / 32) % 32)) := by
  rw [kernel_append, show (2 : Nat) ^ a.alphas.length = 32 by simp [Block2L.alphas],
    kernel5_eq_laneProduct a idx, kernel5_eq_laneProduct b (idx / 32)]

theorem project2LSpec_eq (cl : FClaim) (eq : Equation) (a b : Block2L)
    (ha : eq.alphas.toList = a.alphas ++ b.alphas) :
    project2LSpec cl eq = projected2L a (initialWeight2L cl eq.lambda.toE2) (baseView2L b eq.poly) := by
  rw [projected2L_expand, initialWeight2L, front2L_apply]
  unfold project2LSpec
  refine Fintype.sum_congr _ _ fun idx => ?_
  by_cases hu : usedSlot idx.val
  · rw [ite_eq_left hu, interleaved2L, baseView2L]
    have hlt : idx.val / 32 < 11168 := by have := idx.isLt; unfold totalSlots at this; omega
    rw [short_read2L (b := 14) (n := 11168) (by omega) (by omega) _ _ _ _ hlt]
    rw [ha, kernel10_split a b idx.val idx.isLt, woven2L, highE]
    have hdiv : (idx.val / 32) / 32 = idx.val / 1024 := by omega
    have hget : eq.poly.getD (idx.val / 1024) 0 = eq.poly[idx.val / 1024]! := by
      by_cases h : idx.val / 1024 < eq.poly.size
      · simp [Array.getD, h]
      · simp [Array.getD, h]; rfl
    rw [hdiv, hget, mul_assoc]
  · rw [ite_eq_right hu]
    have hzero : ∀ k : Fin 4, column2L (dualWord2L cl) idx k = 0 := by
      intro k; unfold column2L dualWord2L
      exact sum_eq_zero fun u _ => by simp [hu]
    simp [hzero]

private theorem scaleTerms2L_zero (fs alphas : Array FE2) (skip : Nat) (s : FE2) :
    scaleTerms2L fs alphas skip 0 s = s := rfl

private theorem scaleTerms2L_succ (fs alphas : Array FE2) (skip k : Nat) (s : FE2) :
    scaleTerms2L fs alphas skip (k + 1) s =
      scaleTerms2L fs alphas skip k s * (1 + alphas[10 - skip + k]! + alphas[10 - skip + k]! * fs[k]!) := rfl

private theorem termFinal2L_loop (z u : FE2) (a b : Block2L) (alphas poly : Array FE2)
    (ha : alphas.toList = a.alphas ++ b.alphas) :
    (termFinal2L ⟨z, u, 5⟩ alphas poly).toE2 =
      u.toE2 * (∏ i : Fin 5, (1 + (b i).toE2 + (b i).toE2 * factorVal z.toE2 i.val)) *
      (evaluate9 (factors z) 5 poly).toE2 := by
  have ha_get (i : Nat) (hi : i < 5) : alphas[5 + i]! = b ⟨i, hi⟩ := by
    have hsz : alphas.size = 10 := by
      have := congrArg List.length ha; simp [Block2L.alphas] at this; exact this
    have hmem : alphas[5 + i]! = alphas.toList[5 + i]! := by
      rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by rw [Array.length_toList]; omega)]; rfl
    rw [hmem, ha]
    have hi5 : i < 5 := hi
    interval_cases i <;> simp [Block2L.alphas]
  have hsc : (scaleTerms2L (factors z) alphas 5 5 u).toE2 =
      u.toE2 * ∏ i : Fin 5, (1 + (b i).toE2 + (b i).toE2 * factorVal z.toE2 i.val) := by
    have h5 : (10 - 5 : Nat) = 5 := rfl
    have hv3 : (3 : Fin 5).val = 3 := rfl
    have hv4 : (4 : Fin 5).val = 4 := rfl
    have hf0 : (⟨0, by decide⟩ : Fin 5) = 0 := rfl
    have hf1 : (⟨1, by decide⟩ : Fin 5) = 1 := rfl
    have hf2 : (⟨2, by decide⟩ : Fin 5) = 2 := rfl
    have hf3 : (⟨3, by decide⟩ : Fin 5) = 3 := rfl
    have hf4 : (⟨4, by decide⟩ : Fin 5) = 4 := rfl
    rw [scaleTerms2L_succ, scaleTerms2L_succ, scaleTerms2L_succ, scaleTerms2L_succ,
      scaleTerms2L_succ, scaleTerms2L_zero]
    simp only [h5, ha_get 0 (by decide), ha_get 1 (by decide), ha_get 2 (by decide),
      ha_get 3 (by decide), ha_get 4 (by decide), hf0, hf1, hf2, hf3, hf4,
      FE2.fe2_mul_eq, FE2.toE2_add, FE2.toE2_one,
      factors_spec z 0 (by decide), factors_spec z 1 (by decide),
      factors_spec z 2 (by decide), factors_spec z 3 (by decide),
      factors_spec z 4 (by decide), Fin.prod_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4]
    simp only [mul_assoc]
  rw [termFinal2L, FE2.fe2_mul_eq, hsc]

private theorem termFinal2L_prod5 (z : FE2) (b : Block2L) :
    (∏ i : Fin 5, (1 + (b i).toE2 + (b i).toE2 * factorVal z.toE2 i.val)) =
      ∑ r ∈ range 32, laneProduct b.alphas (BEEP.laneBits 5 r) * atom z.toE2 r := by
  let c : Nat → E2 := fun i => (b.alphas.getD i 0).toE2
  have hstep (n : Nat) :
      (∏ i : Fin n, (1 + c i.val + c i.val * factorVal z.toE2 i.val)) =
      ∑ r ∈ range (2^n), (∏ i : Fin n,
        if r.testBit i.val then c i.val * factorVal z.toE2 i.val else 1 + c i.val) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ', two_mul, sum_range_add]
      have hlo : ∑ r ∈ range (2^n), (∏ i : Fin (n + 1),
            if r.testBit i.val then c i.val * factorVal z.toE2 i.val else 1 + c i.val) =
          (1 + c n) * ∑ r ∈ range (2^n), (∏ i : Fin n,
            if r.testBit i.val then c i.val * factorVal z.toE2 i.val else 1 + c i.val) := by
        rw [mul_sum]
        refine sum_congr rfl fun r hr => ?_
        have hr' := mem_range.mp hr
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [Nat.testBit_eq_false_of_lt hr', ite_eq_right Bool.false_ne_true, mul_comm]
      have hhi : ∑ r ∈ range (2^n), (∏ i : Fin (n + 1),
            if (2^n + r).testBit i.val then c i.val * factorVal z.toE2 i.val else 1 + c i.val) =
          (c n * factorVal z.toE2 n) * ∑ r ∈ range (2^n), (∏ i : Fin n,
            if r.testBit i.val then c i.val * factorVal z.toE2 i.val else 1 + c i.val) := by
        rw [mul_sum]
        refine sum_congr rfl fun r hr => ?_
        have hr' := mem_range.mp hr
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [testBit_add_pow2_self hr', ite_eq_left rfl, mul_comm]
        apply congrArg ((c n * factorVal z.toE2 n) * ·)
        refine prod_congr rfl fun i _ => ?_
        rw [Nat.add_comm, testBit_add_pow2_lt i.isLt]
      rw [hlo, hhi, ← add_mul, mul_comm]
  have hcb : (∏ i : Fin 5, (1 + (b i).toE2 + (b i).toE2 * factorVal z.toE2 i.val)) =
      ∏ i : Fin 5, (1 + c i.val + c i.val * factorVal z.toE2 i.val) := by
    refine prod_congr rfl fun i _ => ?_
    have hget : c i.val = (b i).toE2 := by fin_cases i <;> rfl
    rw [hget]
  rw [hcb, hstep 5]
  refine sum_congr rfl fun r hr => ?_
  have hr' := mem_range.mp hr
  rw [laneProduct_eq_kernel5 b.alphas r hr']
  have ha5 : atom z.toE2 r = ∏ i : Fin 5, if r.testBit i.val then factorVal z.toE2 i.val else 1 := by
    simpa only [Nat.pow_zero, Nat.mul_one, Nat.zero_add] using atom_mul_pow2 z.toE2 0 5 r (by decide) hr'
  rw [ha5, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases r.testBit i.val <;> simp [c]

private theorem atom_32_add (z : E2) (j r : Nat) (hj : j < 512) (hr : r < 32) :
    atom z (32 * j + r) = atom z r * atom z (j * 2^5) := by
  have h1 := atom_mul_pow2 z 5 9 j (by decide) hj
  have h2 := atom_mul_pow2 z 0 5 r (by decide) hr
  have h3 := atom_mul_pow2 z 0 14 (32 * j + r) (by decide) (by omega)
  simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_add] at h2 h3
  rw [h1, h2, h3,
    Fin.prod_univ_eq_prod_range (fun x => if (32 * j + r).testBit x then factorVal z x else 1) 14,
    Fin.prod_univ_eq_prod_range (fun x => if r.testBit x then factorVal z x else 1) 5,
    Fin.prod_univ_eq_prod_range (fun b => if j.testBit b then factorVal z (5 + b) else 1) 9,
    show (14 : Nat) = 5 + 9 by decide, Finset.prod_range_add]
  refine congrArg₂ (· * ·) (prod_congr rfl fun k hk => ?_) (prod_congr rfl fun k hk => ?_)
  · have hk' := mem_range.mp hk
    have htb : (32 * j + r).testBit k = r.testBit k := by
      have := Nat.testBit_mod_two_pow (32 * j + r) 5 k
      rw [show (32 * j + r) % 2^5 = r by omega] at this
      simpa [hk'] using this.symm
    rw [htb]
  · have htb : (32 * j + r).testBit (5 + k) = j.testBit k := by
      rw [Nat.add_comm 5 k, ← Nat.testBit_div_two_pow, show (32 * j + r) / 2^5 = j by omega]
    rw [htb]

private theorem sum_range_comm {M : Type} [AddCommMonoid M] (a b : Nat) (f : Nat → Nat → M) :
    (∑ i ∈ range a, ∑ j ∈ range b, f i j) = ∑ j ∈ range b, ∑ i ∈ range a, f i j :=
  Finset.sum_comm

private theorem sum_range_mul_sum {R : Type} [Semiring R] (a b : Nat) (f g : Nat → R) :
    (∑ i ∈ range a, f i) * (∑ j ∈ range b, g j) = ∑ i ∈ range a, ∑ j ∈ range b, f i * g j :=
  Finset.sum_mul_sum (range a) (range b) f g

theorem termFinal2L_spec (z u : FE2) (a b : Block2L) (alphas poly : Array FE2)
    (ha : alphas.toList = a.alphas ++ b.alphas) (hp : poly.size = numBands) :
    (termFinal2L ⟨z, u, 5⟩ alphas poly).toE2 = u.toE2 * (baseView2L b poly).eval z.toE2 := by
  rw [termFinal2L_loop z u a b alphas poly ha,
    evaluate9_spec z 5 (by decide) poly (by unfold numBands at hp; omega),
    hp, baseView2L, message_at, termFinal2L_prod5 z b, mul_assoc]
  apply congrArg (u.toE2 * ·)
  rw [sum_range_mul_sum 32 numBands, show (11168 : Nat) = 32 * numBands by decide]
  have hsplit : ∀ m : Nat, ∑ i ∈ range (32 * m), woven2L b.alphas (highE poly) i * atom z.toE2 i =
      ∑ j ∈ range m, ∑ r ∈ range 32,
        woven2L b.alphas (highE poly) (32 * j + r) * atom z.toE2 (32 * j + r) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, sum_range_add, ih, ← sum_range_succ]
  rw [hsplit numBands, sum_range_comm numBands 32]
  refine sum_range_congr 32 fun r hr' => sum_range_congr numBands fun j hj' => ?_
  have hmod : (32 * j + r) % 32 = r := by omega
  have hdiv : (32 * j + r) / 32 = j := by omega
  rw [woven2L, hmod, hdiv, highE, atom_32_add z.toE2 j r (by unfold numBands at hj'; omega) hr']
  ring

def finalSum2L (alphas poly : Array FE2) (terms : Array Term) : E2 :=
  (terms.toList.map fun t => (termFinal2L t alphas poly).toE2).sum

theorem short_sum_read2L (r : FE2) (tail : Array FE2) (ss : List Sample)
    (st : FE2 × Array Term × FE2) (a b : Block2L) (alphas poly : Array FE2)
    (ha : alphas.toList = a.alphas ++ b.alphas) (hp : poly.size = numBands) :
    finalSum2L alphas poly (ss.foldl (mixStep2L r tail) st).2.1 =
      finalSum2L alphas poly st.2.1 +
        st.2.2.toE2 * (batchPoly (fun s => (baseView2L b poly).eval s.z.toE2) ss).eval r.toE2 := by
  induction ss generalizing st with
  | nil => simp [batchPoly]
  | cons s ss ih =>
    rw [List.foldl_cons, ih]
    simp only [mixStep2L, finalSum2L, Array.toList_push, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_singleton, termFinal2L_spec _ _ a b alphas poly ha hp,
      FE2.fe2_mul_eq, batchPoly, eval_add, eval_C, eval_mul, eval_X]
    ring

theorem equation2L_required (s : PartialOpening2L) (lambda : FE2) (cs : Array (FE2 × FE2))
    (y : FE2) (poly : Array FE2) :
    (equation2L s lambda cs y poly).required.toE2 =
      y.toE2 + finalSum2L (s.alphas ++ cs.map Prod.fst) (poly.extract 0 numBands) s.terms := by
  simp only [equation2L, finalSum2L]
  have hfold : ∀ (l : List Term) (acc : FE2),
      (l.foldl (fun t term => t + termFinal2L term (s.alphas ++ cs.map Prod.fst) (poly.extract 0 numBands)) acc).toE2 =
      acc.toE2 + (l.map fun t => (termFinal2L t (s.alphas ++ cs.map Prod.fst) (poly.extract 0 numBands)).toE2).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      rw [List.foldl_cons, ih, FE2.toE2_add, List.map_cons, List.sum_cons, add_assoc]
  rw [← Array.foldl_toList]
  exact hfold s.terms.toList y

theorem terminal_projection2L (W : Tup E2 5 →ₗ[E2] E2) (a b : Block2L) (r t : FE2)
    (tail : Array FE2) (xs : List Sample) (alphas poly : Array FE2)
    (ha : alphas.toList = a.alphas ++ b.alphas) (hp : numBands ≤ poly.size) :
    projected2L b (transmit2L a W r xs) (Basis.message terminalSize (highE poly)) =
      projected2L a W (baseView2L b (poly.extract 0 numBands)) +
        finalSum2L alphas (poly.extract 0 numBands) (mix2L r tail t #[] xs).2.1 := by
  have hsz : (poly.extract 0 numBands).size = numBands := by
    simp [Array.size_extract]; omega
  rw [projected2L_expand, transmit2L, transfer2L_eval, base_short2L,
    batchWith, eval_add, eval_C, eval_mul, eval_X, mix2L,
    short_sum_read2L r tail xs _ a b alphas (poly.extract 0 numBands) ha hsz]
  simp [finalSum2L]

end
end Packed674.S2.Terminal2L
