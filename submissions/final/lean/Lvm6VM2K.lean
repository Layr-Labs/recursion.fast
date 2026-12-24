-- New for lvm6 (MUL2): the `E2` products of V's Keccak reductions (the GKR layers, the input ends, the sponge link)
-- and of the tree, sponge and commitment phases' point claims on MUL's `m2B`. Each twin is its original with the hot
-- products as `m2B`; each `_eq` is unconditional.
import PackedBundle0214Part1
import Lvm6VMulB
import LvmE2VRingA

/-!
# MUL2: the Keccak reductions on `m2B`

The tree and sponge phases spend most of their `E2` products in a few generic kernels (`corrAF`, `weightedCF`,
`weightedRefF`, `eqKernelAF`, `outerUGF`, `eqAtF`, `treeFast`, `spFast`, the link's shift sum). At `F = FE2` each `*`
there is `FE2.mul`: four out-of-line `FK.mul` (the fourth is `x·p₁`). `m2B` (`Lvm6VMulB`) is the same product with
six `bmul64`, seven bit reversals and two reductions (`m2B_mul : m2B a b = a * b`).

* kernels: `eqKernelAFB`, `eqAtFB`, `corrAFB`, `weightedCFB`, `weightedRefFB`, `outerUGFB`, `treeFastB`,
  `spFastB`, `eqSpHB`, `contShiftHB`, `polyEvalFB`, `fSumcheckB`, `laneWAB`, each with `_eq` (its original at
  `FE2`);
* the chain to the phases, each the original with its callees replaced: `WRep.dotB`, `fLayerTailB`, `fLayerB`,
  `fLayersB`, `firstWArrB`, `fFirstB`, `midWtFB`, `fKHead6B`, `WRep.arrB`, `toKFB`, `treeSumFB`, `spSumFB`,
  `fTreeEnd6B`, `fSpongeEnd6B`, `fTreeProgB`, `fTreeProgS6B`, `fSpongeCore6B`, `fSpCaller6B`, `fKsLinkB`;
* the phases' claims: `eqPtFB` (one product a coordinate: `r t + (1 + r)(1 + t) = 1 + r + t` in characteristic two,
  `eqPt_term`), `pcFB`, `laneSFB`, `cmBaseFB`, `cmTabFB`, `cMFB`, `treePhFB`, `spSFB`; the commitment phase over
  `pcFB`, **`fCommit6B`** (`= fCommit6`);
* **`fSpongePhase6B`** (`= fSpongePhase6H`) and **`fTreeProgS6B`** (`= fTreeProgS6`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)
open Finset

/-- **`m2B` is the product of `FE2`.** -/
theorem m2B_mul (a b : FE2) : m2B a b = a * b := (m2B_eq a b).trans (Lvm.Typed.KT.m2_eq a b)

/-- Unboxed countdown loop for `∑ i ∈ Finset.range n, f i` in `FE2` (avoids `Finset`/`Multiset` boxing). -/
@[specialize] def sumRangeGo (f : ℕ → FE2) : ℕ → FE2 → FE2
  | 0, acc => acc
  | n + 1, acc => sumRangeGo f n (acc + f n)

theorem sumRangeGo_eq (f : ℕ → FE2) : ∀ n acc,
    sumRangeGo f n acc = acc + ∑ i ∈ Finset.range n, f i
  | 0, acc => by simp [sumRangeGo]
  | n + 1, acc => by
    rw [sumRangeGo, sumRangeGo_eq f n (acc + f n), Finset.sum_range_succ, add_assoc, add_comm (f n)]

@[inline] def sumRangeFE2 (n : ℕ) (f : ℕ → FE2) : FE2 := sumRangeGo f n 0

theorem sumRangeFE2_eq (n : ℕ) (f : ℕ → FE2) : sumRangeFE2 n f = ∑ i ∈ Finset.range n, f i := by
  rw [sumRangeFE2, sumRangeGo_eq, zero_add]

/-! ## Kernels -/

/-- `eqKernelAF` on `m2B` with pre-reversed `r`, `USize` loop, and preallocated output arrays. -/
@[inline] private def mulKPre (v : FE2) (rr ri rrr rri rmx rrmx : UInt64) : FE2 :=
  let vr := v.re.val; let vi := v.im.val
  let rvr := rev64 vr; let rvi := rev64 vi
  let l0 := bmul64 vr rr
  let l1 := bmul64 vi ri
  let lm := bmul64 (vr ^^^ vi) rmx
  let h0 := bmul64 rvr rrr
  let h1 := bmul64 rvi rri
  let hm := bmul64 (rvr ^^^ rvi) rrmx
  let rl := l0 ^^^ l1
  let rh := rev64 (h0 ^^^ h1) >>> 1
  let p1h := rev64 h1 >>> 1
  let mh := rev64 (hm ^^^ h0 ^^^ h1) >>> 1
  ⟨⟨FK.reduce rl rh⟩,
    ⟨FK.reduce (lm ^^^ rl ^^^ (l1 <<< 1)) (mh ^^^ ((p1h <<< 1) ||| (l1 >>> 63)))⟩⟩

private theorem mulKPre_eq (v r : FE2) :
    mulKPre v r.re.val r.im.val (rev64 r.re.val) (rev64 r.im.val)
      (r.re.val ^^^ r.im.val) (rev64 r.re.val ^^^ rev64 r.im.val) = m2B v r := rfl

private theorem m2k_usize_toNat_ofNat_lt (n : ℕ) (h : n < 4294967296) : (USize.ofNat n).toNat = n := by
  have hs : (4294967296 : ℕ) ≤ USize.size := USize.le_size
  exact @USize.toNat_ofNat_of_lt n (Nat.lt_of_lt_of_le h hs)

private theorem m2k_usize_toNat_one : (1 : USize).toNat = 1 :=
  m2k_usize_toNat_ofNat_lt 1 (by decide)

private def eqKerStepUGo (out : @& Array FE2) (rr ri rrr rri rmx rrmx : UInt64)
    (i rem : USize) (hi : i.toNat + rem.toNat ≤ out.size) (hO32 : out.size < 1073741824)
    (lo hiArr : Array FE2) : Array FE2 :=
  if h0 : rem == 0 then lo ++ hiArr
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0 (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hsz : (4294967296 : ℕ) ≤ USize.size := USize.le_size
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, m2k_usize_toNat_one, Nat.mod_eq_of_lt (by change i.toNat + 1 < USize.size; omega)]
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := by
      have hlt : rem.toNat < 2 ^ System.Platform.numBits := USize.toNat_lt_size rem
      rw [USize.toNat_sub, m2k_usize_toNat_one,
        show 2 ^ System.Platform.numBits - 1 + rem.toNat = (rem.toNat - 1) + 2 ^ System.Platform.numBits by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    let v := out.uget i (by omega)
    let t := mulKPre v rr ri rrr rri rmx rrmx
    eqKerStepUGo out rr ri rrr rri rmx rrmx (i + 1) (rem - 1) (by omega) hO32
      (lo.push (v + t)) (hiArr.push t)
termination_by rem.toNat

private theorem eqKerStepUGo_eq (out : Array FE2) (r : FE2) (hO32 : out.size < 1073741824) :
    ∀ (d : ℕ) (i rem : USize) (hi : i.toNat + rem.toNat = out.size) (lo hiArr : Array FE2),
      rem.toNat = d →
      (eqKerStepUGo out r.re.val r.im.val (rev64 r.re.val) (rev64 r.im.val)
        (r.re.val ^^^ r.im.val) (rev64 r.re.val ^^^ rev64 r.im.val) i rem (le_of_eq hi) hO32 lo hiArr).toList =
        (lo.toList ++ ((out.toList.drop i.toNat).map (fun v => v * (1 + r)))) ++
          (hiArr.toList ++ ((out.toList.drop i.toNat).map (fun v => v * r)))
  | 0, i, rem, hi, lo, hiArr, hd => by
    have hrz : rem.toNat = 0 := hd
    have h0 : (rem == 0) = true := beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [hrz, USize.toNat_zero]))
    rw [eqKerStepUGo, dite_eq_left h0, Array.toList_append]
    have hi_end : i.toNat = out.size := by omega
    rw [hi_end, List.drop_eq_nil_of_le (by simp)]; simp
  | d + 1, i, rem, hi, lo, hiArr, hd => by
    have hrem1 : 1 ≤ rem.toNat := by omega
    have h0 : (rem == 0) = false := beq_false_of_ne (fun h => by
      have := congrArg USize.toNat h; rw [USize.toNat_zero] at this; omega)
    have hsz : (4294967296 : ℕ) ≤ USize.size := USize.le_size
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, m2k_usize_toNat_one, Nat.mod_eq_of_lt (by change i.toNat + 1 < USize.size; omega)]
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := by
      have hlt : rem.toNat < 2 ^ System.Platform.numBits := USize.toNat_lt_size rem
      rw [USize.toNat_sub, m2k_usize_toNat_one,
        show 2 ^ System.Platform.numBits - 1 + rem.toNat = (rem.toNat - 1) + 2 ^ System.Platform.numBits by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [eqKerStepUGo, dite_eq_right (by simp [h0])]
    dsimp only [Array.uget]
    rw [eqKerStepUGo_eq out r hO32 d (i + 1) (rem - 1) (by omega) _ _ (by omega)]
    have hil : i.toNat < out.size := by omega
    have hdrop : out.toList.drop i.toNat = out[i.toNat] :: out.toList.drop (i.toNat + 1) := by
      rw [← Array.getElem_toList (xs := out) (i := i.toNat) hil]
      exact List.drop_eq_getElem_cons (by simpa using hil)
    have hvr : out[i.toNat] + mulKPre out[i.toNat] r.re.val r.im.val (rev64 r.re.val) (rev64 r.im.val)
        (r.re.val ^^^ r.im.val) (rev64 r.re.val ^^^ rev64 r.im.val) = out[i.toNat] * (1 + r) := by
      rw [mulKPre_eq, m2B_mul, mul_add, mul_one]
    have hvr2 : mulKPre out[i.toNat] r.re.val r.im.val (rev64 r.re.val) (rev64 r.im.val)
        (r.re.val ^^^ r.im.val) (rev64 r.re.val ^^^ rev64 r.im.val) = out[i.toNat] * r := by
      rw [mulKPre_eq, m2B_mul]
    rw [hdrop, List.map_cons, List.map_cons, hvr, hvr2, hi1]
    simp [Array.toList_push, List.append_assoc]

private def eqKerStepB (out : Array FE2) (r : FE2) : Array FE2 :=
  if h32 : out.size < 1073741824 then
    let rr := r.re.val; let ri := r.im.val
    let rrr := rev64 rr; let rri := rev64 ri
    have hrem : (0 : USize).toNat + (USize.ofNat out.size).toNat ≤ out.size := by
      rw [USize.toNat_zero, m2k_usize_toNat_ofNat_lt out.size (by omega), Nat.zero_add]
    eqKerStepUGo out rr ri rrr rri (rr ^^^ ri) (rrr ^^^ rri) 0 (USize.ofNat out.size) hrem h32
      (Array.mkEmpty (2 * out.size)) (Array.mkEmpty out.size)
  else
    out.map (fun v => m2B v (1 + r)) ++ out.map (fun v => m2B v r)

private theorem eqKerStepB_eq (out : Array FE2) (r : FE2) :
    eqKerStepB out r = out.map (fun v => v * (1 + r)) ++ out.map (fun v => v * r) := by
  apply Array.ext'
  unfold eqKerStepB
  split
  · rename_i h32
    have heq : (0 : USize).toNat + (USize.ofNat out.size).toNat = out.size := by
      rw [USize.toNat_zero, m2k_usize_toNat_ofNat_lt out.size (by omega), Nat.zero_add]
    rw [eqKerStepUGo_eq out r h32 (USize.ofNat out.size).toNat 0 (USize.ofNat out.size) heq _ _ rfl]
    simp [Array.mkEmpty_eq, USize.toNat_zero]
  · simp [m2B_mul]

/-- `eqKernelAF` on `m2B`. -/
def eqKernelAFB (point : List FE2) : Array FE2 :=
  point.foldl eqKerStepB #[1]

theorem eqKernelAFB_eq (point : List FE2) : eqKernelAFB point = eqKernelAF point := by
  have h : eqKerStepB = fun out r => out.map (fun v => v * (1 + r)) ++ out.map (fun v => v * r) :=
    funext fun out => funext fun r => eqKerStepB_eq out r
  unfold eqKernelAFB eqKernelAF
  rw [h]

private def eqAtFBGo : List FE2 → ℕ → FE2 → FE2
  | [], _, acc => acc
  | r :: rs, w, acc => eqAtFBGo rs (w >>> 1) (m2B acc (if w &&& 1 == 1 then r else 1 + r))

private theorem eqAtFBGo_eq : ∀ (ρ : List FE2) (w : ℕ) (acc : FE2),
    eqAtFBGo ρ w acc = acc * eqAtF ρ w
  | [], _, acc => by simp [eqAtFBGo, Lvm.E2V.eqAtF]
  | r :: rs, w, acc => by
    rw [eqAtFBGo, eqAtFBGo_eq rs, Lvm.E2V.eqAtF, m2B_mul]
    have hbit : ((w &&& 1 == 1) = true) ↔ (w % 2 = 1) := by
      rw [beq_iff_eq, Nat.and_one_is_mod]
    have hdiv : w >>> 1 = w / 2 := Nat.shiftRight_eq_div_pow w 1
    rw [hdiv]
    by_cases hw : w % 2 = 1
    · have ht : (w &&& 1 == 1) = true := hbit.mpr hw
      simp only [ht, ↓reduceIte, hw, mul_assoc, mul_comm (if w % 2 = 1 then r else 1 + r)]
    · have hf : (w &&& 1 == 1) = false := Bool.eq_false_iff.mpr (fun h => hw (hbit.mp h))
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hw, mul_assoc]

/-- `eqAtF` on `m2B`, tail-recursive without `Nat.div`/`Nat.mod`. -/
def eqAtFB : List FE2 → ℕ → FE2
  | [], _ => 1
  | r :: rs, w => eqAtFBGo rs (w >>> 1) (if w &&& 1 == 1 then r else 1 + r)

theorem eqAtFB_eq : ∀ (ρ : List FE2) (w : ℕ), eqAtFB ρ w = eqAtF ρ w
  | [], _ => rfl
  | r :: rs, w => by
    rw [eqAtFB, eqAtFBGo_eq rs, Lvm.E2V.eqAtF]
    have hbit : ((w &&& 1 == 1) = true) ↔ (w % 2 = 1) := by
      rw [beq_iff_eq, Nat.and_one_is_mod]
    have hdiv : w >>> 1 = w / 2 := Nat.shiftRight_eq_div_pow w 1
    rw [hdiv]
    by_cases hw : w % 2 = 1
    · have ht : (w &&& 1 == 1) = true := hbit.mpr hw
      simp [ht, hw]
    · have hf : (w &&& 1 == 1) = false := Bool.eq_false_iff.mpr (fun h => hw (hbit.mp h))
      simp [hf, hw]

@[inline] private def corrStep (m01 m10 d : FE2) (bit0 : Bool) (v0 v1 : FE2) : FE2 × FE2 :=
  if bit0 then (m2B v0 d + m2B v1 m01, m2B v1 m10)
  else (m2B v0 m01, m2B v0 m10 + m2B v1 d)

/-- `corrAF` on `m2B`, unrolled over `0..5` without `Range.forIn'` or `Option` `getD`. -/
def corrAFB (t : Array (FE2 × FE2 × FE2)) (r : Nat) : FE2 :=
  if h6 : 6 ≤ t.size then
    let m := USize.ofNat (r &&& 63)
    let (m01_0, m10_0, d_0) := t[0]
    let (v0, v1) := corrStep m01_0 m10_0 d_0 ((m &&& 1) == 0) 1 0
    let (m01_1, m10_1, d_1) := t[1]
    let (v0, v1) := corrStep m01_1 m10_1 d_1 (((m >>> 1) &&& 1) == 0) v0 v1
    let (m01_2, m10_2, d_2) := t[2]
    let (v0, v1) := corrStep m01_2 m10_2 d_2 (((m >>> 2) &&& 1) == 0) v0 v1
    let (m01_3, m10_3, d_3) := t[3]
    let (v0, v1) := corrStep m01_3 m10_3 d_3 (((m >>> 3) &&& 1) == 0) v0 v1
    let (m01_4, m10_4, d_4) := t[4]
    let (v0, v1) := corrStep m01_4 m10_4 d_4 (((m >>> 4) &&& 1) == 0) v0 v1
    let (m01_5, m10_5, d_5) := t[5]
    let (v0, v1) := corrStep m01_5 m10_5 d_5 (((m >>> 5) &&& 1) == 0) v0 v1
    v0 + v1
  else Id.run do
    let mut v0 : FE2 := 1
    let mut v1 : FE2 := 0
    for k in [:6] do
      let (m01, m10, d) := t.getD k (0, 0, 0)
      if (r >>> k) % 2 == 0 then
        (v0, v1) := (m2B v0 d + m2B v1 m01, m2B v1 m10)
      else
        (v0, v1) := (m2B v0 m01, m2B v0 m10 + m2B v1 d)
    return v0 + v1

private def corrStepSpec (t : Array (FE2 × FE2 × FE2)) (r k : ℕ) (st : FE2 × FE2) : FE2 × FE2 :=
  let (m01, m10, d) := t.getD k (0, 0, 0)
  if (r >>> k) % 2 == 0 then (st.1 * d + st.2 * m01, st.2 * m10)
  else (st.1 * m01, st.1 * m10 + st.2 * d)

private theorem corrStep_bit (t : Array (FE2 × FE2 × FE2)) (r k : ℕ) (kU : USize)
    (hkU : kU.toNat = k) (hk : k < 6) (h6 : 6 ≤ t.size)
    (v0 v1 : FE2) :
    corrStep t[k].1 t[k].2.1 t[k].2.2 (((USize.ofNat (r &&& 63) >>> kU) &&& 1) == 0) v0 v1 =
      corrStepSpec t r k (v0, v1) := by
  have hget : t.getD k (0, 0, 0) = t[k] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : k < t.size)]
  have hbit : (((USize.ofNat (r &&& 63) >>> kU) &&& 1) == 0) = ((r >>> k) % 2 == 0) := by
    have hlt64 : r &&& 63 < 64 := by
      rw [show (63 : ℕ) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt r (by decide)
    have hnb : 32 ≤ System.Platform.numBits := by
      have hs : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by simpa [USize.size] using USize.le_size
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hs
    have hLHS : ((USize.ofNat (r &&& 63) >>> kU) &&& 1).toNat = ((r &&& 63) >>> k) &&& 1 := by
      rw [USize.toNat_and, USize.toNat_shiftRight, m2k_usize_toNat_ofNat_lt (r &&& 63) (by omega),
        hkU, m2k_usize_toNat_one, Nat.mod_eq_of_lt (by omega)]
    have hmod : ((r &&& 63) >>> k) &&& 1 = (r >>> k) % 2 := by
      rw [Nat.and_one_is_mod, show (63 : ℕ) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have h2k : 2 * 2 ^ (5 - k) = 64 / 2 ^ k := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [show (r % 64) / 2 ^ k = (r / 2 ^ k) % (64 / 2 ^ k) by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> omega]
      rw [← h2k, Nat.mod_mul_right_mod]
    have h0 : (((USize.ofNat (r &&& 63) >>> kU) &&& 1) == 0) =
        (((USize.ofNat (r &&& 63) >>> kU) &&& 1).toNat == 0) := by
      by_cases hb : ((USize.ofNat (r &&& 63) >>> kU) &&& 1) = 0
      · rw [hb, USize.toNat_zero]; rfl
      · have hne : ((USize.ofNat (r &&& 63) >>> kU) &&& 1).toNat ≠ 0 :=
          fun h => hb (USize.toNat_inj.mp (by rw [h, USize.toNat_zero]))
        rw [beq_eq_false_iff_ne.mpr hb, beq_eq_false_iff_ne.mpr hne]
    rw [h0, hLHS, hmod]
  rw [corrStep, corrStepSpec, hget, hbit]
  simp only [m2B_mul]

theorem corrAFB_eq : corrAFB = corrAF := by
  funext t r
  unfold corrAFB corrAF
  split
  · rename_i h6
    dsimp only
    have hm0 : ((USize.ofNat (r &&& 63) &&& 1) == 0) =
        (((USize.ofNat (r &&& 63) >>> (0 : USize)) &&& 1) == 0) := by
      rw [USize.shiftRight_zero]
    rw [hm0]
    rw [corrStep_bit t r 0 0 USize.toNat_zero (by decide) h6,
      corrStep_bit t r 1 1 m2k_usize_toNat_one (by decide) h6,
      corrStep_bit t r 2 2 (m2k_usize_toNat_ofNat_lt 2 (by decide)) (by decide) h6,
      corrStep_bit t r 3 3 (m2k_usize_toNat_ofNat_lt 3 (by decide)) (by decide) h6,
      corrStep_bit t r 4 4 (m2k_usize_toNat_ofNat_lt 4 (by decide)) (by decide) h6,
      corrStep_bit t r 5 5 (m2k_usize_toNat_ofNat_lt 5 (by decide)) (by decide) h6]
    simp only [Id.run_bind, Id.run_pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    rw [show List.range' 0 [:6].size = [0, 1, 2, 3, 4, 5] by decide]
    simp only [List.forIn_cons, List.forIn_nil, ← apply_ite (ForInStep.yield (α := FE2 × FE2)),
      ← apply_ite (pure (f := Id)), bind_pure_comp, map_pure, pure_bind, Prod.mk.eta,
      corrStepSpec, Array.getD]
    rfl
  · simp only [m2B_mul]

-- A lane rotation uses six binary transitions. Share the forward states
-- of the first three bits and the transposed states of the last three
-- across all fifty calls in weightedCFB.
private def corrLeft (t : Array (FE2 × FE2 × FE2)) (r k : ℕ) (s : FE2 × FE2) :=
  let (a,b,d) := t.getD k (0,0,0)
  corrStep a b d ((r >>> k) % 2 == 0) s.1 s.2

private def corrRight (t : Array (FE2 × FE2 × FE2)) (r k : ℕ) (s : FE2 × FE2) :=
  let (a,b,d) := t.getD k (0,0,0)
  if (r >>> k) % 2 == 0 then (m2B d s.1, m2B a s.1 + m2B b s.2)
  else (m2B a s.1 + m2B b s.2, m2B d s.2)

private def corrPair (u v : FE2 × FE2) := m2B u.1 v.1 + m2B u.2 v.2

private theorem corrPair_right (t : Array (FE2 × FE2 × FE2)) (r k : ℕ) (u v : FE2 × FE2) :
    corrPair u (corrRight t r k v) = corrPair (corrLeft t r k u) v := by
  simp only [corrLeft, corrRight, corrStep, corrPair]
  split <;> simp only [m2B_mul] <;> ring

private def corrLow (t : Array (FE2 × FE2 × FE2)) (r : ℕ) :=
  corrLeft t r 2 (corrLeft t r 1 (corrLeft t r 0 (1,0)))

private def corrHigh (t : Array (FE2 × FE2 × FE2)) (r : ℕ) :=
  corrRight t r 3 (corrRight t r 4 (corrRight t r 5 (1,1)))

private def corrTable (t : Array (FE2 × FE2 × FE2)) : ℕ → FE2 :=
  let low := Array.ofFn (n := 8) fun i => corrLow t i.val
  let high := Array.ofFn (n := 8) fun i => corrHigh t (8*i.val)
  fun r => corrPair (low.getD (r%8) (0,0)) (high.getD (r/8%8) (0,0))

private theorem corrTable_eq (t : Array (FE2 × FE2 × FE2)) : corrTable t = corrAF t := by
  funext r
  have get (f : Fin 8 → FE2 × FE2) (i : ℕ) (hi : i < 8) :
      (Array.ofFn f).getD i (0,0) = f ⟨i,hi⟩ := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hi]), Array.getElem_ofFn]; rfl
  have low : corrLow t (r%8) = corrLow t r := by
    simp only [corrLow, corrLeft, Nat.shiftRight_eq_div_pow,
      show r%8/2^0%2 = r/2^0%2 by omega, show r%8/2^1%2 = r/2^1%2 by omega,
      show r%8/2^2%2 = r/2^2%2 by omega]
  have high : corrHigh t (8*(r/8%8)) = corrHigh t r := by
    simp only [corrHigh, corrRight, Nat.shiftRight_eq_div_pow,
      show 8*(r/8%8)/2^3%2 = r/2^3%2 by omega, show 8*(r/8%8)/2^4%2 = r/2^4%2 by omega,
      show 8*(r/8%8)/2^5%2 = r/2^5%2 by omega]
  unfold corrTable
  rw [get _ _ (by omega), get _ _ (by omega)]
  dsimp only
  rw [low, high, corrHigh, corrPair_right, corrPair_right, corrPair_right]
  unfold corrPair corrLow corrAF
  simp only [m2B_mul, mul_one, Id.run_bind, Id.run_pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [show List.range' 0 [:6].size = [0, 1, 2, 3, 4, 5] by decide]
  simp only [List.forIn_cons, List.forIn_nil, ← apply_ite (ForInStep.yield (α := FE2 × FE2)),
    ← apply_ite (pure (f := Id)), bind_pure_comp, map_pure, pure_bind, Prod.mk.eta,
    corrLeft, corrStep, m2B_mul, Array.getD]
  rfl

/-- `weightedCF` on `m2B`. -/
def weightedCFB (corr : Nat → FE2) (eqL laneW : Array FE2) : FE2 := Id.run do
  let S : Array FE2 := (Array.range 5).map fun c =>
    eqL.getD c 0 + eqL.getD (c + 5) 0 + eqL.getD (c + 10) 0 + eqL.getD (c + 15) 0 + eqL.getD (c + 20) 0
  let mut acc : FE2 := 0
  for l in [:25] do
    let x := l % 5
    let rl := rhoA.getD l 0
    acc := acc + m2B (laneW.getD (Lvm.keccakPi l) 0)
      (m2B (eqL.getD l 0 + S.getD ((x + 4) % 5) 0) (corr rl) + m2B (S.getD ((x + 1) % 5) 0) (corr ((rl + 1) % 64)))
  return acc

theorem weightedCFB_eq (corr : Nat → FE2) (eqL laneW : Array FE2) :
    weightedCFB corr eqL laneW = weightedCF corr eqL laneW := by
  simp only [weightedCFB, weightedCF, m2B_mul]

/-- `weightedRefF` on `m2B`. -/
def weightedRefFB (eqZ eqL : Array FE2) (w : List FE2) : FE2 :=
  let w := w.toArray
  sumF ((List.range 25).map fun l => m2B (eqL.getD l 0)
    (sumF ((List.range 64).map fun z => m2B (eqZ.getD z 0) (w.getD (64 * l + z) 0))))

theorem weightedRefFB_eq (eqZ eqL : Array FE2) (w : List FE2) :
    weightedRefFB eqZ eqL w = weightedRefF eqZ eqL w := by
  simp only [weightedRefFB, weightedRefF, m2B_mul]

/-- `outerUGF` on `m2B`. -/
def outerUGFB (A laneW : Array FE2) : List FE2 :=
  (List.range keccakBits).map fun j => m2B (A.getD (j % 64) 0) (laneW.getD (j / 64) 0)

theorem outerUGFB_eq (A laneW : Array FE2) : outerUGFB A laneW = outerUGF A laneW := by
  simp only [outerUGFB, outerUGF, m2B_mul]

/-- `treeFast` on `m2B` (zero-midstate `slots 0..7`). -/
def treeFastB (A B : FE2) (e w s : ℕ → FE2) : FE2 :=
  sumRangeFE2 8 fun o => m2B (e o)
    (m2B (A + if o < 4 then B else 0) (sumRangeFE2 64 fun z => m2B (shG w o z) (s z)))

theorem treeFastB_eq (A B : FE2) (e w s : ℕ → FE2) : treeFastB A B e w s = treeFast A B e w s := by
  simp only [treeFastB, treeFast, sumRangeFE2_eq, m2B_mul]

/-- `eqSpH` on `m2B`. -/
def eqSpHB (ρ : List FE2) (ok : Bool) (N : ℕ) (lo hi : Array FE2) (i : ℕ) : FE2 :=
  if ok && decide (i < N) then m2B (lo.getD (i % 64) 0) (hi.getD (i / 64) 0) else eqAtFB ρ i

theorem eqSpHB_eq (ρ : List FE2) (ok : Bool) (N : ℕ) (lo hi : Array FE2) (i : ℕ) :
    eqSpHB ρ ok N lo hi i = eqSpH ρ ok N lo hi i := by
  simp only [eqSpHB, eqSpH, m2B_mul, eqAtFB_eq]

/-- `contShiftH` on `m2B`. -/
def contShiftHB (rows : List ℕ) (ρ ρ' : List FE2) : FE2 :=
  let lo := eqKernelAFB (ρ.take 6)
  let hi := eqKernelAFB (ρ.drop 6)
  let lo' := eqKernelAFB (ρ'.take 6)
  let hi' := eqKernelAFB (ρ'.drop 6)
  let n := ρ.length
  let n' := ρ'.length
  let ok := decide (6 ≤ n)
  let ok' := decide (6 ≤ n')
  let N := 2 ^ n
  let N' := 2 ^ n'
  rows.foldl (fun acc i => acc + m2B (eqSpHB ρ ok N lo hi i) (eqSpHB ρ' ok' N' lo' hi' (i - 1))) 0

theorem contShiftHB_eq (rows : List ℕ) (ρ ρ' : List FE2) : contShiftHB rows ρ ρ' = contShiftH rows ρ ρ' := by
  simp only [contShiftHB, contShiftH, eqKernelAFB_eq, eqSpHB_eq, m2B_mul]

/-- `polyEvalF` on `m2B`. -/
def polyEvalFB (coefficients : List FE2) (point : FE2) : FE2 :=
  coefficients.foldr (fun c acc ↦ m2B acc point + c) 0

theorem polyEvalFB_eq : polyEvalFB = polyEvalF := by
  funext coefficients point
  simp only [polyEvalFB, polyEvalF, m2B_mul]

/-- `fSumcheck` over `polyEvalFB`. -/
def fSumcheckB (g : ℕ) (claim : FE2) (count : ℕ) : List (Option FE2) → VF (List FE2 × FE2)
  | [] => VF.pure ([], claim)
  | mode :: modes => VF.bind (fRoundPoly count claim mode) fun msg => VF.bind (fE2Sample g) fun c =>
      VF.bind (fSumcheckB g (polyEvalFB msg c) count modes) fun res => VF.pure (c :: res.1, res.2)

theorem fSumcheckB_eq (g count : ℕ) : ∀ (modes : List (Option FE2)) (claim : FE2),
    fSumcheckB g claim count modes = fSumcheck g claim count modes
  | [], _ => rfl
  | mode :: modes, claim => by
    simp only [fSumcheckB, fSumcheck, polyEvalFB_eq, fSumcheckB_eq g count modes]

/-- `laneWA` on `m2B`. -/
def laneWAB (eqL : Array FE2) (beta : FE2) : Array FE2 :=
  (Array.range 25).map fun l => eqL.getD l 0 + m2B beta (eqL.getD ((l % 5 + 4) % 5 + 5 * (l / 5)) 0 +
    m2B beta (eqL.getD ((l % 5 + 3) % 5 + 5 * (l / 5)) 0))

theorem laneWAB_eq (eqL : Array FE2) (beta : FE2) : laneWAB eqL beta = laneWA eqL beta := by
  simp only [laneWAB, laneWA, m2B_mul]

/-! ## The GKR layers -/

-- Allocate both arrays outside the callback passed to the lane loop.
private def weightedTable (t : Array (FE2 × FE2 × FE2)) (eqL laneW : Array FE2) : FE2 :=
  let low := Array.ofFn (n := 8) fun i => corrLow t i.val
  let high := Array.ofFn (n := 8) fun i => corrHigh t (8*i.val)
  weightedCFB (fun r => corrPair (low.getD (r%8) (0,0)) (high.getD (r/8%8) (0,0))) eqL laneW

private theorem weightedTable_eq (t : Array (FE2 × FE2 × FE2)) (eqL laneW : Array FE2) :
    weightedTable t eqL laneW = weightedCF (corrAF t) eqL laneW := by
  change weightedCFB (corrTable t) eqL laneW = _
  rw [corrTable_eq, weightedCFB_eq]

/-- `WRep.dot` on the kernels. -/
def WRep.dotB : WRep → List FE2 → Array FE2 → Array FE2 → FE2
  | .mat w, _, eqZ, eqL => weightedRefFB eqZ eqL w.toList
  | .tro pA _ ℓ _ _, q, _, eqL => weightedTable (corrTabF q pA) eqL ℓ

theorem WRep.dotB_eq : WRep.dotB = WRep.dot := by
  funext W q eqZ eqL
  cases W <;> simp only [WRep.dotB, WRep.dot, weightedRefFB_eq, weightedTable_eq]

/-- `fLayerTail` on `m2B` (`16:1` packed RMFE). -/
def fLayerTailB (c : LClaim) (s : FE2) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 3) fun t =>
  let k := sumF (instWeightsF s)
  VF.guard (decide (m2B (c.W.dotB (z6 lv.1) (eqKernelAFB (z6 lv.1)) (eqKernelAFB (lv.1.drop 6)))
      (m2B k (t.getD 0 0) + m2B (k + t.getD 1 0) (t.getD 2 0)) = lv.2)) <|
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure ⟨t.getD 0 0 + m2B beta (t.getD 1 0 + m2B beta (t.getD 2 0)), instWeightsF s, point,
    .tro (z6 lv.1) (eqKernelAFB (z6 lv.1)) (laneWAB (eqKernelAFB (lv.1.drop 6)) beta) (z6_length _)
      (eqKernelAFB_eq _)⟩

theorem fLayerTailB_eq : fLayerTailB = fLayerTail := by
  funext c s point lv
  simp only [fLayerTailB, fLayerTail, WRep.dotB_eq, eqKernelAFB_eq, laneWAB_eq, m2B_mul]

/-- `fLayer` over `fLayerTailB` (zero-midstate `16:1` RMFE `D = 24, S = 1`, `Shape.tape`). -/
def fLayerB (κ step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      m2B (iotaG Shape.tape κ step c.point c.W.rc) (sumF c.mu) = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalFB product s)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTailB c s vp.2 lv

theorem fLayerB_eq : fLayerB = fLayer := by
  funext κ step c
  simp only [fLayerB, fLayer, fLayerTailB_eq, polyEvalFB_eq, fSumcheckB_eq, m2B_mul]

/-- `fLayers` over `fLayerB`. -/
def fLayersB (κ : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerB κ step c) fun c' => fLayersB κ steps c'

theorem fLayersB_eq (κ : ℕ) :
    ∀ (steps : List ℕ) (c : LClaim), fLayersB κ steps c = fLayers κ steps c
  | [], _ => rfl
  | step :: steps, c => by
    simp only [fLayersB, fLayers, fLayerB_eq, fLayersB_eq κ steps]

/-- `firstWArr` on the kernels. -/
def firstWArrB (lp : List FE2) : Array FE2 :=
  let E := eqKernelAFB lp
  ((List.range keccakBits).map fun j => m2B (E.getD (j / 64) 0) (xsTab.getD (j % 64) 0)).toArray

theorem firstWArrB_eq (lp : List FE2) : firstWArrB lp = firstWArr lp := by
  simp only [firstWArrB, firstWArr, eqKernelAFB_eq, m2B_mul]

/-- `fFirst` over `firstWArrB` (zero-midstate `16:1` RMFE). -/
def fFirstB (inst lanesPt output : List FE2) : LClaim :=
  ⟨dotF ((eqKernelF lanesPt).take 25) output, eqKernelF (inst.take 4), inst.drop 4, .mat (firstWArrB lanesPt)⟩

theorem fFirstB_eq (inst lanesPt output : List FE2) :
    fFirstB inst lanesPt output = fFirst inst lanesPt output := by
  simp only [fFirstB, fFirst, firstWArrB_eq]

/-- `fKHead6` over `fLayersB`, `fFirstB` (zero-midstate `16:1` RMFE `D = 24, S = 1`). -/
def fKHead6B (κ : ℕ) (inst output : List FE2) : VF TreeHeadOutF :=
  VF.bind (fGPoint Lvm6.K.gSeg 4) fun lanes =>
  VF.bind (fLayersB κ (List.range 24) (fFirstB inst lanes output)) fun claim =>
  VF.pure ⟨lanes, claim⟩

theorem fKHead6B_eq : fKHead6B = fKHead6 := by
  funext κ inst output
  simp only [fKHead6B, fKHead6, fLayersB_eq, fFirstB_eq]

/-- `WRep.arr` on `outerUGFB`. -/
def WRep.arrB : WRep → Array FE2
  | .mat w => w
  | .tro _ A ℓ _ _ => (linearTransposeF (outerUGFB A ℓ)).toArray

theorem WRep.arrB_eq : WRep.arrB = WRep.arr := by
  funext W
  cases W <;> simp only [WRep.arrB, WRep.arr, outerUGFB_eq]

/-- `toKF` over `WRep.arrB`. -/
def toKFB (c : LClaim) : KClaimF := ⟨c.value, c.mu, c.point, c.W.arrB⟩

theorem toKFB_eq : toKFB = toKF := by
  funext c
  simp only [toKFB, toKF, WRep.arrB_eq]

/-! ## The tree input end (zero-midstate `16:1` RMFE, 8 rounds) -/

/-- `treeSumF` on `treeFastB`, `eqAtFB` (zero-midstate `16:1` RMFE). -/
def treeSumFB (κ : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let rtop := c.point.getD (κ - 5) 0
  let ϱtop := ϱ.getD 4 0
  let sA := s.toArray
  treeFastB ((1 + rtop) * (1 + ϱtop)) (rtop * ϱtop)
    (eqAtFB (ϱ.drop 5)) (fun i => c.weights.getD i 0) (fun i => sA.getD i 0)

theorem treeSumFB_eq : treeSumFB = treeSumF := by
  funext κ c ϱ s
  have e : eqAtFB (ϱ.drop 5) = eqAtF (ϱ.drop 5) := funext (eqAtFB_eq _)
  simp only [treeSumFB, treeSumF, treeFastB_eq, e]

/-- `fTreeEnd6` over `treeSumFB` (zero-midstate `16:1` RMFE, 8 rounds + `[0]` top bit). -/
def fTreeEnd6B (κ : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheckB gC2 (treeV'F κ c) 3 (List.replicate 8 none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (m2B (multilinearEvalF c.mu (lv.1.take 4)) (treeSumFB κ c lv.1 s) = lv.2))
    (VF.pure ⟨lv.1, lv.1.take 4 ++ c.point.take (κ - 5) ++ lv.1.drop 4 ++ [0], s⟩)

theorem fTreeEnd6B_eq : fTreeEnd6B = fTreeEnd6 := by
  funext κ c
  simp only [fTreeEnd6B, fTreeEnd6, treeSumFB_eq, fSumcheckB_eq, m2B_mul]

/-! ## The tree program -/

/-- `fTreeProg` over `fKHead6B`, `fTreeEnd6B`, `toKFB` (zero-midstate `16:1` RMFE). -/
def fTreeProgB (κ : ℕ) : VF TreeOutF :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint Lvm6.K.gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample Lvm6.K.gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fKHead6B κ (u :: ρ) (oLowF u dd ++ o')) fun hd =>
  VF.bind (fTreeEnd6B κ (toKFB hd.claim)) fun en =>
  VF.pure ⟨δ, ρ, dd, u, oLowF u dd ++ o', hd, en⟩

theorem fTreeProgB_eq : fTreeProgB = fTreeProg := by
  funext κ
  simp only [fTreeProgB, fTreeProg, fKHead6B_eq, fTreeEnd6B_eq, toKFB_eq]

/-- **`fTreeProgS6` over `fTreeProgB`.** -/
def fTreeProgS6B (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VF TreeSF :=
  if Lvm6.K.TreeShapeOK sh ∧ sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25 then
    VF.bind (fTreeProgB (sh.logN + 1)) fun out => VF.pure (toSF (sh.logN + 1) x.h out)
  else fun _ _ => none

theorem fTreeProgS6B_eq : fTreeProgS6B = fTreeProgS6 := by
  funext sh x
  simp only [fTreeProgS6B, fTreeProgS6, fTreeProgB_eq]

/-! ## Zero-RMFE multi-segment (`D = 3, S = 8`) sponge caller on `m2B` -/

/-- Precomputed `eqKernelAFB` lookup when `ρ.length = n`, fallback to `eqAtFB` otherwise. -/
def eqTabB (n : ℕ) (ρ : List FE2) : ℕ → FE2 :=
  if ρ.length = n then
    let a := eqKernelAFB ρ
    fun i => a.getD i 0
  else eqAtFB ρ

theorem eqTabB_eq {n : ℕ} (ρ : List FE2) {i : ℕ} (hi : i < 2 ^ n) : eqTabB n ρ i = eqAtF ρ i := by
  unfold eqTabB
  split_ifs with h
  · dsimp only
    rw [eqKernelAFB_eq, arr_getD_toList, eqKernelAF_toList, eqKernelF_getD, h, ite_eq_left hi]
  · exact eqAtFB_eq ρ i

def fLayerTailMultiB (c : LClaim) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 3) fun t =>
  VF.guard (decide (m2B (c.W.dotB (z6 lv.1) (eqKernelAFB (z6 lv.1)) (eqKernelAFB (lv.1.drop 6)))
      (t.getD 0 0 + m2B (1 + t.getD 1 0) (t.getD 2 0)) = lv.2)) <|
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure ⟨t.getD 0 0 + m2B beta (t.getD 1 0 + m2B beta (t.getD 2 0)), [], point,
    .tro (z6 lv.1) (eqKernelAFB (z6 lv.1)) (laneWAB (eqKernelAFB (lv.1.drop 6)) beta) (z6_length _)
      (eqKernelAFB_eq _)⟩

theorem fLayerTailMultiB_eq : fLayerTailMultiB = fLayerTailMulti := by
  funext c point lv
  simp only [fLayerTailMultiB, fLayerTailMulti, WRep.dotB_eq, eqKernelAFB_eq, laneWAB_eq, m2B_mul]

def fLayerMultiB (h step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + Lvm6.KB.iotaGB h step c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTailMultiB c vp.2 lv

theorem fLayerMultiB_eq : fLayerMultiB = fLayerMulti := by
  funext h step c
  simp only [fLayerMultiB, fLayerMulti, fLayerTailMultiB_eq, fSumcheckB_eq]

def fLayersMultiB (h : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerMultiB h step c) fun c' => fLayersMultiB h steps c'

theorem fLayersMultiB_eq (h : ℕ) :
    ∀ (steps : List ℕ) (c : LClaim), fLayersMultiB h steps c = fLayersMulti h steps c
  | [], _ => rfl
  | step :: steps, c => by
    simp only [fLayersMultiB, fLayersMulti, fLayerMultiB_eq, fLayersMultiB_eq h steps]

def fFirstMultiB (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + (eqKernelF segment).getD 7 0 * dotF ((eqKernelF lanesPt).take 25) output,
    [], inst ++ segment, .mat (firstWArrB lanesPt)⟩

theorem fFirstMultiB_eq (inst segment lanesPt output : List FE2) (committed : FE2) :
    fFirstMultiB inst segment lanesPt output committed = fFirstMulti inst segment lanesPt output committed := by
  simp only [fFirstMultiB, fFirstMulti, firstWArrB_eq]

def midWtMultiFB (rseg rlane ϱ : List FE2) : FE2 :=
  let eSeg := eqTabB 3 rseg
  let eLane := eqTabB 5 rlane
  let eSlot := eqTabB 8 ϱ
  sumRangeFE2 7 fun m => m2B (eSeg m) (sumRangeFE2 25 fun l => m2B (eSlot (25 * (m + 1) + l)) (eLane l))

theorem midWtMultiFB_eq (rseg rlane ϱ : List FE2) :
    midWtMultiFB rseg rlane ϱ = midWtMultiF rseg rlane ϱ := by
  simp only [midWtMultiFB, midWtMultiF, sumRangeFE2_eq, m2B_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqTabB_eq rseg (by omega)]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun l hl => ?_)
  have hl' := Finset.mem_range.1 hl
  rw [eqTabB_eq ϱ (by omega), eqTabB_eq rlane (by omega)]

def fKHead6MultiB (h : ℕ) (inst output : List FE2) : VF HeadOutF :=
  VF.bind (fGPoint Lvm6.KB.gSegB 7) fun sl =>
  VF.bind fReadF fun cst =>
  VF.bind (fLayersMultiB h (List.range 3) (fFirstMultiB inst (sl.take 3) (sl.drop 3) output cst)) fun claim =>
  VF.bind (fSumcheckB gC2 cst 3 (List.replicate 8 none)) fun om =>
  VF.bind fReadF fun cout =>
  VF.guard (decide (midWtMultiFB (sl.take 3) (sl.drop 3) om.1 * cout = om.2))
    (VF.pure ⟨sl, cst, claim, om.1, cout⟩)

theorem fKHead6MultiB_eq : fKHead6MultiB = fKHead6Multi := by
  funext h inst output
  simp only [fKHead6MultiB, fKHead6Multi, fLayersMultiB_eq, fFirstMultiB_eq, midWtMultiFB_eq, fSumcheckB_eq]

def spFastMultiB (eSeg eSlot w s : ℕ → FE2) : FE2 :=
  sumRangeFE2 25 fun l =>
    m2B (sumRangeFE2 8 fun m => m2B (eSeg m) (eSlot (25 * m + l)))
      (sumRangeFE2 64 fun z => m2B (w (64 * l + z)) (s z))

theorem spFastMultiB_eq (eSeg eSlot w s : ℕ → FE2) :
    spFastMultiB eSeg eSlot w s = spFastMulti eSeg eSlot w s := by
  simp only [spFastMultiB, spFastMulti, sumRangeFE2_eq, m2B_mul]

def spSumMultiFB (h : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let sA := s.toArray
  let eSeg := eqTabB 3 (c.point.drop h)
  let eSlot := eqTabB 8 ϱ
  spFastMultiB eSeg eSlot (fun i => c.weights.getD i 0) (fun i => sA.getD i 0)

theorem spSumMultiFB_eq : spSumMultiFB = spSumMultiF := by
  funext h c ϱ s
  simp only [spSumMultiFB, spSumMultiF, spFastMultiB_eq, spFastMulti]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  refine congrArg (· * _) (Finset.sum_congr rfl fun m hm => ?_)
  have hm' := Finset.mem_range.1 hm
  rw [eqTabB_eq _ (by omega), eqTabB_eq _ (by omega)]

def fSpongeEnd6MultiB (h : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheckB gC2 c.value 3 (List.replicate 8 none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (spSumMultiFB h c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, c.point.take h ++ lv.1, s⟩)

theorem fSpongeEnd6MultiB_eq : fSpongeEnd6MultiB = fSpongeEnd6Multi := by
  funext h c
  simp only [fSpongeEnd6MultiB, fSpongeEnd6Multi, spSumMultiFB_eq, fSumcheckB_eq]

def fSpongeCore6MultiB (h : ℕ) (inst output : List FE2) : VF (HeadOutF × EndOutF) :=
  VF.bind (fKHead6MultiB h inst output) fun hd =>
  VF.bind (fSpongeEnd6MultiB h (toKFB hd.claim)) fun en => VF.pure (hd, en)

theorem fSpongeCore6MultiB_eq : fSpongeCore6MultiB = fSpongeCore6Multi := by
  funext h inst output
  simp only [fSpongeCore6MultiB, fSpongeCore6Multi, fKHead6MultiB_eq, fSpongeEnd6MultiB_eq, toKFB_eq]

def fSpCaller6MultiB (h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fE2Reads 25) fun v =>
  VF.bind (fSpongeCore6MultiB h r v) fun res => VF.pure (r, v, res)

theorem fSpCaller6MultiB_eq : fSpCaller6MultiB = fSpCaller6Multi := by
  funext h
  simp only [fSpCaller6MultiB, fSpCaller6Multi, fSpongeCore6MultiB_eq]

/-- `fKsLinkH` over `contShiftHB`. -/
def fKsLinkB (hk xl : ℕ) (rows : List ℕ) : VF (List FE2 × (List FE2 × FE2) × List FE2) :=
  VF.bind (fE2Samples gC1 (hk + 5)) fun kchal =>
  VF.bind (fSumcheckB gC2 0 3 (List.replicate hk none)) fun kshift =>
  VF.bind (fE2Reads 4) fun vals =>
  VF.guard (decide (kshift.2 = contShiftHB rows (kchal.take hk) kshift.1 * vals.getD 0 0 +
      eqEvalF (kchal.take hk) kshift.1 * (vals.getD 1 0 + vals.getD 2 0 + selXF xl kshift.1 * vals.getD 3 0)))
    (VF.pure (kchal, kshift, vals))

theorem fKsLinkB_eq : fKsLinkB = fKsLinkH := by
  funext hk xl rows
  simp only [fKsLinkB, fKsLinkH, contShiftHB_eq, fSumcheckB_eq]

/-! ## The tree and sponge phases' claims -/

private theorem fk_add_self (a : FK) : a + a = 0 := by
  cases a with
  | mk v => show FK.mk (v ^^^ v) = FK.mk 0; rw [UInt64.xor_self]

private theorem fe2_add_self (a : FE2) : a + a = 0 := by
  cases a with
  | mk re im => show FE2.mk (re + re) (im + im) = FE2.mk 0 0; rw [fk_add_self, fk_add_self]

/-- In characteristic two, `r t + (1 + r)(1 + t) = 1 + r + t`. -/
theorem eqPt_term (r t : FE2) : r * t + (1 + r) * (1 + t) = 1 + r + t := by
  linear_combination fe2_add_self (r * t)

/-- `eqPtF` with one product a coordinate (`eqPt_term`), on `m2B`. -/
def eqPtFB : List FE2 → List FE2 → FE2
  | r :: a, t :: b => m2B (1 + r + t) (eqPtFB a b)
  | _, _ => 1

theorem eqPtFB_eq : ∀ (a b : List FE2), eqPtFB a b = eqPtF a b
  | r :: a, t :: b => by
    rw [eqPtFB, eqPtFB_eq a b, m2B_mul, eqPtF, eqPtF, List.zipWith_cons_cons, List.prod_cons, eqPt_term]
  | [], _ => by simp only [eqPtFB, eqPtF, List.zipWith_nil_left, List.prod_nil]
  | _ :: _, [] => by simp only [eqPtFB, eqPtF, List.zipWith_nil_right, List.prod_nil]

/-- `pcF` over `eqPtFB`. -/
def pcFB (c : List FE2 × FE2) : FClaim := ⟨fun x => eqPtFB c.1 x, c.2⟩

theorem pcFB_eq : pcFB = pcF := by
  funext c
  simp only [pcFB, pcF, eqPtFB_eq]

/-- `laneSF` over `eqAtFB`, `eqPtFB`. -/
def laneSFB (lam p : List FE2) (base n w : ℕ) (v : FE2) : FClaim :=
  ⟨fun x => sumRangeFE2 n fun l => m2B (eqAtFB lam l) (eqPtFB (p ++ bitsF (base + l) w) x), v⟩

theorem laneSFB_eq : laneSFB = laneSF := by
  funext lam p base n w v
  simp only [laneSFB, laneSF, sumRangeFE2_eq, eqAtFB_eq, eqPtFB_eq, m2B_mul]

/-- `cmBaseF` over `eqAtFB`. -/
def cmBaseFB (ρ lam : List FE2) (X L : ℕ) : FE2 :=
  m2B (sumRangeFE2 X fun x => eqAtFB ρ x) (sumRangeFE2 L fun l => eqAtFB lam l)

theorem cmBaseFB_eq : cmBaseFB = cmBaseF := by
  funext ρ lam X L
  simp only [cmBaseFB, cmBaseF, sumRangeFE2_eq, eqAtFB_eq, m2B_mul]

/-- `cmTabF` on `m2B`. -/
def cmTabFB (ρ lam : List FE2) : List FE2 → ℕ → ℕ → Array FE2
  | [], X, L => Array.ofFn (n := 72) fun j => cmBaseFB ρ lam (X + j.1 / 2 % 2) (L + j.1 % 2)
  | y :: Y, X, L =>
    let nxt := cmTabFB ρ.tail lam.tail Y (X / 2) (L / 2)
    let ws : Array FE2 := Array.ofFn (n := 8) fun k => cmWF ρ lam y (k.1 / 4) (k.1 / 2 % 2) (k.1 % 2)
    Array.ofFn (n := 72) fun i =>
      let p := i.1 / 4 % 2
      let X' := X + i.1 / 2 % 2
      let L' := L + i.1 % 2
      m2B (ws.getD (4 * p + 0) 0) (nxt.getD (C44.cmIdx 0 0 (i.1 / 4) X' L' X L) 0) +
        m2B (ws.getD (4 * p + 1) 0) (nxt.getD (C44.cmIdx 0 1 (i.1 / 4) X' L' X L) 0) +
        (m2B (ws.getD (4 * p + 2) 0) (nxt.getD (C44.cmIdx 1 0 (i.1 / 4) X' L' X L) 0) +
        m2B (ws.getD (4 * p + 3) 0) (nxt.getD (C44.cmIdx 1 1 (i.1 / 4) X' L' X L) 0))

theorem cmTabFB_eq : ∀ (ρ lam Y : List FE2) (X L : ℕ), cmTabFB ρ lam Y X L = cmTabF ρ lam Y X L
  | ρ, lam, [], X, L => by simp only [cmTabFB, cmTabF, cmBaseFB_eq]
  | ρ, lam, y :: Y, X, L => by simp only [cmTabFB, cmTabF, cmTabFB_eq ρ.tail lam.tail Y, m2B_mul]

/-- `cMF` over `cmTabFB`. -/
def cMFB (ρ' lam : List FE2) (v : FE2) : FClaim :=
  ⟨fun x => m2B (eqAtFB ((x.take 22).drop 16) 45) ((cmTabFB ρ' lam ((x.take 22).take 16) 3072 17).getD 0 0), v⟩

theorem cMFB_eq : cMFB = cMF := by
  funext ρ' lam v
  simp only [cMFB, cMF, eqAtFB_eq, cmTabFB_eq, m2B_mul]

/-- `treePhF` over `pcFB`. -/
def treePhFB (t : TreeSF) : PhF := (⟨t.pt, t.s⟩, t.cols.map pcFB)

theorem treePhFB_eq : treePhFB = treePhF := by
  funext t
  simp only [treePhFB, treePhF, pcFB_eq]

/-- `spSF` over `pcFB`, `laneSFB`, `cMFB`. -/
def spSFB (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (lk : LkF) : PhF :=
  (⟨o.2.2.2.pt ++ bitsF 2 2, o.2.2.2.s⟩,
    pcFB (o.1 ++ o.2.2.1.ϱm ++ bitsF 2 2, o.2.2.1.cout) ::
      ((List.range 25).map (fun l => pcFB (o.1 ++ bitsF (736 + l) 10, o.2.1.getD l 0)) ++
        [laneSFB (lk.1.drop 12) lk.2.1.1 736 25 10 (lk.2.2.getD 0 0),
          laneSFB (lk.1.drop 12) lk.2.1.1 512 25 10 (lk.2.2.getD 1 0),
          cMFB lk.2.1.1 (lk.1.drop 12) (lk.2.2.getD 2 0),
          laneSFB (lk.1.drop 12) (lk.2.1.1.take 10) 2848 17 12 (lk.2.2.getD 3 0)]))

theorem spSFB_eq : spSFB = spSF := by
  funext o lk
  simp only [spSFB, spSF, pcFB_eq, laneSFB_eq, cMFB_eq]

/-- **`fSpongePhase6H` over `fSpCaller6MultiB`, `fKsLinkB`, `spSFB`.** -/
def fSpongePhase6B (sh : Lvm6.Shape) : VF PhF :=
  if SP.SpShapeOK sh then
    VF.bind (fSpCaller6MultiB 12) fun o => VF.bind (fKsLinkB 12 10 SP.contRows6) fun lk => VF.pure (spSFB o lk)
  else fun _ _ => none

theorem fSpongePhase6B_eq : fSpongePhase6B = fSpongePhase6H := by
  funext sh
  simp only [fSpongePhase6B, fSpongePhase6H, fSpCaller6MultiB_eq, fKsLinkB_eq, spSFB_eq]

/-- **`fCommit6` over `pcFB`.** -/
def fCommit6B (sh : Lvm6.Shape) : VF FClaim :=
  VF.bind (fCommit (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd) fun _ =>
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind (fGrp (sh.lvl 0).gOod (sh.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.pure (pcFB (z, y))

theorem fCommit6B_eq : fCommit6B = fCommit6 := by
  funext sh
  simp only [fCommit6B, fCommit6, pcFB_eq]

end Lvm6.V
