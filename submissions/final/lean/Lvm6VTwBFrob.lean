-- RF6 (the logarithmic Frobenius switch of shape B), verifier side in the word field: the claim the switch leaves
-- (`frobClaimF`, two ring weights under coefficient lists) proved equal to the halved bundle's claim, and the
-- coefficient lists on `m2B`/`mKU` (`upsFB`, `cfListB`). Also `d2`'s pushed weights in the word field.
import Lvm6KMultiTwB
import Lvm6FrobK

/-!
# RF6 in the word field

* `sqF_mul`; `mKU` (the unreduced product by a `K` word), `tauDot`, `upsGoB`/`upsFB` with `upsFB_eq : upsFB = upsF`
  (the conjugate coefficients `υ_k = Σ_z τ_z·ω_z^(2^k)`: 64 products by a `K` word per `k`, one reduction).
* `cfListB`/`cfListB_eq` (the halving coefficients on `m2B`).
* E2 side: `ringWeight_eqPt` (the ring weight of any point and coefficient list as `Σ_k c_k·eq(r^(2^k), ·)`),
  `pushR_sum`, `pushR_smul` (`Dup.pushR` is linear in the weight).
* `set1F`, `pushF`, `cutF`, `pushRF` and their decodings (`d2`).
* `ringWFn` (the ring weight in the word field), `frobClaimF` and **`frobClaimF_dec`**: the claim left by merging
  the pushed sponge bundle with the planes bundle and halving six times is two ring weights, the sponge's pushed.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring Lvm6.FrobK
open Finset

/-! ## Squaring and products by a `K` word -/

theorem sqF_mul (v : FE2) : FE2.sq v = v * v :=
  FE2.toE2_injective (by rw [FE2.toE2_sq, FE2.fe2_mul_eq])

theorem fe2MulK_eq (a : FE2) (k : FK) : FE2.mulK a k = a * FE2.ofK k :=
  FE2.toE2_injective (by rw [FE2.toE2_mulK, FE2.fe2_mul_eq, FE2.toE2_ofK])

/-- `c·x` for `c ∈ K`, unreduced: `m2U ⟨c, 0⟩ x` without its two products by zero. -/
@[inline] def mKU (c : UInt64) (x : FE2) : U6 :=
  let xr := x.re.val; let xi := x.im.val; let rc := rev64 c; let rxr := rev64 xr; let rxi := rev64 xi
  ⟨bmul64 c xr, 0, bmul64 c (xr ^^^ xi), bmul64 rc rxr, 0, bmul64 rc (rxr ^^^ rxi)⟩

theorem bmul64_zero_left (y : UInt64) : bmul64 0 y = 0 := by
  simp [bmul64]

theorem mKU_eq (c : UInt64) (x : FE2) : mKU c x = m2U ⟨⟨c⟩, ⟨0⟩⟩ x := by
  simp only [mKU, m2U, rev64_zero, bmul64_zero_left, UInt64.xor_zero]

theorem fin_mKU (c : UInt64) (x : FE2) : (mKU c x).fin = ⟨⟨c⟩, ⟨0⟩⟩ * x := by
  rw [mKU_eq, fin_m2U_eq]

theorem fin_mKU_ofK (k : FK) (x : FE2) : (mKU k.val x).fin = FE2.ofK k * x :=
  fin_mKU k.val x

/-! ## The conjugate coefficients `υ_k = Σ_z τ_z·ω_z^(2^k)` -/

/-- `Σ_{z<n} τ_z·p_z` for `τ_z ∈ K`: accumulated unreduced, reduced once. -/
@[inline] def tauDot (tau : Array FK) (n : ℕ) (p : Array FE2) : FE2 :=
  sumU (fun z => mKU (tau.getD z 0).val (p.getD z 0)) 0 n

theorem tauDot_eq (tau : Array FK) (n : ℕ) (p : Array FE2) :
    tauDot tau n p = ∑ z ∈ range n, FE2.ofK (tau.getD z 0) * p.getD z 0 := by
  simp only [tauDot, sumU_eq, Nat.sub_zero, ← List.range_eq_range', fin_mKU_ofK]
  rw [← sumF_eq_sum, sumF_map_range]

theorem sum_dotKF : ∀ (tab : List FK) (ws : List FE2),
    ∑ z ∈ range tab.length, FE2.ofK (tab.getD z 0) * ws.getD z 0 = dotKF tab ws
  | [], ws => by cases ws <;> simp [dotKF]
  | t :: ts, [] => by simp [dotKF]
  | t :: ts, w :: ws => by
    rw [List.length_cons, Finset.sum_range_succ', dotKF, ← sum_dotKF ts ws, fe2MulK_eq]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem getD_toArrayF (l : List FE2) (i : ℕ) : l.toArray.getD i 0 = l.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem getD_toArrayK (l : List FK) (i : ℕ) : l.toArray.getD i 0 = l.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem tauDot_dotKF (tab : List FK) (ws : List FE2) :
    tauDot tab.toArray tab.length ws.toArray = dotKF tab ws := by
  rw [tauDot_eq, ← sum_dotKF]
  exact Finset.sum_congr rfl fun z _ => by rw [getD_toArrayK, getD_toArrayF]

/-- `upsGoF` with the table as an array of `n` words and each dot product accumulated unreduced. -/
def upsGoB (tau : Array FK) (n : ℕ) : ℕ → List FE2 → List FE2
  | 0, _ => []
  | K + 1, p => tauDot tau n p.toArray :: upsGoB tau n K (p.map FE2.sq)

theorem upsGoB_eq (tab : List FK) : ∀ (K : ℕ) (ws : List FE2),
    upsGoB tab.toArray tab.length K ws = upsGoF tab K ws
  | 0, _ => rfl
  | K + 1, ws => by rw [upsGoB, upsGoF, tauDot_dotKF, upsGoB_eq tab K]

/-- **`υ_0 … υ_63`** of 64 weights: `upsF` on `mKU`. -/
def upsFB (ws : List FE2) : List FE2 := upsGoB tau64FK 64 64 ws

theorem upsFB_eq : upsFB = upsF := by
  funext ws
  exact upsGoB_eq tau64L 64 ws

/-! ## The halving coefficients -/

/-- `cfListF` on `m2B`. -/
def cfListB : List FE2 → List FE2
  | [] => [1]
  | lam :: ls =>
    let L := cfListB ls
    L ++ List.zipWith m2B (frobPowsF L.length lam) L

theorem zipWith_m2B : (List.zipWith m2B : List FE2 → List FE2 → List FE2) = List.zipWith (· * ·) := by
  funext a b
  exact congrArg (fun f => List.zipWith f a b) (funext fun x => funext fun y => m2B_mul x y)

theorem cfListB_eq : ∀ ls : List FE2, cfListB ls = cfListF ls
  | [] => rfl
  | lam :: ls => by
    rw [cfListB, cfListF, cfListB_eq ls, zipWith_m2B]

/-! ## The ring weight in closed form, and `Dup.pushR` as a linear map (in `E2`) -/

theorem zipFold_eqPt (c : E2) : ∀ (r y : List E2),
    (List.zip r y).foldl (fun product (p : E2 × E2) ↦ product * (1 + p.1 + p.2)) c = c * eqPt r y
  | [], _ => by simp [eqPt]
  | _ :: _, [] => by simp [eqPt]
  | a :: r, b :: y => by
    rw [List.zip_cons_cons, List.foldl_cons, zipFold_eqPt _ r y, C44.eqPt_cons']
    ring

theorem ringWeight_foldE (y : List E2) : ∀ (cs : List E2) (a : E2) (r : List E2),
    (cs.foldl (fun (acc : E2 × List E2) c ↦
      (acc.1 + (List.zip acc.2 y).foldl (fun product (p : E2 × E2) ↦ product * (1 + p.1 + p.2)) c,
        acc.2.map fun value ↦ value * value)) (a, r)).1 =
      a + ∑ k ∈ range cs.length, cs.getD k 0 * eqPt (r.map (frobE2 k)) y
  | [], a, r => by simp
  | c :: cs, a, r => by
    rw [List.foldl_cons, ringWeight_foldE y cs, zipFold_eqPt, List.length_cons, Finset.sum_range_succ', add_assoc]
    refine congrArg (a + ·) ?_
    rw [add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
    · rw [List.getD_cons_succ, List.map_map]
      refine congrArg (fun l => cs.getD k 0 * eqPt l y) (List.map_congr_left fun v _ => ?_)
      rw [Function.comp_apply, frobE2_succ_sq]
    · rw [List.getD_cons_zero]
      refine congrArg (fun l => c * eqPt l y) ?_
      exact (List.map_id'' (fun v => frobE2_zero_idx v) r).symm

/-- **The ring weight of a point and a coefficient list**: `Σ_k c_k·eq(r^(2^k), y)` (lists of any length). -/
theorem ringWeight_eqPt (r y cs : List E2) :
    ringWeight r y cs = ∑ k ∈ range cs.length, cs.getD k 0 * eqPt (r.map (frobE2 k)) y :=
  (ringWeight_foldE y cs 0 r).trans (zero_add _)

theorem eqPt_take : ∀ (a x : List E2), eqPt a (x.take a.length) = eqPt a x
  | [], _ => by simp [eqPt]
  | _ :: _, [] => by simp [eqPt]
  | a :: as, b :: x => by
    rw [List.length_cons, List.take_succ_cons, C44.eqPt_cons', C44.eqPt_cons', eqPt_take as x]

/-- `Dup.pushR` of a combination of weights. -/
theorem pushR_sum (n : ℕ) (a : ℕ → E2) (W : ℕ → List E2 → E2) (pt : List E2) :
    Dup.pushR (fun y ↦ ∑ k ∈ range n, a k * W k y) pt = ∑ k ∈ range n, a k * Dup.pushR (W k) pt := by
  simp only [Dup.pushR, Dup.cutW, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `Dup.pushR` of a scaled weight. -/
theorem pushR_smul (c : E2) (W : List E2 → E2) (pt : List E2) :
    Dup.pushR (fun y ↦ c * W y) pt = c * Dup.pushR W pt := by
  simp only [Dup.pushR, Dup.cutW]
  ring

/-! ## `d2`: the weights of the logical stack on the committed one, in the word field -/

theorem decBits (n k : ℕ) : (bitsF n k : List FE2).map FE2.toE2 = bitsF n k := map_bitsF tE n k

/-- `Dup.set1` in the word field. -/
def set1F (x : List FE2) : List FE2 := (((x.set 9 1).set 10 1).set 11 1).set 12 1

/-- `Dup.pushW` in the word field. -/
def pushF (W : List FE2 → FE2) (x : List FE2) : FE2 :=
  W x + x.getD 9 0 * x.getD 10 0 * x.getD 11 0 * W (set1F x)

/-- `Dup.cutW` in the word field. -/
def cutF (W : List FE2 → FE2) (x : List FE2) : FE2 :=
  W x + x.getD 21 0 * W (x.set 21 1) +
    (1 + x.getD 21 0) *
      (x.getD 18 0 * x.getD 19 0 * x.getD 20 0 * W ((((x.set 18 1).set 19 1).set 20 1).set 21 0) +
        eqPtF (bitsF 224 8) ((x.drop 13).take 8) * W (x.take 13 ++ bitsF 224 8 ++ [0]))

/-- `Dup.pushR` in the word field. -/
def pushRF (W : List FE2 → FE2) (x : List FE2) : FE2 :=
  W x + x.getD 9 0 * x.getD 10 0 * x.getD 11 0 * cutF W (set1F x)

theorem ofE2_one' : FE2.ofE2 (1 : E2) = 1 := by rw [← toE2_one', FE2.ofE2_toE2]

theorem ofE2_zero' : FE2.ofE2 (0 : E2) = 0 := by rw [← toE2_zero', FE2.ofE2_toE2]

theorem mapOfTo (x : List FE2) : (x.map FE2.toE2).map FE2.ofE2 = x := by
  rw [List.map_map]; exact List.map_id'' (fun y => FE2.ofE2_toE2 y) x

theorem set1F_map (x : List E2) : set1F (x.map FE2.ofE2) = (Dup.set1 x).map FE2.ofE2 := by
  simp only [set1F, Dup.set1, List.map_set, ofE2_one']

/-- **`pushF` decodes to `Dup.pushW`.** -/
theorem pushF_dec (W : List FE2 → FE2) (x : List E2) :
    FE2.toE2 (pushF W (x.map FE2.ofE2)) = Dup.pushW (fun y => FE2.toE2 (W (y.map FE2.ofE2))) x := by
  simp only [pushF, Dup.pushW, set1F_map, toE2_add', toE2_mul', toE2_getD, map_toE2_ofE2]

/-- **`cutF` decodes to `Dup.cutW`.** -/
theorem cutF_dec (W : List FE2 → FE2) (x : List E2) :
    FE2.toE2 (cutF W (x.map FE2.ofE2)) = Dup.cutW (fun y => FE2.toE2 (W (y.map FE2.ofE2))) x := by
  have hb : ((bitsF 224 8 : List E2).map FE2.ofE2) = bitsF 224 8 := by
    rw [← decBits 224 8, mapOfTo]
  simp only [cutF, Dup.cutW, toE2_add', toE2_mul', toE2_one', toE2_getD, map_toE2_ofE2, List.map_set, ofE2_one',
    ofE2_zero', toE2_eqPtF, decBits, List.map_take, List.map_drop, List.map_append, List.map_cons, List.map_nil, hb]

/-- **`pushRF` decodes to `Dup.pushR`.** -/
theorem pushRF_dec (W : List FE2 → FE2) (x : List E2) :
    FE2.toE2 (pushRF W (x.map FE2.ofE2)) = Dup.pushR (fun y => FE2.toE2 (W (y.map FE2.ofE2))) x := by
  simp only [pushRF, Dup.pushR, toE2_add', toE2_mul', toE2_getD, map_toE2_ofE2, set1F_map, cutF_dec]

/-! ## Bit-linear claims in the word field -/

/-- A bit-linear claim (`Lvm6.BitClaim`) in the word field. -/
structure BitClaimF where
  pt : List FE2
  om : List FE2
  v : FE2

/-- Its value in `E2`. -/
def BitClaimF.dec (c : BitClaimF) : BitClaim := ⟨c.pt.map FE2.toE2, c.om.map FE2.toE2, FE2.toE2 c.v⟩

/-! ## The claim the switch leaves, in the word field -/

/-- **The ring weight of a point under a coefficient list** (whole stack): `x ↦ Σ_k cf_k·eq(pt^(2^k), x)`. -/
def ringWFn (pt cf : List FE2) : List FE2 → FE2 :=
  fun x => eqEvalF [] (x.drop pt.length) * ringWeight pt (x.take pt.length) cf

theorem toE2_ringWFn (pt cf : List FE2) (x : List E2) :
    FE2.toE2 (ringWFn pt cf (x.map FE2.ofE2)) =
      ∑ k ∈ range cf.length, FE2.toE2 (cf.getD k 0) * eqPt ((pt.map FE2.toE2).map (frobE2 k)) x := by
  have h1 : FE2.toE2 (eqEvalF [] ((x.map FE2.ofE2).drop pt.length)) = 1 := by
    simp [eqEvalF, toE2_one']
  rw [ringWFn, toE2_mul', h1, one_mul, toE2_ringWeight, ringWeight_eqPt, List.length_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 := eqPt_take ((pt.map FE2.toE2).map (frobE2 k)) x
  rw [List.length_map, List.length_map] at h2
  rw [← toE2_getD, List.map_take, map_toE2_ofE2, h2]

/-- `frobClaimF`'s two coefficient lists: the sponge's `cf_k·υ_k` and the planes' `cf_k·μ^(2^k)·ϑ_k`. -/
def frobCoefsF (omS omW : List FE2) (μ : FE2) (rl : List (FE2 × FE2)) : List FE2 × List FE2 :=
  let cf := cfListF (rl.map Prod.snd)
  (List.zipWith (· * ·) cf (upsF omS), List.zipWith (· * ·) (List.zipWith (· * ·) cf (frobPowsF 64 μ)) (upsF omW))

/-- **The claim the Frobenius switch leaves** (`rf6`), from the sponge's bit claim `(ptS, omS, vS)` (on the logical
stack), the planes' `(ptW, omW, vW)`, the merge challenge `μ` and the six `(R_i, λ_i)`: the sponge's ring weight
under the coefficients `cf_k·υ_k`, pushed, plus the planes' under `cf_k·μ^(2^k)·ϑ_k`. -/
def frobClaimF (ptS omS : List FE2) (vS : FE2) (ptW omW : List FE2) (vW μ : FE2) (rl : List (FE2 × FE2)) :
    FClaim :=
  let cf := frobCoefsF omS omW μ rl
  ⟨fun x => pushRF (ringWFn ptS cf.1) x + ringWFn ptW cf.2 x, valFoldF 64 rl (vS + μ * vW)⟩

theorem getD_map_rangeE (f : ℕ → E2) (n k : ℕ) (hk : k < n) : ((List.range n).map f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hk]

theorem getD_zipWith_mul : ∀ (a b : List FE2) (k : ℕ), k < a.length → k < b.length →
    (List.zipWith (· * ·) a b).getD k 0 = a.getD k 0 * b.getD k 0
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: a, y :: b, 0, _, _ => rfl
  | x :: a, y :: b, k + 1, h1, h2 => by
    rw [List.zipWith_cons_cons, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_zipWith_mul a b k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem toE2_cfListF_getD (ls : List FE2) (k : ℕ) (hk : k < 2 ^ ls.length) :
    FE2.toE2 ((cfListF ls).getD k 0) = cfL (ls.map FE2.toE2) k := by
  rw [toE2_getD, toE2_cfListF, getD_map_rangeE _ _ _ hk]

theorem toE2_upsF_getD (ws : List FE2) (k : ℕ) (hk : k < 64) :
    FE2.toE2 ((upsF ws).getD k 0) = ups (fun z ↦ FE2.toE2 (ws.getD z 0)) k := by
  rw [toE2_getD, toE2_upsF, getD_map_rangeE _ _ _ hk]

theorem toE2_frobPowsF_getD (n : ℕ) (x : FE2) (k : ℕ) (hk : k < n) :
    FE2.toE2 ((frobPowsF n x).getD k 0) = frobE2 k (FE2.toE2 x) := by
  rw [toE2_getD, toE2_frobPowsF, getD_map_rangeE _ _ _ hk]

set_option maxRecDepth 8000 in
/-- **`frobClaimF` is the claim of the halved bundle**: the sponge's slice bundle pushed onto the committed stack,
merged with the planes' by `μ`, halved by the six `(R_i, λ_i)`. -/
theorem frobClaimF_dec (ptS omS : List FE2) (vS : FE2) (ptW omW : List FE2) (vW μ : FE2)
    (rl : List (FE2 × FE2)) (hrl : rl.length = 6) :
    (frobClaimF ptS omS vS ptW omW vW μ rl).dec =
      ((FrobB.merge (FE2.toE2 μ)
          (sliceB (ptS.map FE2.toE2) (fun z ↦ FE2.toE2 (omS.getD z 0)) (FE2.toE2 vS)).push
          (sliceB (ptW.map FE2.toE2) (fun z ↦ FE2.toE2 (omW.getD z 0)) (FE2.toE2 vW))).halves
        (rl.map fun p ↦ (FE2.toE2 p.1, FE2.toE2 p.2))).claim := by
  have hls : ((rl.map fun p ↦ (FE2.toE2 p.1, FE2.toE2 p.2)).map Prod.snd) = (rl.map Prod.snd).map FE2.toE2 := by
    simp only [List.map_map, Function.comp_def]
  have hl6 : (rl.map Prod.snd).length = 6 := by rw [List.length_map, hrl]
  have hcf : (cfListF (rl.map Prod.snd)).length = 64 := by rw [cfListF_length, hl6]; rfl
  have hups : ∀ ws : List FE2, (upsF ws).length = 64 := fun ws => upsGoF_length tau64L 64 ws
  have hpw : (frobPowsF 64 μ).length = 64 := frobPowsF_length 64 μ
  have hn : (FrobB.merge (FE2.toE2 μ)
      (sliceB (ptS.map FE2.toE2) (fun z ↦ FE2.toE2 (omS.getD z 0)) (FE2.toE2 vS)).push
      (sliceB (ptW.map FE2.toE2) (fun z ↦ FE2.toE2 (omW.getD z 0)) (FE2.toE2 vW))).n =
      2 ^ (rl.map fun p ↦ (FE2.toE2 p.1, FE2.toE2 p.2)).length := by
    rw [List.length_map, hrl]
    rfl
  rw [FrobB.halves_claim _ _ hn, hls]
  refine Prod.ext (funext fun x => ?_) ?_
  · simp only [FClaim.dec, frobClaimF, FrobB.merge, FrobB.push, sliceB]
    have hS : (fun y : List E2 => FE2.toE2 (ringWFn ptS (frobCoefsF omS omW μ rl).1 (y.map FE2.ofE2))) =
        fun y => ∑ k ∈ range 64, (cfL ((rl.map Prod.snd).map FE2.toE2) k *
          ups (fun z ↦ FE2.toE2 (omS.getD z 0)) k) * eqPt ((ptS.map FE2.toE2).map (frobE2 k)) y := by
      funext y
      rw [toE2_ringWFn, frobCoefsF, List.length_zipWith, hcf, hups, Nat.min_self]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [getD_zipWith_mul _ _ k (by rw [hcf]; exact hk') (by rw [hups]; exact hk'), toE2_mul',
        toE2_cfListF_getD _ k (by rw [hl6]; exact hk'), toE2_upsF_getD _ k hk']
    rw [toE2_add', pushRF_dec, hS, pushR_sum, toE2_ringWFn, frobCoefsF, List.length_zipWith, List.length_zipWith,
      hcf, hpw, hups, Nat.min_self, Nat.min_self, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [getD_zipWith_mul _ _ k (by rw [List.length_zipWith, hcf, hpw]; exact hk') (by rw [hups]; exact hk'),
      getD_zipWith_mul _ _ k (by rw [hcf]; exact hk') (by rw [hpw]; exact hk'), toE2_mul', toE2_mul',
      toE2_cfListF_getD _ k (by rw [hl6]; exact hk'), toE2_upsF_getD _ k hk', toE2_frobPowsF_getD _ _ k hk',
      pushR_smul]
    ring
  · simp only [FClaim.dec, frobClaimF, FrobB.merge, FrobB.push, sliceB]
    rw [toE2_valFoldF, toE2_add', toE2_mul']

/-! ## The coefficient lists on `m2B` -/

/-- `frobCoefsF` on `m2B`/`mKU`. -/
def frobCoefsB (omS omW : List FE2) (μ : FE2) (rl : List (FE2 × FE2)) : List FE2 × List FE2 :=
  let cf := cfListB (rl.map Prod.snd)
  (List.zipWith m2B cf (upsFB omS), List.zipWith m2B (List.zipWith m2B cf (frobPowsF 64 μ)) (upsFB omW))

theorem frobCoefsB_eq : frobCoefsB = frobCoefsF := by
  funext omS omW μ rl
  simp only [frobCoefsB, frobCoefsF, cfListB_eq, upsFB_eq, zipWith_m2B]

end Lvm6.V
