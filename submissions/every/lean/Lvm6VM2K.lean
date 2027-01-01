-- New for lvm6 (MUL2): the `E2` products of V's Keccak reductions (the GKR layers, the input ends, the sponge link)
-- and of the tree, sponge and commitment phases' point claims on MUL's `m2B`. Each twin is its original with the hot
-- products as `m2B`; each `_eq` is unconditional.
import Lvm6VS1Ks
import Lvm6VMulB
import Lvm6VPhiR3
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

/-- Use the same prepared coordinate product for the circuit and Keccak equality tables. -/
def eqKernelStepB (out : Array FE2) (r : FE2) : Array FE2 := kerStep out r

private theorem eqKernelStepB_eq (out : Array FE2) (r : FE2) :
    eqKernelStepB out r = out.map (· * (1 + r)) ++ out.map (· * r) := kerStep_eq out r

def eqKernelAFB (point : List FE2) : Array FE2 := point.foldl eqKernelStepB #[1]

theorem eqKernelAFB_eq (point : List FE2) : eqKernelAFB point = eqKernelAF point := by
  have h := funext fun a => funext (eqKernelStepB_eq a)
  simp only [eqKernelAFB, eqKernelAF, h]

/-- `eqAtF` on `m2B`. -/
def eqAtFB : List FE2 → ℕ → FE2
  | [], _ => 1
  | r :: rs, w => m2B (if w % 2 = 1 then r else 1 + r) (eqAtFB rs (w / 2))

theorem eqAtFB_eq : ∀ (ρ : List FE2) (w : ℕ), eqAtFB ρ w = eqAtF ρ w
  | [], _ => rfl
  | r :: rs, w => by
    rw [eqAtFB, Lvm.E2V.eqAtF, eqAtFB_eq rs, m2B_mul]

/-- `corrAF` on `m2B`. -/
def corrAFB (t : Array (FE2 × FE2 × FE2)) (r : Nat) : FE2 := Id.run do
  let mut v0 : FE2 := 1
  let mut v1 : FE2 := 0
  for k in [:6] do
    let (m01, m10, d) := t.getD k (0, 0, 0)
    if (r >>> k) % 2 == 0 then
      (v0, v1) := (m2B v0 d + m2B v1 m01, m2B v1 m10)
    else
      (v0, v1) := (m2B v0 m01, m2B v0 m10 + m2B v1 d)
  return v0 + v1

theorem corrAFB_eq : corrAFB = corrAF := by
  funext t r
  simp only [corrAFB, corrAF, m2B_mul]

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

/-- `corrTabF` on `m2B`. -/
def corrTabFB (q p : List FE2) : Array (FE2 × FE2 × FE2) :=
  ((List.range 6).map fun k =>
    let qk := q.getD k 0
    let pk := p.getD k 0
    (m2B (1 + qk) pk, m2B qk (1 + pk), m2B (1 + qk) (1 + pk) + m2B qk pk)).toArray

theorem corrTabFB_eq (q p : List FE2) : corrTabFB q p = corrTabF q p := by
  simp only [corrTabFB, corrTabF, m2B_mul]

/-- `WRep.dot` on the kernels. -/
def WRep.dotB : WRep → List FE2 → Array FE2 → Array FE2 → FE2
  | .mat w, _, eqZ, eqL => weightedRefFB eqZ eqL w.toList
  | .tro pA _ ℓ _ _, q, _, eqL => weightedCFB (corrAFB (corrTabFB q pA)) eqL ℓ

theorem WRep.dotB_eq : WRep.dotB = WRep.dot := by
  funext W q eqZ eqL
  cases W <;> simp only [WRep.dotB, WRep.dot, weightedRefFB_eq, weightedCFB_eq, corrAFB_eq, corrTabFB_eq]

private theorem u64_bit_eq_testBit (w : UInt64) {z : ℕ} (hz : z < 64) :
    (((w >>> z.toUInt64) &&& 1) == 1) = w.toNat.testBit z := by
  have hz64 : z.toUInt64.toNat = z := by
    change z % UInt64.size = z
    exact Nat.mod_eq_of_lt (lt_trans hz (by decide))
  have hval : ((w >>> z.toUInt64) &&& 1).toNat = (w.toNat / 2 ^ z) % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hz64, Nat.mod_eq_of_lt hz,
      Nat.shiftRight_eq_div_pow, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, pow_one]
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : ((w >>> z.toUInt64) &&& 1 == 1)
  · have hne : ((w >>> z.toUInt64) &&& 1).toNat ≠ 1 := fun heq => by
      have h1 : (w >>> z.toUInt64) &&& 1 = 1 := UInt64.toNat_inj.mp heq
      rw [h1] at h; simp at h
    rw [hval] at hne
    have h0 : (w.toNat / 2 ^ z) % 2 = 0 := by omega
    simp [h0]
  · have h1 : (w >>> z.toUInt64) &&& 1 = 1 := beq_iff_eq.mp h
    have h1' : (w.toNat / 2 ^ z) % 2 = 1 := by rw [← hval, h1]; rfl
    simp [h1']

private theorem sumF_range_filterMap_ite (n : ℕ) (p : ℕ → Bool) (f : ℕ → FE2) :
    sumF ((List.range n).filterMap fun i => if p i then some (f i) else none) =
      ∑ i ∈ Finset.range n, if p i then f i else 0 := by
  rw [E2V.sumF_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.sum_append, ih, Finset.sum_range_succ]
    simp only [List.filterMap_cons, List.filterMap_nil]
    cases p n <;> simp

/-- `rcOuterF` on `m2B` and zero-GMP bitwise pre-filtered set bits (only ~4-7 active bits per round). -/
def rcOuterFB (A laneW : Array FE2) (rc : UInt64) : FE2 := Id.run do
  let bits := ((List.range 64).filter fun z => ((rc >>> z.toUInt64) &&& 1) == 1).toArray
  let sh (l off : Nat) : FE2 :=
    let r := rhoA.getD l 0
    bits.foldl (fun acc z => acc + A.getD ((z + off + r) % 64) 0) 0
  let mut acc : FE2 := m2B (laneW.getD (Lvm.keccakPi 0) 0) (sh 0 0)
  for y in [:5] do
    acc := acc + m2B (laneW.getD (Lvm.keccakPi (1 + 5 * y)) 0) (sh (1 + 5 * y) 0) +
      m2B (laneW.getD (Lvm.keccakPi (4 + 5 * y)) 0) (sh (4 + 5 * y) 1)
  return acc

theorem rcOuterFB_eq (A laneW : Array FE2) (rc : UInt64) : rcOuterFB A laneW rc = rcOuterF A laneW rc := by
  have hfilt : ((List.range 64).filter fun z => ((rc >>> z.toUInt64) &&& 1) == 1) =
      ((List.range 64).filter fun z => rc.toNat.testBit z) := by
    refine List.filter_congr fun z hz => ?_
    exact u64_bit_eq_testBit rc (List.mem_range.mp hz)
  have hsh : ∀ l off,
      (((List.range 64).filter fun z => ((rc >>> z.toUInt64) &&& 1) == 1).toArray.foldl
        (fun acc z => acc + A.getD ((z + off + rhoA.getD l 0) % 64) 0) 0) =
      sumF (((List.range 64).filter fun z => rc.toNat.testBit z).map fun z =>
        A.getD ((z + off + rhoA.getD l 0) % 64) 0) := by
    intro l off
    rw [hfilt, List.foldl_toArray']
    · unfold sumF; rw [List.foldl_map]
    · rfl
  simp only [rcOuterFB, rcOuterF, m2B_mul, hsh]

/-- `WRep.rc` on zero-GMP `rcOuterFB` and bitwise array `rcRefF`. -/
def WRep.rcB : WRep → UInt64 → FE2
  | .mat w, rc => sumRangeFE2 64 fun z => if ((rc >>> z.toUInt64) &&& 1) == 1 then w.getD z 0 else 0
  | .tro _ A ℓ _ _, rc => rcOuterFB A ℓ rc

theorem WRep.rcB_eq : WRep.rcB = WRep.rc := by
  funext W rc
  cases W with
  | mat w =>
    simp only [WRep.rcB, WRep.rc, rcRefF, sumRangeFE2_eq, sumF_range_filterMap_ite]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [u64_bit_eq_testBit rc (Finset.mem_range.mp hz)]
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  | tro _ A ℓ _ _ => exact rcOuterFB_eq A ℓ rc

/-- `fLayerTail` on `m2B` (zero-RMFE). -/
def fLayerTailB (c : LClaim) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 3) fun t =>
  VF.guard (decide (m2B (c.W.dotB (z6 lv.1) (eqKernelAFB (z6 lv.1)) (eqKernelAFB (lv.1.drop 6)))
      (t.getD 0 0 + m2B (1 + t.getD 1 0) (t.getD 2 0)) = lv.2)) <|
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure ⟨t.getD 0 0 + m2B beta (t.getD 1 0 + m2B beta (t.getD 2 0)), [], point,
    .tro (z6 lv.1) (eqKernelAFB (z6 lv.1)) (laneWAB (eqKernelAFB (lv.1.drop 6)) beta) (z6_length _)
      (eqKernelAFB_eq _)⟩

theorem fLayerTailB_eq : fLayerTailB = fLayerTail := by
  funext c point lv
  simp only [fLayerTailB, fLayerTail, WRep.dotB_eq, eqKernelAFB_eq, laneWAB_eq, m2B_mul]

/-- `fLayer` over `fLayerTailB` (zero-midstate `D = 24, S = 1`). -/
def fLayerB (step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + Lvm6.K.iotaGT step c.W.rc)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTailB c vp.2 lv

theorem fLayerB_eq : fLayerB = fLayer := by
  funext step c
  simp only [fLayerB, fLayer, fLayerTailB_eq, fSumcheckB_eq]

/-- K1b: `fSumcheckVac` over `fSumcheckB`. -/
def fSumcheckVacB (g : ℕ) (claim : FE2) (count k m : ℕ) : VF (List FE2 × FE2) :=
  VF.bind (fSumcheckB g claim count (List.replicate k none)) fun r =>
  VF.bind (fVacRounds g r.2 count m) fun v => VF.pure (r.1 ++ v.1, v.2)

theorem fSumcheckVacB_eq : fSumcheckVacB = fSumcheckVac := by
  funext g claim count k m
  simp only [fSumcheckVacB, fSumcheckVac, fSumcheckB_eq]

/-- K1b: `fLayerK` over `fLayerTailB` (zero-midstate unpacked `D = 24, S = 1`). -/
def fLayerKB (step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + Lvm6.K.iotaGT step c.W.rc)) fun vp =>
  VF.bind (fSumcheckVacB gC3 vp.1 4 8 3) fun lv =>
  fLayerTailB c vp.2 lv

theorem fLayerKB_eq : fLayerKB = fLayerK := by
  funext step c
  simp only [fLayerKB, fLayerK, fLayerTailB_eq, fSumcheckVacB_eq]

/-- `fLayers` over `fLayerB`. -/
def fLayersB : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerB step c) fun c' => fLayersB steps c'

theorem fLayersB_eq :
    ∀ (steps : List ℕ) (c : LClaim), fLayersB steps c = fLayers steps c
  | [], _ => rfl
  | step :: steps, c => by
    simp only [fLayersB, fLayers, fLayerB_eq, fLayersB_eq steps]

/-- `firstWArr` on the kernels. -/
def firstWArrB (lp : List FE2) : Array FE2 :=
  let E := eqKernelAFB lp
  ((List.range keccakBits).map fun j => m2B (E.getD (j / 64) 0) (xsTab.getD (j % 64) 0)).toArray

theorem firstWArrB_eq (lp : List FE2) : firstWArrB lp = firstWArr lp := by
  simp only [firstWArrB, firstWArr, eqKernelAFB_eq, m2B_mul]

/-- `fFirst` over `firstWArrB` (zero-midstate). -/
def fFirstB (inst lanesPt output : List FE2) : LClaim :=
  ⟨dotF ((eqKernelF lanesPt).take 25) output, [], inst, .mat (firstWArrB lanesPt)⟩

theorem fFirstB_eq (inst lanesPt output : List FE2) :
    fFirstB inst lanesPt output = fFirst inst lanesPt output := by
  simp only [fFirstB, fFirst, firstWArrB_eq]

/-- `fKHead6` over `fLayersB`, `fFirstB` (zero-midstate `D = 24, S = 1`). -/
def fKHead6B (inst output : List FE2) : VF TreeHeadOutF :=
  VF.bind (fGPoint Lvm6.K.gSeg 4) fun lanes =>
  VF.bind (fLayerKB 0 (fFirstB inst (lanes.take 2 ++ [0, 0, 0]) output)) fun c0 =>
  VF.bind (fLayersB (List.range' 1 23) c0) fun claim =>
  VF.pure ⟨lanes, claim⟩

theorem fKHead6B_eq : fKHead6B = fKHead6 := by
  funext inst output
  simp only [fKHead6B, fKHead6, fLayersB_eq, fLayerKB_eq, fFirstB_eq]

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

/-! ## The tree input end (zero-midstate, 4 rounds) -/

/-- `treeSumF` on `treeFastB`, `eqAtFB` (zero-midstate). -/
def treeSumFB (κ : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let rtop := c.point.getD (κ - 1) 0
  let ϱtop := ϱ.getD 0 0
  let sA := s.toArray
  treeFastB ((1 + rtop) * (1 + ϱtop)) (rtop * ϱtop)
    (eqAtFB (ϱ.drop 1)) (fun i => c.weights.getD i 0) (fun i => sA.getD i 0)

theorem treeSumFB_eq : treeSumFB = treeSumF := by
  funext κ c ϱ s
  have e : eqAtFB (ϱ.drop 1) = eqAtF (ϱ.drop 1) := funext (eqAtFB_eq _)
  simp only [treeSumFB, treeSumF, treeFastB_eq, e]

/-- `fTreeEnd6` over `treeSumFB` (zero-midstate, 4 rounds + `[0]` top bit). -/
def fTreeEnd6B (κ : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheckB gC2 (treeV'F κ c) 3 (List.replicate 4 none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (treeSumFB κ c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, c.point.take (κ - 1) ++ lv.1 ++ [0], s⟩)

theorem fTreeEnd6B_eq : fTreeEnd6B = fTreeEnd6 := by
  funext κ c
  simp only [fTreeEnd6B, fTreeEnd6, treeSumFB_eq, fSumcheckB_eq]

/-! ## The tree program -/

/-- `fTreeProg` over `fKHead6B`, `fTreeEnd6B`, `toKFB` (zero-midstate). -/
def fTreeProgB (κ : ℕ) : VF TreeOutF :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint Lvm6.K.gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample Lvm6.K.gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fKHead6B (u :: ρ) (oLowF u dd ++ o')) fun hd =>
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

/-- The table of `eqTabB n ρ` on `[0, 2^n)`, built once (a function-valued `eqTabB` is eta-expanded by the
compiler, which rebuilds its kernel at every call). -/
def eqArrB (n : ℕ) (ρ : List FE2) : Array FE2 :=
  if ρ.length = n then eqKernelAFB ρ else (Array.range (2 ^ n)).map (eqAtFB ρ)

theorem eqArrB_getD {n : ℕ} (ρ : List FE2) {i : ℕ} (hi : i < 2 ^ n) : (eqArrB n ρ).getD i 0 = eqAtF ρ i := by
  rw [← eqTabB_eq ρ hi]
  unfold eqArrB eqTabB
  split_ifs
  · rfl
  · simp [Array.getD_eq_getD_getElem?, hi]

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

/-- `midWtMultiFB` on prebuilt tables. -/
def midWtArrB (aSeg aLane aSlot : Array FE2) : FE2 :=
  sumRangeFE2 7 fun m => m2B (aSeg.getD m 0) (sumRangeFE2 25 fun l => m2B (aSlot.getD (25 * (m + 1) + l) 0) (aLane.getD l 0))

def midWtMultiFB (rseg rlane ϱ : List FE2) : FE2 :=
  midWtArrB (eqArrB 3 rseg) (eqArrB 5 rlane) (eqArrB 8 ϱ)

theorem midWtMultiFB_eq (rseg rlane ϱ : List FE2) :
    midWtMultiFB rseg rlane ϱ = midWtMultiF rseg rlane ϱ := by
  simp only [midWtMultiFB, midWtArrB, midWtMultiF, sumRangeFE2_eq, m2B_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  rw [eqArrB_getD rseg (by omega)]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun l hl => ?_)
  have hl' := Finset.mem_range.1 hl
  rw [eqArrB_getD ϱ (by omega), eqArrB_getD rlane (by omega)]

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
  let aSeg := eqArrB 3 (c.point.drop h)
  let aSlot := eqArrB 8 ϱ
  spFastMultiB (fun i => aSeg.getD i 0) (fun i => aSlot.getD i 0) (fun i => c.weights.getD i 0) (fun i => sA.getD i 0)

theorem spSumMultiFB_eq : spSumMultiFB = spSumMultiF := by
  funext h c ϱ s
  simp only [spSumMultiFB, spSumMultiF, spFastMultiB_eq, spFastMulti]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  refine congrArg (· * _) (Finset.sum_congr rfl fun m hm => ?_)
  have hm' := Finset.mem_range.1 hm
  rw [eqArrB_getD _ (by omega), eqArrB_getD _ (by omega)]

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
