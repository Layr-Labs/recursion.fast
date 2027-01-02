-- Stage 2D (EV-HPQ2 + FROB6): deployed fast stage-2 verifier (`V.EV.FREVXRF`) agreeing with `layeredVS2 (phasesFEV ...)`.
-- Includes zero-GMP `WRep.rcB` (all 8 sites) and full `m2B` fast twins across `WRep.lanes`, `fPivotNext`,
-- `fCloseR`, `fPivotR`, `fPackRoundsN`, `fRideRounds`, `fRideRoundsN`, `spLayerEndF`, `drvEndFEV`, `spSFB`, `pcFB`.
import SmallCapsS2F
import Lvm6VTwEV
import SmallCapsFastReader
import Lvm6CertMA

set_option autoImplicit false

namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)
open Finset

private theorem rf_u64_bit_eq_testBit (w : UInt64) {z : ℕ} (hz : z < 64) :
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

private theorem rf_sumF_range_filterMap_ite (n : ℕ) (p : ℕ → Bool) (f : ℕ → FE2) :
    sumF ((List.range n).filterMap fun i => if p i then some (f i) else none) =
      ∑ i ∈ Finset.range n, if p i then f i else 0 := by
  rw [E2V.sumF_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.sum_append, ih, Finset.sum_range_succ]
    simp only [List.filterMap_cons, List.filterMap_nil]
    cases p n <;> simp

private theorem rf_sumF_range_map (n : ℕ) (f : ℕ → FE2) :
    sumF ((List.range n).map f) = ∑ i ∈ Finset.range n, f i := by
  rw [E2V.sumF_eq_sum]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-! ## 1. Zero-GMP `WRep.rcB` and `iotaGB` / `projectedFB` -/

/-- `rcOuterF` on `m2B` and zero-GMP bitwise pre-filtered set bits. -/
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
    exact rf_u64_bit_eq_testBit rc (List.mem_range.mp hz)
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
    simp only [WRep.rcB, WRep.rc, rcRefF, sumRangeFE2_eq, rf_sumF_range_filterMap_ite]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [rf_u64_bit_eq_testBit rc (Finset.mem_range.mp hz)]
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  | tro _ A ℓ _ _ => exact rcOuterFB_eq A ℓ rc

/-- `iotaG` on `eqKernelAFB` + `m2B` + `sumRangeFE2`. -/
def iotaGB (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (point : List FE2) (rc : UInt64 → FE2) : FE2 :=
  let segments := eqKernelAFB (point.drop (logSteps - 4))
  sumRangeFE2 sh.segments fun segment =>
    m2B (segments.getD segment 0) (rc (Lvm.keccakRC.getD (sh.depth * (segment + 1) - step - 1) 0))

theorem iotaGB_eq (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (point : List FE2) (rc : UInt64 → FE2) :
    iotaGB sh logSteps step point rc = iotaG sh logSteps step point rc := by
  unfold iotaGB iotaG
  rw [sumRangeFE2_eq, rf_sumF_range_map, eqKernelAFB_eq]
  refine Finset.sum_congr rfl fun seg _ => ?_
  rw [m2B_mul, ← eqKernelAF_toList]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- `projectedF` on `m2B` + `sumRangeFE2`. -/
def projectedFB (mu product : List FE2) : FE2 :=
  sumRangeFE2 LeanVM.Protocol.Verifier.productBits fun c =>
    m2B (sumF ((List.zip mu rmfeProject).filterMap fun (m, mask) =>
      if mask.testBit c then some m else none)) (product.getD c 0)

theorem projectedFB_eq (mu product : List FE2) :
    projectedFB mu product = projectedF (⟨0, mu, [], []⟩ : KClaim FE2) product := by
  unfold projectedFB projectedF
  rw [sumRangeFE2_eq, rf_sumF_range_map]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [m2B_mul]

/-! ## 2. Fast `m2B` `WRep.lanesB`, `pivotCoefEB`, `fPivotNextB`, `oLowFB` -/

@[inline] def khGB (corr : ℕ → FE2) (ℓ : Array FE2) (l : ℕ) : FE2 :=
  m2B (ℓ.getD (Lvm.keccakPi l) 0) (corr (Lvm.keccakRho.getD l 0))

@[inline] def khHB (corr : ℕ → FE2) (ℓ : Array FE2) (l : ℕ) : FE2 :=
  m2B (ℓ.getD (Lvm.keccakPi l) 0) (corr ((Lvm.keccakRho.getD l 0 + 1) % 64))

theorem khGB_eq : khGB = khG := by
  funext corr ℓ l; simp only [khGB, khG, m2B_mul]

theorem khHB_eq : khHB = khH := by
  funext corr ℓ l; simp only [khHB, khH, m2B_mul]

def lanesCFB (corr : ℕ → FE2) (ℓ : Array FE2) : Array FE2 :=
  let g := (Array.range 25).map (khGB corr ℓ)
  let h := (Array.range 25).map (khHB corr ℓ)
  let col (a : Array FE2) (c : ℕ) : FE2 :=
    a.getD c 0 + a.getD (c + 5) 0 + a.getD (c + 10) 0 + a.getD (c + 15) 0 + a.getD (c + 20) 0
  (Array.range 25).map fun m => g.getD m 0 + col g ((m % 5 + 1) % 5) + col h ((m % 5 + 4) % 5)

theorem lanesCFB_eq : lanesCFB = lanesCF := by
  funext corr ℓ; simp only [lanesCFB, lanesCF, khGB_eq, khHB_eq]

def laneRefFB (eqZ w : Array FE2) (l : ℕ) : FE2 :=
  sumRangeFE2 64 fun z => m2B (eqZ.getD z 0) (w.getD (64 * l + z) 0)

theorem laneRefFB_eq (eqZ w : Array FE2) (l : ℕ) :
    laneRefFB eqZ w l = laneRefF eqZ w.toList l := by
  unfold laneRefFB laneRefF
  rw [sumRangeFE2_eq, rf_sumF_range_map, Array.toArray_toList]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [m2B_mul]

def WRep.lanesB : WRep → List FE2 → Array FE2
  | .mat w, q => (Array.range 25).map (laneRefFB (eqKernelAFB q) w)
  | .tro pA _ ℓ _ _, q => lanesCFB (corrAFB (corrTabFB q pA)) ℓ

theorem WRep.lanesB_eq : WRep.lanesB = WRep.lanes := by
  funext W q
  cases W with
  | mat w =>
    simp only [WRep.lanesB, WRep.lanes, eqKernelAFB_eq]
    exact congrArg (fun f => (Array.range 25).map f) (funext (laneRefFB_eq (eqKernelAF q) w))
  | tro pA _ ℓ _ _ =>
    simp only [WRep.lanesB, WRep.lanes, lanesCFB_eq, corrAFB_eq, corrTabFB_eq]

@[inline] def rowBcB (w e : ℕ → FE2) (x : ℕ) : FE2 :=
  if x = 1 then m2B (e 0) (w 4) + m2B (e 1) (w 0)
  else if x = 3 then m2B (e 1) (w 1) + m2B (e 2) (w 2)
  else if x = 4 then m2B (e 0) (w 3)
  else 0

theorem rowBcB_eq (w e : ℕ → FE2) (x : ℕ) : rowBcB w e x = Lvm6.KH.rowBc w e x := by
  unfold rowBcB Lvm6.KH.rowBc
  split_ifs <;> simp only [m2B_mul]

@[inline] def bCoefB (κ : FE2) (W e : ℕ → FE2) (l : ℕ) : FE2 :=
  rowBcB (fun x => W (x + 5 * (l / 5))) (fun i => e (i + 3 * (l / 5))) (l % 5) +
    m2B (e 15) (m2B κ (W l + W (Lvm6.KH.laneAlong l 3)))

theorem bCoefB_eq (κ : FE2) (W e : ℕ → FE2) (l : ℕ) : bCoefB κ W e l = Lvm6.KH.bCoef κ W e l := by
  unfold bCoefB Lvm6.KH.bCoef
  rw [rowBcB_eq, m2B_mul, m2B_mul]

def pivotCoefEB (κ : FE2) (W e0 e1 : ℕ → FE2) (m0 m1 beta : FE2) (l : ℕ) : FE2 :=
  m2B m0 (bCoefB κ W e0 l) + m2B m1 (bCoefB κ W e1 l) +
    m2B beta (Lvm6.KH.aCoef e0 l + m2B beta (Lvm6.KH.aCoef e1 l))

theorem pivotCoefEB_eq (κ : FE2) (W e0 e1 : ℕ → FE2) (m0 m1 beta : FE2) (l : ℕ) :
    pivotCoefEB κ W e0 e1 m0 m1 beta l = pivotCoefE κ W e0 e1 m0 m1 beta l := by
  unfold pivotCoefEB pivotCoefE
  simp only [bCoefB_eq, m2B_mul]

def fPivotNextB (c : LClaim) (s : FE2) (point rz ρ : List FE2) (v m0 m1 beta : FE2) : LClaim :=
  let Wl := c.W.lanesB (z6 rz)
  let e0 := eqKernelAFB (ρ ++ [0])
  let e1 := eqKernelAFB (ρ ++ [1])
  let coef := (Array.range 25).map
    (pivotCoefEB (sumF (instWeightsF s)) (fun i => Wl.getD i 0) (fun o => e0.getD o 0) (fun o => e1.getD o 0)
      m0 m1 beta)
  ⟨v + m2B beta (m0 + m2B beta (m1 + e1.getD 15 0)), instWeightsF s, point,
    .tro (z6 rz) (eqKernelAFB (z6 rz)) coef (z6_length _) (eqKernelAFB_eq (z6 rz))⟩

theorem fPivotNextB_eq : fPivotNextB = fPivotNext := by
  funext c s point rz ρ v m0 m1 beta
  simp only [fPivotNextB, fPivotNext, WRep.lanesB_eq, eqKernelAFB_eq, m2B_mul]
  congr 1; congr 1; exact congrArg (fun f => (Array.range 25).map f) (funext (pivotCoefEB_eq _ _ _ _ _ _ _))

def oLowFB (u : FE2) (dd : List FE2) : List FE2 :=
  (List.range 4).map fun m => m2B (1 + u) (dd.getD m 0) + m2B u (dd.getD (4 + m) 0)

theorem oLowFB_eq (u : FE2) (dd : List FE2) : oLowFB u dd = oLowF u dd := by
  simp only [oLowFB, oLowF, m2B_mul]

def wBatchFB (γ : FE2) (v : List FE2) : FE2 :=
  v.getD 0 0 + m2B γ (v.getD 1 0) + m2B (m2B γ γ) (v.getD 2 0)

theorem wBatchFB_eq (γ : FE2) (v : List FE2) : wBatchFB γ v = wBatchF γ v := by
  simp only [wBatchFB, wBatchF, m2B_mul, sq]

def wGFB (γ : FE2) (vs : List FE2) : FE2 :=
  vs.getD 0 0 + m2B γ (vs.getD 1 0) + m2B (m2B γ γ) (vs.getD 2 0 + vs.getD 3 0)

theorem wGFB_eq (γ : FE2) (vs : List FE2) : wGFB γ vs = wGF γ vs := by
  simp only [wGFB, wGF, m2B_mul, sq]

def fRoundPolyB (count : ℕ) (claim : FE2) : Option FE2 → VF (List FE2)
  | none => VF.bind fReadF fun c0 => VF.bind (fE2Reads (count - 2)) fun tail =>
      VF.pure (c0 :: (claim + sumF tail) :: tail)
  | some r => VF.bind (fE2Reads (count - 1)) fun tail => VF.pure ((claim + m2B r (sumF tail)) :: tail)

theorem fRoundPolyB_eq : fRoundPolyB = fRoundPoly := by
  funext count claim mode
  cases mode <;> simp only [fRoundPolyB, fRoundPoly, m2B_mul]

def fPackRoundsNB (g : ℕ) : List FE2 → FE2 → VF (FE2 × List FE2)
  | [], value => VF.pure (value, [])
  | r :: rs, value => VF.bind (fRoundPolyB 3 value (some r)) fun msg => VF.bind (fE2Sample g) fun c =>
      VF.bind (fPackRoundsNB g rs (polyEvalFB msg c)) fun res => VF.pure (res.1, c :: res.2)

theorem fPackRoundsNB_eq : fPackRoundsNB = fPackRoundsN := by
  funext g rs
  induction rs with
  | nil => funext v; rfl
  | cons r rs ih =>
    funext v
    simp only [fPackRoundsNB, fPackRoundsN, fRoundPolyB_eq, polyEvalFB_eq, ih]

def fVacRoundsB (g : ℕ) (claim : FE2) (count : ℕ) : ℕ → VF (List FE2 × FE2)
  | 0 => VF.pure ([], claim)
  | n + 1 => VF.bind (fRoundPolyB count claim none) fun _ => VF.bind (fE2Sample g) fun _ =>
      VF.bind (fVacRoundsB g claim count n) fun res => VF.pure (0 :: res.1, res.2)

theorem fVacRoundsB_eq : fVacRoundsB = fVacRounds := by
  funext g claim count n
  induction n with
  | zero => rfl
  | succ n ih => simp only [fVacRoundsB, fVacRounds, fRoundPolyB_eq, ih]

end Lvm6.V

namespace Lvm6.K.RideP
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open RecursionFast Lvm Lvm.E2V Lvm6.KPack Lvm6.V
variable {σF : Type}

/-! ## 3. Fast `m2B` host rounds, close, pivot, and sponge/driver ends -/

def eqPreFB : List FE2 → List FE2 → FE2
  | r :: rs, a :: as => m2B (1 + r + a) (eqPreFB rs as)
  | _, _ => 1

theorem eqPreFB_eq : ∀ a b : List FE2, eqPreFB a b = eqPreF a b
  | [], b => by cases b <;> rfl
  | _ :: _, [] => rfl
  | r :: rs, a :: as => by simp only [eqPreFB, eqPreF, m2B_mul, eqPreFB_eq rs as]

/-- Zero-list `weightedRefFB` directly on `Array FE2`. -/
def weightedRefArrB (eqZ eqL w : Array FE2) : FE2 :=
  sumRangeFE2 25 fun l =>
    m2B (eqL.getD l 0) (sumRangeFE2 64 fun z => m2B (eqZ.getD z 0) (w.getD (64 * l + z) 0))

theorem weightedRefArrB_eq (eqZ eqL w : Array FE2) :
    weightedRefArrB eqZ eqL w = weightedRefFB eqZ eqL w.toList := by
  unfold weightedRefArrB weightedRefFB
  rw [Array.toArray_toList, sumRangeFE2_eq, rf_sumF_range_map]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sumRangeFE2_eq, rf_sumF_range_map]

/-- Zero-list `outerUGFB` returning `Array FE2`. -/
def outerUGArrB (A laneW : Array FE2) : Array FE2 :=
  Array.ofFn fun (j : Fin LeanVM.Protocol.Verifier.keccakBits) =>
    m2B (A.getD (j.val % 64) 0) (laneW.getD (j.val / 64) 0)

theorem outerUGArrB_eq (A laneW : Array FE2) :
    outerUGArrB A laneW = (outerUGFB A laneW).toArray := by
  apply Array.ext
  · simp [outerUGArrB, outerUGFB]; rfl
  · intro i h1 h2
    simp [outerUGArrB, outerUGFB]

/-- Zero-list `linearTransposeF` operating directly on `Array FE2` (`Array.ofFn`). -/
def linearTransposeArrB (w : Array FE2) : Array FE2 :=
  let g : Array FE2 := (List.range 25).foldl (fun g lane => (List.range 64).foldl (fun g z =>
    g.setIfInBounds (64 * lane + z)
      (w.getD (64 * Lvm.keccakPi lane + (z + Lvm.keccakRho.getD lane 0) % 64) 0)) g)
    (Array.replicate LeanVM.Protocol.Verifier.keccakBits 0)
  let columns : Array FE2 := Array.ofFn fun (idx : Fin 320) =>
    let x := idx.val / 64
    let z := idx.val % 64
    g.getD (64 * x + z) 0 + g.getD (64 * (x + 5) + z) 0 + g.getD (64 * (x + 10) + z) 0 +
      g.getD (64 * (x + 15) + z) 0 + g.getD (64 * (x + 20) + z) 0
  Array.ofFn fun (idx : Fin LeanVM.Protocol.Verifier.keccakBits) =>
    let lane := idx.val / 64
    let z := idx.val % 64
    g.getD (64 * lane + z) 0 + columns.getD (64 * ((lane % 5 + 1) % 5) + z) 0 +
      columns.getD (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0

private theorem sum5_eq_sumF (f : ℕ → FE2) :
    f 0 + f 1 + f 2 + f 3 + f 4 = sumF ((List.range 5).map f) := by
  simp [sumF, List.range_succ, add_assoc]

private theorem flatMap_range64_toArray (m : ℕ) (f : ℕ → ℕ → FE2) :
    Array.ofFn (fun (idx : Fin (m * 64)) => f (idx.val / 64) (idx.val % 64)) =
      ((List.range m).flatMap fun a => (List.range 64).map fun b => f a b).toArray := by
  apply Array.ext
  · simp [List.length_flatMap, List.map_const', List.sum_replicate]
  · intro i h1 h2
    simp only [Array.getElem_ofFn, List.getElem_toArray]
    have hlt : i < m * 64 := by simpa using h1
    have hq : i / 64 < m := Nat.div_lt_of_lt_mul (by omega)
    have hr : i % 64 < 64 := Nat.mod_lt i (by omega)
    have hpart : (List.range m).flatMap (fun a => (List.range 64).map (fun b => f a b)) =
        ((List.range (i / 64)).flatMap (fun a => (List.range 64).map (fun b => f a b))) ++
        ((List.range 64).map (fun b => f (i / 64) b)) ++
        (((List.range m).drop (i / 64 + 1)).flatMap (fun a => (List.range 64).map (fun b => f a b))) := by
      have hsplit : List.range m = List.range (i / 64) ++ [i / 64] ++ (List.range m).drop (i / 64 + 1) := by
        apply List.ext_getElem
        · simp [List.length_drop]; omega
        · intro k hk1 hk2
          by_cases hkA : k < i / 64
          · simp [List.getElem_append_left, hkA]
          · by_cases hkB : k = i / 64
            · subst hkB; simp [List.getElem_append_right]
            · rw [List.getElem_append_right (by simp; omega)]
              simp [List.getElem_drop]; omega
      conv_lhs => rw [hsplit]
      simp [List.flatMap_append]
    have hlen1 : ((List.range (i / 64)).flatMap (fun a => (List.range 64).map (fun b => f a b))).length =
        (i / 64) * 64 := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate]
    have hlen2 : ((List.range 64).map (fun b => f (i / 64) b)).length = 64 := by simp
    rw [List.getElem_of_eq hpart,
      List.getElem_append_left (by rw [List.length_append, hlen1, hlen2]; omega),
      List.getElem_append_right (by rw [hlen1]; omega)]
    simp [hlen1, show i - i / 64 * 64 = i % 64 by omega]

theorem linearTransposeArrB_eq (w : List FE2) :
    linearTransposeArrB w.toArray = (linearTransposeF w).toArray := by
  unfold linearTransposeArrB linearTransposeF
  dsimp only
  set g : Array FE2 := (List.range 25).foldl (fun g lane => (List.range 64).foldl (fun g z =>
    g.setIfInBounds (64 * lane + z)
      (w.toArray.getD (64 * Lvm.keccakPi lane + (z + Lvm.keccakRho.getD lane 0) % 64) 0)) g)
    (Array.replicate LeanVM.Protocol.Verifier.keccakBits 0)
  have hcols : (Array.ofFn fun (idx : Fin 320) =>
      let x := idx.val / 64
      let z := idx.val % 64
      g.getD (64 * x + z) 0 + g.getD (64 * (x + 5) + z) 0 + g.getD (64 * (x + 10) + z) 0 +
        g.getD (64 * (x + 15) + z) 0 + g.getD (64 * (x + 20) + z) 0) =
      ((List.range 5).flatMap fun x => (List.range 64).map fun z =>
        sumF ((List.range 5).map fun y => g.getD (64 * (x + 5 * y) + z) 0)).toArray := by
    have h := flatMap_range64_toArray 5 (fun x z => sumF ((List.range 5).map fun y => g.getD (64 * (x + 5 * y) + z) 0))
    rw [← h]
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_ofFn]
      rw [← sum5_eq_sumF (fun y => g.getD (64 * (i / 64 + 5 * y) + i % 64) 0)]
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  rw [hcols]
  exact flatMap_range64_toArray 25 (fun lane z =>
    g.getD (64 * lane + z) 0 +
      (((List.range 5).flatMap fun x => (List.range 64).map fun z =>
        sumF ((List.range 5).map fun y => g.getD (64 * (x + 5 * y) + z) 0)).toArray).getD
        (64 * ((lane % 5 + 1) % 5) + z) 0 +
      (((List.range 5).flatMap fun x => (List.range 64).map fun z =>
        sumF ((List.range 5).map fun y => g.getD (64 * (x + 5 * y) + z) 0)).toArray).getD
        (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0)

def batchWArrB (p : List FE2) (beta : FE2) : Array FE2 :=
  if p.length = 11 then outerUGArrB (eqKernelAFB (p.take 6)) (laneWAB (eqKernelAFB (p.drop 6)) beta)
  else (batchWF p beta).toArray

theorem batchWArrB_eq (p : List FE2) (beta : FE2) :
    batchWArrB p beta = (batchWFast p beta).toArray := by
  unfold batchWArrB batchWFast
  split_ifs
  · simp only [outerUGArrB_eq, outerUGFB_eq, laneWAB_eq, eqKernelAFB_eq]
  · rfl

def dotKFastArrB (lv : List FE2) (w : Array FE2) : FE2 :=
  if lv.length = 11 then weightedRefArrB (eqKernelAFB (lv.take 6)) (eqKernelAFB (lv.drop 6)) w
  else dotF ((eqKernelF lv).take LeanVM.Protocol.Verifier.keccakBits) w.toList

theorem dotKFastArrB_eq (lv : List FE2) (w : Array FE2) :
    dotKFastArrB lv w = dotKFast lv w.toList := by
  unfold dotKFastArrB dotKFast
  split_ifs
  · simp only [weightedRefArrB_eq, weightedRefFB_eq, eqKernelAFB_eq]
  · rfl

def spLayerEndFB (pt : List FE2) (d : RStF) : VF (FE2 × RStF) :=
  VF.bind (fE2Reads 3) fun t => VF.bind (fE2Sample gC2) fun beta =>
  VF.pure (m2B (eqPreFB d.cl.point (pt.take d.cl.point.length))
      (m2B (dotKFastArrB (pt.drop d.cl.point.length) d.cl.W.arrB)
        (t.getD 0 0 + m2B (1 + t.getD 1 0) (t.getD 2 0))),
    { d with cl := ⟨t.getD 0 0 + m2B beta (t.getD 1 0 + m2B beta (t.getD 2 0)), [], pt.take d.cl.point.length,
      .mat (linearTransposeArrB (batchWArrB (pt.drop d.cl.point.length) beta))⟩ })

theorem spLayerEndFB_eq : spLayerEndFB = spLayerEndF := by
  funext pt d
  simp only [spLayerEndFB, spLayerEndF, eqPreFB_eq, dotKFastArrB_eq, WRep.arrB_eq,
    batchWArrB_eq, linearTransposeArrB_eq, m2B_mul]

def eqEvalFB (left right : List FE2) : FE2 :=
  (List.zipWith (fun x z => 1 + x + z) left right).foldl m2B 1

theorem eqEvalFB_eq (left right : List FE2) : eqEvalFB left right = eqEvalF left right := by
  unfold eqEvalFB eqEvalF
  rw [show m2B = (· * ·) from funext₂ m2B_mul]

def linkVB (kchal pt vals : List FE2) : FE2 :=
  m2B (contShiftHB SP.contRows6 (kchal.take hS) pt) (vals.getD 0 0) +
    m2B (eqEvalFB (kchal.take hS) pt) (vals.getD 1 0 + vals.getD 2 0 + m2B (selXF 10 pt) (vals.getD 3 0))

theorem linkVB_eq (kchal pt vals : List FE2) : linkVB kchal pt vals = linkV kchal pt vals := by
  unfold linkVB linkV
  rw [contShiftHB_eq, contShiftH_eq, contShiftFast_eq, eqEvalFB_eq]
  simp only [m2B_mul]

def drvStartFRF : Ride.Rider → RStF → FE2
  | .zc, _ => 0
  | .wire, d => wBatchFB d.γ d.abc
  | .spL0, d => d.cl.value + KB.iotaGB hS (spStep .spL0) d.cl.point d.cl.W.rcB
  | .spL1, d => d.cl.value + KB.iotaGB hS (spStep .spL1) d.cl.point d.cl.W.rcB
  | .spL2, d => d.cl.value + KB.iotaGB hS (spStep .spL2) d.cl.point d.cl.W.rcB
  | .spL3, d => d.cl.value + KB.iotaGB hS (spStep .spL3) d.cl.point d.cl.W.rcB
  | .spL4, d => d.cl.value + KB.iotaGB hS (spStep .spL4) d.cl.point d.cl.W.rcB
  | .spL5, d => d.cl.value + KB.iotaGB hS (spStep .spL5) d.cl.point d.cl.W.rcB
  | .spEnd, d => d.cl.value
  | .spOut, d => d.cst
  | .link, _ => 0

theorem drvStartFRF_eq : drvStartFRF = drvStartF := by
  funext r d
  cases r <;> simp only [drvStartFRF, drvStartF, WRep.rcB_eq, wBatchFB_eq]

def fJoinsB (DF : DriverF σF) (st : StF σF) :
    List Ride.Stretch → FE2 → List (Ride.Rider × FE2) → VF (FE2 × List (Ride.Rider × FE2))
  | [], c, acts => VF.pure (c, acts)
  | s :: ss, c, acts => VF.bind (fE2Sample gJoin) fun μ =>
      fJoinsB DF st ss (c + m2B μ (if s.k₀ = 0 then DF.start s.r st.d else st.held s.r)) ((s.r, μ) :: acts)

theorem fJoinsB_eq : @fJoinsB σF = @fJoins σF := by
  funext DF st ss
  induction ss with
  | nil => funext c acts; rfl
  | cons s ss ih =>
    funext c acts
    simp only [fJoinsB, fJoins, m2B_mul, ih]

def fEndsB (DF : DriverF σF) (acts : List (Ride.Rider × FE2)) :
    List Ride.Stretch → FE2 → StF σF → VF (FE2 × StF σF)
  | [], c, st => VF.pure (c, st)
  | s :: ss, c, st => VF.bind (DF.endP s.r (st.pts s.r) st.d) fun ed =>
      fEndsB DF acts ss (c + m2B (muOfF acts s.r) ed.1) { st with d := ed.2 }

theorem fEndsB_eq : @fEndsB σF = @fEnds σF := by
  funext DF acts ss
  induction ss with
  | nil => funext c st; rfl
  | cons s ss ih =>
    funext c st
    simp only [fEndsB, fEnds, m2B_mul, ih]

def fRideRoundsB (DF : DriverF σF) (P : List Ride.Stretch) (L : ℕ) :
    List ℕ → FE2 → List (Ride.Rider × FE2) → StF σF →
      VF (List FE2 × FE2 × List (Ride.Rider × FE2) × StF σF)
  | [], c, acts, st => VF.pure ([], c, acts, st)
  | h :: hs, c, acts, st =>
    VF.bind (fJoinsB DF st (startsAt P L h) c acts) fun ja =>
    VF.bind (fRoundPolyB 4 ja.1 none) fun msg => VF.bind (fE2Sample gC3) fun x =>
    VF.bind (fEndsB DF ja.2 (endingAt P L h) (polyEvalFB msg x) (fBindPt P L h x st)) fun ec =>
    VF.bind (fRideRoundsB DF P L hs ec.1 ja.2 ec.2) fun res => VF.pure (x :: res.1, res.2)

theorem fRideRoundsB_eq : @fRideRoundsB σF = @fRideRounds σF := by
  funext DF P L hs
  induction hs with
  | nil => funext c acts st; rfl
  | cons h hs ih =>
    funext c acts st
    simp only [fRideRoundsB, fRideRounds, fJoinsB_eq, fRoundPolyB_eq, fEndsB_eq, polyEvalFB_eq, ih]

def fRideRoundsNB (DF : DriverF σF) (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ) :
    List ℕ → FE2 → List (Ride.Rider × FE2) → StF σF →
      VF (List FE2 × FE2 × List (Ride.Rider × FE2) × StF σF)
  | [], c, acts, st => VF.pure ([], c, acts, st)
  | h :: hs, c, acts, st =>
    VF.bind (fJoinsB DF st (startsAt P L h) c acts) fun ja =>
    VF.bind (fRoundPolyB (cnt h) ja.1 none) fun msg => VF.bind (fE2Sample gC3) fun x =>
    VF.bind (fEndsB DF ja.2 (endingAt P L h) (polyEvalFB msg x) (fBindPt P L h x st)) fun ec =>
    VF.bind (fRideRoundsNB DF P L cnt hs ec.1 ja.2 ec.2) fun res => VF.pure (x :: res.1, res.2)

theorem fRideRoundsNB_eq : @fRideRoundsNB σF = @fRideRoundsN σF := by
  funext DF P L cnt hs
  induction hs with
  | nil => funext c acts st; rfl
  | cons h hs ih =>
    funext c acts st
    simp only [fRideRoundsNB, fRideRoundsN, fJoinsB_eq, fRoundPolyB_eq, fEndsB_eq, polyEvalFB_eq, ih]

def fRoundsRB (DF : DriverF σF) (P : List Ride.Stretch) (L : ℕ) (v : FE2) (st : StF σF) :
    VF (List FE2 × FE2 × List (Ride.Rider × FE2) × StF σF) :=
  if L = 0 then
    VF.bind (fRideRoundsB DF P L (List.range 8) v [] st) fun rr =>
      VF.bind (fVacRoundsB gC3 rr.2.1 4 3) fun w => VF.pure (rr.1 ++ w.1, w.2, rr.2.2.1, rr.2.2.2)
  else fRideRoundsB DF P L (List.range 11) v [] st

theorem fRoundsRB_eq : @fRoundsRB σF = @fRoundsR σF := by
  funext DF P L v st
  simp only [fRoundsRB, fRoundsR, fRideRoundsB_eq, fVacRoundsB_eq]

def fBsumB (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (bs : List FE2) : FE2 :=
  (List.zipWith (fun (sx : Ride.Stretch) b => m2B (muOfF acts sx.r) b) (inflightAt P L) bs).sum

theorem fBsumB_eq : fBsumB = fBsum := by
  funext P L acts bs
  simp only [fBsumB, fBsum, m2B_mul]

private def prodB : List FE2 → FE2
  | [] => 1
  | x :: xs => m2B x (prodB xs)

private theorem prodB_eq : ∀ l : List FE2, prodB l = l.prod
  | [] => rfl
  | x :: xs => by simp only [prodB, List.prod_cons, m2B_mul, prodB_eq xs]

def heldFacFB (nh : ℕ) (s : Ride.Stretch) (xs : List FE2) : FE2 :=
  prodB ((List.range' (s.h₀ + s.n) (nh - (s.h₀ + s.n))).map fun h => xs.getD h 0)

theorem heldFacFB_eq (nh : ℕ) (s : Ride.Stretch) (xs : List FE2) : heldFacFB nh s xs = heldFacF nh s xs :=
  prodB_eq _

def fBsumPB (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (nh : ℕ) (xs : List FE2)
    (bs : List FE2) : FE2 :=
  (List.zipWith (fun (sx : Ride.Stretch) b => m2B (m2B (muOfF acts sx.r) (heldFacFB nh sx xs)) b)
    (inflightAt P L) bs).sum

theorem fBsumPB_eq : fBsumPB = fBsumP := by
  funext P L acts nh xs bs
  simp only [fBsumPB, fBsumP, heldFacFB_eq, m2B_mul]

def fCloseRB (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (st : StF σF) (c : LClaim) (s : FE2)
    (point : List FE2) (lv : List FE2 × FE2) : VF (LClaim × StF σF) :=
  VF.bind (fE2Reads 3) fun t =>
  VF.bind (fE2Reads (inflightAt P L).length) fun bs =>
  VF.guard (decide (m2B (c.W.dotB (z6 lv.1) (eqKernelAFB (z6 lv.1)) (eqKernelAFB (lv.1.drop 6)))
      (m2B (sumF (instWeightsF s)) (t.getD 0 0) + m2B (sumF (instWeightsF s) + t.getD 1 0) (t.getD 2 0)) =
      lv.2 + fBsumB P L acts bs)) <|
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure (⟨t.getD 0 0 + m2B beta (t.getD 1 0 + m2B beta (t.getD 2 0)), instWeightsF s, point,
    .tro (z6 lv.1) (eqKernelAFB (z6 lv.1)) (laneWAB (eqKernelAFB (lv.1.drop 6)) beta) (z6_length _) (eqKernelAFB_eq (z6 lv.1))⟩,
    { st with held := heldOfF P L st.held bs })

theorem fCloseRB_eq : @fCloseRB σF = @fCloseR σF := by
  funext P L acts st c s point lv
  simp only [fCloseRB, fCloseR, WRep.dotB_eq, eqKernelAFB_eq, laneWAB_eq, fBsumB_eq, m2B_mul]

def fPivotRB (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (st : StF σF) (c : LClaim) (s : FE2)
    (point : List FE2) (lv : List FE2 × FE2) : VF (LClaim × StF σF) :=
  VF.bind (fE2Reads 2) fun m =>
  VF.bind (fE2Reads (inflightAt P L).length) fun bs =>
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure (fPivotNextB c s point (lv.1.take 6) (lv.1.drop 6) (lv.2 + fBsumPB P L acts 9 lv.1 bs) (m.getD 0 0)
      (m.getD 1 0) beta,
    { st with held := heldOfF P L st.held bs })

theorem fPivotRB_eq : @fPivotRB σF = @fPivotR σF := by
  funext P L acts st c s point lv
  simp only [fPivotRB, fPivotR, fPivotNextB_eq, fBsumPB_eq]

def fLayerRRF (DF : DriverF σF) (P : List Ride.Stretch) (κ L : ℕ) (c : LClaim) (st : StF σF) :
    VF (LClaim × StF σF) :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedFB c.mu product +
      m2B (iotaGB Shape.tape κ L c.point c.W.rcB) (sumF c.mu) = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsNB gC3 c.point (polyEvalFB product s)) fun vp =>
  VF.bind (fRoundsRB DF P L vp.1 st) fun rr =>
  fCloseRB P L rr.2.2.1 rr.2.2.2 c s vp.2 (rr.1, rr.2.1)

theorem fLayerRRF_eq : @fLayerRRF σF = @fLayerR σF := by
  funext DF P κ L c st
  simp only [fLayerRRF, fLayerR, projectedFB_eq, iotaGB_eq, WRep.rcB_eq, m2B_mul,
    fPackRoundsNB_eq, polyEvalFB_eq, fRoundsRB_eq, fCloseRB_eq]

def fLayerRHRF (DF : DriverF σF) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L : ℕ) (c : LClaim)
    (st : StF σF) : VF (LClaim × StF σF) :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedFB c.mu product +
      m2B (iotaGB Shape.tape κ L c.point c.W.rcB) (sumF c.mu) = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsNB gC3 c.point (polyEvalFB product s)) fun vp =>
  VF.bind (fRideRoundsNB DF P L (cntR kd P L) (List.range 9) vp.1 [] st) fun rr =>
  fPivotRB P L rr.2.2.1 rr.2.2.2 c s vp.2 (rr.1, rr.2.1)

theorem fLayerRHRF_eq : @fLayerRHRF σF = @fLayerRH σF := by
  funext DF kd P κ L c st
  simp only [fLayerRHRF, fLayerRH, projectedFB_eq, iotaGB_eq, WRep.rcB_eq, m2B_mul,
    fPackRoundsNB_eq, polyEvalFB_eq, fRideRoundsNB_eq, fPivotRB_eq]

def fLayerRKRF (kd : ℕ → Ride.LKind) (DF : DriverF σF) (P : List Ride.Stretch) (κ L : ℕ) (c : LClaim)
    (st : StF σF) : VF (LClaim × StF σF) :=
  match kd L with
  | .K => fLayerRRF DF P κ L c st
  | .H => fLayerRHRF DF kd P κ L c st

theorem fLayerRKRF_eq : @fLayerRKRF σF = @fLayerRK σF := by
  funext kd DF P κ L c st
  simp only [fLayerRKRF, fLayerRK, fLayerRRF_eq, fLayerRHRF_eq]
  rfl

def fLayersRKRF (kd : ℕ → Ride.LKind) (DF : DriverF σF) (P : List Ride.Stretch) (κ : ℕ) :
    List ℕ → LClaim → StF σF → VF (LClaim × StF σF)
  | [], c, st => VF.pure (c, st)
  | L :: Ls, c, st => VF.bind (fLayerRKRF kd DF P κ L c st) fun r => fLayersRKRF kd DF P κ Ls r.1 r.2

theorem fLayersRKRF_eq : @fLayersRKRF σF = @fLayersRK σF := by
  funext kd DF P κ Ls
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
    funext c st
    simp only [fLayersRKRF, fLayersRK, fLayerRKRF_eq, ih]

/-! ## 4. Table-backed `(Ride.kdH, Ride.PH)` schedule + array-backed `lBindPt` (zero `ridersAt` & closure chains) -/
private theorem ofTab_allR {α : Type} (d : α) (f : Ride.Rider → α) (r : Ride.Rider) :
    Adv2.ofTab d (Adv2.allR.map f).toArray r = f r := by
  cases r <;> rfl

def lBindPtB (rs : List (Ride.Rider × Nat)) (x : FE2) (st : StF σF) : StF σF :=
  { st with pts := Adv2.ofTab [] (Adv2.allR.map fun r =>
      if rs.any (fun rk => rk.1 == r) then st.pts r ++ [x] else st.pts r).toArray }

private theorem lBindPtB_eq (P : List Ride.Stretch) (L h : ℕ) (x : FE2) (st : StF σF) :
    lBindPtB (Ride.ridersAt P L h) x st = fBindPt P L h x st := by
  cases st
  simp only [lBindPtB, fBindPt, StF.mk.injEq, true_and, and_true]
  funext r
  rw [ofTab_allR]

private theorem flatMap_range11_getD {α : Type} (d : α) (f : ℕ → ℕ → α) {L h : ℕ} (hL : L < 24) (hh : h < 11) :
    (((List.range 24).flatMap fun a => (List.range 11).map fun b => f a b).toArray).getD (11 * L + h) d = f L h := by
  have hlt : 11 * L + h < 24 * 11 := by omega
  have hlen : ((List.range 24).flatMap fun a => (List.range 11).map fun b => f a b).length = 24 * 11 := by
    simp [List.length_flatMap, List.map_const']
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hlen]; omega), Option.getD_some, List.getElem_toArray]
  have hsplit : List.range 24 = List.range L ++ [L] ++ (List.range 24).drop (L + 1) := by
    apply List.ext_getElem
    · simp [List.length_drop]; omega
    · intro k hk1 hk2
      by_cases hkA : k < L
      · simp [List.getElem_append_left, hkA]
      · by_cases hkB : k = L
        · subst hkB; simp [List.getElem_append_right]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [List.getElem_drop]; omega
  have hpart : (List.range 24).flatMap (fun a => (List.range 11).map fun b => f a b) =
      ((List.range L).flatMap (fun a => (List.range 11).map fun b => f a b)) ++
      ((List.range 11).map fun b => f L b) ++
      (((List.range 24).drop (L + 1)).flatMap (fun a => (List.range 11).map fun b => f a b)) := by
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append]
  have hlen1 : ((List.range L).flatMap (fun a => (List.range 11).map fun b => f a b)).length = L * 11 := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate]
  have hlen2 : ((List.range 11).map fun b => f L b).length = 11 := by simp
  rw [List.getElem_of_eq hpart,
    List.getElem_append_left (by rw [List.length_append, hlen1, hlen2]; omega),
    List.getElem_append_right (by rw [hlen1]; omega)]
  simp [hlen1, show 11 * L + h - L * 11 = h by omega]

private theorem schedTabH_getD {L h : ℕ} (hL : L < 24) (hh : h < 11) :
    Adv2.schedTabH.getD (11 * L + h) ⟨[], [], []⟩ =
      ⟨startsAt Ride.PH L h, endingAt Ride.PH L h, Ride.ridersAt Ride.PH L h⟩ :=
  flatMap_range11_getD _ _ hL hh

private theorem cntTabH_getD {L h : ℕ} (hL : L < 24) (hh : h < 11) :
    Adv2.cntTabH.getD (11 * L + h) 0 = cntR Ride.kdH Ride.PH L h :=
  flatMap_range11_getD _ _ hL hh

private theorem inflTabH_getD {L : ℕ} (hL : L < 24) :
    Adv2.inflTabH.getD L [] = inflightAt Ride.PH L := by
  unfold Adv2.inflTabH Adv2.inflTabOf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_toArray]
  simp

def fRideRoundsHB (DF : DriverF σF) (L : ℕ) :
    List ℕ → FE2 → List (Ride.Rider × FE2) → StF σF →
      VF (List FE2 × FE2 × List (Ride.Rider × FE2) × StF σF)
  | [], c, acts, st => VF.pure ([], c, acts, st)
  | h :: hs, c, acts, st =>
    let sc := Adv2.schedTabH.getD (11 * L + h) ⟨[], [], []⟩
    VF.bind (fJoinsB DF st sc.starts c acts) fun ja =>
    VF.bind (fRoundPolyB 4 ja.1 none) fun msg => VF.bind (fE2Sample gC3) fun x =>
    VF.bind (fEndsB DF ja.2 sc.ends (polyEvalFB msg x) (lBindPtB sc.riders x st)) fun ec =>
    VF.bind (fRideRoundsHB DF L hs ec.1 ja.2 ec.2) fun res => VF.pure (x :: res.1, res.2)

private theorem fRideRoundsHB_eq (DF : DriverF σF) {L : ℕ} (hL : L < 24) :
    ∀ (hs : List ℕ), (∀ h ∈ hs, h < 11) → ∀ c acts st,
      fRideRoundsHB DF L hs c acts st = fRideRoundsB DF Ride.PH L hs c acts st
  | [], _, _, _, _ => rfl
  | h :: hs, hlt, c, acts, st => by
    have hh : h < 11 := hlt h (by simp)
    have hrest : ∀ h' ∈ hs, h' < 11 := fun h' hm => hlt h' (by simp [hm])
    simp only [fRideRoundsHB, fRideRoundsB, schedTabH_getD hL hh, lBindPtB_eq]
    congr 1; funext ja; congr 1; funext msg; congr 1; funext x; congr 1; funext ec
    rw [fRideRoundsHB_eq DF hL hs hrest]

def fRideRoundsNHB (DF : DriverF σF) (L : ℕ) :
    List ℕ → FE2 → List (Ride.Rider × FE2) → StF σF →
      VF (List FE2 × FE2 × List (Ride.Rider × FE2) × StF σF)
  | [], c, acts, st => VF.pure ([], c, acts, st)
  | h :: hs, c, acts, st =>
    let sc := Adv2.schedTabH.getD (11 * L + h) ⟨[], [], []⟩
    VF.bind (fJoinsB DF st sc.starts c acts) fun ja =>
    VF.bind (fRoundPolyB (Adv2.cntTabH.getD (11 * L + h) 0) ja.1 none) fun msg => VF.bind (fE2Sample gC3) fun x =>
    VF.bind (fEndsB DF ja.2 sc.ends (polyEvalFB msg x) (lBindPtB sc.riders x st)) fun ec =>
    VF.bind (fRideRoundsNHB DF L hs ec.1 ja.2 ec.2) fun res => VF.pure (x :: res.1, res.2)

private theorem fRideRoundsNHB_eq (DF : DriverF σF) {L : ℕ} (hL : L < 24) :
    ∀ (hs : List ℕ), (∀ h ∈ hs, h < 11) → ∀ c acts st,
      fRideRoundsNHB DF L hs c acts st = fRideRoundsNB DF Ride.PH L (cntR Ride.kdH Ride.PH L) hs c acts st
  | [], _, _, _, _ => rfl
  | h :: hs, hlt, c, acts, st => by
    have hh : h < 11 := hlt h (by simp)
    have hrest : ∀ h' ∈ hs, h' < 11 := fun h' hm => hlt h' (by simp [hm])
    simp only [fRideRoundsNHB, fRideRoundsNB, schedTabH_getD hL hh, cntTabH_getD hL hh, lBindPtB_eq]
    congr 1; funext ja; congr 1; funext msg; congr 1; funext x; congr 1; funext ec
    rw [fRideRoundsNHB_eq DF hL hs hrest]

def fCloseRHB (L : ℕ) (acts : List (Ride.Rider × FE2)) (st : StF σF) (c : LClaim) (s : FE2)
    (point : List FE2) (lv : List FE2 × FE2) : VF (LClaim × StF σF) :=
  let infl := Adv2.inflTabH.getD L []
  VF.bind (fE2Reads 3) fun t =>
  VF.bind (fE2Reads infl.length) fun bs =>
  VF.guard (decide (m2B (c.W.dotB (z6 lv.1) (eqKernelAFB (z6 lv.1)) (eqKernelAFB (lv.1.drop 6)))
      (m2B (sumF (instWeightsF s)) (t.getD 0 0) + m2B (sumF (instWeightsF s) + t.getD 1 0) (t.getD 2 0)) =
      lv.2 + (List.zipWith (fun (sx : Ride.Stretch) b => m2B (muOfF acts sx.r) b) infl bs).sum)) <|
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure (⟨t.getD 0 0 + m2B beta (t.getD 1 0 + m2B beta (t.getD 2 0)), instWeightsF s, point,
    .tro (z6 lv.1) (eqKernelAFB (z6 lv.1)) (laneWAB (eqKernelAFB (lv.1.drop 6)) beta) (z6_length _) (eqKernelAFB_eq (z6 lv.1))⟩,
    { st with held := Adv2.ofTab 0 (Adv2.allR.map (heldOfF Ride.PH L st.held bs)).toArray })

private theorem fCloseRHB_eq {L : ℕ} (hL : L < 24) (acts : List (Ride.Rider × FE2)) (st : StF σF) (c : LClaim)
    (s : FE2) (point : List FE2) (lv : List FE2 × FE2) :
    fCloseRHB L acts st c s point lv = fCloseRB Ride.PH L acts st c s point lv := by
  simp only [fCloseRHB, fCloseRB, fBsumB, inflTabH_getD hL]
  congr 1; funext t; congr 1; funext bs; congr 1; funext _; congr 1; funext beta
  congr 1; congr 1; cases st; simp only [StF.mk.injEq, true_and]; funext r; exact ofTab_allR 0 _ r

def fPivotRHB (L : ℕ) (acts : List (Ride.Rider × FE2)) (st : StF σF) (c : LClaim) (s : FE2)
    (point : List FE2) (lv : List FE2 × FE2) : VF (LClaim × StF σF) :=
  let infl := Adv2.inflTabH.getD L []
  VF.bind (fE2Reads 2) fun m =>
  VF.bind (fE2Reads infl.length) fun bs =>
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure (fPivotNextB c s point (lv.1.take 6) (lv.1.drop 6)
      (lv.2 + (List.zipWith (fun (sx : Ride.Stretch) b => m2B (m2B (muOfF acts sx.r) (heldFacFB 9 sx lv.1)) b) infl bs).sum)
      (m.getD 0 0) (m.getD 1 0) beta,
    { st with held := Adv2.ofTab 0 (Adv2.allR.map (heldOfF Ride.PH L st.held bs)).toArray })

private theorem fPivotRHB_eq {L : ℕ} (hL : L < 24) (acts : List (Ride.Rider × FE2)) (st : StF σF) (c : LClaim)
    (s : FE2) (point : List FE2) (lv : List FE2 × FE2) :
    fPivotRHB L acts st c s point lv = fPivotRB Ride.PH L acts st c s point lv := by
  simp only [fPivotRHB, fPivotRB, fBsumPB, inflTabH_getD hL]
  congr 1; funext m; congr 1; funext bs; congr 1; funext beta
  congr 1; congr 1; cases st; simp only [StF.mk.injEq, true_and]; funext r; exact ofTab_allR 0 _ r

def fLayerRKRFH (DF : DriverF σF) (κ L : ℕ) (c : LClaim) (st : StF σF) : VF (LClaim × StF σF) :=
  match Ride.kdH L with
  | .K =>
    VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
    VF.guard (decide (projectedFB c.mu product +
        m2B (iotaGB Shape.tape κ L c.point c.W.rcB) (sumF c.mu) = c.value)) <|
    VF.bind (fE2Sample gC46) fun s =>
    VF.bind (fPackRoundsNB gC3 c.point (polyEvalFB product s)) fun vp =>
    VF.bind (if L = 0 then
        VF.bind (fRideRoundsHB DF L (List.range 8) vp.1 [] st) fun rr =>
          VF.bind (fVacRoundsB gC3 rr.2.1 4 3) fun w => VF.pure (rr.1 ++ w.1, w.2, rr.2.2.1, rr.2.2.2)
      else fRideRoundsHB DF L (List.range 11) vp.1 [] st) fun rr =>
    fCloseRHB L rr.2.2.1 rr.2.2.2 c s vp.2 (rr.1, rr.2.1)
  | .H =>
    VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
    VF.guard (decide (projectedFB c.mu product +
        m2B (iotaGB Shape.tape κ L c.point c.W.rcB) (sumF c.mu) = c.value)) <|
    VF.bind (fE2Sample gC46) fun s =>
    VF.bind (fPackRoundsNB gC3 c.point (polyEvalFB product s)) fun vp =>
    VF.bind (fRideRoundsNHB DF L (List.range 9) vp.1 [] st) fun rr =>
    fPivotRHB L rr.2.2.1 rr.2.2.2 c s vp.2 (rr.1, rr.2.1)

private theorem fLayerRKRFH_eq (DF : DriverF σF) (κ : ℕ) {L : ℕ} (hL : L < 24) (c : LClaim) (st : StF σF) :
    fLayerRKRFH DF κ L c st = fLayerRKRF Ride.kdH DF Ride.PH κ L c st := by
  unfold fLayerRKRFH fLayerRKRF fLayerRRF fLayerRHRF fRoundsRB
  cases Ride.kdH L
  · simp only [fRideRoundsHB_eq DF hL (List.range 8) (fun h hm => Nat.lt_trans (List.mem_range.mp hm) (by omega)),
      fRideRoundsHB_eq DF hL (List.range 11) (fun h hm => List.mem_range.mp hm),
      fCloseRHB_eq hL]
  · simp only [fRideRoundsNHB_eq DF hL (List.range 9) (fun h hm => Nat.lt_trans (List.mem_range.mp hm) (by omega)),
      fPivotRHB_eq hL]

def fLayersRKRFH (DF : DriverF σF) (κ : ℕ) : List ℕ → LClaim → StF σF → VF (LClaim × StF σF)
  | [], c, st => VF.pure (c, st)
  | L :: Ls, c, st => VF.bind (fLayerRKRFH DF κ L c st) fun r => fLayersRKRFH DF κ Ls r.1 r.2

theorem fLayersRKRFH_eq (DF : DriverF σF) (κ : ℕ) :
    ∀ (Ls : List ℕ), (∀ L ∈ Ls, L < 24) → ∀ c st,
      fLayersRKRFH DF κ Ls c st = fLayersRKRF Ride.kdH DF Ride.PH κ Ls c st
  | [], _, _, _ => rfl
  | L :: Ls, hlt, c, st => by
    have hL : L < 24 := hlt L (by simp)
    have hrest : ∀ L' ∈ Ls, L' < 24 := fun L' hm => hlt L' (by simp [hm])
    simp only [fLayersRKRFH, fLayersRKRF, fLayerRKRFH_eq DF κ hL]
    congr 1; funext r
    exact fLayersRKRFH_eq DF κ Ls hrest r.1 r.2

end Lvm6.K.RideP

namespace Lvm6.V.EV
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.KPack Lvm6.K Lvm6.K.RideP Lvm6.K.RideP.EV Lvm6.QK.En.Frob6 Lvm6.QRideFrob6
open Lvm6.AsmFrob6 Lvm6.V Lvm6.V.Frob6
open Finset

def drvEndFEVRF (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2) :
    Ride.Rider → List FE2 → RStF → VF (FE2 × RStF)
  | .zc, pt, d => VF.bind (fE2Reads 3) fun v => VF.bind (fE2Sample Ty.gGamma) fun γ =>
      VF.pure (m2B (eqPreFB d.τ pt) (m2B (v.getD 0 0) (v.getD 1 0) + v.getD 2 0), { d with rx := pt, abc := v, γ := γ })
  | .wire, pt, d => VF.bind (fE2Reads 4) fun vs => VF.bind (fE2Reads 4) fun rv =>
      VF.bind (fAcc ev (FE2.ofE2 acc.2) (acc.1.map FE2.ofE2) (d.rx ++ pt) vs) fun _ =>
      VF.pure (m2B (wGFB d.γ vs) (sumF rv + virtW Ti pw pt), { d with ry := pt, vs := vs, rv := rv })
  | .spL0, pt, d => spLayerEndFB pt d
  | .spL1, pt, d => spLayerEndFB pt d
  | .spL2, pt, d => spLayerEndFB pt d
  | .spL3, pt, d => spLayerEndFB pt d
  | .spL4, pt, d => spLayerEndFB pt d
  | .spL5, pt, d => spLayerEndFB pt d
  | .spEnd, pt, d =>
      VF.bind (fSpEndFrobDrv (toKFB d.cl) pt) fun ed =>
        VF.pure (ed.1, { d with en := ⟨ed.2.ϱ, ed.2.pt, ed.2.om ++ [ed.2.v]⟩ })
  | .spOut, pt, d => VF.bind fReadF fun cout =>
      VF.pure (m2B (midWtMultiFB (d.sl.take 2) (d.sl.drop 2) pt) cout, { d with ϱm := pt, cout := cout })
  | .link, pt, d => VF.bind (fE2Reads 4) fun vals =>
      let lv := linkVB d.kchal pt vals
      VF.pure (lv, { d with lpt := pt, lfin := lv, vals := vals })

theorem drvEndFEVRF_eq : drvEndFEVRF = drvEndFEV := by
  funext Ti pw ev acc r pt d
  cases r <;> simp only [drvEndFEVRF, drvEndFEV, drvEndF, eqPreFB_eq, wGFB_eq,
    spLayerEndFB_eq, toKFB_eq, midWtMultiFB_eq, linkVB_eq, m2B_mul]

def drvFEVRF (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2) : DriverF RStF where
  pre := drvPreF
  start := drvStartFRF
  endP := drvEndFEVRF Ti pw ev acc

theorem drvFEVRF_eq : drvFEVRF = drvFEV := by
  funext Ti pw ev acc
  simp only [drvFEVRF, drvFEV, drvStartFRF_eq, drvEndFEVRF_eq]

def fTreeProgRKFrobRF {σF : Type} (kd : ℕ → Ride.LKind) (DF : DriverF σF) (P : List Ride.Stretch)
    (κ : ℕ) : VF (TreeOutFrobF × σF) :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fGPoint gSeg 4) fun lanes =>
  VF.bind DF.pre fun d =>
  let ol := oLowFB u dd ++ o'
  VF.bind (fLayersRKRF kd DF P κ (List.range 24) (fFirstB (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) ol)
    ⟨d, fun _ => [], fun _ => 0⟩) fun r =>
  VF.bind (fTreeEndFrob6 κ (toKFB r.1)) fun en =>
  VF.pure (⟨δ, ρ, dd, u, ol, ⟨lanes, r.1⟩, en⟩, r.2.d)

theorem fTreeProgRKFrobRF_eq {σF : Type} : @fTreeProgRKFrobRF σF = @fTreeProgRKFrob σF := by
  funext kd DF P κ
  simp only [fTreeProgRKFrobRF, fTreeProgRKFrob, fLayersRKRF_eq, fFirstB_eq, toKFB_eq, oLowFB_eq]

def fTreeProgRKFrobRFH {σF : Type} (DF : DriverF σF) (κ : ℕ) : VF (TreeOutFrobF × σF) :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fGPoint gSeg 4) fun lanes =>
  VF.bind DF.pre fun d =>
  let ol := oLowFB u dd ++ o'
  VF.bind (fLayersRKRFH DF κ (List.range 24) (fFirstB (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) ol)
    ⟨d, fun _ => [], fun _ => 0⟩) fun r =>
  VF.bind (fTreeEndFrob6 κ (toKFB r.1)) fun en =>
  VF.pure (⟨δ, ρ, dd, u, ol, ⟨lanes, r.1⟩, en⟩, r.2.d)

theorem fTreeProgRKFrobRFH_eq {σF : Type} (DF : DriverF σF) (κ : ℕ) :
    fTreeProgRKFrobRFH DF κ = fTreeProgRKFrob Ride.kdH DF Ride.PH κ := by
  rw [← fTreeProgRKFrobRF_eq]
  unfold fTreeProgRKFrobRFH fTreeProgRKFrobRF
  simp only [fLayersRKRFH_eq DF κ (List.range 24) (fun L hL => List.mem_range.mp hL)]

def treeClaimsFrobFB (κ : ℕ) (h : Digest) (out : TreeOutFrobF) : List FClaim :=
  (treeColsF κ h out.toDummy).map pcFB

theorem treeClaimsFrobFB_eq : treeClaimsFrobFB = treeClaimsFrobF := by
  funext κ h out
  simp only [treeClaimsFrobFB, treeClaimsFrobF, pcFB_eq]

def spClaimsEVFB (d : RStF) : List FClaim :=
  (spSFB (d.r, d.v, (⟨d.sl, d.cst, d.cl, d.ϱm, d.cout⟩, d.en))
    (d.kchal, (d.lpt, d.lfin), d.vals)).2

theorem spClaimsEVFB_eq : spClaimsEVFB = spClaimsEVF := by
  funext d
  simp only [spClaimsEVFB, spClaimsEVF, spSFB_eq]

def fRideProgEVXRF (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2)
    (h : Digest) (κ : ℕ) : VF (FClaim × List FClaim) :=
  VF.bind (fTreeProgRKFrobRFH (drvFEVRF Ti pw ev acc) κ) fun r =>
    let trB := treeBitClaimF r.1
    let spB := spBitClaimF r.2
    VF.bind (fFrobEnd6B trB spB) fun fo =>
      VF.pure (fo.2.2,
        treeClaimsFrobFB κ h r.1 ++ spClaimsEVFB r.2 ++ tyStackFX Ti r.2.ry r.2.rv)

theorem fRideProgEVXRF_eq : fRideProgEVXRF = fRideProgEVX := by
  funext Ti pw ev acc h κ
  simp only [fRideProgEVXRF, fRideProgEVX, fTreeProgRKFrobRFH_eq, drvFEVRF_eq,
    treeClaimsFrobFB_eq, spClaimsEVFB_eq]

def fRideProgSEVXRF (inst : Hdr → Ty.TyInst6) (evOf : Hdr → List FE2 → FE2) (sh : Lvm6.Shape)
    (x : Hdr) : VF (FClaim × List FClaim) :=
  if RideShapeOK sh then
    fRideProgEVXRF (inst x).Ti (inst x).pw (evOf x) (inst x).acc x.h (sh.logN + 1)
  else fun _ _ => none

theorem fRideProgSEVXRF_eq : fRideProgSEVXRF = fRideProgSEVX := by
  funext inst ev sh x
  simp only [fRideProgSEVXRF, fRideProgSEVX, fRideProgEVXRF_eq]

def fRest6FEVXRF (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (sh : Lvm6.Shape)
    (x : Hdr) (c0 : FClaim) : VF Bool :=
  VF.bind (fRideProgSEVXRF inst ev sh x) fun o =>
  VF.guard (decide (1 + (c0 :: o.2).length ≤ sh.J₀)) <|
  VF.bind (fBatchOnly6B sh o.1 (c0 :: o.2)) fun cl =>
  fWhirPQ2B cl.f cl.v

theorem fRest6FEVXRF_eq : fRest6FEVXRF = fRest6FEVX := by
  funext inst ev sh x c0
  simp only [fRest6FEVXRF, fRest6FEVX, fRideProgSEVXRF_eq]

def fProg6FEVXRF (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (sh : Lvm6.Shape)
    (x : Hdr) : VF Bool :=
  VF.bind (fCommit6B sh) fun c0 => fRest6FEVXRF inst ev sh x c0

theorem fProg6FEVXRF_eq : fProg6FEVXRF = fProg6FEVX := by
  funext inst ev sh x
  simp only [fProg6FEVXRF, fProg6FEVX, fRest6FEVXRF_eq]

def FREVXRF (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2) (v : VShape) (sh : Lvm6.Shape)
    (π : ByteArray) (acc : List NV) : Bool :=
  match fProg6FEVXRF inst ev sh (hdrView sh (bl (π.extract 0 (hdrLen v)))) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem FREVXRF_eq : FREVXRF = FREVX := by
  funext inst ev v sh π acc
  simp only [FREVXRF, FREVX, fProg6FEVXRF_eq]
  rfl

end Lvm6.V.EV

namespace Multiproof.SmallCapsS2

open Multiproof.SmallCaps Multiproof.SmallCaps2
open RecursionFast Lvm6 Lvm6.V Lvm6.Cert

/-- **The fast stage-2 EV10 decision** at the guard instance (`V.EV.FREVXRF`). -/
def fastDecision2 (h : guard6 = true) : ByteArray → List NV → Bool :=
  Lvm6.V.EV.FREVXRF (inst6F base6 h) (fun _ => phiFast6) vS2 P17

/-- **The deployed stage-2 EV10 verifier.** -/
def fastVerifier2 : Lvm.T.SProg := fun vk c p =>
  if h : guard6 = true then runSmallCaps2F (fastDecision2 h) vk c p
  else .ret false

theorem fastDecision2_eq (h : guard6 = true) (vk : Digest) :
    fastDecision2 h = F6FT (fun _ ↦ vS2) (Lvm6.phasesFEV (inst6 base6 h)) P17 vk := by
  unfold fastDecision2
  rw [Lvm6.V.EV.FREVXRF_eq, inst6F_eq base6 (show staticOk6 base6 = true from h)]
  funext π acc
  refine Lvm6.V.EV.FREVX_eq (inst6 base6 h) (fun _ => phiFast6)
    (fun _ => (staticOk6_ok h).tyLay) (fun _ => (staticOk6_ok h).regs) (fun _ => ?_)
    vS2 P17 rfl openKey_P17 vk π acc
  rw [phiFast6_eq]
  exact phiChk_ok (staticOk6_ok h).lay (staticOk6_ok h).phi

/-- **The deployed stage-2 EV10 verifier is the layered verifier** at `phasesFEV (inst6 base6 h)`. -/
theorem fastVerifier2_on (h : guard6 = true) :
    fastVerifier2 = layeredVS2 (Lvm6.phasesFEV (inst6 base6 h)) := by
  funext vk c p
  rw [layeredVS2_eq, ← fastDecision2_eq h vk]
  simp only [fastVerifier2, dite_eq_left, h]

end Multiproof.SmallCapsS2

#print axioms Multiproof.SmallCapsS2.fastVerifier2_on
