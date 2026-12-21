-- Pure-Lean fast verifier twin for H19 / 3L-766 (`finishFast = finish`).
-- Wires existing `m2B`/`kmulB`/`pwA`/`contShiftHB`/`ringOfFB`/`fMiniBus6B` twins plus
-- zero/one-short-circuiting tile/claim evaluators, zero-skipping `foldRecB`, and table-driven
-- `fpolyEvalFB` into `Lvm6.H19.finish`.
import R16Child
import Lvm6VM2K
import Lvm6VM2W
import Lvm6VS1Drv

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

namespace Lvm6.H19.Fast

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm6.V Lvm6.V.T24 Lvm6.V.T24N
open Finset

/-! ## 1. Low-level `m2B`, `kmulB`, `pwA`, and zero/one short-circuiting primitives -/

/-- `FE2.mulK` on `kmulB`. -/
@[inline] def mulKFB (a : FE2) (k : FK) : FE2 := ⟨kmulB a.re k, kmulB a.im k⟩

theorem mulKFB_eq (a : FE2) (k : FK) : mulKFB a k = FE2.mulK a k := by
  simp only [mulKFB, FE2.mulK, kmulB_eq]

theorem mulKFB_eq_mul_ofK (a : FE2) (k : FK) : mulKFB a k = a * FE2.ofK k := by
  apply FE2.toE2_injective
  rw [mulKFB_eq, FE2.toE2_mulK, toE2_mul', toE2_ofK']
  rfl

theorem mulKFB_eq_ofK_mul (a : FE2) (k : FK) : mulKFB a k = FE2.ofK k * a := by
  apply FE2.toE2_injective
  rw [mulKFB_eq, FE2.toE2_mulK, toE2_mul', toE2_ofK', mul_comm]
  rfl

/-- `eqAtF` on `m2B` with `0`/`1` short-circuiting (skips constant tile bits with zero products). -/
def eqAtFB2 : List FE2 → ℕ → FE2
  | [], _ => 1
  | r :: rs, w =>
    let f := if w % 2 = 1 then r else 1 + r
    if f == 0 then 0
    else
      let rest := eqAtFB2 rs (w / 2)
      if rest == 0 then 0
      else if f == 1 then rest
      else if rest == 1 then f
      else m2B f rest

theorem eqAtFB2_eq : ∀ (ρ : List FE2) (w : ℕ), eqAtFB2 ρ w = eqAtF ρ w
  | [], _ => rfl
  | r :: rs, w => by
    rw [eqAtFB2, Lvm.E2V.eqAtF]
    dsimp only
    rw [eqAtFB2_eq rs (w / 2)]
    generalize (if w % 2 = 1 then r else 1 + r) = f
    split_ifs with h0 h1 h2 h3
    · rw [beq_iff_eq.mp h0, zero_mul]
    · rw [beq_iff_eq.mp h1, mul_zero]
    · rw [beq_iff_eq.mp h2, one_mul]
    · rw [beq_iff_eq.mp h3, mul_one]
    · exact m2B_mul _ _

/-- `eqPtF` on `m2B` with `0`/`1` short-circuiting. -/
def eqPtFB2 : List FE2 → List FE2 → FE2
  | r :: a, t :: b =>
    let d := 1 + r + t
    if d == 0 then 0
    else
      let rest := eqPtFB2 a b
      if rest == 0 then 0
      else if d == 1 then rest
      else if rest == 1 then d
      else m2B d rest
  | _, _ => 1

theorem eqPtFB2_eq_eqPtFB : ∀ (a b : List FE2), eqPtFB2 a b = eqPtFB a b
  | r :: a, t :: b => by
    rw [eqPtFB2, eqPtFB]
    dsimp only
    rw [eqPtFB2_eq_eqPtFB a b]
    split_ifs with h0 h1 h2 h3
    · rw [m2B_mul, beq_iff_eq.mp h0, zero_mul]
    · rw [m2B_mul, beq_iff_eq.mp h1, mul_zero]
    · rw [m2B_mul, beq_iff_eq.mp h2, one_mul]
    · rw [m2B_mul, beq_iff_eq.mp h3, mul_one]
    · rfl
  | [], _ => rfl
  | _ :: _, [] => rfl

theorem eqPtFB2_eq (a b : List FE2) : eqPtFB2 a b = eqPtF a b :=
  (eqPtFB2_eq_eqPtFB a b).trans (eqPtFB_eq a b)

theorem eqPtFB2_eq_eqEvalF (a b : List FE2) : eqPtFB2 a b = eqEvalF a b := by
  have aux : ∀ (l₁ l₂ : List FE2) (acc : FE2),
      (List.zipWith (fun x z => 1 + x + z) l₁ l₂).foldl (· * ·) acc = acc * eqPtFB l₁ l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ acc; simp [eqPtFB]
    | cons r a ih =>
      intro l₂ acc
      cases l₂ with
      | nil => simp [eqPtFB]
      | cons t b =>
        simp only [List.zipWith_cons_cons, List.foldl_cons, eqPtFB, m2B_mul]
        rw [ih b (acc * (1 + r + t)), mul_assoc]
  rw [eqPtFB2_eq_eqPtFB]
  unfold eqEvalF
  rw [aux a b 1, one_mul]

/-- `eqAboveFH` over `eqAtFB2`. -/
@[inline] def eqAboveFB2 (p : Plc) (pt : List FE2) : FE2 :=
  eqAtFB2 (pt.drop p.variableCount) (p.index >>> p.variableCount)

theorem eqAboveFB2_eq : eqAboveFB2 = eqAboveF := by
  funext p pt
  rw [← eqAboveFH_eq]
  simp only [eqAboveFB2, eqAboveFH, eqAtFB2_eq]

/-- `pcF` over `eqPtFB2`. -/
def pcFB2 (c : List FE2 × FE2) : FClaim := ⟨fun x => eqPtFB2 c.1 x, c.2⟩

theorem pcFB2_eq : pcFB2 = pcF := by
  funext c
  simp only [pcFB2, pcF, eqPtFB2_eq]

/-- `cutF` with `m2B`, `eqAtFB2`, and zero-skipping. -/
def tileWeightB (f : List FE2 → FE2) (x : List FE2) (u : R13.Packing.Tile) : FE2 :=
  let fx := f (x.take u.logWidth ++ bitsF (u.src / R13.Packing.width u) (24 - u.logWidth))
  if fx == 0 then 0 else m2B fx (eqAtFB2 (x.drop u.logWidth) (u.dst / R13.Packing.width u))

theorem tileWeightB_eq (f : List FE2 → FE2) (x : List FE2) (u : R13.Packing.Tile) :
    tileWeightB f x u = tileWeight f x u := by
  unfold tileWeightB tileWeight
  dsimp only
  split_ifs with h0
  · rw [beq_iff_eq.mp h0, zero_mul]
  · rw [m2B_mul, eqAtFB2_eq]

def weightB (f : List FE2 → FE2) (x : List FE2) : FE2 :=
  R13.Packing.tiles.foldr (fun u s => tileWeightB f x u + s) 0

theorem weightB_eq (f : List FE2 → FE2) (x : List FE2) : weightB f x = weight f x := by
  unfold weightB weight
  have h : (fun u s => tileWeightB f x u + s) = (fun u s => tileWeight f x u + s) := by
    funext u s; rw [tileWeightB_eq]
  rw [h]

def cutFB (c : FClaim) : FClaim := ⟨weightB c.f, c.v⟩

theorem cutFB_eq : cutFB = cutF := by
  funext c
  simp only [cutFB, cutF]
  congr 1
  funext x
  exact weightB_eq c.f x

/-- `fE2Sample` using lane-2 shift `pwA`. -/
def fE2SampleB (g : ℕ) : VF FE2 :=
  VF.bind fRead fun _ => VF.bind fSample fun a => VF.guard (pwA g a) (VF.pure (fe2OfAns a))

theorem fE2SampleB_eq : fE2SampleB = fE2Sample := by
  funext g
  simp only [fE2SampleB, fE2Sample, pwA_eq]

/-- `fE2Samples` over `fE2SampleB`. -/
def fE2SamplesB (g : ℕ) : ℕ → VF (List FE2)
  | 0 => VF.pure []
  | n + 1 => VF.bind (fE2SampleB g) fun x => VF.bind (fE2SamplesB g n) fun xs => VF.pure (x :: xs)

theorem fE2SamplesB_eq (g : ℕ) : ∀ n, fE2SamplesB g n = fE2Samples g n
  | 0 => rfl
  | n + 1 => by simp only [fE2SamplesB, fE2Samples, fE2SampleB_eq, fE2SamplesB_eq g n]

/-- `fGPoint` over `fE2SampleB`. -/
def fGPointB (g n : ℕ) : VF (List FE2) :=
  VF.bind (fE2SampleB g) fun c => VF.bind (fDDraws n) fun cs => VF.pure (c :: cs)

theorem fGPointB_eq : fGPointB = fGPoint := by
  funext g n
  simp only [fGPointB, fGPoint, fE2SampleB_eq]

/-- `fGrp` over `fE2SampleB`. -/
def fGrpB (g k : ℕ) : VF (List FE2) :=
  VF.bind (fE2SampleB g) fun c => VF.bind (fDraws k) fun cs => VF.pure (c :: cs)

theorem fGrpB_eq : fGrpB = fGrp := by
  funext g k
  simp only [fGrpB, fGrp, fE2SampleB_eq]

/-- `powHead` over `pwA`. -/
def powHeadB (g : ℕ) : List Digest → Bool
  | a :: _ => pwA g a
  | [] => decide (LeanVM.Protocol.Verifier.powOK g 0)

theorem powHeadB_eq : powHeadB = powHead := by
  funext g as
  cases as <;> simp only [powHeadB, powHead, pwA_eq]

/-- `fRoundPoly` over `m2B`. -/
def fRoundPolyB (count : ℕ) (claim : FE2) : Option FE2 → VF (List FE2)
  | none => VF.bind fReadF fun c0 => VF.bind (fE2Reads (count - 2)) fun tail =>
      VF.pure (c0 :: (claim + sumF tail) :: tail)
  | some r => VF.bind (fE2Reads (count - 1)) fun tail => VF.pure ((claim + m2B r (sumF tail)) :: tail)

theorem fRoundPolyB_eq : fRoundPolyB = fRoundPoly := by
  funext count claim mode
  cases mode <;> simp only [fRoundPolyB, fRoundPoly, m2B_mul]

/-- `fSumcheck` over `fRoundPolyB`, `fE2SampleB`, `polyEvalFB`. -/
def fSumcheckB2 (g : ℕ) (claim : FE2) (count : ℕ) : List (Option FE2) → VF (List FE2 × FE2)
  | [] => VF.pure ([], claim)
  | mode :: modes => VF.bind (fRoundPolyB count claim mode) fun msg => VF.bind (fE2SampleB g) fun c =>
      VF.bind (fSumcheckB2 g (polyEvalFB msg c) count modes) fun res => VF.pure (c :: res.1, res.2)

theorem fSumcheckB2_eq (g count : ℕ) : ∀ (modes : List (Option FE2)) (claim : FE2),
    fSumcheckB2 g claim count modes = fSumcheck g claim count modes
  | [], _ => rfl
  | mode :: modes, claim => by
    simp only [fSumcheckB2, fSumcheck, fRoundPolyB_eq, fE2SampleB_eq, polyEvalFB_eq, fSumcheckB2_eq g count modes]

/-- `fPackRoundsN` over `fRoundPolyB`, `fE2SampleB`, `polyEvalFB`. -/
def fPackRoundsNB (g : ℕ) : List FE2 → FE2 → VF (FE2 × List FE2)
  | [], value => VF.pure (value, [])
  | r :: rs, value => VF.bind (fRoundPolyB 3 value (some r)) fun msg => VF.bind (fE2SampleB g) fun c =>
      VF.bind (fPackRoundsNB g rs (polyEvalFB msg c)) fun res => VF.pure (res.1, c :: res.2)

theorem fPackRoundsNB_eq (g : ℕ) : ∀ (rs : List FE2) (value : FE2),
    fPackRoundsNB g rs value = fPackRoundsN g rs value
  | [], _ => rfl
  | r :: rs, value => by
    simp only [fPackRoundsNB, fPackRoundsN, fRoundPolyB_eq, fE2SampleB_eq, polyEvalFB_eq, fPackRoundsNB_eq g rs]

/-- `dotF` on `m2B`. -/
def dotFB (left right : List FE2) : FE2 := (List.zipWith m2B left right).foldl (· + ·) 0

theorem dotFB_eq : dotFB = dotF := by
  funext left right
  simp only [dotFB, dotF]
  have hm : m2B = (· * ·) := funext fun a => funext fun b => m2B_mul a b
  rw [hm]

/-- `powersFromF` on `m2B`. -/
def powersFromFB (acc base : FE2) : ℕ → List FE2
  | 0 => []
  | count + 1 => acc :: powersFromFB (m2B acc base) base count

theorem powersFromFB_eq : ∀ (count : ℕ) (acc base : FE2), powersFromFB acc base count = powersFromF acc base count
  | 0, _, _ => rfl
  | count + 1, acc, base => by
    simp only [powersFromFB, powersFromF, m2B_mul, powersFromFB_eq count]

/-- `powersF` on `m2B`. -/
def powersFB (base : FE2) (count : ℕ) : List FE2 := powersFromFB 1 base count

theorem powersFB_eq (base : FE2) (count : ℕ) : powersFB base count = powersF base count :=
  powersFromFB_eq count 1 base

/-- `instWeightsF` on `powersFB`. -/
def instWeightsFB (s : FE2) : List FE2 :=
  let sPowers := (powersFB s embedBits).toArray
  rmfeEmbed.map fun e ↦
    sumF ((List.range embedBits).filterMap fun b ↦
      if e.testBit b then some (sPowers.getD b 0) else none)

theorem instWeightsFB_eq : instWeightsFB = instWeightsF := by
  funext s
  simp only [instWeightsFB, instWeightsF, powersFB_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD]

/-- `projectedF` on `m2B`. -/
def projectedFB (mu product : List FE2) : FE2 :=
  let pA := product.toArray
  sumF ((List.range productBits).map fun c ↦
    m2B (sumF ((List.zip mu rmfeProject).filterMap fun (m, mask) ↦
      if mask.testBit c then some m else none)) (pA.getD c 0))

theorem projectedFB_eq (mu product : List FE2) :
    projectedFB mu product = projectedF (⟨0, mu, [], []⟩ : KClaim FE2) product := by
  simp only [projectedFB, projectedF, m2B_mul, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD]

/-! ## 2. Commit phase -/

/-- `fCommit6` over `fGrpB` and `pcFB2`. -/
def fCommit6Fast (sh : Lvm6.Shape) : VF FClaim :=
  VF.bind (fCommit (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd) fun _ =>
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind (fGrpB (sh.lvl 0).gOod (sh.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.pure (pcFB2 (z, y))

theorem fCommit6Fast_eq : fCommit6Fast = fCommit6 := by
  funext sh
  simp only [fCommit6Fast, fCommit6, fGrpB_eq, pcFB2_eq]

/-! ## 3. Tree phase (`fTreePh24B`) -/

/-- `fLayerTail` with hoisted `eqKernelAFB` and `instWeightsFB`, on `m2B` and `fE2SampleB`. -/
def fLayerTailFast (c : LClaim) (s : FE2) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 3) fun t =>
  let eqZ := eqKernelAFB (z6 lv.1)
  let eqL := eqKernelAFB (lv.1.drop 6)
  let iw := instWeightsFB s
  let siw := sumF iw
  VF.guard (decide (m2B (c.W.dotB (z6 lv.1) eqZ eqL)
      (m2B siw (t.getD 0 0) + m2B (siw + t.getD 1 0) (t.getD 2 0)) = lv.2)) <|
  VF.bind (fE2SampleB gC2) fun beta =>
  VF.pure ⟨t.getD 0 0 + m2B beta (t.getD 1 0 + m2B beta (t.getD 2 0)), iw, point,
    .tro (z6 lv.1) eqZ (laneWAB eqL beta) (z6_length _) (eqKernelAFB_eq _)⟩

theorem fLayerTailFast_eq : fLayerTailFast = fLayerTail := by
  funext c s point lv
  simp only [fLayerTailFast, fLayerTail, WRep.dotB_eq, eqKernelAFB_eq, instWeightsFB_eq, laneWAB_eq,
    fE2SampleB_eq, m2B_mul]

/-- `fLayerSh` on `m2B`, `fPackRoundsNB`, `fSumcheckB2`, `fLayerTailFast`. -/
def fLayerShB (sh : KShape) (logSteps step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedFB c.mu product +
      m2B (iotaG sh logSteps step c.point c.W.rc) (sumF c.mu) = c.value)) <|
  VF.bind (fE2SampleB gC46) fun s =>
  VF.bind (fPackRoundsNB gC3 c.point (polyEvalFB product s)) fun vp =>
  VF.bind (fSumcheckB2 gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTailFast c s vp.2 lv

theorem fLayerShB_eq : fLayerShB = fLayerSh := by
  funext sh logSteps step c
  simp only [fLayerShB, fLayerSh, projectedFB_eq, m2B_mul, fE2SampleB_eq, polyEvalFB_eq,
    fPackRoundsNB_eq, fSumcheckB2_eq, fLayerTailFast_eq]

/-- `fLayersSh` over `fLayerShB`. -/
def fLayersShB (sh : KShape) (logSteps : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerShB sh logSteps step c) fun c' => fLayersShB sh logSteps steps c'

theorem fLayersShB_eq (sh : KShape) (logSteps : ℕ) :
    ∀ (steps : List ℕ) (c : LClaim), fLayersShB sh logSteps steps c = fLayersSh sh logSteps steps c
  | [], _ => rfl
  | step :: steps, c => by
    simp only [fLayersShB, fLayersSh, fLayerShB_eq, fLayersShB_eq sh logSteps steps]

/-- `fFirstSh` over `firstWArrB`. -/
def fFirstShB (sh : KShape) (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + m2B ((eqKernelF segment).getD (sh.segments - 1) 0) (dotFB ((eqKernelF lanesPt).take 25) output),
    eqKernelF (inst.take 4), inst.drop 4 ++ segment, .mat (firstWArrB lanesPt)⟩

theorem fFirstShB_eq : fFirstShB = fFirstSh := by
  funext sh inst segment lanesPt output committed
  simp only [fFirstShB, fFirstSh, firstWArrB_eq, dotFB_eq, m2B_mul]

/-- `fTreeEnd6` over `fSumcheckB2`, `treeSumFB`, `m2B`. -/
def fTreeEnd6Fast (P : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheckB2 gC2 (treeV'F P c) 3 (List.replicate 11 none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (m2B (multilinearEvalF c.mu (lv.1.take 4)) (treeSumFB P c lv.1 s) = lv.2))
    (VF.pure ⟨lv.1, lv.1.take 4 ++ c.point.take (P - 1) ++ [lv.1.getD 4 0] ++ lv.1.drop 5, s⟩)

theorem fTreeEnd6Fast_eq : fTreeEnd6Fast = fTreeEnd6 := by
  funext P c
  simp only [fTreeEnd6Fast, fTreeEnd6, fSumcheckB2_eq, treeSumFB_eq, m2B_mul]

/-- `fTreeProg24` over the `m2B` twins. -/
def fTreeProg24B (κ : ℕ) : VF TreeOut24F :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPointB Lvm6.K.gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2SampleB Lvm6.K.gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fGPointB Lvm6.K.gSeg 4) fun lp =>
  VF.bind (fLayersShB Shape.tape κ (List.range 24)
      (fFirstShB Shape.tape (u :: ρ) [] lp (oLowF u dd ++ o') 0)) fun c =>
  VF.bind (fTreeEnd6Fast (κ - 4) (toKFB c)) fun en =>
  VF.pure ⟨δ, ρ, dd, u, oLowF u dd ++ o', c, en⟩

theorem fTreeProg24B_eq : fTreeProg24B = fTreeProg24 := by
  funext κ
  simp only [fTreeProg24B, fTreeProg24, fGPointB_eq, fE2SampleB_eq, fLayersShB_eq, fFirstShB_eq,
    fTreeEnd6Fast_eq, toKFB_eq]

/-- `fTreeProgS24` over `fTreeProg24B`. -/
def fTreeProgS24B (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VF TreeSF :=
  if treeShapeOK24 sh && decide (sh.M = sh.logN + 7) && decide (4 ≤ sh.logN) && decide (sh.logN ≤ 28) then
    VF.bind (fTreeProg24B (sh.logN + 1)) fun out => VF.pure (toSF24 (sh.logN + 1) x.h out)
  else fun _ _ => none

theorem fTreeProgS24B_eq : fTreeProgS24B = fTreeProgS24 := by
  funext sh x
  simp only [fTreeProgS24B, fTreeProgS24, fTreeProg24B_eq]

/-- `treePhF` over `pcFB2`. -/
def treePhFB2 (t : TreeSF) : PhF := (⟨t.pt, t.s⟩, t.cols.map pcFB2)

theorem treePhFB2_eq : treePhFB2 = treePhF := by
  funext t
  simp only [treePhFB2, treePhF, pcFB2_eq]

/-- `fTreePh24` over `fTreeProgS24B` and `treePhFB2`. -/
def fTreePh24B (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VF PhF :=
  VF.bind (fTreeProgS24B sh x) fun t => VF.pure (treePhFB2 t)

theorem fTreePh24B_eq : fTreePh24B = fTreePh24 := by
  funext sh x
  simp only [fTreePh24B, fTreePh24, fTreeProgS24B_eq, treePhFB2_eq]

/-! ## 4. Sponge phase (`fSpongePhase24NB`, `spFB`) -/

/-- `fKHead6` over `fGPointB`, `fLayersShB Shape.v1`, `fFirstB`, `fSumcheckB2`, `midWtFB`. -/
def fKHead6Fast (P base : ℕ) (inst output : List FE2) : VF HeadOutF :=
  VF.bind (fGPointB Lvm6.K.gSeg 5) fun sl =>
  VF.bind fReadF fun cst =>
  VF.bind (fLayersShB Shape.v1 (P + 4) (List.range 12) (fFirstB inst (sl.take 1) (sl.drop 1) output cst)) fun claim =>
  VF.bind (fSumcheckB2 gC2 cst 3 (List.replicate 6 none)) fun om =>
  VF.bind fReadF fun cout =>
  VF.guard (decide (m2B (midWtFB base (sl.headD 0) (sl.drop 1) om.1) cout = om.2))
    (VF.pure ⟨sl, cst, claim, om.1, cout⟩)

theorem fLayersSh_v1_eq (logSteps : ℕ) : ∀ (steps : List ℕ) (c : LClaim),
    fLayersSh Shape.v1 logSteps steps c = fLayers logSteps steps c
  | [], _ => rfl
  | step :: steps, c => by
    simp only [fLayersSh, fLayers, fLayerSh, fLayer, fLayersSh_v1_eq logSteps steps]

theorem fKHead6Fast_eq : fKHead6Fast = fKHead6 := by
  funext P base inst output
  simp only [fKHead6Fast, fKHead6, fGPointB_eq, fLayersShB_eq, fLayersSh_v1_eq, fFirstB_eq,
    fSumcheckB2_eq, midWtFB_eq, m2B_mul]

/-- `fSpongeEnd6` over `fSumcheckB2`, `spSumFB`, `m2B`. -/
def fSpongeEnd6Fast (P : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheckB2 gC2 c.value 3 (List.replicate 10 none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (m2B (multilinearEvalF c.mu (lv.1.take 4)) (spSumFB P c lv.1 s) = lv.2))
    (VF.pure ⟨lv.1, lv.1.take 4 ++ c.point.take P ++ lv.1.drop 4, s⟩)

theorem fSpongeEnd6Fast_eq : fSpongeEnd6Fast = fSpongeEnd6 := by
  funext P c
  simp only [fSpongeEnd6Fast, fSpongeEnd6, fSumcheckB2_eq, spSumFB_eq, m2B_mul]

/-- `fSpongeCore6` over `fKHead6Fast`, `fSpongeEnd6Fast`, `toKFB`. -/
def fSpongeCore6Fast (P : ℕ) (inst output : List FE2) : VF (HeadOutF × EndOutF) :=
  VF.bind (fKHead6Fast P 25 inst output) fun hd =>
  VF.bind (fSpongeEnd6Fast P (toKFB hd.claim)) fun en => VF.pure (hd, en)

theorem fSpongeCore6Fast_eq : fSpongeCore6Fast = fSpongeCore6 := by
  funext P inst output
  simp only [fSpongeCore6Fast, fSpongeCore6, fKHead6Fast_eq, fSpongeEnd6Fast_eq, toKFB_eq]

/-- `fSpCaller6` over `fE2SamplesB`, `fSpongeCore6Fast`. -/
def fSpCaller6Fast (h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  VF.bind (fE2SamplesB gC1 h) fun r =>
  VF.bind (fE2Reads 25) fun v =>
  VF.bind (fSpongeCore6Fast (h - 4) r v) fun res => VF.pure (r, v, res)

theorem fSpCaller6Fast_eq : fSpCaller6Fast = fSpCaller6 := by
  funext h
  simp only [fSpCaller6Fast, fSpCaller6, fE2SamplesB_eq, fSpongeCore6Fast_eq]

/-- `fKsLink` over `fE2SamplesB`, `fSumcheckB2`, `contShiftHB`, `eqPtFB2`, `m2B`. -/
def fKsLinkFast (hk xl : ℕ) (rows : List ℕ) : VF (List FE2 × (List FE2 × FE2) × List FE2) :=
  VF.bind (fE2SamplesB gC1 (hk + 5)) fun kchal =>
  VF.bind (fSumcheckB2 gC2 0 3 (List.replicate hk none)) fun kshift =>
  VF.bind (fE2Reads 4) fun vals =>
  VF.guard (decide (kshift.2 = m2B (contShiftHB rows (kchal.take hk) kshift.1) (vals.getD 0 0) +
      m2B (eqPtFB2 (kchal.take hk) kshift.1)
        (vals.getD 1 0 + vals.getD 2 0 + m2B (selXF xl kshift.1) (vals.getD 3 0))))
    (VF.pure (kchal, kshift, vals))

theorem fKsLinkFast_eq : fKsLinkFast = fKsLink := by
  funext hk xl rows
  rw [← fKsLinkH_eq]
  simp only [fKsLinkFast, fKsLinkH, fE2SamplesB_eq, fSumcheckB2_eq, contShiftHB_eq, eqPtFB2_eq_eqEvalF, m2B_mul]

/-- `cMF24` over `eqAtFB2` (skipping `cmTabFB` on all 12 non-slot-14 tiles!) and `cmTabFB`. -/
def cMF24B (ρ' lam : List FE2) (v : FE2) : FClaim :=
  ⟨fun x =>
    let e := eqAtFB2 ((x.take 24).drop 18) recSlot24
    if e == 0 then 0
    else
      let t := (cmTabFB ρ' lam ((x.take 24).take 18) 7168 17).getD 0 0
      if e == 1 then t else m2B e t, v⟩

theorem cMF24B_eq : cMF24B = cMF24 := by
  funext ρ' lam v
  simp only [cMF24B, cMF24]
  congr 1
  funext x
  rw [eqAtFB2_eq, cmTabFB_eq]
  split_ifs with h0 h1
  · rw [beq_iff_eq.mp h0, zero_mul]
  · rw [beq_iff_eq.mp h1, one_mul]
  · exact m2B_mul _ _

theorem eqPtFB_append : ∀ (p q x : List FE2), p.length ≤ x.length →
    eqPtFB (p ++ q) x = eqPtFB p (x.take p.length) * eqPtFB q (x.drop p.length)
  | [], q, x, _ => by simp [eqPtFB]
  | r :: p, q, [], h => by simp at h
  | r :: p, q, t :: x, h => by
    simp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons, eqPtFB, m2B_mul]
    rw [eqPtFB_append p q x (by simpa using h), mul_assoc]

private theorem fe2_one_add_one : (1 : FE2) + 1 = 0 := by
  apply FE2.toE2_injective
  rw [toE2_add', toE2_one', toE2_zero', CharTwo.add_self_eq_zero]

theorem eqPtFB_bitsF : ∀ (w k : ℕ) (y : List FE2), y.length = w →
    eqPtFB (bitsF k w) y = eqAtF y k
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | w + 1, _, [], h => by simp at h
  | w + 1, k, r :: rs, h => by
    simp only [bitsF, eqPtFB, Lvm.E2V.eqAtF, m2B_mul]
    rw [eqPtFB_bitsF w (k / 2) rs (by simpa using h)]
    congr 1
    by_cases hk : k % 2 = 1
    · simp only [hk, ite_true]
      rw [fe2_one_add_one, zero_add]
    · simp only [hk, ite_false, add_zero]

/-- `laneSF` factored: checks high bits (`eqAtFB2`) first and hoists `eqPtFB2 p` outside the lane loop. -/
def laneSFB2 (lam p : List FE2) (base n w : ℕ) (v : FE2) : FClaim :=
  ⟨fun x =>
    if x.length == p.length + w then
      let xhi := x.drop p.length
      let s := ∑ l ∈ range n,
        let e2 := eqAtFB2 xhi (base + l)
        if e2 == 0 then 0
        else
          let e1 := eqAtFB2 lam l
          if e2 == 1 then e1 else m2B e1 e2
      if s == 0 then 0 else m2B (eqPtFB2 p (x.take p.length)) s
    else
      ∑ l ∈ range n,
        let e2 := eqPtFB2 (p ++ bitsF (base + l) w) x
        if e2 == 0 then 0 else m2B (eqAtFB2 lam l) e2, v⟩

theorem laneSFB2_eq : laneSFB2 = laneSF := by
  funext lam p base n w v
  simp only [laneSFB2, laneSF]
  congr 1
  funext x
  by_cases hlen : (x.length == p.length + w) = true
  · rw [ite_eq_left hlen]
    have hlen' : x.length = p.length + w := beq_iff_eq.mp hlen
    have hhi : (x.drop p.length).length = w := by simp [hlen']
    have hsum : (∑ l ∈ range n,
        let e2 := eqAtFB2 (x.drop p.length) (base + l)
        if e2 == 0 then 0 else let e1 := eqAtFB2 lam l; if e2 == 1 then e1 else m2B e1 e2) =
        ∑ l ∈ range n, eqAtF lam l * eqAtF (x.drop p.length) (base + l) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only
      rw [eqAtFB2_eq, eqAtFB2_eq]
      split_ifs with h0 h1
      · rw [beq_iff_eq.mp h0, mul_zero]
      · rw [beq_iff_eq.mp h1, mul_one]
      · exact m2B_mul _ _
    rw [hsum]
    have hmul : eqPtF p (x.take p.length) * ∑ l ∈ range n, eqAtF lam l * eqAtF (x.drop p.length) (base + l) =
        ∑ l ∈ range n, eqAtF lam l * eqPtF (p ++ bitsF (base + l) w) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← eqPtFB_eq (p ++ bitsF (base + l) w) x, eqPtFB_append p _ x (by omega), eqPtFB_eq, eqPtFB_bitsF w (base + l) _ hhi]
      ring
    split_ifs with hs
    · rw [beq_iff_eq.mp hs, mul_zero] at hmul
      exact hmul
    · rw [m2B_mul, eqPtFB2_eq]
      exact hmul
  · rw [ite_eq_right hlen]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [eqPtFB2_eq, eqAtFB2_eq]
    split_ifs with h0
    · rw [beq_iff_eq.mp h0, mul_zero]
    · exact m2B_mul _ _

/-- `spSF24` over `pcFB2`, `laneSFB2`, `cMF24B`. -/
def spSF24B (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (lk : LkF) : PhF :=
  (⟨o.2.2.2.pt ++ bitsF 6 5, o.2.2.2.s⟩,
    pcFB2 (o.1 ++ o.2.2.1.ϱm ++ bitsF 6 5, o.2.2.1.cout) ::
      ((List.range 25).map (fun l => pcFB2 (o.1 ++ bitsF (15 * 32 + l) 11, o.2.1.getD l 0)) ++
        [laneSFB2 (lk.1.drop 13) lk.2.1.1 (15 * 32) 25 11 (lk.2.2.getD 0 0),
          laneSFB2 (lk.1.drop 13) lk.2.1.1 (6 * 64) 25 11 (lk.2.2.getD 1 0),
          cMF24B lk.2.1.1 (lk.1.drop 13) (lk.2.2.getD 2 0),
          laneSFB2 (lk.1.drop 13) (lk.2.1.1.take 10) (17 * 2 ^ 8) 17 14 (lk.2.2.getD 3 0)]))

theorem spSF24B_eq : spSF24B = spSF24 := by
  funext o lk
  simp only [spSF24B, spSF24, pcFB2_eq, laneSFB2_eq, cMF24B_eq]

/-- `fSpongePhase24N` over `fSpCaller6Fast`, `fKsLinkFast`, `spSF24B`. -/
def fSpongePhase24NB (sh : Lvm6.Shape) : VF PhF :=
  if decide (SP.SpShapeOK sh) then
    VF.bind (fSpCaller6Fast 13) fun o => VF.bind (fKsLinkFast 13 10 (contRowsOf bT24)) fun lk => VF.pure (spSF24B o lk)
  else fun _ _ => none

theorem fSpongePhase24NB_eq : fSpongePhase24NB = fSpongePhase24N := by
  funext sh
  simp only [fSpongePhase24NB, fSpongePhase24N, fSpCaller6Fast_eq, fKsLinkFast_eq, spSF24B_eq]

/-- `spF` over `fSpongePhase24NB` and `cutFB`. -/
def spFB (sh : Lvm6.Shape) : VF PhF :=
  VF.bind (fSpongePhase24NB sh) fun s => VF.pure (s.1, s.2.map cutFB)

theorem spFB_eq : spFB = spF := by
  funext sh
  simp only [spFB, spF, fSpongePhase24NB_eq, cutFB_eq]

/-! ## 5. Typed phase (`fTypedPhase24B`, `tyFB`) -/

/-- `fZero` over `fE2SamplesB`, `fSumcheckB2`, `m2B`. -/
def fZeroB : VF (List FE2 × List FE2) :=
  VF.bind (fE2SamplesB Lvm6.Ty.gTau Lvm.Typed.xVars) fun τ =>
  VF.bind (fSumcheckB2 Lvm6.Ty.gZero 0 3 (τ.map some)) fun rf =>
  VF.bind (fE2Reads 3) fun v =>
  VF.guard (decide (rf.2 = m2B (v.getD 0 0) (v.getD 1 0) + v.getD 2 0)) (VF.pure (rf.1, v))

theorem fZeroB_eq : fZeroB = fZero := by
  simp only [fZeroB, fZero, fE2SamplesB_eq, fSumcheckB2_eq, m2B_mul]

/-- `virtF` over `eqKernelAFB`, `eqAtFB2`, `mulKFB`, `m2B`. -/
def virtFB (Ti : Lvm6.Ty.TInst6) (pw : ℕ → FK) (ry : List FE2) : FE2 :=
  let pb := Lvm6.QD.pubBase Ti
  let t := eqKernelAFB (ry.take 10)
  m2B (eqAtFB2 (ry.drop 10) (pb / 2 ^ 10))
      (sumF ((List.range (2 ^ 10)).map fun j => mulKFB (t.getD j 0) (pw (pb + j)))) +
    sumF ((Lvm6.QD.onesOf Ti).map fun R => eqAtFB2 (ry.drop R.log) (R.base / 2 ^ R.log))

theorem virtFB_eq : virtFB = virtF := by
  funext Ti pw ry
  simp only [virtFB, virtF, eqKernelAFB_eq, eqAtFB2_eq, mulKFB_eq, m2B_mul]

/-- `fWire` over `fE2SampleB`, `fSumcheckB2`, `virtFB`, `m2B`. -/
def fWireB (Ti : Lvm6.Ty.TInst6) (pw : ℕ → FK) (v : List FE2) : VF (List FE2 × List FE2 × List FE2) :=
  VF.bind (fE2SampleB Lvm6.Ty.gGamma) fun γ =>
  VF.bind (fSumcheckB2 Lvm6.Ty.gWire (wBatchF γ v) 3 (List.replicate Lvm.Typed.yVars none)) fun rf =>
  VF.bind (fE2Reads 4) fun vs => VF.bind (fE2Reads 4) fun rv =>
  VF.guard (decide (rf.2 = m2B (wGF γ vs) (sumF rv + virtFB Ti pw rf.1))) (VF.pure (rf.1, vs, rv))

theorem fWireB_eq : fWireB = fWire := by
  funext Ti pw v
  simp only [fWireB, fWire, fE2SampleB_eq, fSumcheckB2_eq, virtFB_eq, m2B_mul]

/-- `kernF` over `eqAtFB2`, `eqPtFB2`, `m2B`. -/
def kernFB (Ti : Lvm6.Ty.TInst6) (ry r : List FE2) : FE2 :=
  m2B (eqAtFB2 (ry.drop Lvm6.Ty.relayRounds) (Lvm6.QD.sflatBase Ti / 2 ^ Lvm6.Ty.relayRounds))
    (eqPtFB2 (ry.take Lvm6.Ty.relayRounds) r)

theorem kernFB_eq : kernFB = kernF := by
  funext Ti ry r
  simp only [kernFB, kernF, eqAtFB2_eq, eqPtFB2_eq_eqEvalF, m2B_mul]

/-- `fRelay` over `fSumcheckB2`, `kernFB`, `m2B`. -/
def fRelayB (Ti : Lvm6.Ty.TInst6) (ry : List FE2) (vS : FE2) : VF (List FE2 × FE2) :=
  VF.bind (fSumcheckB2 Lvm6.Ty.gWire vS 3 (List.replicate Lvm6.Ty.relayRounds none)) fun rf =>
  VF.bind fReadF fun vR =>
  VF.guard (decide (rf.2 = m2B (kernFB Ti ry rf.1) vR)) (VF.pure (rf.1, vR))

theorem fRelayB_eq : fRelayB = fRelay := by
  funext Ti ry vS
  simp only [fRelayB, fRelay, fSumcheckB2_eq, kernFB_eq, m2B_mul]

/-- `fAcc` over `fE2SamplesB`, `fE2SampleB`. -/
def fAccB (ev : List FE2 → FE2) (yIn : FE2) (a rxy vs : List FE2) : VF Unit :=
  VF.bind (fE2SamplesB Lvm6.Ty.gKappa Lvm6.Ty.selBitsE) fun κ =>
  VF.bind (fE2Reads (Lvm6.Ty.phiVarsE + 1)) fun hs =>
  VF.bind (fE2SampleB Lvm6.Ty.gT) fun t => VF.guard (accFlag ev yIn a rxy vs κ hs t) (VF.pure ())

theorem fAccB_eq : fAccB = fAcc := by
  funext ev yIn a rxy vs
  simp only [fAccB, fAcc, fE2SamplesB_eq, fE2SampleB_eq]

/-- `mbClaimFB` with zero-skipping on `eqAboveFB2` (skips ~90% of tile evaluations). -/
def mbClaimFB2 (nu : ℕ) (parts : List (FE2 × Plc × List FE2)) (v : FE2) : FClaim :=
  ⟨fun x =>
    let e0 := eqAboveFB2 ⟨nu, 0⟩ x
    if e0 == 0 then 0
    else
      let xt := x.take nu
      let s := parts.foldl (fun acc p =>
        let ea := eqAboveFB2 p.2.1 xt
        if ea == 0 then acc
        else
          let p1 := if ea == 1 then p.1 else m2B p.1 ea
          let ev := eqPtFB2 p.2.2 (xt.take p.2.1.variableCount)
          if ev == 0 then acc else acc + m2B p1 ev) 0
      if e0 == 1 then s else m2B e0 s, v⟩

theorem mbClaimFB2_eq : mbClaimFB2 = mbClaimFB := by
  funext nu parts v
  simp only [mbClaimFB2, mbClaimFB]
  congr 1
  funext x
  have hstep : (fun acc (p : FE2 × Plc × List FE2) =>
      let ea := eqAboveFB2 p.2.1 (x.take nu)
      if ea == 0 then acc
      else
        let p1 := if ea == 1 then p.1 else m2B p.1 ea
        let ev := eqPtFB2 p.2.2 ((x.take nu).take p.2.1.variableCount)
        if ev == 0 then acc else acc + m2B p1 ev) =
      (fun acc (p : FE2 × Plc × List FE2) =>
        acc + m2B (m2B p.1 (eqAboveFB p.2.1 (x.take nu))) (eqEvalFB p.2.2 ((x.take nu).take p.2.1.variableCount))) := by
    funext acc p
    dsimp only
    rw [eqAboveFB2_eq, eqAboveFB_eq, eqAboveFH_eq, eqPtFB2_eq_eqEvalF, eqEvalFB_eq]
    split_ifs with h0 h1 h2
    · rw [m2B_mul, m2B_mul, beq_iff_eq.mp h0, mul_zero, zero_mul, add_zero]
    · rw [m2B_mul, m2B_mul, beq_iff_eq.mp h1, mul_zero, add_zero]
    · rw [m2B_mul, m2B_mul, m2B_mul, beq_iff_eq.mp h2, mul_one]
    · rfl
  rw [hstep, eqAboveFB2_eq, eqAboveFB_eq, eqAboveFH_eq]
  split_ifs with h0 h1
  · rw [m2B_mul, beq_iff_eq.mp h0, zero_mul]
  · rw [m2B_mul, beq_iff_eq.mp h1, one_mul]
  · rfl

/-- `mbClaimsFB` over `mbClaimFB2`. -/
def mbClaimsFB2 (nu : ℕ) (tabs : List Lvm.M3.Tab) (b : LBusF) : List FClaim :=
  let r := busFinalFB tabs b.alphas b.beta b.point b.values
  let pre := mbPre tabs r
  (List.range 3).map fun s => mbClaimFB2 nu (mbPartsF tabs r s) (mbValueFH r s pre)

theorem mbClaimsFB2_eq : mbClaimsFB2 = mbClaimsFB := by
  funext nu tabs b
  simp only [mbClaimsFB2, mbClaimsFB, mbClaimFB2_eq]

/-- `fMiniBus6B` over `mbClaimsFB2`. -/
def fMiniBus6B2 (L : Lvm.M3.Lay) (tabs : List Lvm.M3.Tab) (μ : ℕ) : VF (List FClaim) :=
  VF.bind (fLvmBus μ) fun b => VF.pure (mbClaimsFB2 L.nuMain tabs b)

theorem fMiniBus6B2_eq : fMiniBus6B2 = fMiniBus6 := by
  funext L tabs μ
  rw [← fMiniBus6H_eq, ← fMiniBus6B_eq]
  simp only [fMiniBus6B2, fMiniBus6B, mbClaimsFB2_eq]

/-- `pointRecF` over `eqAboveFB2` and `eqPtFB2` with zero-skipping. -/
def pointRecFB (rr : List FE2) (vR : FE2) : FClaim :=
  ⟨fun x =>
    let e := eqAboveFB2 ⟨Lvm6.Ty.relayRounds, 0⟩ x
    if e == 0 then 0
    else
      let ev := eqPtFB2 rr (x.take Lvm6.Ty.relayRounds)
      if e == 1 then ev else m2B e ev, vR⟩

theorem pointRecFB_eq : pointRecFB = pointRecF := by
  funext rr vR
  simp only [pointRecFB, pointRecF]
  congr 1
  funext x
  rw [eqAboveFB2_eq, eqPtFB2_eq_eqEvalF]
  split_ifs with h0 h1
  · rw [beq_iff_eq.mp h0, zero_mul]
  · rw [beq_iff_eq.mp h1, one_mul]
  · exact m2B_mul _ _

/-- `regTermFM` checking `eqAtFB2 (X.drop l) (wb / p)` first (skips `eqAtM`, `hzip`, `wPreH` on mismatched tiles). -/
def regTermFM2 (r X : List FE2) (w : ℕ → ℕ) (reg : Lvm.Typed.YReg) : FE2 :=
  let l := reg.log
  let wb := w reg.base
  let p := 1 <<< l
  if l ≤ r.length ∧ l ≤ X.length ∧ reg.base % p = 0 ∧ wb % p = 0 then
    let ex := eqAtFB2 (X.drop l) (wb / p)
    if ex == 0 then 0
    else
      let er := eqAtFB2 (r.drop l) (reg.base / p)
      let wp := (wPreH (hzip (r.take l) (X.take l)) p).1
      m2B (if ex == 1 then er else m2B er ex) wp
  else ((List.range p).map fun i =>
    let ex := eqAtFB2 X (w (reg.base + i))
    if ex == 0 then 0 else m2B (eqAtFB2 r (reg.base + i)) ex).sum

theorem regTermFM2_eq : regTermFM2 = regTermFM := by
  funext r X w reg
  unfold regTermFM2 regTermFM
  dsimp only
  split_ifs with hcond h0 h1
  · rw [m2B_mul, m2B_mul, eqAtM_eq, eqAtM_eq, ← eqAtFB2_eq (X.drop reg.log), beq_iff_eq.mp h0, mul_zero, zero_mul]
  · rw [m2B_mul, m2B_mul, m2B_mul, eqAtM_eq, eqAtM_eq, eqAtFB2_eq, ← eqAtFB2_eq (X.drop reg.log),
      beq_iff_eq.mp h1, mul_one]
  · rw [eqAtFB2_eq, eqAtFB2_eq, eqAtM_eq, eqAtM_eq]
  · congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [eqAtFB2_eq, eqAtM_eq, eqAtM_eq]
    split_ifs with hz
    · rw [m2B_mul, beq_iff_eq.mp hz, mul_zero]
    · rw [eqAtFB2_eq]

/-- `regSumF` over `regTermFM2`. -/
def regSumFB (Ti : Lvm6.Ty.TInst6) (s : Lvm.Typed.YSrc) (w : ℕ → ℕ) (r X : List FE2) : FE2 :=
  (Ti.lay.yregs.map fun reg => if (reg.src == s) = true then regTermFM2 r X w reg else 0).sum

theorem regSumFB_eq : regSumFB = regSumF := by
  funext Ti s w r X
  simp only [regSumFB, regSumF, regTermFM2_eq]

/-- `regClaimFF` over `regSumFB`. -/
def regClaimFFB (Ti : Lvm6.Ty.TInst6) (s : Lvm.Typed.YSrc) (w : ℕ → ℕ) (r : List FE2) (v : FE2) : FClaim :=
  ⟨fun X => regSumFB Ti s w r X, v⟩

theorem regClaimFFB_eq : regClaimFFB = regClaimFF := by
  funext Ti s w r v
  simp only [regClaimFFB, regClaimFF, regSumFB_eq]

/-- `typedClaimsFX` over `pointRecFB` and `regClaimFFB`. -/
def typedClaimsFXB (Ti : Lvm6.Ty.TInst6) (ry rv rr : List FE2) (vR : FE2) (cl : List FClaim) :
    List FClaim × List FClaim :=
  ([pointRecFB rr vR, regClaimFFB Ti .sigma Ti.sigmaW ry (rv.getD 2 0)],
    [regClaimFFB Ti .com Ti.comW ry (rv.getD 0 0), regClaimFFB Ti .ks Ti.ksW ry (rv.getD 3 0)] ++ cl)

theorem typedClaimsFXB_eq : typedClaimsFXB = typedClaimsFX := by
  funext Ti ry rv rr vR cl
  simp only [typedClaimsFXB, typedClaimsFX, pointRecFB_eq, regClaimFFB_eq]

/-- `fTypedProgEX` over the `m2B` / `pwA` / zero-skipping twins. -/
def fTypedProgEXFast (Ti : Lvm6.Ty.TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (tab : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) : VF (List FClaim × List FClaim) :=
  VF.bind fZeroB fun z => VF.bind (fWireB Ti pw z.2) fun w => VF.bind (fRelayB Ti w.1 (w.2.2.getD 1 0)) fun r =>
  VF.bind (fAccB tab accY accP (z.1 ++ w.1) w.2.1) fun _ =>
  VF.bind (fMiniBus6B2 L Ti.mbT Lvm6.Mb.miniDepth) fun cl => VF.pure (typedClaimsFXB Ti w.1 w.2.2 r.1 r.2 cl)

theorem fTypedProgEXFast_eq : fTypedProgEXFast = fTypedProgEX := by
  funext Ti L pw tab accP accY
  simp only [fTypedProgEXFast, fTypedProgEX, fZeroB_eq, fWireB_eq, fRelayB_eq, fAccB_eq,
    fMiniBus6B2_eq, typedClaimsFXB_eq]

/-- `recClaimF24` over `eqAboveFB2` with zero-skipping (skips 12 of 14 tiles!). -/
def recClaimF24B (c : FClaim) : FClaim :=
  ⟨fun X =>
    let e := eqAboveFB2 ⟨18, recOff24⟩ X
    if e == 0 then 0
    else
      let v := c.f (X.take 18)
      if e == 1 then v else m2B e v, c.v⟩

theorem recClaimF24B_eq : recClaimF24B = recClaimF24 := by
  funext c
  simp only [recClaimF24B, recClaimF24]
  congr 1
  funext X
  rw [eqAboveFB2_eq]
  split_ifs with h0 h1
  · rw [beq_iff_eq.mp h0, zero_mul]
  · rw [beq_iff_eq.mp h1, one_mul]
  · exact m2B_mul _ _

/-- `fTypedPhase24` over `fTypedProgEXFast` and `recClaimF24B`. -/
def fTypedPhase24B (sh : Lvm6.Shape) (Ti : Lvm6.Ty.TInst6) (pw : ℕ → FK) (acc : List E2 × E2)
    (tab : List FE2 → FE2) : VF (List FClaim) :=
  if sh.M = Lvm6.Ty.L6.nuMain then
    VF.bind (fTypedProgEXFast Ti Lvm6.Ty.L6 pw tab (acc.1.map FE2.ofE2) (FE2.ofE2 acc.2)) fun out =>
      VF.pure (out.1.map recClaimF24B ++ out.2)
  else fun _ _ => none

theorem fTypedPhase24B_eq : fTypedPhase24B = fTypedPhase24 := by
  funext sh Ti pw acc tab
  simp only [fTypedPhase24B, fTypedPhase24, fTypedProgEXFast_eq, recClaimF24B_eq]

/-- `tyF` over `fTypedPhase24B` and `cutFB`. -/
def tyFB (sh : Lvm6.Shape) (Ti : Lvm6.Ty.TInst6) (pw : ℕ → FK) (acc : List E2 × E2)
    (tab : List FE2 → FE2) : VF (List FClaim) :=
  VF.bind (fTypedPhase24B sh Ti pw acc tab) fun cs => VF.pure (cs.map cutFB)

theorem tyFB_eq : tyFB = tyF := by
  funext sh Ti pw acc tab
  simp only [tyFB, tyF, fTypedPhase24B_eq, cutFB_eq]

/-! ## 6. Ring phase (`fRingPhase24B`) -/

/-- `batchF` with precomputed powers and `dotFB`. -/
def batchFB (lam : FE2) (cs : List FClaim) : FClaim :=
  let ps := powersFB lam cs.length
  ⟨fun x => dotFB ps (cs.map fun c => c.f x), dotFB ps (cs.map (·.v))⟩

theorem batchFB_eq : batchFB = batchF := by
  funext lam cs
  simp only [batchFB, batchF, powersFB_eq, dotFB_eq]

/-- `claimOf24F` over `batchFB` and `ringOfFB`. -/
def claimOf24FB (sl : List SliceF) (st : List FClaim)
    (o : ((List FE2 × List FE2) × (List FE2 × List FE2)) × FE2) : FClaim :=
  batchFB o.2 (placeRingF24 (ringOfFB (sl.getD 0 ⟨[], []⟩) o.1.1.1 o.1.1.2)
    (ringOfFB (sl.getD 1 ⟨[], []⟩) o.1.2.1 o.1.2.2) st)

theorem claimOf24FB_eq : claimOf24FB = claimOf24F := by
  funext sl st o
  simp only [claimOf24FB, claimOf24F, batchFB_eq, ringOfFB_eq]

/-- `fRingPhase24` over `powHeadB` and `claimOf24FB`. -/
def fRingPhase24B (sh : Lvm6.Shape) (sl : List SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Lvm6.Params.admits ((sh.J₀ + 3) * sh.L₀) sh.gRing = true ∧ sh.gRing ≤ 64 ∧
      (∀ c ∈ sl, c.pt.length = sh.M) ∧ sl.length = 2)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 33) fun as =>
  VF.guard (powHeadB sh.gRing as) (VF.pure (claimOf24FB sl st (ringOut6F as)))

theorem fRingPhase24B_eq : fRingPhase24B = fRingPhase24 := by
  funext sh sl st
  simp only [fRingPhase24B, fRingPhase24, powHeadB_eq, claimOf24FB_eq]

/-! ## 7. WHIR-19 opening (`fWhir19B`) -/

/-- `vStep` on `kmulB`. -/
@[inline] def vStepB (r w : FK) : FK := kmulB w w + kmulB r w

theorem vStepB_eq : vStepB = vStep := by
  funext r w
  simp only [vStepB, vStep, kmulB_eq]

/-- `vanL` on `vStepB`. -/
def vanLB : List FK → FK → List FK
  | [], w => [w]
  | r :: rs, w => w :: vanLB rs (vStepB r w)

theorem vanLB_eq : ∀ (rs : List FK) (w : FK), vanLB rs w = vanL rs w
  | [], _ => rfl
  | r :: rs, w => by simp only [vanLB, vanL, vStepB_eq, vanLB_eq rs]

/-- `nwFH` on `kmulB` and `vanLB`. -/
def nwFHB (a : FK) : List FK := List.zipWith kmulB (vanLB rootsN a) invRootsN

theorem nwFHB_eq : nwFHB = nwF := by
  rw [← nwFH_eq]
  funext a
  simp only [nwFHB, nwFH, vanLB_eq]
  have hk : kmulB = (· * ·) := funext fun x => funext fun y => kmulB_eq x y
  rw [hk]

/-- `novN` on `Array FK` and `kmulB`. -/
def novNB (WA : Array FK) (j : ℕ) : ℕ → FK
  | 0 => 1
  | k + 1 =>
    let p := novNB WA j k
    if j.testBit k then kmulB p (WA.getD k 0) else p

theorem novNB_eq (W : List FK) (j : ℕ) : ∀ k, novNB W.toArray j k = novN W j k
  | 0 => rfl
  | k + 1 => by
    simp only [novNB, novN, novNB_eq W j k, kmulB_eq, array_getD_toArrayF]
    split <;> simp

/-- All `2^k` novel basis evaluations `[novN W j k | j < 2^k]` built by doubling in `2^k - 1` `kmulB`s. -/
def novTabB (WA : Array FK) : ℕ → Array FK
  | 0 => #[1]
  | k + 1 =>
    let prev := novTabB WA k
    let wk := WA.getD k 0
    prev ++ prev.map (fun x => kmulB x wk)

theorem novTabB_size (WA : Array FK) : ∀ k, (novTabB WA k).size = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [novTabB, Array.size_append, Array.size_map, novTabB_size WA k, pow_succ, mul_two]

theorem novN_congr_low (W : List FK) : ∀ (k j₁ j₂ : ℕ),
    (∀ i < k, j₁.testBit i = j₂.testBit i) → novN W j₁ k = novN W j₂ k
  | 0, _, _, _ => rfl
  | k + 1, j₁, j₂, h => by
    simp only [novN, novN_congr_low W k j₁ j₂ (fun i hi => h i (by omega)), h k (by omega)]

theorem testBit_add_two_pow (k j i : ℕ) (hi : i < k) :
    (j + 2 ^ k).testBit i = j.testBit i := by
  have hd : (2 ^ k) / 2 ^ i = 2 ^ (k - i) := by
    rw [← Nat.pow_sub_mul_pow 2 (Nat.le_of_lt hi)]
    exact Nat.mul_div_cancel _ (Nat.two_pow_pos i)
  have h2 : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 (Nat.le_of_lt hi)
  have hev : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.add_div_of_dvd_left h2, hd]
  obtain ⟨m, hm⟩ := hev
  rw [hm]
  simp [Nat.add_mul_mod_self_left]

theorem testBit_add_two_pow_self (k j : ℕ) (hj : j < 2 ^ k) :
    (j + 2 ^ k).testBit k = true := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.add_div_of_dvd_left (dvd_refl _), Nat.div_eq_of_lt hj, Nat.div_self (Nat.two_pow_pos k)]
  decide

theorem novTabB_getD (W : List FK) : ∀ (k j : ℕ), j < 2 ^ k → (novTabB W.toArray k).getD j 0 = novN W j k
  | 0, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  | k + 1, j, hj => by
    have hsz : (novTabB W.toArray k).size = 2 ^ k := novTabB_size W.toArray k
    by_cases hlt : j < 2 ^ k
    · have hget : (novTabB W.toArray (k + 1)).getD j 0 = (novTabB W.toArray k).getD j 0 := by
        simp only [novTabB, Array.getD_eq_getD_getElem?]
        rw [Array.getElem?_append_left (by rw [hsz]; exact hlt)]
      rw [hget, novTabB_getD W k j hlt, novN, Nat.testBit_lt_two_pow hlt]
      simp
    · have hj' : j - 2 ^ k < 2 ^ k := by rw [pow_succ, mul_two] at hj; omega
      have hjeq : j = (j - 2 ^ k) + 2 ^ k := by omega
      have hget : (novTabB W.toArray (k + 1)).getD j 0 =
          kmulB ((novTabB W.toArray k).getD (j - 2 ^ k) 0) (W.toArray.getD k 0) := by
        have hmem : j - 2 ^ k < (novTabB W.toArray k).size := by rw [hsz]; exact hj'
        simp only [novTabB, Array.getD_eq_getD_getElem?]
        rw [Array.getElem?_append_right (by rw [hsz]; omega), hsz, Array.getElem?_map,
          Array.getElem?_eq_getElem hmem, Option.map_some, Option.getD_some]
        rfl
      rw [hget, novTabB_getD W k (j - 2 ^ k) hj', kmulB_eq, array_getD_toArrayF, novN]
      have hbit : j.testBit k = true := by
        conv_lhs => rw [hjeq]
        exact testBit_add_two_pow_self k (j - 2 ^ k) hj'
      have hlow : novN W j k = novN W (j - 2 ^ k) k :=
        novN_congr_low W k j (j - 2 ^ k) fun i hi => by
          conv_lhs => rw [hjeq]
          exact testBit_add_two_pow k (j - 2 ^ k) i hi
      rw [hbit, hlow]
      simp

theorem sumR_congr {f g : ℕ → FE2} : ∀ n, (∀ i < n, f i = g i) → sumR f n = sumR g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumR, sumR_congr n (fun i hi => h i (by omega)), h n (by omega)]

/-- `highEvalF` over `Array`, `novNB`, and `mulKFB`. -/
def highEvalFB (κ ℓ : ℕ) (hiA : Array FE2) (WA : Array FK) : FE2 :=
  mulKFB (sumR (fun s => mulKFB (hiA.getD s 0) (novNB WA s 3)) ℓ) (WA.getD κ 0)

theorem highEvalFB_eq (κ ℓ : ℕ) (hi : List FE2) (W : List FK) :
    highEvalFB κ ℓ hi.toArray W.toArray = highEvalF κ ℓ hi W := by
  unfold highEvalFB highEvalF
  rw [mulKFB_eq_ofK_mul, array_getD_toArrayF]
  congr 1
  refine sumR_congr ℓ fun s _ => ?_
  rw [mulKFB_eq_mul_ofK, novNB_eq, array_getD_toArrayF]

/-- `fpolyEvalF` with precomputed `sA`, `novTabB`, `mulKFB`, and `highEvalFB`. -/
def fpolyEvalFB (κ ℓ : ℕ) (sA hiA : Array FE2) (W : List FK) : FE2 :=
  let WA := W.toArray
  let nt := novTabB WA κ
  sumR (fun j => mulKFB (sA.getD j 0) (nt.getD j 0)) (2 ^ κ) + highEvalFB κ ℓ hiA WA

theorem fpolyEvalFB_eq (κ ℓ : ℕ) (s : List FE2) (W : List FK) :
    fpolyEvalFB κ ℓ s.toArray (s.drop (2 ^ κ)).toArray W = fpolyEvalF κ ℓ s W := by
  simp only [fpolyEvalFB, fpolyEvalF, highEvalFB_eq]
  congr 1
  refine sumR_congr (2 ^ κ) fun j hj => ?_
  rw [mulKFB_eq_mul_ofK, novTabB_getD W κ j hj, array_getD_toArrayF]

/-! ### Zero-skipping, allocation-free row folding -/

/-- `foldRowF` peels round `j` at the top of the tree. -/
theorem foldRowF_step_top (x : FE2) : ∀ (j : ℕ) (rs : List RndF) (L : ℕ → FE2) (u : ℕ),
    foldRowF x (j + 1) rs L u =
      foldRowF x j rs L (2 * u + 1) +
        ((rs.getD j default).α + (rs.getD j default).β * x) * foldRowF x j rs L (2 * u)
  | 0, rs, L, u => by
    simp only [foldRowF]
    cases rs <;> rfl
  | j + 1, rs, L, u => by
    have htail : rs.tail.getD j default = rs.getD (j + 1) default := by
      cases rs <;> simp
    show foldRowF x (j + 1) rs.tail (fun v => L (2 * v + 1) + ((rs.headD default).α + (rs.headD default).β * x) * L (2 * v)) u = _
    rw [foldRowF_step_top x j rs.tail _ u, htail]
    rfl

/-- If `L s = 0` for all `s ≥ lim`, then `foldRowF x j rs L u = 0` whenever `u * 2^j ≥ lim`. -/
theorem foldRowF_zero_of_ge (x : FE2) : ∀ (j : ℕ) (lim : ℕ) (rs : List RndF) (L : ℕ → FE2),
    (∀ s, lim ≤ s → L s = 0) → ∀ u, lim ≤ u * 2 ^ j → foldRowF x j rs L u = 0
  | 0, lim, _, L, hL, u, hu => hL u (by simpa using hu)
  | j + 1, lim, rs, L, hL, u, hu => by
    rw [foldRowF_step_top]
    have h1 : lim ≤ (2 * u + 1) * 2 ^ j := by rw [pow_succ] at hu; nlinarith [Nat.two_pow_pos j]
    have h0 : lim ≤ (2 * u) * 2 ^ j := by rw [pow_succ] at hu; linarith
    rw [foldRowF_zero_of_ge x j lim rs L hL (2 * u + 1) h1,
      foldRowF_zero_of_ge x j lim rs L hL (2 * u) h0, mul_zero, add_zero]

/-- Zero-skipping, allocation-free recursive row fold on precomputed `cs[i] = r_i.α + r_i.β * x`. -/
def foldRecB (cs : Array FE2) (L : ℕ → FE2) (lim : ℕ) : ℕ → ℕ → FE2
  | 0, u => if u < lim then L u else 0
  | j + 1, u =>
    if lim ≤ u <<< (j + 1) then 0
    else
      let hi := foldRecB cs L lim j (2 * u + 1)
      let lo := foldRecB cs L lim j (2 * u)
      hi + m2B (cs.getD j 0) lo

theorem foldRecB_eq (x : FE2) (cs : Array FE2) (rs : List RndF) (L : ℕ → FE2) (lim : ℕ)
    (hL : ∀ s, lim ≤ s → L s = 0) :
    ∀ j, (∀ i < j, cs.getD i 0 = (rs.getD i default).α + (rs.getD i default).β * x) →
      ∀ u, foldRecB cs L lim j u = foldRowF x j rs L u
  | 0, _, u => by
    simp only [foldRecB, foldRowF]
    split
    · rfl
    · rename_i h; exact (hL u (by omega)).symm
  | j + 1, hcs, u => by
    simp only [foldRecB, Nat.shiftLeft_eq]
    split
    · rename_i hge
      exact (foldRowF_zero_of_ge x (j + 1) lim rs L hL u hge).symm
    · rw [foldRowF_step_top, foldRecB_eq x cs rs L lim hL j (fun i hi => hcs i (by omega)) (2 * u + 1),
        foldRecB_eq x cs rs L lim hL j (fun i hi => hcs i (by omega)) (2 * u), m2B_mul, hcs j (by omega)]

/-- Active lane count for `laneF19` (`laneF19 z π r oo s = 0` for all `s ≥ laneLim19 z r oo`). -/
@[inline] def laneLim19 (z : Bool) (r : RowsF) (oo : Option ℕ) : ℕ :=
  match oo with
  | none => 0
  | some _ => if z then min r.oc r.wd else (r.wd + 1) / 2

theorem rowWordF_zero_of_ge (π : ByteArray) (r : RowsF) (o j : ℕ) (hj : r.wd ≤ j) :
    rowWordF π r o j = 0 := by
  unfold rowWordF
  split
  · rfl
  · split
    · omega
    · rfl

theorem laneF19_zero_of_ge (z : Bool) (π : ByteArray) (r : RowsF) (oo : Option ℕ) (s : ℕ)
    (hs : laneLim19 z r oo ≤ s) : laneF19 z π r oo s = 0 := by
  cases oo with
  | none => rfl
  | some o =>
    cases z with
    | false =>
      simp only [laneLim19, Bool.false_eq_true, ↓reduceIte] at hs
      simp only [laneF19, Bool.false_eq_true, ↓reduceIte]
      rw [rowWordF_zero_of_ge π r o (2 * s) (by omega), rowWordF_zero_of_ge π r o (2 * s + 1) (by omega)]
      rfl
    | true =>
      simp only [laneLim19, ↓reduceIte] at hs
      simp only [laneF19, ↓reduceIte]
      split
      · rename_i hlt
        unfold rowWordF
        rw [ite_eq_left (by omega)]
        rfl
      · rw [rowWordF_zero_of_ge π r o r.wd le_rfl]
        rfl

/-- Precomputed per-round fold coefficients `r_i.α + r_i.β * FE2.ofK a`. -/
def foldCsB (a : FK) (ℓ : ℕ) (rsA : Array RndF) : Array FE2 :=
  Array.ofFn (n := ℓ) fun i =>
    let r := rsA.getD i.1 default
    r.α + mulKFB r.β a

theorem foldCsB_getD (a : FK) (ℓ : ℕ) (rs : List RndF) (i : ℕ) (hi : i < ℓ) :
    (foldCsB a ℓ rs.toArray).getD i 0 = (rs.getD i default).α + (rs.getD i default).β * FE2.ofK a := by
  simp only [foldCsB, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi, Option.getD_some,
    mulKFB_eq_mul_ofK, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]

/-- Fast `foldRowF (FE2.ofK a) ℓ rs (laneF19 z π r oo) 0`. -/
def foldRow19B (a : FK) (ℓ : ℕ) (rsA : Array RndF) (z : Bool) (π : ByteArray) (r : RowsF) (oo : Option ℕ) : FE2 :=
  foldRecB (foldCsB a ℓ rsA) (laneF19 z π r oo) (laneLim19 z r oo) ℓ 0

theorem foldRow19B_eq (a : FK) (ℓ : ℕ) (rs : List RndF) (z : Bool) (π : ByteArray) (r : RowsF) (oo : Option ℕ) :
    foldRow19B a ℓ rs.toArray z π r oo = foldRowF (FE2.ofK a) ℓ rs (laneF19 z π r oo) 0 :=
  foldRecB_eq (FE2.ofK a) _ rs _ _ (laneF19_zero_of_ge z π r oo) ℓ (foldCsB_getD a ℓ rs) 0

/-- `valsMidF19` over `foldRow19B`, `highEvalFB`, `nwFHB`. -/
def valsMidF19B (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  let rsA := rs.toArray
  let hiA := hi.toArray
  let osA := r.os.toArray
  List.ofFn fun k : Fin t =>
    let a := kOfNat (posNF h c qv k)
    foldRow19B a ℓ rsA z π r osA[(k : ℕ)]? - highEvalFB κ ℓ hiA (nwFHB a).toArray

theorem valsMidF19B_eq : valsMidF19B = valsMidF19 := by
  funext z κ ℓ h c t rs π hi qv r
  simp only [valsMidF19B, valsMidF19, valAtF]
  congr 1
  funext k
  have hos : r.os.toArray[(k : ℕ)]? = r.os[(k : ℕ)]? := by simp
  rw [hos, foldRow19B_eq, highEvalFB_eq, nwFHB_eq]

/-- `colGoB` over `mulKFB` and `m2B`. -/
def colGoFB : ℕ → List FK → List FE2 → FE2
  | 0, _, _ => 1
  | n + 1, W, y => m2B ((1 - y.headD 0) + mulKFB (y.headD 0) (W.headD 0)) (colGoFB n W.tail y.tail)

theorem colGoFB_eq : ∀ (n : ℕ) (W : List FK) (y : List FE2), colGoFB n W y = colGo n W y
  | 0, _, _ => rfl
  | n + 1, W, y => by rw [colGoFB, colGo, colGoFB_eq n W.tail y.tail, mulKFB_eq, m2B_mul]

/-- `eqLF` on `m2B` without nested closures. -/
def eqLFB : ℕ → List FE2 → List FE2 → FE2
  | 0, _, _ => 1
  | n + 1, z, y =>
    let zi := z.headD 0
    let yi := y.headD 0
    m2B (1 + zi + yi) (eqLFB n z.tail y.tail)

private theorem eqLF_step (n : ℕ) (z y : List FE2) :
    eqLF (n + 1) z y = (1 + z.headD 0 + y.headD 0) * eqLF n z.tail y.tail := by
  unfold eqLF
  rw [prodLF]
  have h0 : z.getD 0 0 * y.headD 0 + (1 - z.getD 0 0) * (1 - y.headD 0) = 1 + z.headD 0 + y.headD 0 := by
    have hz : z.getD 0 0 = z.headD 0 := by cases z <;> rfl
    rw [hz]
    have hsub : ∀ a b : FE2, a - b = a + b := fun a b => by
      apply FE2.toE2_injective
      rw [toE2_sub', toE2_add', sub_eq_add_neg, CharTwo.neg_eq]
    rw [hsub, hsub, eqPt_term]
  rw [h0]
  congr 1
  have htl : ∀ i, z.getD (i + 1) 0 = z.tail.getD i 0 := fun i => by cases z <;> simp
  simp only [htl]

theorem eqLFB_eq : ∀ (n : ℕ) (z y : List FE2), eqLFB n z y = eqLF n z y
  | 0, _, _ => rfl
  | n + 1, z, y => by rw [eqLFB, eqLF_step, eqLFB_eq n z.tail y.tail, m2B_mul]

/-- `psum` on `m2B`. -/
def psumB (lam : FE2) (f : ℕ → FE2) : ℕ → FE2 × FE2
  | 0 => (0, m2B lam lam)
  | n + 1 => let r := psumB lam f n; (r.1 + m2B r.2 (f n), m2B r.2 lam)

theorem psumB_eq (lam : FE2) (f : ℕ → FE2) : ∀ n, psumB lam f n = psum lam f n
  | 0 => by simp only [psumB, psum, m2B_mul]
  | n + 1 => by simp only [psumB, psum, psumB_eq lam f n, m2B_mul]

/-- `glueF` over `eqLFB`, `psumB`, `colGoFB`, `nwFHB`, `m2B`. -/
def glueFB2 (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + m2B lam (eqLFB (ko + 1) zv y) + (psumB lam (fun k => colGoFB (ko + 1) (nwFHB (kOfNat (pk k))) y) t).1

theorem glueFB2_eq : glueFB2 = glueF := by
  rw [← glueFH_eq]
  funext ko t φ zv lam pk y
  simp only [glueFB2, glueFH, eqLFB_eq, psumB_eq, colGoFB_eq, nwFHB_eq, nwFH_eq, m2B_mul]

/-- `fRound` over `fGrpB`. -/
def fRoundB (g : ℕ) : VF RndF :=
  VF.bind fReadF fun u₀ => VF.bind fReadF fun w => VF.bind fReadF fun c₀ => VF.bind fReadF fun c₁ =>
    VF.bind (fGrpB g 1) fun v => VF.pure ⟨u₀, w, c₀, c₁, v.getD 0 0, v.getD 1 0⟩

theorem fRoundB_eq : fRoundB = fRound := by
  funext g
  simp only [fRoundB, fRound, fGrpB_eq]

/-- `fRounds` over `fRoundB`. -/
def fRoundsB (g : ℕ) : ℕ → VF (List RndF)
  | 0 => VF.pure []
  | n + 1 => VF.bind (fRoundB g) fun r => VF.bind (fRoundsB g n) fun rs => VF.pure (r :: rs)

theorem fRoundsB_eq (g : ℕ) : ∀ n, fRoundsB g n = fRounds g n
  | 0 => rfl
  | n + 1 => by simp only [fRoundsB, fRounds, fRoundB_eq, fRoundsB_eq g n]

/-- `fTail` over `fGrpB`. -/
def fTailB (nh ht wd i gO ko gQ kq : ℕ) (psF : List FE2 → List ℕ)
    (valsF : ByteArray → List FE2 → List FE2 → RowsF → List FE2) : VF TailOutF :=
  VF.bind (fE2Reads nh) fun hi => VF.bind (fCommit ht wd) fun _ => VF.bind fSep fun _ =>
  VF.bind (fGrpB gO ko) fun zv => VF.bind fReadF fun y => VF.bind (fGrpB gQ (kq + 1)) fun qv =>
  VF.bind (fQuery i (psF qv)) fun r => fun π tr => some (⟨hi, zv, y, qv, valsF π hi qv r⟩, tr)

theorem fTailB_eq : fTailB = fTail := by
  funext nh ht wd i gO ko gQ kq psF valsF
  simp only [fTailB, fTail, fGrpB_eq]

/-- `fMid6519` over `fRoundsB`, `fTailB`, `valsMidF19B`, `glueFB2`. -/
def fMid6519B (gOd i ko ℓ h h' kq t c gQ wd : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsB 10 ℓ) fun rs =>
  VF.bind (fTailB ℓ h' wd i gOd ko gQ kq (posListF h c t) (valsMidF19B z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueFB2 ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF (foldsCF ℓ rs σ) o.y (o.qv.getD (kq + 1) 0) t o.c)

theorem fMid6519B_eq (gOd i ko ℓ h h' kq t c gQ wd : ℕ) (z : Bool)
    (frest frest' : (List FE2 → FE2) → FE2 → VF Bool) (hfr : frest = frest') :
    fMid6519B gOd i ko ℓ h h' kq t c gQ wd z frest = fMid6519 gOd i ko ℓ h h' kq t c gQ wd z frest' := by
  subst hfr
  funext φ σ
  simp only [fMid6519B, fMid6519, fRoundsB_eq, fTailB_eq, valsMidF19B_eq, glueFB2_eq]

/-- Direct loop for `finRowsOK19` over `foldRow19B`, `fpolyEvalFB`, `nwFHB`. -/
def finRowsLoop19 (π : ByteArray) (rsA : Array RndF) (sA hiA : Array FE2) (qv : List FE2)
    (r : RowsF) (osA : Array ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let a := kOfNat (posNF 13 9 qv k)
    decide (foldRow19B a 5 rsA false π r osA[k]? = fpolyEvalFB 7 5 sA hiA (nwFHB a)) &&
      finRowsLoop19 π rsA sA hiA qv r osA k

theorem finRowsLoop19_iff (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    ∀ n, finRowsLoop19 π rs.toArray s.toArray (s.drop 128).toArray qv r r.os.toArray n = true ↔
      ∀ k, k < n →
        foldRowF (FE2.ofK (kOfNat (posNF 13 9 qv k))) 5 rs (laneF19 false π r r.os[k]?) 0 =
          fpolyEvalF 7 5 s (nwF (kOfNat (posNF 13 9 qv k)))
  | 0 => by simp [finRowsLoop19]
  | n + 1 => by
    rw [finRowsLoop19, Bool.and_eq_true, decide_eq_true_iff, finRowsLoop19_iff π rs s qv r n]
    have hstep : (foldRow19B (kOfNat (posNF 13 9 qv n)) 5 rs.toArray false π r r.os.toArray[n]? =
        fpolyEvalFB 7 5 s.toArray (s.drop 128).toArray (nwFHB (kOfNat (posNF 13 9 qv n)))) ↔
        (foldRowF (FE2.ofK (kOfNat (posNF 13 9 qv n))) 5 rs (laneF19 false π r r.os[n]?) 0 =
        fpolyEvalF 7 5 s (nwF (kOfNat (posNF 13 9 qv n)))) := by
      have hos : r.os.toArray[n]? = r.os[n]? := by simp
      have h128 : (128 : ℕ) = 2 ^ 7 := by decide
      rw [hos, foldRow19B_eq, h128, fpolyEvalFB_eq, nwFHB_eq]
    rw [hstep]
    constructor
    · rintro ⟨hn, hlt⟩ k hk
      by_cases hkn : k < n
      · exact hlt k hkn
      · have heq : k = n := by omega
        subst heq; exact hn
    · intro h
      exact ⟨h n (by omega), fun k hk => h k (by omega)⟩

/-- `finRowsOK19` over `finRowsLoop19`. -/
def finRowsOK19B (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  finRowsLoop19 π rs.toArray s.toArray (s.drop 128).toArray qv r r.os.toArray 43

theorem finRowsOK19B_eq : finRowsOK19B = finRowsOK19 := by
  funext π rs s qv r
  apply Bool.eq_iff_iff.mpr
  unfold finRowsOK19B finRowsOK19
  rw [finRowsLoop19_iff, decide_eq_true_iff]
  exact ⟨fun h k => h k.1 k.2, fun h k hk => h ⟨k, hk⟩⟩

/-- `fSumP` over `fGrpB` and `m2B`. -/
def fSumPB (g : ℕ) (φ μ : List FE2 → FE2) : ℕ → List FE2 → FE2 → VF Bool
  | 0, τ, c => VF.pure (decide (m2B (φ τ) (μ τ) = c))
  | n + 1, τ, c => VF.bind fReadF fun c₀ => VF.bind fReadF fun c₂ => VF.bind (fGrpB g 0) fun v =>
      fSumPB g φ μ n (τ ++ [v.getD 0 0]) (roundPolyF c c₀ c₂ (v.getD 0 0))

theorem fSumPB_eq (g : ℕ) (φ μ : List FE2 → FE2) : ∀ (n : ℕ) (τ : List FE2) (c : FE2),
    fSumPB g φ μ n τ c = fSumP g φ μ n τ c
  | 0, τ, c => by simp only [fSumPB, fSumP, m2B_mul]
  | n + 1, τ, c => by simp only [fSumPB, fSumP, fGrpB_eq, fSumPB_eq g φ μ n]

/-- `fFin19` over `fRoundsB`, `fGrpB`, `finRowsOK19B`, `fSumPB`. -/
def fFin19B (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsB 10 5) fun rs => VF.bind (fE2Reads 133) fun s => VF.bind (fGrpB 12 4) fun qv =>
  VF.bind (fQuery 2 (posListF 13 9 43 qv)) fun r => fun π tr =>
    if finRowsOK19B π rs s qv r then
      fSumPB 2 (fun y => φ (alphasF 5 rs ++ y)) (mleLF 7 s) 7 [] (foldsCF 5 rs σ) π tr
    else none

theorem fFin19B_eq : fFin19B = fFin19 := by
  funext φ σ
  simp only [fFin19B, fFin19, fRoundsB_eq, fGrpB_eq, finRowsOK19B_eq, fSumPB_eq]

/-- `fWhir19` over `fMid6519B` and `fFin19B`. -/
def fWhir19B (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMid6519B 13 0 16 7 18 15 33 233 7 14 64 true
    (fMid6519B 12 1 11 5 15 13 9 80 8 13 64 false fFin19B)
    (fun y => f ((padF y).drop 7 ++ (padF y).take 7)) v

theorem fWhir19B_eq : fWhir19B = fWhir19 := by
  funext f v
  unfold fWhir19B fWhir19
  rw [fMid6519B_eq 13 0 16 7 18 15 33 233 7 14 64 true _ _
    (fMid6519B_eq 12 1 11 5 15 13 9 80 8 13 64 false fFin19B fFin19 fFin19B_eq)]

end Lvm6.H19.Fast

namespace Lvm6.H19

open Lvm Lvm6.V Lvm6.V.T24 Lvm6.V.T24N Lvm6.H19.Fast

/-- `restF` over all `m2B` / `kmulB` / `pwA` / zero-skipping fast phase twins. -/
def restFast (inst : Inst24) (tab : List FE2 → FE2) (sh : Lvm6.Shape) (x : Lvm6.Hdr) (c0 : FClaim) : VF Bool :=
  VF.bind (fTreePh24B sh x) fun t =>
  VF.bind (spFB sh) fun s =>
  VF.bind (tyFB sh (inst x).1 (inst x).2.1 (inst x).2.2 tab) fun cs =>
  VF.guard (decide ([t.1, s.1].length + (c0 :: (t.2 ++ (s.2 ++ cs))).length ≤ sh.J₀))
    (VF.bind (fRingPhase24B sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ cs)))) fun cl => fWhir19B cl.f cl.v)

theorem restFast_eq : restFast = restF := by
  funext inst tab sh x c0
  simp only [restFast, restF, fTreePh24B_eq, spFB_eq, tyFB_eq, fRingPhase24B_eq, fWhir19B_eq]

/-- Fast verifier decision twin of `Lvm6.H19.finish`. -/
def finishFast (inst : Inst24) (tab : List FE2 → FE2) (sh : Lvm6.Shape) (π : ByteArray) (acc : List NV) : Bool :=
  match (VF.bind (fCommit6Fast sh) fun c0 => restFast inst tab sh (hdrView sh (V.hdrBytes sh π)) c0) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem finishFast_eq : finishFast = finish := by
  funext inst tab sh π acc
  simp only [finishFast, finish, fCommit6Fast_eq, restFast_eq]
  rfl

#print axioms finishFast_eq

end Lvm6.H19
