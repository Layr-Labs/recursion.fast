-- New for every H(0) (Δ4): the H(0) tree layers on `m2B` and the fast decision `FBH` with them (beside `Lvm6VM2K`,
-- `Lvm6VM2F`).
import Lvm6VM2F
import Lvm6VTwLH
import Lvm6SpH

/-!
# MUL2 for the H(0) tree

* `laneFormsCB`, `WRep.lanesB`, `hLaneWB`, `fLayerTailHB`, **`fLayerHB`**, `fLayersHB`, **`fTreeLayersHB`**, each
  with `_eq` (its `Lvm6VTwLH` original);
* the chain to the decision, each the leader's (`Lvm6VM2K`, `Lvm6VM2F`) with `fLayersB` replaced by `fLayersHB`:
  `fKHead6HB`, `fTreeProgHB`, `fTreeProgS6HB`, `fTreePhHB`, `fRest6HB`, `fProg6HB`, **`FBH`**. They differ from the
  leader's only there (the tree end reads the H(0) layers' `.tro` weights as it reads the leader's), and in
  `fRest6HB`'s sponge phase, `fSpongePhaseHB` (`Lvm6SpH`: the H(0) trace's continuation rows).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm6.H
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)

/-! ## Kernels -/

/-- `laneFormsOf` on `m2B`-free sums (only additions; the column sums). -/
def laneFormsCB (corr : ℕ → FE2) (ℓ : Array FE2) : Array FE2 :=
  laneFormsOf ((Array.range 25).map fun l => m2B (ℓ.getD (Lvm.keccakPi l) 0) (corr (rhoA.getD l 0)))
    ((Array.range 25).map fun l => m2B (ℓ.getD (Lvm.keccakPi l) 0) (corr ((rhoA.getD l 0 + 1) % 64)))

theorem laneFormsCB_eq : laneFormsCB = laneFormsC := by
  funext corr ℓ
  simp only [laneFormsCB, laneFormsC, m2B_mul]

/-- `laneRead` on `m2B`. -/
def laneReadB (eqZ : Array FE2) (w : List FE2) : Array FE2 :=
  let w := w.toArray
  (Array.range 25).map fun l => sumF ((List.range 64).map fun z => m2B (eqZ.getD z 0) (w.getD (64 * l + z) 0))

theorem laneReadB_eq : laneReadB = laneRead := by
  funext eqZ w
  simp only [laneReadB, laneRead, m2B_mul, array_getD_toArrayF]

/-- `WRep.lanes` on the kernels. -/
def WRep.lanesB : WRep → List FE2 → Array FE2 → Array FE2
  | .mat w, _, eqZ => laneReadB eqZ w.toList
  | .tro pA _ ℓ _ _, q, _ => laneFormsCB (corrAFB (corrTabF q pA)) ℓ

theorem WRep.lanesB_eq : WRep.lanesB = WRep.lanes := by
  funext W q eqZ
  cases W <;> simp only [WRep.lanesB, WRep.lanes, laneReadB_eq, laneFormsCB_eq, corrAFB_eq]

/-- `slotA` on `m2B`. -/
def slotAB (eL : Array FE2) (beta : FE2) (S : ℕ) : FE2 :=
  m2B (if S < 8 then beta else m2B beta beta) (eL.getD (S % 8) 0)

/-- `slotB` on `m2B`. -/
def slotBB (eL : Array FE2) (m0 m1 : FE2) (S : ℕ) : FE2 := m2B (if S < 8 then m0 else m1) (eL.getD (S % 8) 0)

/-- `hLaneW` on `m2B`. -/
def hLaneWB (W eL : Array FE2) (m0 m1 beta kappa : FE2) : Array FE2 :=
  let lam := m2B (m2B m1 (eL.getD 7 0)) kappa
  (Array.range 25).map fun L =>
    let r := L / 5
    let x := L % 5
    let w (i : ℕ) : FE2 := W.getD (5 * r + i % 5) 0
    let a (h : ℕ) : FE2 := slotAB eL beta (5 * h + r)
    let b (h : ℕ) : FE2 := slotBB eL m0 m1 (5 * h + r)
    m2B lam (w x + w (x + 3)) +
      if x = 0 then a 0 + m2B (b 2) (w 3)
      else if x = 1 then m2B (b 0) (w 4) + m2B (b 1) (w 0)
      else if x = 2 then a 1
      else if x = 3 then m2B (b 1) (w 1) + m2B (b 2) (w 2)
      else a 2

theorem hLaneWB_eq : hLaneWB = hLaneW := by
  funext W eL m0 m1 beta kappa
  simp only [hLaneWB, hLaneW, slotAB, slotA, slotBB, slotB, m2B_mul]

/-! ## The H(0) layers -/

/-- `fLayerTailH` on the kernels. -/
def fLayerTailHB (c : LClaim) (s : FE2) (point pHi : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 2) fun m =>
  VF.bind (fE2Sample gC2) fun beta =>
  let q := z6 pHi
  let A := eqKernelAFB q
  let eL := eqKernelAFB lv.1
  VF.pure ⟨lv.2 + m2B beta (m.getD 0 0 + m2B beta (m.getD 1 0 + eL.getD 7 0)), instWeightsF s, point,
    .tro q A (hLaneWB (c.W.lanesB q A) eL (m.getD 0 0) (m.getD 1 0) beta (sumF (instWeightsF s))) (z6_length _)
      (eqKernelAFB_eq _)⟩

theorem fLayerTailHB_eq : fLayerTailHB = fLayerTailH := by
  funext c s point pHi lv
  simp only [fLayerTailHB, fLayerTailH, WRep.lanesB_eq, eqKernelAFB_eq, hLaneWB_eq, m2B_mul]

/-- `fLayerH` over `fLayerTailHB` (zero-midstate `16:1` RMFE `D = 24, S = 1`, `Shape.tape`). -/
def fLayerHB (κ step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      m2B (iotaG Shape.tape κ step c.point c.W.rc) (sumF c.mu) = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalFB product s)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate 6 none)) fun zv =>
  VF.bind (fSumcheckB gC2 zv.2 3 (List.replicate 3 none)) fun lv =>
  fLayerTailHB c s vp.2 zv.1 lv

theorem fLayerHB_eq : fLayerHB = fLayerH := by
  funext κ step c
  simp only [fLayerHB, fLayerH, fLayerTailHB_eq, polyEvalFB_eq, fSumcheckB_eq, m2B_mul]

/-- `fLayersH` over `fLayerHB`. -/
def fLayersHB (κ : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerHB κ step c) fun c' => fLayersHB κ steps c'

theorem fLayersHB_eq (κ : ℕ) : ∀ (steps : List ℕ) (c : LClaim), fLayersHB κ steps c = fLayersH κ steps c
  | [], _ => rfl
  | step :: steps, c => by simp only [fLayersHB, fLayersH, fLayerHB_eq, fLayersHB_eq κ steps]

/-- `fTreeLayersH` over `fLayerKB`, `fLayersHB`. -/
def fTreeLayersHB (κ : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fLayerKB κ 0 c) fun c0 => fLayersHB κ (List.range' 1 23) c0

theorem fTreeLayersHB_eq : fTreeLayersHB = fTreeLayersH := by
  funext κ c
  simp only [fTreeLayersHB, fTreeLayersH, fLayerKB_eq, fLayersHB_eq]

/-! ## The chain to the decision -/

/-- `fKHead6B` with the H(0) layers (`fTreeLayersHB`). -/
def fKHead6HB (κ : ℕ) (inst output : List FE2) : VF TreeHeadOutF :=
  VF.bind (fGPoint Lvm6.K.gSeg 4) fun lanes =>
  VF.bind (fTreeLayersHB κ (fFirstB inst (lanes.take 2 ++ [0, 0, 0]) output)) fun claim =>
  VF.pure ⟨lanes, claim⟩

/-- `fTreeProgB` over `fKHead6HB`. -/
def fTreeProgHB (κ : ℕ) : VF TreeOutF :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint Lvm6.K.gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample Lvm6.K.gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fKHead6HB κ (u :: ρ) (oLowF u dd ++ o')) fun hd =>
  VF.bind (fTreeEnd6B κ (toKFB hd.claim)) fun en =>
  VF.pure ⟨δ, ρ, dd, u, oLowF u dd ++ o', hd, en⟩

/-- `fTreeProgS6B` over `fTreeProgHB`. -/
def fTreeProgS6HB (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VF TreeSF :=
  if Lvm6.K.TreeShapeOK sh ∧ sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25 then
    VF.bind (fTreeProgHB (sh.logN + 1)) fun out => VF.pure (toSF (sh.logN + 1) x.h out)
  else fun _ _ => none

/-- `fTreePhB` over `fTreeProgS6HB`. -/
def fTreePhHB (sh : Lvm6.Shape) (x : Hdr) : VF PhF := VF.bind (fTreeProgS6HB sh x) fun t => VF.pure (treePhFB t)

/-- `fRest6B` over `fTreePhHB`. -/
def fRest6HB (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) (c0 : FClaim) :
    VF Bool :=
  VF.bind (fTreePhHB sh x) fun t =>
  VF.bind (fSpongePhaseHB sh) fun s =>
  VF.bind (fTypedPhase6XB sh (inst x) ev) fun ty =>
  VF.guard (decide ([t.1, s.1].length + (c0 :: (t.2 ++ (s.2 ++ ty))).length ≤ sh.J₀))
    (VF.bind (fRingPhase6B sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty)))) fun cl => fWhirB cl.f cl.v)

/-- `fProg6B` over `fRest6HB`. -/
def fProg6HB (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) : VF Bool :=
  VF.bind (fCommit6B sh) fun c0 => fRest6HB inst ev sh x c0

/-- **The H(0) fast decision**: `FB` with the H(0) tree layers. -/
def FBH (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (π : ByteArray) (acc : List NV) : Bool :=
  match fProg6HB inst ev sh (hdrView sh (hdrBytes sh π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

end Lvm6.V
