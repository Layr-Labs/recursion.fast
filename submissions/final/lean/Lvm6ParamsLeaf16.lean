-- Pure-Leaf_16 (`P17L`, version `0x04`): frozen parameters, shape, schedule, and `Q_link` static checks.
-- Two-level WHIR (`M = 21`, `lanes = 64`, `fold = [6, 6]`, `ht = [21, 19]`, `lv = [2, 2]`, `q = [38, 24]`,
-- `tail = 9`, `finalLen = 518`), zero-midstate `16:1` RMFE tree (`D = 24, S = 1`), no sponge/typed/bus,
-- 1 ring switch (`D 16`, `gRing = 12`, `J₀ = 16`, `RSN = 2`), canonical row-major `VS6M magicLeaf`.
import Lvm6FormatP17
import Lvm6QLink
import Lvm6QFast
import Lvm6QDriveV

set_option autoImplicit false

namespace Lvm6.ParamsLeaf16

open Lvm6.Params17 (jl bigM qE roundN roundD roundA sixSum admissibleFast foldRoundOK admits foldBudget
  levelRoundsOK listOf queryMsgOK queryOK)

def stackLog : ℕ := 21
def rate0 : ℕ := 6
def residualLog : ℕ := 9
def leaf0Lanes : ℕ := 64
def stackedClaims : ℕ := 16
def ringSwitchNumerator : ℕ := 2
def maxList0 : ℕ := 166

def levels : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(15, 6, 6, 271553,
      [(16, 10524, 266761), (16, 10532, 266761), (16, 10540, 266761),
       (16, 10548, 266761), (16, 10556, 266761), (16, 10564, 266761)]),
   (9, 10, 6, 19788,
      [(3, 1158, 17603), (3, 1159, 17603), (3, 1161, 17603),
       (3, 1162, 17603), (3, 1164, 17603), (3, 1165, 17603)])]

def queries : List ℕ := [38, 24]
def logCaps : List ℕ := [2, 2]
def foldGrind : List ℕ := [9, 9]
def oodGrind : List ℕ := [17, 16]
def queryGrind : List ℕ := [19, 18]
def batchGrind : ℕ := 12
def qV : ℕ := 16384
def qS : ℕ := 1976

def listOK (first : Bool) (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (gOod : ℕ) : Bool :=
  let κ := lv.1; let R := lv.2.1; let k := lv.2.2.1; let A0 := lv.2.2.2.1 - k
  let n := roundN κ R; let d := roundD κ k; let ℓ := jl n A0 d
  decide (n * d < A0 * A0) && admits (ℓ * (ℓ - 1) / 2 * (κ + k)) gOod &&
    (!first || (decide (ℓ ≤ maxList0) && admits ((stackedClaims + ringSwitchNumerator - 1) * ℓ) batchGrind))

def shapeOK : Bool :=
  match levels with
  | [l0, l1] =>
    decide (l0.1 + l0.2.2.1 = stackLog) && decide (l0.2.1 = rate0) && decide (l0.2.2.1 = 6) &&
      decide (l1.2.2.1 = 6) && decide (l0.1 = l1.1 + l1.2.2.1) &&
      decide (l1.1 = residualLog) && decide (residualLog ≤ 9)
  | _ => false

def whirOK : Bool :=
  shapeOK && levels.length == queries.length && levels.length == foldGrind.length &&
    levels.length == oodGrind.length && levels.length == queryGrind.length &&
    (List.range levels.length).all fun i ↦
      let lv := levels.getD i (0, 0, 0, 0, [])
      let ℓ' := if i + 1 < levels.length then listOf (levels.getD (i + 1) (0, 0, 0, 0, [])) else 0
      levelRoundsOK lv (foldGrind.getD i 0) && listOK (i == 0) lv (oodGrind.getD i 0) &&
        queryOK lv (queries.getD i 0) ℓ' (queryGrind.getD i 0)

theorem whir_ok : whirOK = true := by decide +kernel

theorem qV_ok : qV ≤ 2 ^ 16 ∧ qS * 3 / 2 ≤ qV := by decide

end Lvm6.ParamsLeaf16

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-- Magic bytes of Pure-Leaf_16 (version `0x04`). -/
def magicLeaf : List UInt8 := [0x53, 0x6C, 0x76, 0x6D, 0x36, 0x00, 0x00, 0x04]

/-- Empty sub-schedules of Pure-Leaf_16 (no sponge, typed, or mini-bus). -/
def subTLeaf : SubT := ⟨[], [], [], []⟩

/-- **The Pure-Leaf_16 shape** (`M = 21`, `lanes = 64`, 2-level WHIR `ht = [21, 19]`, `lv = [2, 2]`,
`q = [38, 24]`, `fold = [6, 6]`, `tail = 9`, `finalLen = 518`, 1 ring switch `D 16`). -/
def P17L : Shape where
  logN := 17
  κ := 18
  κs := 12
  M := 21
  lanes := 64
  phiVars := 43
  layers := 24
  prodLen := 47
  posRounds := 11
  levels := [⟨21, 2, 512, 38, 6, 9, 17, 19⟩, ⟨19, 2, 1024, 24, 6, 9, 16, 18⟩]
  finalLen := 518
  tail := 9
  gRing := 12
  J₀ := 16
  L₀ := 99
  gr := grinds18
  subT := subTLeaf
  qS := 1976
  piLen := 140624
  spMulti := false
  treeTape := true

/-- Single-ring-switch section of Pure-Leaf_16 (`16` ring coords + `λ₀`). -/
def ringPartL (sh : Shape) : List Item := [.B, .G sh.gRing, .D 16]

/-- Schedule of Pure-Leaf_16: §6.1 commit, §6.2 tree, §6.5 single ring switch, §6.6 two-level WHIR. -/
def sched6L (sh : Shape) : List Item :=
  sh.commitPart ++ sh.treePart ++ ringPartL sh ++ sh.openPart

/-- V1 shape of Pure-Leaf_16. -/
def toVL (sh : Shape) : V.VShape := ⟨2 ^ sh.logN, sh.phiVars, sh.levs, sched6L sh⟩

def qSOfL (sh : Shape) : ℕ := 2 + V.queriesOf sh.levs (sched6L sh)
def bodyLenL (sh : Shape) : ℕ := V.bytesOf sh.levs (sched6L sh)
def piLenOfL (sh : Shape) : ℕ := hdrLen sh + bodyLenL sh
def fsLenOKL (sh : Shape) : Bool := V.fsLenOK sh.levs (sched6L sh)

theorem qS_P17L : qSOfL P17L = P17L.qS := by decide +kernel
theorem piLen_P17L : piLenOfL P17L = P17L.piLen := by decide +kernel
theorem fsLenOK_P17L : fsLenOKL P17L = true := by decide +kernel
theorem shapeOK_P17L : shapeOK P17L = true := by decide +kernel
theorem seedLen_P17L : seedLen P17L = 856 ∧ hdrLen P17L = 824 := by decide
theorem levs_P17L : P17L.levs = [⟨21, 2, 64, 64, 38⟩, ⟨19, 2, 128, 128, 24⟩] := by decide

/-- Zero `(ht, wd)` collision between `P17L` and `P17`. -/
theorem caps_agree_P17L :
    P17L.levs.all (fun l => (V.levOf P17.levs l.ht l.wd).all fun m => m.lv == l.lv && m.oc == l.oc) = true := by
  decide +kernel

theorem P17L_params :
    P17L.M = ParamsLeaf16.stackLog ∧ P17L.lanes = ParamsLeaf16.leaf0Lanes ∧ P17L.tail = ParamsLeaf16.residualLog ∧
    P17L.gRing = ParamsLeaf16.batchGrind ∧ P17L.J₀ = ParamsLeaf16.stackedClaims ∧
    P17L.L₀ = Params17.listOf (ParamsLeaf16.levels.getD 0 (0, 0, 0, 0, [])) ∧
    P17L.levels.map (fun l => (l.ht, l.fold)) =
      ParamsLeaf16.levels.map (fun l => (l.1 + l.2.1, l.2.2.1)) ∧
    P17L.levels.map (·.nOpen) = ParamsLeaf16.queries ∧ P17L.levels.map (·.lv) = ParamsLeaf16.logCaps ∧
    P17L.levels.map (·.gFold) = ParamsLeaf16.foldGrind ∧ P17L.levels.map (·.gOod) = ParamsLeaf16.oodGrind ∧
    P17L.levels.map (·.gQuery) = ParamsLeaf16.queryGrind := by
  decide +kernel

/-- The openings of `P17L`'s canonical plan. -/
def opensTabP17L : List Q.Open6Q :=
  [⟨758, 38, 512, 19, 21, 750, 6, 2, 32⟩,
   ⟨1535, 24, 1024, 17, 19, 1531, 6, 734, 32⟩]

end Lvm6

namespace Lvm6.Q

open Lvm.QLink

/-- Items of Pure-Leaf_16's schedule as CA items. -/
def itsOfL (sh : Lvm6.Shape) : List It := (Lvm6.sched6L sh).flatMap (itOfs (lvOf sh))

/-- Plan of Pure-Leaf_16's schedule (`q₀`, seed `a₀ ‖ HDR`, then items). -/
def planOfL (sh : Lvm6.Shape) : List PE6 :=
  ⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen sh⟩ :: (walk (lvOf sh) w06 (itsOfL sh)).1

/-- The canonical plan of `P17L` (`1,976` entries). -/
def PL : List PE6 := planOfL Lvm6.P17L

/-- The openings of `P17L`'s plan. -/
def opensP17L : List Open6Q := opens6 (lvOf Lvm6.P17L) (itsOfL Lvm6.P17L)

theorem opensP17L_eq : opensP17L = Lvm6.opensTabP17L := by decide +kernel

theorem streamOkP17L : streamOkL6 PL = true := by
  rw [PL, streamOkL6_eq_F]
  decide +kernel

theorem opensOKP17L : opensOK PL opensP17L = true := by
  rw [PL, opensP17L_eq, opensOK_eq_F]
  decide +kernel

theorem qOkSP17L : qOkS6 PL opensP17L 16 6 10 = true := by
  rw [PL, opensP17L_eq, qOkS6_eq_F]
  decide +kernel

theorem qOkP17L (lay : Layout6) (hm : 16 ≤ lay.m) (hK : 6 ≤ lay.K) (haQ : 10 ≤ lay.aQ) :
    qOk6 PL opensP17L lay = true :=
  qOk6_of_S streamOkP17L (qOkS6_mono qOkSP17L hm hK haQ)

theorem cdConsts_P17L :
    Lvm6.P17L.phiVars = 43 ∧ Lvm6.hdrLen Lvm6.P17L = 824 ∧ (PL.getD 0 default).len = 7 ∧
      (PL.getD 1 default).len = 856 ∧ 2 ≤ PL.length ∧
      hashedLen6 PL = 280888 ∧ Lvm.KSponge.nBlk (hashedLen6 PL) = 2066 ∧
      17 * Lvm.KSponge.nBlk (hashedLen6 PL) ≤ 35 * 2 ^ 10 ∧ 35 * 2 ^ 10 + 597 ≤ 2 ^ 16 := by
  decide +kernel

/-- Static simulation facts for `sched6L sh`. -/
def simOKL (sh : Lvm6.Shape) : Bool :=
  walkOK (lvOf sh) (itsOfL sh) &&
    sOK (lvOf sh) sh.levels.length (w06, none) (Lvm6.sched6L sh) &&
    levOK sh &&
    (planOfL sh).all fun e => decide (e.len ≤ RecursionFast.queryCap)

theorem simOK_P17L : simOKL Lvm6.P17L = true := by
  decide +kernel

end Lvm6.Q
