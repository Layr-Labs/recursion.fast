import SparsePack017
import SparsePack016
import UnifiedFrontFast
import UnifiedPadOpt
import UnifiedInputOpt

section ScopeUnifiedContraction
namespace Packed674.Unified.Terminal.Placement
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

abbrev InputFn := List FE2 → List FE2 → Nat → FE2

def InputOk (f : InputFn) := ∀ r p l, l < 25 → f r p l = laneSum false r p l

def laneFn (f : InputFn) (top : Bool) (r p : List FE2) : Nat → FE2 :=
  let low := lowPair id 9 r p
  let tail := repeated r
  let a := r.drop 9
  let b := p.drop 9
  let state := fun l =>
    low * sumRangeFE2 5 (fun j => eqAtFB a j * eqAtFB b (j+5*l)) +
      tail * eqAtFB p (l*rows+2559)
  if top then state else fun l => if l < 25 then f r p l else state (l-25)

theorem laneFn_eq {f : InputFn} (hf : InputOk f) (top : Bool) (r p : List FE2)
    (l : Nat) (h : 7 ≤ r.length) : laneFn f top r p l = laneSum top r p l := by
  cases top
  · by_cases hl : l < 25
    · simpa only [laneFn, Bool.false_eq_true, ↓reduceIte, ite_eq_left hl] using hf r p l hl
    change (if l < 25 then f r p l else stateLane r p (l-25)) = _
    rw [ite_eq_right hl, stateLane_eq _ _ _ h]
    refine sum_congr rfl fun x hx => ?_
    have hlt : x < 4096 := by have := mem_range.mp hx; omega
    simp only [readAt, Bool.false_eq_true, ↓reduceIte, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ (by decide : 0 < 4096),
      Nat.div_eq_of_lt hlt, zero_add, ite_eq_right hl, Read.linear]
  · change stateLane r p l = _
    rw [stateLane_eq _ _ _ h]
    refine sum_congr rfl fun x hx => ?_
    have hlt : x < 4096 := by have := mem_range.mp hx; omega
    simp only [readAt, ↓reduceIte, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
      Nat.add_mul_div_left _ _ (by decide : 0 < 4096), Nat.div_eq_of_lt hlt, zero_add, Read.linear]

def physicalOpt (f : InputFn) (top : Bool) (claim : KClaimF) (k : Fin 32) : List FE2 → FE2 :=
  if claim.point.length = 15 then
    let r := coeffRow claim k
    let col := coeffCol claim k
    fun p =>
      let eval := laneFn f top r ((p.take 21).drop 1)
      sumRangeFE2 150 fun l => laneScale col p l * eval l
  else physicalF top claim k

theorem physicalOpt_eq {f : InputFn} (hf : InputOk f) (top : Bool) (claim : KClaimF) (k : Fin 32) :
    physicalOpt f top claim k = physicalF top claim k := by
  funext p
  unfold physicalOpt
  split
  next hc =>
    have h := coeffRow_length claim k hc
    rw [contract_eq top claim k p _ _ (coeffCol_zero claim k) (coefficient_eq claim k hc)]
    dsimp only
    rw [sumRangeFE2_eq, contracted]
    exact sum_congr rfl fun l _ => congrArg (_ * ·) (laneFn_eq hf top _ _ l (by omega))
  · rfl

end Packed674.Unified.Terminal.Placement
end ScopeUnifiedContraction

section ScopeUnifiedOptimized
namespace Packed674.Unified.Terminal.Grid
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Placement Lvm6.Ring
open LeanVM.Parameters LeanVM.Protocol.Compile Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

def adjustedOpt (top : Bool) (c : KClaimF) := c.value - paddingOpt top c

def bundleOpt (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (ts : List FE2) : FrobBundleF32 :=
  let tK : Fin 32 → FE2 := fun k =>
    if k.1 = 0 then
      adjustedOpt false sp.1 + μ * adjustedOpt true sp.2 + (μ * μ) * o.wEval +
        ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
    else ts.getD (k.1 - 1) 0
  ⟨fun k =>
    let bot := physicalOpt inputOpt false sp.1 k
    let top := physicalOpt inputOpt true sp.2 k
    let a := invFrobFE2 k.1 μ
    let b := invFrobFE2 k.1 (μ * μ)
    ⟨fun pt => bot pt + a * top pt + b * planeOpt o.ry k pt, tK k⟩⟩

theorem bundleOpt_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (ts : List FE2) :
    bundleOpt sp o μ ts = bundleF sp o μ ts := by
  simp only [bundleOpt, bundleF, adjustedOpt, adjusted, paddingOpt_eq,
    physicalOpt_eq inputOpt_eq, planeOpt_eq]

def endOpt (sp : KClaimF × KClaimF) (o : Wire.FastResult) : VF FrobBundleF32 :=
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.pure (bundleOpt sp o μ ts)

def fastOpt (ev ev0 ev1 : List FE2 → FE2) (x : Hdr) : VF FClaim :=
  VF.bind fSpongeBodyB fun sp =>
  VF.bind (Wire.fast ev) fun o =>
  VF.bind (fAccProgBoth ev0 ev1 (x.accIn.1.map FE2.ofE2, FE2.ofE2 x.accIn.2)) fun _ =>
  VF.bind (endOpt sp o) fun fb =>
  fRingPhaseB P17B fb [scalarOpt x o]

theorem fastOpt_eq (ev ev0 ev1 : List FE2 → FE2) (x : Hdr) :
    fastOpt ev ev0 ev1 x = fast ev ev0 ev1 x := by
  simp only [fastOpt, fast, endOpt, endF, bundleOpt_eq, scalarOpt_eq]

end Packed674.Unified.Terminal.Grid
end ScopeUnifiedOptimized
