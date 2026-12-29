import CompactFront
import UnifiedFrontFast

namespace Packed674.Unified.Terminal.Grid.Compact
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Placement Lvm6.Ring Lvm.Typed
open LeanVM.Parameters LeanVM.Protocol.Compile Finset
open Packed674.Compact.Matrix Packed674.Halving
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

/-- Executable reference for the value that a compiled sparse cache must return. -/
def coefficient (es : List EntT) (γ : FE2) (pt : List FE2) : FE2 :=
  es.foldr (fun e acc =>
    let g := if e.o = 0 then 1 else if e.o = 1 then γ else γ*γ
    g * (e.c * eqAtF pt (e.x + 2^xVars * e.y)) + acc) 0

def CoefficientOk (es : List EntT) (ev : FE2 → List FE2 → FE2) : Prop :=
  ∀ γ rx ry, (ev γ (rx ++ ry)).toE2 =
    PhB.wireMES es xVars γ.toE2 (rx.map FE2.toE2) (ry.map FE2.toE2)

theorem coefficient_ok (es : List EntT) : CoefficientOk es (coefficient es) := by
  intro γ rx ry
  induction es with
  | nil => simp [coefficient,PhB.wireMES]
  | cons e es ih =>
    unfold coefficient PhB.wireMES at *
    rw [List.foldr_cons,List.map_cons,List.sum_cons,toE2_add',ih]
    simp only [toE2_mul',toE2_eqAtF,List.map_append,PhB.cE,Ty.kE]
    split_ifs <;> simp [sq]

def wireF (ev : FE2 → List FE2 → FE2) : VF Wire.FastResult :=
  VF.bind fZero fun z =>
  VF.bind (fWireSumQ2B z.2) fun w =>
  VF.pure ⟨w.2.1.1,w.2.2,ev w.1 (z.1 ++ w.2.1.1),w.2.1.2⟩

theorem wire_twin {es : List EntT} {ev : FE2 → List FE2 → FE2} (ok : CoefficientOk es ev) :
    TwinF Wire.FastResult.decode (Wire.phaseOn es) (wireF ev) := by
  unfold Wire.phaseOn wireF
  refine tw_bind tw_zero fun z => ?_
  refine twP_bind (tw_wireSumQ2B z.2 _ rfl) fun w _ => ?_
  refine tw_pure ?_
  simp only [Wire.FastResult.decode,woD,scD,l2D,ok _ _ _]

variable (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)

def incomingF := adjusted false sp.1 + μ * adjusted true sp.2 + (μ*μ)*o.wEval

def weightF (k : Fin 32) (pt : List FE2) :=
  physicalF false sp.1 k pt + invFrobFE2 k.val μ * physicalF true sp.2 k pt +
    invFrobFE2 k.val (μ*μ) * planeF o.ry k pt

def combineF (x : Hdr) (a : State FE2) : FClaim :=
  let ty := scalarF x o
  ⟨fun pt => (∑ k, a.weights k * weightF sp o μ k pt) + ty.f pt,
   a.target + ty.v⟩

theorem combine_decode (x : Hdr) (a : State FE2) :
    (combineF sp o μ x a).dec =
      combine (sp.1.dec,sp.2.dec) o.decode μ.toE2 x (Packed674.Compact.Batch.decode a) := by
  rw [combine,← scalarF_dec]
  apply Prod.ext
  · funext pt
    simp only [combineF,FClaim.dec,toE2_add',Packed674.Compact.Batch.decode]
    rw [← coe_tE,map_sum]
    refine congrArg (· + _) (sum_congr rfl fun k _ => ?_)
    simp only [coe_tE,weightF,weight,Wire.FastResult.decode,toE2_add',toE2_mul',physicalF_dec,
      toE2_invFrobFE2,planeF_dec]
  · exact toE2_add' _ _

def finishF (x : Hdr) : VF FClaim :=
  VF.bind (fE2Sample 2) fun r =>
  VF.bind (Packed674.Compact.Batch.verify (incomingF sp o r)) fun a =>
  VF.pure (combineF sp o r x a)

theorem finish_twin (x : Hdr) :
    TwinF FClaim.dec (finish (sp.1.dec,sp.2.dec) o.decode x) (finishF sp o x) := by
  unfold finish finishF
  refine tw_bind (tw_e2Sample 2) fun r => ?_
  have eq : (incomingF sp o r).toE2 = incoming (sp.1.dec,sp.2.dec) o.decode r.toE2 := by
    simp only [incomingF,incoming,Wire.FastResult.decode,toE2_add',toE2_mul',adjusted_dec]
  rw [← eq]
  exact tw_bind (Packed674.Compact.Batch.verify_twin _) fun a => tw_pure (combine_decode sp o r x a)

def fast (ev : FE2 → List FE2 → FE2) (ev0 ev1 : List FE2 → FE2) (x : Hdr) : VF FClaim :=
  VF.bind fSpongeBodyB fun sp =>
  VF.bind (wireF ev) fun o =>
  VF.bind (fAccProgBoth ev0 ev1 (x.accIn.1.map FE2.ofE2,FE2.ofE2 x.accIn.2)) fun _ =>
  finishF sp o x

theorem fast_twin {ly : Lay} {ev : FE2 → List FE2 → FE2} {ev0 ev1 : List FE2 → FE2}
    (cols : Columns) (x : Hdr)
    (ok : CoefficientOk (substitute cols (Ty.entsE program ly)) ev)
    (h0 : PhiOk ev0 (iBdep x).Ti0.Q (iBdep x).Ti0.lay)
    (h1 : PhiOk ev1 (iBdep x).Ti1.Q (iBdep x).Ti1.lay) :
    TwinF FClaim.dec (front cols ly x) (fast ev ev0 ev1 x) := by
  unfold front fast
  refine tw_bind tw_spongeBodyB fun sp => tw_bind (wire_twin ok) fun o => ?_
  have h := tw_accProgBoth h0 h1 (x.accIn.1.map FE2.ofE2,FE2.ofE2 x.accIn.2)
  dsimp only at h
  rw [map_toE2_ofE2,FE2.toE2_ofE2,Prod.mk.eta] at h
  exact tw_bind h fun _ => finish_twin sp o x

end Packed674.Unified.Terminal.Grid.Compact
