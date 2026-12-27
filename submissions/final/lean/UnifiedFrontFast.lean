import SparsePack016
import Lvm6VBRing

namespace Packed674.Unified.Terminal.Grid
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Placement Lvm6.Ring
open LeanVM.Parameters LeanVM.Protocol.Compile Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

def adjusted (top : Bool) (c : KClaimF) := c.value - paddingF top c

theorem adjusted_dec (top : Bool) (c : KClaimF) :
    (adjusted top c).toE2 = Batch.target top c.dec := by
  rw [adjusted, toE2_sub', paddingF_dec]
  rfl

def bundleF (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (ts : List FE2) : FrobBundleF32 :=
  let tK : Fin 32 → FE2 := fun k =>
    if k.1 = 0 then
      adjusted false sp.1 + μ * adjusted true sp.2 + (μ * μ) * o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
    else
      ts.getD (k.1 - 1) 0
  ⟨fun k => ⟨fun pt =>
    physicalF false sp.1 k pt + invFrobFE2 k.1 μ * physicalF true sp.2 k pt +
      invFrobFE2 k.1 (μ * μ) * planeF o.ry k pt, tK k⟩⟩

theorem bundleF_dec (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (ts : List FE2) :
    (bundleF sp o μ ts).dec = Batch.frobBundleOf (sp.1.dec, sp.2.dec) o.decode.eval (FE2.toE2 μ) (ts.map FE2.toE2) := by
  unfold FrobBundleF32.dec bundleF Batch.frobBundleOf
  apply congrArg FrobBundle32.mk
  funext k
  refine Prod.ext (funext fun x => ?_) ?_
  · simp only [FClaim.dec, toE2_add', toE2_mul', physicalF_dec, Wire.FastResult.decode,
      toE2_invFrobFE2, planeF_dec]
  · simp only [FClaim.dec]
    split_ifs
    · rw [toE2_add', toE2_add', toE2_add', toE2_mul', toE2_mul', toE2_mul', adjusted_dec, adjusted_dec, ← coe_tE, map_sum]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
      rw [coe_tE, toE2_frobFE2, toE2_getD]
    · exact toE2_getD ts (k.1 - 1)

/-- **Fast `Batch.frobEndB`** (`G(2) E(31)`). -/
def endF (sp : KClaimF × KClaimF) (o : Wire.FastResult) : VF FrobBundleF32 :=
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.pure (bundleF sp o μ ts)

theorem end_twin (sp : KClaimF × KClaimF) (o : Wire.FastResult) :
    TwinF FrobBundleF32.dec (Batch.frobEndB (sp.1.dec, sp.2.dec) o.decode.eval) (endF sp o) := by
  unfold Batch.frobEndB endF
  exact tw_bind (tw_e2Sample 2) fun μ =>
    tw_bind (tw_e2Reads 31) fun ts =>
      tw_pure (bundleF_dec sp o μ ts)

def fast (ev ev0 ev1 : List FE2 → FE2) (x : Hdr) : VF FClaim :=
  VF.bind fSpongeBodyB fun sp =>
  VF.bind (Wire.fast ev) fun o =>
  VF.bind (fAccProgBoth ev0 ev1 (x.accIn.1.map FE2.ofE2, FE2.ofE2 x.accIn.2)) fun _ =>
  VF.bind (endF sp o) fun fb =>
  fRingPhaseB P17B fb [scalarF x o]

theorem fast_twin {ly : Lvm.Typed.Lay} {ev ev0 ev1 : List FE2 → FE2} (x : Hdr)
    (ok : PhiOk ev program ly)
    (h0 : PhiOk ev0 (iBdep x).Ti0.Q (iBdep x).Ti0.lay)
    (h1 : PhiOk ev1 (iBdep x).Ti1.Q (iBdep x).Ti1.lay) :
    TwinF FClaim.dec (front ly x) (fast ev ev0 ev1 x) := by
  unfold front fast
  refine tw_bind tw_spongeBodyB fun sp => tw_bind (Wire.twin ok) fun o => ?_
  have h := tw_accProgBoth h0 h1 (x.accIn.1.map FE2.ofE2, FE2.ofE2 x.accIn.2)
  dsimp only at h
  rw [map_toE2_ofE2, FE2.toE2_ofE2, Prod.mk.eta] at h
  refine tw_bind h fun _ => tw_bind (end_twin sp o) fun fb => ?_
  have e := tw_ringPhaseB P17B fb [scalarF x o]
  rwa [List.map_singleton, scalarF_dec] at e

end Packed674.Unified.Terminal.Grid
