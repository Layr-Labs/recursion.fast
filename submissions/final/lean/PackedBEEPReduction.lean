import PackedBundle0349

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open Machine Wire Machine.Future
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
namespace Execution

def middleWeight (e : Execution) (W : Weight) :=
  transmit 11 W e.first.block e.first.r e.first.samples

variable {L : Log} {c : Cursor} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {eq : Equation} {e : Execution} {W : Weight}

-- Transport the terminal array before applying the polynomial functional.
-- Unfolding the array projection inside the full endpoint normalizes a 132-term polynomial.
private theorem final_at {s z : Wire.State} {b : Block} {j k : Cursor} {r : Request}
    (h : FinalRun L s z j k b r) (a : Array FE2) (same : a = z.2.2.2.2.2)
    (claim : projected b W (terminalPoly a) = z.2.1.toE2) :
    Settled L 2 s b W (terminalPoly a) r := by
  subst a
  exact final_settled (W := W) h claim

theorem Run.settle_last (h : e.Run L c target initial eq)
    (front : projected e.first.block W (baseView e.middle.block e.last e.poly) = eq.required.toE2) :
    Settled L 2 e.b e.last (e.finalWeight W) (terminalPoly e.poly) e.request :=
  final_at (W := e.finalWeight W) h.last e.poly rfl (h.endpoint W front)

theorem Run.settle_middle (h : e.Run L c target initial eq)
    (T : Tup E2 4) (p : Plan) (clean : ¬FullBad L) (live : (book p L).failed = false)
    (assigned : (groupSeg e.middle.groupStart e.j).Assigned L p (9+(tree 1).draws)
      (e.middle.event 1 2 T (e.middleWeight W)))
    (claim : e.finalWeight W T = e.b.2.1.toE2) :
    Settled L 1 e.a e.middle.block (e.middleWeight W) (e.middle.result 1 2 T) e.middle.request :=
  by
    unfold finalWeight at claim
    rw [show 7 = Basis.bits 2 by rfl] at claim
    unfold middleWeight at assigned ⊢
    exact early_settled (W := transmit 11 W e.first.block e.first.r e.first.samples) h.middle (by decide) (l := 2) rfl
      (transmit_ignores 11 (by decide) (by decide) W e.first.block e.first.r e.first.samples)
      T p clean live assigned claim

theorem Run.settle_first (h : e.Run L c target initial eq)
    (hw : Ignores 15 W) (T : Tup E2 4) (p : Plan) (clean : ¬FullBad L) (live : (book p L).failed = false)
    (assigned : (groupSeg e.first.groupStart e.i).Assigned L p (9+(tree 0).draws)
      (e.first.event 0 1 T W))
    (claim : e.middleWeight W T = e.a.2.1.toE2) :
    Settled L 0 (e.start target initial eq) e.first.block W (e.first.result 0 1 T) e.first.request :=
  early_settled (W := W) h.first (by decide) (l := 1) rfl hw T p clean live assigned claim

end Execution
end
end Packed674.BEEP
