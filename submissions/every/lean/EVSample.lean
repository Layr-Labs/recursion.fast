import EVStreams
import Lvm6QCL1PQ2
import Lvm6QCPQ2

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

namespace Lvm6.Node2.EV.Row
open Lvm6.Node.Dep Lvm6.QC Lvm6.QC.PQ2 Lvm6.QC.L1PQ2
open Lvm6.Whir.PQ.TermP1
open LeanVM.Parameters LeanVM.Protocol.Compile
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

theorem nextStep {α β : Type} {m : BM α} {f : α → BM β} {Q : β → Prop}
    (h : ∀ a, HsA c M (f a) Q) : HsA c M (m >>= f) Q :=
  hsA_bind (P := fun _ => True) (fun _ _ _ => trivial) fun a _ => h a

/-- The sampling requirement belongs to the level-1 verifier, while its circuit
    assertion is emitted by the level-2 generator. Extract just that assertion
    without requiring the final claim or the output of level 1 to be correct. -/
theorem xiFromFin (posG : (Fin 3 → C2) → Cell → BM (List Cell)) (wG : List C2 → Cell → BM C2)
    (lev : Level) (wdI a : ℕ) (smpC : PQ2SmpC) (σc : C2) (gate : Cell)
    (hg : gate.val M = 1) (hxi : ∀ x ∈ smpC.xi, isKC2 x) :
    HsA c M (pq2FinGen posG wG lev wdI a smpC σc gate)
      fun _ => ∀ x ∈ smpC.xi, (ev2 M x).im ≠ 0 := by
  unfold pq2FinGen
  refine hsA_bind (hsA_of_hs (hs_g2Zero σc)) fun z hz => ?_
  have hz0 : ev2 M z = 0 := ev2_of_zero hz
  have hzre : kv M z.re = 0 := kv_re_zero hz0
  refine nextStep fun _ => nextStep fun _ => nextStep fun _ => ?_
  refine nextStep fun _ => nextStep fun _ => nextStep fun _ => ?_
  refine nextStep fun _ => nextStep fun _ => nextStep fun _ => nextStep fun _ => ?_
  have ht : ∀ x ∈ smpC.xi ++ [ld2 (a + 247)], x.im.ty = .K := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact (hxi x h).2
    · rw [List.mem_singleton.mp h]; rfl
  refine hsA_bind (hsA_allImNonZeroG hzre hg _ ht) fun _ nz => ?_
  exact fun _ _ _ x hx => nz x (List.mem_append_left _ hx)

def sampleStart (a : ℕ) := pq2SmpAt 4 1 (a + 27 * 4)

theorem level1Cells (B a : ℕ) (gate : Cell) :
    HsA c M (levCall1PQ2 B a gate) fun o =>
      o.2.1.xi = (pq2SmpCells (sampleStart a)).xi ∧
      o.2.1.alpha = (pq2SmpCells (sampleStart a)).alpha ∧
      o.2.1.v = (pq2SmpCells (sampleStart a)).v := by
  unfold levCall1PQ2
  exact nextStep fun _ => nextStep fun _ => nextStep fun _ => hsA_pure ⟨rfl,rfl,rfl⟩

def sampleOKAt (M : Mem) (a : ℕ) :=
  smpOKD (fun j => ev2 M (ansAt (sampleStart a) j.val)) = true

theorem allXi (a : ℕ) (nz : ∀ x ∈ (pq2SmpCells (sampleStart a)).xi, (ev2 M x).im ≠ 0) :
    sampleOKAt M a := by
  unfold sampleOKAt smpOKD
  apply decide_eq_true
  intro i
  apply nz
  exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩

theorem ccSampleOK (I : Inp) (vT vS : C2) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (ccGIEV I vT vS B gate) fun _ => sampleOKAt M (I.aL 1) := by
  unfold ccGIEV
  refine nextStep fun _ => nextStep fun _ => ?_
  refine hsA_bind (level1Cells B (I.aL 1) gate) fun l1 h1 => ?_
  refine nextStep fun _ => nextStep fun _ => nextStep fun _ => ?_
  have hxi : ∀ x ∈ l1.2.1.xi, isKC2 x := by
    rw [h1.1]; exact (pq2SmpCells_isK _).1
  refine hsA_bind (xiFromFin _ _ _ _ _ ⟨l1.2.1.xi,l1.2.1.alpha,l1.2.1.v⟩ _ gate hg hxi) fun _ hn => ?_
  refine hsA_pure (allXi _ ?_)
  rw [← h1.1]
  exact hn

theorem goSampleOK (r : Lvm6.QR.EV.RideOutEV) (lay : Lvm.Typed.Lay)
    (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (ccGo r lay B gate) fun _ => sampleOKAt M (inpD.aL 1) := by
  unfold ccGo
  exact nextStep fun pr => ccSampleOK (inpReal (outOfRideEV r) lay pr.1 pr.2.1 pr.2.2)
    r.vT (r.d.enS.getD 64 pr.1) B gate hg
end Lvm6.Node2.EV.Row
