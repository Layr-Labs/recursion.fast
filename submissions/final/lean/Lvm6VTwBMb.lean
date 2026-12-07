-- New for H6 (shape B, helper L3): the computable twin of shape B's doubled mini-bus (`Lvm6PhBMb.miniBusLProgB`:
-- the bus program with the fingerprint draws at `G(17)` (`gABB`), the GKR walk at depth 13, the claims).
import Lvm6VTwTMb
import Lvm6PhBMb

/-!
# Fast twin: the shape-B mini-bus

* **`fLvmBusB`**, `tw_lvmBusB` (`lvmBusProgGB μ`); **`fMiniBusB`**, **`tw_miniBusB : TwinF (List.map FClaim.dec)
  (MbB.miniBusLProgB L tabs) (fMiniBusB L tabs)`** (any tables: the doubled list `mbTBOf …` included).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Mb

/-- **Fast `MbB.lvmBusProgGB μ`.** -/
def fLvmBusB (μ : ℕ) : VF LBusF :=
  VF.bind (fE2SampleN MbB.gABB 5) fun ab => VF.bind (fVerifyGkr μ) fun r =>
  VF.guard (decide (r.1 ≠ 0)) (VF.pure ⟨ab.take 4, ab.getD 4 0, r.2.1, r.2.2⟩)

theorem tw_lvmBusB (μ : ℕ) : TwinF lbD (MbB.lvmBusProgGB μ) (fLvmBusB μ) := by
  unfold MbB.lvmBusProgGB fLvmBusB
  refine tw_bind (tw_e2SampleN _ _) fun ab => tw_bind (tw_verifyGkr μ) fun r => tw_guard _ _ ?_ (tw_pure ?_)
  · simp only [vD, decide_eq_true_eq, ne_eq]
    rw [← toE2_zero', FE2.toE2_injective.eq_iff]
  · simp only [lbD, vD, List.map_take, toE2_getD]

/-- **Fast `MbB.miniBusLProgB L tabs`** (depth `miniDepthB = 13`). -/
def fMiniBusB (L : Lay) (tabs : List Tab) : VF (List FClaim) :=
  VF.bind (fLvmBusB MbB.miniDepthB) fun b => VF.pure (mbClaimsF L.nuMain tabs b)

theorem tw_miniBusB (L : Lay) (tabs : List Tab) :
    TwinF (List.map FClaim.dec) (MbB.miniBusLProgB L tabs) (fMiniBusB L tabs) := by
  unfold MbB.miniBusLProgB fMiniBusB
  exact tw_bind (tw_lvmBusB _) fun b => tw_pure (mbClaimsF_dec _ _ _)

end Lvm6.V
