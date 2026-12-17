-- New for M-c3x (C7 stage 2, item 1): `ChainHyp2` discharged, and the stage-2 compact verifier's log theorem
-- without open hypotheses.
import SmallCapsS2Msg
import SmallCapsMsg2
import DriverChainDrawsV

/-!
# The stage-2 driver chain

* **`msgW_eq_msg2`**: M-c3w's message map `msgW` is M-c7's `SmallCaps2.msg2` (`rfl`).
* **`fsQS2_msgW`**: `fsQS2 msgW = fsQV vS2` (`rfl`), the generic driver chain's query map at `vS2`.
* **`walkOK_vS2`**: the walk's static facts at `vS2` (`decide +kernel`).
* **`chainHyp2_msgW`** / **`chainHyp2_msg2`**: `ChainHyp2` holds (`DriverChainV.driver_chain_ofV vS2`).
* **`runSmallCaps2_log2`**: an accepting run of `runSmallCaps2` gives a raw proof that `VS6 vS2` accepts on the same
  log, `Filled2`, `Restored`, and the checkpoint is the chain's answer at `ckChain2` under `msg2`; no hypotheses
  beyond the decision's `ValExt`.
-/

set_option autoImplicit false

namespace Multiproof.SmallCapsS2

open Multiproof.SmallCaps Multiproof.SmallCaps2
open RecursionFast Lvm Lvm6 Lvm6.V

theorem msgW_eq_msg2 : msgW = Multiproof.SmallCaps2.msg2 := rfl

theorem fsQS2_msgW : fsQS2 msgW = Lvm6.DriverChainV.fsQV vS2 := rfl

theorem fsQS2_msg2 : fsQS2 Multiproof.SmallCaps2.msg2 = Lvm6.DriverChainV.fsQV vS2 := rfl

/-- **The walk's static facts at the stage-2 shape.** -/
theorem walkOK_vS2 : Lvm6.X.walkOK vS2.levs vS2.sched 0 0 0 = true := by
  decide +kernel

/-- **`ChainHyp2` holds for the stage-2 message map.** -/
theorem chainHyp2_msgW : ChainHyp2 msgW := by
  intro F vk c π L h
  obtain ⟨acc, hF, -, hh⟩ := Lvm6.DriverChainV.driver_chain_ofV vS2 walkOK_vS2 F vk c π L h
  exact ⟨acc, hF, fun j hj => by rw [fsQS2_msgW]; exact hh j hj⟩

theorem chainHyp2_msg2 : ChainHyp2 Multiproof.SmallCaps2.msg2 := chainHyp2_msgW

theorem msgLowHyp2_msg2 : MsgLowHyp2 Multiproof.SmallCaps2.msg2 := msgLowHyp2_msgW

open Lvm6.X Lvm.X in
/-- **What an accepting run of `runSmallCaps2` gives**, with no open hypothesis: a raw stage-2 proof accepted by
`VS6 vS2` on the same log, restored from a filled front of the expanded compact front, with the checkpoint the
first-match chain's answer at `ckChain2` under the stage-2 message map `msg2`. -/
theorem runSmallCaps2_log2 (f : ByteArray → List NV → Bool) (hExt : ValExt (hdrLen vS2) f) (vk c : Digest)
    (proof : Proof) (L : Log) (pass : (runSmallCaps2 f vk c proof).runLog L = some true) :
    ∃ raw front0 front openings, (VS6 vS2 f vk c raw).runLog L = some true ∧ proof.size = packedBytes2 ∧
      expandFrontW2 proof = some front0 ∧ Filled2 front0 front ∧ Restored front raw openings ∧
      fmAns (fsQS2 Multiproof.SmallCaps2.msg2 raw) zeroDL L ckChain2 = some (ckOf2 proof) :=
  runSmallCaps2_log _ chainHyp2_msg2 msgLowHyp2_msg2 f hExt vk c proof L pass

end Multiproof.SmallCapsS2

#print axioms Multiproof.SmallCapsS2.chainHyp2_msgW
#print axioms Multiproof.SmallCapsS2.runSmallCaps2_log2
