-- New for M-c3w (C7 stage 2, deployed verifier, item 3): `MsgLowHyp2` discharged for the stage-2 message map.
import SmallCapsS2V
import Lvm6XChain

/-!
# The stage-2 message map is low

`msgW` is the stage-2 message map in `msg6`'s form over `vS2` (`(0, hdrLen) :: msgsAux vS2.levs vS2.sched …`; the
same formula as M-c7's `Multiproof.SmallCaps2.msg2`, so `msg2 = msgW` should be `rfl`). Every message up to the
checkpoint `ckChain2` lies in region 1 of the stage-2 layout, below 52,656 (`msgsW_low`, by `decide`), so
`MsgLowHyp2 msgW` holds (`msgLowHyp2_msgW`). Note that the bound the copied soundness chain needs is the end of
region 1 (52,656), not `ckByte2` (55,080).
-/

set_option autoImplicit false

namespace Multiproof.SmallCapsS2

open Multiproof.SmallCaps2
open Lvm6 Lvm6.V Lvm6.X

/-- The chain's messages at stage 2: the seed, then `vS2`'s draws. -/
def msgsW : List (ℕ × ℕ) := (0, Lvm6.V.hdrLen vS2) :: msgsAux vS2.levs vS2.sched (Lvm6.V.hdrLen vS2) 0

/-- The message of chain position `p ≥ 1` at stage 2. -/
def msgW (p : ℕ) : ℕ × ℕ := msgsW.getD (p - 1) (0, 0)

/-- **The messages up to the checkpoint lie in region 1.** -/
theorem msgsW_low : (msgsW.take ckChain2).all (fun m => decide (m.1 + m.2 ≤ 52656)) = true := by
  decide +kernel

theorem msgLowHyp2_msgW : MsgLowHyp2 msgW := by
  intro p hp
  unfold msgW
  rw [List.getD_eq_getElem?_getD]
  cases hm : msgsW[p - 1]? with
  | none => simp
  | some m =>
    have hm' : (msgsW.take ckChain2)[p - 1]? = some m := by
      have e : ckChain2 = 794 := rfl
      rw [List.getElem?_take, if_pos (by omega), hm]
    exact of_decide_eq_true (List.all_eq_true.mp msgsW_low m (List.mem_of_getElem? hm'))

end Multiproof.SmallCapsS2
