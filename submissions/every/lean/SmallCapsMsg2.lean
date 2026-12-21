-- M-c7: the extractor's message map at stage 2's transcript shape `vS2` (`Lvm6.X.msgs6`'s copy over a `VShape`).
import SmallCapsDerive2
import Lvm6XChain

/-!
# The stage-2 message map (M-c7)

`Lvm6.X.msgs6 sh` reads the chain's messages from `sched6 sh`, a function of a `Shape`; stage 2's transcript is
`vS2.sched = itemsOf stage2A`, which no `Shape` gives. Here the same map over `vS2`:

* **`msgs2`** = the seed `π[0, hdrLen)`, then `msgsAux vS2.levs vS2.sched`; **`msg2 p`**, **`nCh2`** as `msg6`/`nCh6`;
* **`msgs2_eq`**: it is `msgs6`'s formula with `vS2`'s fields (`rfl`), for the copies of `fsQ6`/`ext_eq6X`;
* **`contig2`**: openings never split a buffer at stage 2 (`contigAux`, what `msgsAux` assumes);
* **`msgs2_low`**/**`msg2_low`**: every message up to the checkpoint `ckChain2` lies below `ckByte2` (55,080)
  (`SmallCapsDerive.msgs_low`'s copy; M-c3v's `fast_to_spec` at stage 2 needs it).
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps2

open Lvm6 Lvm6.V Lvm6.X

/-- **The chain's messages at stage 2**: the seed, then `vS2`'s draws. -/
def msgs2 : List (ℕ × ℕ) := (0, Lvm6.V.hdrLen vS2) :: msgsAux vS2.levs vS2.sched (Lvm6.V.hdrLen vS2) 0

/-- The message of chain position `p ≥ 1` at stage 2. -/
def msg2 (p : ℕ) : ℕ × ℕ := msgs2.getD (p - 1) (0, 0)

/-- The scan's targets at stage 2: `q₀` and one per message. -/
def nCh2 : ℕ := msgs2.length + 1

theorem msgs2_eq : msgs2 = (0, Lvm6.V.hdrLen vS2) :: msgsAux vS2.levs (Lvm6.Ride.itemsOf Lvm6.Ride.stage2A) (Lvm6.V.hdrLen vS2) 0 :=
  rfl

/-- **Openings never split a buffer** at stage 2. -/
theorem contig2 : contigAux vS2.sched 0 = true := by decide +kernel

/-- **The messages up to the checkpoint lie below `ckByte2`.** -/
theorem msgs2_low : (msgs2.take ckChain2).all (fun m => decide (m.1 + m.2 ≤ ckByte2)) = true := by
  decide +kernel

theorem msg2_low {p : ℕ} (hp : p ≤ ckChain2) : (msg2 p).1 + (msg2 p).2 ≤ ckByte2 := by
  unfold msg2
  rw [List.getD_eq_getElem?_getD]
  cases hm : msgs2[p - 1]? with
  | none => simp
  | some m =>
    have hm' : (msgs2.take ckChain2)[p - 1]? = some m := by
      have e : ckChain2 = 794 := rfl
      rw [List.getElem?_take, if_pos (by omega), hm]
    exact of_decide_eq_true (List.all_eq_true.mp msgs2_low m (List.mem_of_getElem? hm'))

end Multiproof.SmallCaps2
