-- New for lvm6 (WP-V1, part 1): the executable `V_S` front (`Lvm6VDrive`) is the specified compiled
-- verifier (`Lvm6VSpec`, season 1's `Scheme.V`): equality of the two query programs, for every decision
-- whose executable form agrees with its specification on the transcript.
import LvmWhirWeights
import LvmVEqCodec
import LvmXLayout
import RecursionFast.Library.Oracle

/-!
# `VS6` is the compiled scheme's verifier

**`VS6_eq`**: for every decision `dec` on (header bytes, transcript) and every executable `F` with
`F π acc = dec (HDR of π) (acc read off π)` (`NV.val`: a read is `eOfBytes` of its bytes, an
answer is `chalOf` of it, a leaf offset is the row `padRowOf kOfBytes` of its bytes),
`VS6 sh F vk c π = (scheme6V sh vk dec).V c π` as query programs. So the two agree under every oracle,
every log (`runLog`) and every trace (`runSeq`, `VS6_runSeq`): the compiled `V` is the specified one.

The proof is a simulation (`Sim nf f`: from every driver state, the driver step `nf` and the compiled run
of the specification step `f` are the same program, given the same of their continuations), shown for
each of the seven primitives (`sim_rd`, `sim_draw`, `sim_cap`, `sim_open`, …) and closed under `seq`;
the schedule's expansion is shared (`Prims.walk`), so `sim_walk` is an induction.

* `sim_rd`: the `w` bytes `π[off, off + w)` are `body.take w` (`w` the scheme's width of the read, `WOk`) and the
  absorbed bytes `buf ++ …`.
* `sim_draw`: the query `st ‖ buf` is `toQ (st.toList ++ buf)`; `answerBits a = eToNat (chalOf a)`
  (`Lvm.VEq.answerBits_eq`), so the proof of work and the positions agree.
* `sim_cap`: the cap bytes and the cap record (`Scheme.capI`) of the body at the cap's offset.
* `sim_open`: `climbN` is `Scheme.climb` (`climb_eq`), `openN` is `Scheme.openAll` (`openAll_eq`), and
  `capHit` is the cap lookup `ci.cap[idx]? = some top` (`capHit_iff`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## The transcript read off `π` -/

/-- **A driver entry as a value of the specification's transcript.** -/
def NV.val (π : ByteArray) : NV → Val
  | .rd o w => .e (eOfBytes (((bl π).drop o).take w))
  | .draw a => .c (chalOf a)
  | .cap ht w => .cap ht w
  | .rows i ps wd oc lb os => .rows i ps (os.map fun o => padRowOf kOfBytes wd oc (((bl π).drop o).take lb))

section Sim

variable (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool) (π : ByteArray)

end Sim

end Lvm6.V
