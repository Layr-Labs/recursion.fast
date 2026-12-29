import Lvm6VBRing
import PackedBundle0266
import Lvm6Inner4Rel
import Lvm6PhBTyCheck
import PackedBundle0250
import Lvm6XBOut
import PackedBundle0204

section BroadPackedBundle0273

section ScopeLvm6XBInd
-- Shape B (`A3b`, `M = 21` / `M_32 = 22`): level 0's column counts (`100` cols = `50` `GF(2^32)` lanes),
-- layout (`2^36` heap), buffer bounds, and glue (`ncB0`, `grpsOKB0`, `layB0`, `numB0`, `glueDB0`).

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.X

/-! ## The glue at level 0 -/

end Lvm6.XB

end ScopeLvm6XBInd
end BroadPackedBundle0273

section BroadCombinedChain
-- Composed specification of the Step-16 `1-SP` program `Lvm6.Subfield32.SpecB.progB`
-- (`T0-3L-S6D4-Mid`: `M_32 = 21`, `L₀ = 2527`, `J₀ = 4`, `SP-NO-SEG0` `frobEndB` (`G(2), E(31)`),
-- `Phi_both` (`tiPure4` + `tiLeaf4Copy1`), `4×8` `frobCombine` 13 draws, `Subfield32.low` on `ballDB`).

set_option autoImplicit false

namespace Lvm6.Subfield32.Snd

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm Lvm.E2V
open scoped ENNReal

/-- Membership in `Subfield32.low` on all `2^21` indices of a `GF(2^32)` stack `q32`. -/
def IsLowB (q32 : Stack) : Prop := ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low

section Chain

variable (i : ProgB.InstB) (hs : PhB.StaticB i.Ti0 i.Ti1 i.acc)

end Chain

section ChainG

variable (i : ProgB.InstB)

end ChainG

end Lvm6.Subfield32.Snd
end BroadCombinedChain

section BroadCombinedFollow
-- Schedule conformance (`progB_follows`) and query-length bound (`progB_qlen`) for `Subfield32.SpecB.progB`
-- (`T0-3L-S6D4-Mid`: `M_32 = 21`, `ht = [25, 24, 24]`, `q = [22, 17, 13]`, `frobEndB` (`G(2), E(31)`),
-- `4×8` `frobCombine` 13 draws). Zero legacy 3L imports!

set_option autoImplicit false

namespace Lvm6.Subfield32.Snd

open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Lvm.E2V
open LeanVM.Protocol.Whir.Sound

end Lvm6.Subfield32.Snd
end BroadCombinedFollow
