-- Shape B header data for the typed phase (`A3b`, Copy 0 `P17` + Copy 1 `Pure-Leaf_16`, zero `p_B`, zero `y_B`).
import Lvm6PhBClaims
import Lvm6VGuard
import Lvm6LeafAsm

set_option autoImplicit false

namespace Lvm6.PhB

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.E2V RecursionFast
open Lvm6.Ty (TInst6)

/-- Copy 0 (`P17`) public words: the parent header's bytes. -/
def pwAOf (Ti0 : TInst6) (x : Hdr) : ℕ → FK := QD.pwOf Ti0 (hdrBytes x)

/-- Copy 1 (`Pure-Leaf_16`) public words: `hdrLeafOf x` (`c' := leafStmtF h n`, zero `accIn`, no `p_B`). -/
def pwBOf (Ti1 : TInst6) (x : Hdr) : ℕ → FK := QD.pwOf Ti1 (hdrBytes (Lvm6.Leaf.Asm.hdrLeafOf x))

end Lvm6.PhB
