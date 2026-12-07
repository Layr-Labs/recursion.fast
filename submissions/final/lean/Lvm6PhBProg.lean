-- New for H6 (shape B): the header data of shape B's typed phase (copy B's header and public words), L1's inputs to
-- L3's composed program `ProgB.progB` (plan item C, LOG-L1).
import Lvm6PhBClaims
import Lvm6VGuard

/-!
# Shape B's header data for the typed phase

P₂ is L3's `ProgB.progB` (integrator decision, 2026-11-26); this module supplies L1's inputs to it:
* `hdrBOf x pB y`: copy B's header (`c′ := leafStmtF h n`, `accIn := (p_B, y)`).
* `pwAOf Ti x`: copy A's public words (the header's bytes, version-1 magic); `pwBOf Ti x pB y`: copy B's.
The typed stack claims are `claimsOnStackB` (`Lvm6PhBClaims`).
-/

set_option autoImplicit false

namespace Lvm6.PhB

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.E2V RecursionFast
open Lvm6.Ty (TInst6)

/-! ## The typed phase at a header -/

/-- **Copy B's header**: the parent's, with `c′ := leafStmt h n` and `accIn := (p_B, y)`. -/
def hdrBOf (x : Hdr) (pB : List E2) (y : E2) : Hdr :=
  { x with c' := leafStmtF x.h x.n.toNat, accIn := (pB, y) }

/-- Copy A's public words (the header's, version-1 magic). -/
def pwAOf (Ti : TInst6) (x : Hdr) : ℕ → FK := QD.pwOf Ti (hdrBytes x)

/-- Copy B's public words at `y_B = y`. -/
def pwBOf (Ti : TInst6) (x : Hdr) (pB : List E2) (y : E2) : ℕ → FK := QD.pwOf Ti (hdrBytes (hdrBOf x pB y))

end Lvm6.PhB
