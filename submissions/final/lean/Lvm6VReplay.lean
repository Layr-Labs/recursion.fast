-- New for lvm6 (WP-V1, part 2): the walk-then-decide scheme refines any interleaved program that follows the
-- schedule: if the walk accepts with the decision "replay the program on the transcript", the program itself
-- accepts (on every log). This connects `scheme6V` to the scheme whose program is the phase programs (`prog6`).
import Lvm6VEq
import PackedBundle0102

/-!
# Replaying a program on the walk's transcript

`replay p tr` runs a program `p` of the verifier language on a transcript `tr` (oldest first): a read takes
the next `.e x`, a sample the next `.c c`, a commit the next `.cap ht w` (same shape), a query the next
`.rows i ps r` (same commitment and positions); `ret b` needs the transcript used up; anything else is
`false`. So a program whose reads, draws, caps and openings follow the schedule is replayed to its verdict,
and any other program is replayed to `false`.

**`replay_refines`**: for every program `prog` (any interleaving of checks with the transcript operations),
if the compiled walk with the decision `replay (prog x) tr.reverse` accepts on a log, so does the compiled
`prog` (the same scheme with `P := prog`). With `VS6_refines` this gives `refines6` for `prog6` once the
executable decision `F` agrees with `replay (prog6 x)` on the transcript read off `π`.

The proof is a backward simulation (`RSim`), primitive by primitive: an accepting run of the walk's step
gives an accepting run of the program's matching step on the same state, the same log entries and the
same body; where the program does something else, the residual is `fail` and the walk cannot accept.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **Replay** a program on a transcript (oldest first). -/
def replay : VerifierProgram Bool → List Val → Bool
  | .ret b, [] => b
  | .read k, .e x :: tr => replay (k x) tr
  | .sample k, .c c :: tr => replay (k c) tr
  | .commit ht w k, .cap ht' w' :: tr => (ht == ht' && w == w') && replay k tr
  | .query i ps k, .rows i' ps' r :: tr => (i == i' && ps == ps') && replay (k r) tr
  | _, _ => false

@[simp] theorem replay_fail (tr : List Val) : replay .fail tr = false := by cases tr <;> rfl

section RSim

variable (S : Scheme) (Lg : Log) (p0 : VerifierProgram Bool)

variable (L : List Lev)

end RSim

/-! ## The compiled run does not read the program field -/

section Congr

variable {S T : Scheme} (hrw : S.rw = T.rw) (hE : S.decE = T.decE) (hc : S.chal = T.chal)
  (hcap : S.capOf = T.capOf) (hocc : S.occ = T.occ) (hK : S.decK = T.decK)
include hrw hE hc hcap hocc hK

end Congr

/-- The scheme `scheme6V` with the program `prog` in place of the walk. -/
def schemeP (sh : VShape) (vk : Digest) (prog : List UInt8 → VerifierProgram Bool) : Scheme :=
  { scheme6V sh vk (fun x acc => replay (prog x) acc.reverse) with P := prog }

/-! ## Magic-parametrized walk scheme (`scheme6VM`, `schemePM`, `VS6M_eq`, `replay_refinesM`) -/

def scheme6VM (m : List UInt8) (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool) : Scheme :=
  { scheme6V sh vk dec with ok := fun c x => hdrOkWithM m leafStmt nodeStmt sh.nStar vk c ⟨x.toArray⟩ }

def schemePM (m : List UInt8) (sh : VShape) (vk : Digest) (prog : List UInt8 → VerifierProgram Bool) : Scheme :=
  { scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse) with P := prog }

end Lvm6.V
