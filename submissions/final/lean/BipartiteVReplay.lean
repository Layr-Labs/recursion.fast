-- Compact verifier primitives used by the shared codec.
import BipartitePotential
import Lvm6VReplay

set_option autoImplicit false

namespace Lvm.Bip

open RecursionFast LeanVM.Parameters Lvm.Replay Lvm6.V
open Lvm.FS hiding PS
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- MCHG-Merkle climb starting at `level` above the leaf (`level = 0` directly above leaf) for tree `tree`
of height `ht`, emitting `pathQueryMchg tree (ht - 1 - level) (q / 2) d sib (q % 2)` at each step. -/
def climbNBip (π : ByteArray) (tree ht : Nat) :
    Nat → Nat → Digest → Nat → Nat → (Digest → Nat → OProg Bool) → OProg Bool
  | _, 0, d, _, off, k => k d off
  | level, n + 1, d, q, off, k =>
    if π.size < off + 32 then .ret false else
    let sib := Lvm.FS.dg ((π.extract off (off + 32)).data.toList)
    .query (pathQueryMchg tree (ht - 1 - level) (q / 2) d sib (q % 2)) fun d' =>
      climbNBip π tree ht (level + 1) n d' (q / 2) (off + 32) k

end Lvm.Bip
