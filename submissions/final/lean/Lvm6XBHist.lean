-- Shape B (`M_32 = 21`, `T0-3L-S6D4-Mid`): the replayed history of an accepting shape-B replay (`schemeB16`)
-- over unified 228-bit `Lvm.FS.Scheme`: its challenges are the chain's over `msgsB`, its three commitments
-- are the padded rows (`Multiproof.TruncatedMerkle.projectedRow`) at the caps `π` carries, and every event
-- is its source's.
import PackedBundle0123
import Lvm6XFront
import CombinedEnd

/-!
# The history at shape B (unified 228-bit `TruncatedMerkle`)

* `capB`, `rowsB` (`projectedRow`), **`levDB`**, **`capEntB`** (via `projectedRow_wordOf6`).
* `fmAnsB_zero`, `fsQB_one`, **`ex_runB`**.
* `srcsB`, **`front_histB`**: `ChainHistB`, `commits h` = the three padded rows, `Forall₂ EvSrcB srcsB h`.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open Lvm6.X
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open Lvm6.Subfield32.Snd (schemeB16 atS_schemeB16)
open Multiproof.TruncatedMerkle

section Sch

variable (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

/-! ## The history -/

/-- **The sources of the shape-B replay's events**, from π offset `840` and chain position 1. -/
def srcsB : List Src :=
  srcsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B)) 840 1
    (opsOf (levsB P17B) (sched6B P17B))

end Sch

end Lvm6.XB
