-- Lane 37b (round 3, build H): exact query-length buckets for the 224-bit bipartite port on OUR tree (kit-base4).
-- Standalone so it compiles against kit-base4 today; lane 32 merges `qTagLen` into its BipartiteMerkle port and the
-- theorems into its BipartiteBridge port (the lean/ cap leaves no room for this file as its own module).
import Lvm6AsmProg
import Lvm6FormatP17B
import Lvm6VSched
import Lvm6UnionBSnd
import Lvm6P17Memo
import Lvm6P17MemoS
import TruncatedFS
import R14Node

set_option autoImplicit false

namespace Lvm6.BipLen

open Lvm6 Lvm6.V

/-- Query bucket by byte length, for OUR transcript (kit-base4 + 224-bit bipartite shape B; settled design
INTERFACE.md §3: modes `full` and `bip224`, no tag-0 bucket because our child P17 uses full 32-byte lookups):
  * `0`: unused;
  * `1`: shape-B 224-bit, even height: `66` (odd-level internal node) and the three tagged leaves:
    `237` (L0: `Lvm6.Leaf.project` of the 368-byte row, already ends in `0x01`), `257` (L1 `256 ++ [0]`),
    `513` (L2 `512 ++ [0]`);
  * `2`: shape-B 224-bit, odd height: `65` (even-level internal node, parents of leaves);
  * `3`: Fiat-Shamir, the child (full-mode) Merkle queries (`64` nodes; `368`, `512`, `256` leaves) and
    everything else. -/
def qTagLen (n : ℕ) : Fin 4 :=
  if n = 66 ∨ n = 237 ∨ n = 257 ∨ n = 513 then 1
  else if n = 65 then 2
  else 3

/-- PR 370's `segLensOp` (BipartiteBridge §5): the byte lengths `32 + |segment|` of every Fiat-Shamir `sample`. -/
def segLensOp (cO : ℕ → ℕ → ℕ) : List ℕ → ℕ → List Op → List ℕ
  | _, _, [] => []
  | ws, b, .rd :: os => segLensOp cO ws.tail (b + ws.getD 0 8) os
  | ws, b, .smp :: os => (32 + b) :: segLensOp cO ws 0 os
  | ws, b, .cap ht w :: os => segLensOp cO ws (b + 32 * 2 ^ cO ht w) os
  | ws, b, .opn _ :: os => segLensOp cO ws b os

/-- The shape-B leaf query length for a committed row of `lb` bytes: the L0 row (368 B) is hashed as its
237-byte projection (`TruncatedFS.openOneT`, `CompactBCodec.hashLeaf`, `TruncatedReplayB`); L1/L2 rows get one
zero tag byte (PR 370's `body.take lb ++ [0]`). -/
def leafLenBip (lb : ℕ) : ℕ := if lb = 368 then 237 else lb + 1

theorem project_size {b : ByteArray} (h : b.size = 368) : (Lvm6.Leaf.project b).size = 237 := by
  unfold Lvm6.Leaf.project Lvm6.Leaf.fold32
  simp [h, ByteArray.size_append, ByteArray.size_extract]
  rfl

theorem segLens_P17_ok :
    (segLensOp (V.capOfL Cert.levs3) (V.widths (sched6 P17)) 0 (opsOf P17.levs (sched6 P17))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  unfold Cert.levs3
  rw [opsOf_P17, sched6_P17_eq]
  decide +kernel

theorem segLens_P17B_ok :
    (segLensOp (V.capOfL Cert.levs3) (V.widths (sched6B P17B)) 0 (opsOf (levsB P17B) (sched6B P17B))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  unfold Cert.levs3
  decide +kernel

/-- The seed query `S.seedQ a₀ x` is `32 + 824 = 856` bytes for both shapes (`hdrLen`). -/
theorem seed_len_ok : qTagLen (32 + hdrLen P17) = 3 ∧ qTagLen (32 + hdrLen P17B) = 3 := by
  decide +kernel

theorem leafTags_P17_ok :
    (opsOf P17.levs (sched6 P17)).all (fun o =>
      match o with
      | .cap ht w => decide (qTagLen (8 * min (V.occL Cert.levs3 ht w) w) = 3)
      | _ => true) = true := by
  unfold Cert.levs3
  rw [opsOf_P17]
  decide +kernel

theorem leafTags_P17B_ok :
    (opsOf (levsB P17B) (sched6B P17B)).all (fun o =>
      match o with
      | .cap ht w => decide (qTagLen (leafLenBip (8 * min (V.occL Cert.levs3 ht w) w)) = 1)
      | _ => true) = true := by
  unfold Cert.levs3
  decide +kernel

/-- Bipartite node lengths land in the two parity buckets (PR 370's `bipNodeSize`: 65 at odd height, 66 at even);
the child's full-mode 64-byte node is untagged. -/
theorem node_tags : qTagLen 65 = 2 ∧ qTagLen 66 = 1 ∧ qTagLen 64 = 3 := by decide

/-- The child (full-mode) P17 leaf lengths, for the record: `[368, 512, 256, 256]` (levels `ht = 20, 16, 15, 13`). -/
theorem leafLens_P17 :
    (opsOf P17.levs (sched6 P17)).filterMap (fun o => match o with
      | .cap ht w => some (8 * min (V.occL Cert.levs3 ht w) w) | _ => none) = [368, 512, 256, 256] := by
  unfold Cert.levs3
  rw [opsOf_P17]
  decide +kernel

/-- The shape-B committed row lengths `[368, 256, 512]` and their query lengths `[237, 257, 513]`. -/
theorem leafLens_P17B :
    (opsOf (levsB P17B) (sched6B P17B)).filterMap (fun o => match o with
      | .cap ht w => some (leafLenBip (8 * min (V.occL Cert.levs3 ht w) w)) | _ => none) = [237, 257, 513] := by
  unfold Cert.levs3
  decide +kernel

/-- The FS sample lengths of shape B (13 distinct values, 433 samples). -/
theorem segLens_P17B_set :
    ∀ n ∈ segLensOp (V.capOfL Cert.levs3) (V.widths (sched6B P17B)) 0 (opsOf (levsB P17B) (sched6B P17B)),
      n ∈ [32, 40, 56, 72, 88, 104, 128, 136, 160, 480, 752, 1048, 4208] := by
  unfold Cert.levs3
  decide +kernel

/-! ## The deployed child is the T24 child (`R16Merge.scheme3T24`: `H19.scheme` over `P17T24`, caps `levs3T24`) -/

/-- `R16Merge.levs3T24`, restated here to avoid importing R16Merge. -/
def levs3T24X : List V.Lev := Lvm6.Node.R14.P17T24.levs ++ levsB P17B

/-- Every FS sample of the T24 child's op list (widths `V.widths (sched6T24 P17T24)`) is untagged. -/
theorem segLens_T24_ok :
    (segLensOp (V.capOfL levs3T24X) (V.widths (Lvm6.Node.R14.sched6T24 Lvm6.Node.R14.P17T24)) 0
      (opsOf Lvm6.Node.R14.P17T24.levs (Lvm6.Node.R14.sched6T24 Lvm6.Node.R14.P17T24))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  unfold levs3T24X
  decide +kernel

/-- Shape B's FS samples at the T24 union's caps (`levs3T24`) are untagged. -/
theorem segLens_P17B_ok24 :
    (segLensOp (V.capOfL levs3T24X) (V.widths (sched6B P17B)) 0 (opsOf (levsB P17B) (sched6B P17B))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  unfold levs3T24X
  decide +kernel

/-- The T24 child's leaves (full mode) are untagged. -/
theorem leafTags_T24_ok :
    (opsOf Lvm6.Node.R14.P17T24.levs (Lvm6.Node.R14.sched6T24 Lvm6.Node.R14.P17T24)).all (fun o =>
      match o with
      | .cap ht w => decide (qTagLen (8 * min (V.occL levs3T24X ht w) w) = 3)
      | _ => true) = true := by
  unfold levs3T24X
  decide +kernel

/-- Shape B's leaves at the T24 union's occupancies are tag 1. -/
theorem leafTags_P17B_ok24 :
    (opsOf (levsB P17B) (sched6B P17B)).all (fun o =>
      match o with
      | .cap ht w => decide (qTagLen (leafLenBip (8 * min (V.occL levs3T24X ht w) w)) = 1)
      | _ => true) = true := by
  unfold levs3T24X
  decide +kernel

theorem hdrLen_T24 : hdrLen Lvm6.Node.R14.P17T24 = 824 := by decide +kernel

end Lvm6.BipLen
