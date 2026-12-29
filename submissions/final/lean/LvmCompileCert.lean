-- WP-5 (FS). New for lvm (BLUEPRINT §7.2): the knowledge certificate `KCert` (leanVM's `Cert`
-- plus a luck predicate and an extraction map) and the escape probability in `ℝ≥0`.
import Mathlib.Basic.ENNReal.BigOperators
import LvmLog
import Mathlib.Logic.Relation

-- ===== merged from `LvmForest` (GOLF module merge: `LvmForest.lean` is now a stub importing `LvmCompileCert`) =====
section
-- WP-5 (FS). New for lvm (BLUEPRINT §7.3). The transcript forest follows FR's `FRLog`
-- (`predIdx`, `back`, `pathOf`) and leanerVM's `ChainLog`/`DecodeChain` in spirit; the reading of a
-- node is the interactive program's, not a fixed item list.

/-!
# The transcript forest of a log

**Reading a message** (`Step`, `Steps`): from an interactive state `PS` (program, history, the
group's start `hb`, the commitments), a Fiat–Shamir message is read the way the compiled verifier
reads the proof body: a `read` takes `rw (nReads h)` bytes (`E` scalar; 24 by default), a `commit` its cap (the word
read by `W`, in the forest `W = wordOf L`), and an opening (`query`) is answered from the history's words
without consuming bytes. A move sets the group's start to the history after it.

**Nodes** (`IsNode L j I`): the entries of `L` that are Fiat–Shamir queries of some transcript,
with their interactive state `I` right after the challenge their answer gives:
* a *seed*: `L[j] = (a₀ ‖ enc x, _)` where an earlier entry is `(q₀, a₀)`; state `P x` at `[]`;
* a *child*: `L[j] = (a ‖ msg, a')` where an earlier node `i` answered `a`, and `msg` reads from
  `i`'s state up to a challenge, with nothing left; state: that challenge `chal a'` taken.
Abandoned branches (several children of one node) are nodes too; the forest is the whole log's.

* `Opens`: openings only (the steps of an empty message).
* **`isNode_unique`**: without bad events a node has one state.
* **`isNode_append`**: without bad events in `L ++ L₂`, the nodes of `L` and their states are
  those of `L ++ L₂` below `|L|` (the first-preimage words are stable, `wordOf_append`).
* **`isNode_new`**: the nodes at a fresh entry are seeds or children of nodes of the old log, read
  with the old log's words.
* **`openAll_rows`** (Merkle): an opening the compiled verifier accepts on the log reads the rows
  of the log's word (no collision suffices).
-/

namespace Lvm.FS

open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast
open scoped NNReal
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent logicalAnswer referenced)

/-- An interactive state: program, history, group start, commitments. -/
structure PS where
  p : VerifierProgram Bool
  h : List Ev
  hb : List Ev
  caps : List CapI

namespace Scheme

variable (S : Scheme)

/-- Structured head-relative offsets (`0..480` step 32) mapping `k -> 32 + k ∈ refOffsets`. -/
def msgHeadOffsets : List ℕ :=
  [0, 32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352, 384, 416, 448, 480]

end Scheme

namespace Scheme

variable (S : Scheme)

/-! ## Reading messages -/

/-- `v` is one of the structured 32-byte cap windows of message `m` (at `m.length - 40` for `L0`
`cap || nonce`, or at head-relative `k ∈ msgHeadOffsets` for `L1`/`L2` `E(fold) || cap`). -/
def InMsg (v : Digest) (m : Bytes) : Prop :=
  (40 ≤ m.length ∧ v = dg (m.drop (m.length - 40))) ∨
  (∃ k ∈ msgHeadOffsets, k + 32 ≤ m.length ∧ v = dg (m.drop k))

/-! ## The forest -/

/-- The structured caps a node's message holds are reference windows of the node's query (`refOffsets`). -/
theorem inWins_of_inMsg {a : Digest} {m : Bytes} (hcap : 32 + m.length ≤ queryCap) {v : Digest}
    (h : InMsg v m) : InWins v (toQ (a.toList ++ m)) := by
  have hs : (toQ (a.toList ++ m)).size = 32 + m.length := by
    rw [size_toQ, List.length_append, Vector.length_toList]
  rcases h with ⟨h40, rfl⟩ | ⟨k, hk, hkm, rfl⟩
  · refine ⟨by rw [hs]; exact hcap, (toQ (a.toList ++ m)).size - 40, by simp [refOffsets], by rw [hs]; omega, ?_⟩
    unfold win
    rw [hs, qb_toQ, List.drop_append,
      List.drop_eq_nil_of_le (show a.toList.length ≤ 32 + m.length - 40 by rw [Vector.length_toList]; omega),
      List.nil_append, Vector.length_toList, show 32 + m.length - 40 - 32 = m.length - 40 by omega]
  · have hmem : 32 + k ∈ refOffsets (toQ (a.toList ++ m)).size := by
      simp only [msgHeadOffsets, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [refOffsets]
    refine ⟨by rw [hs]; exact hcap, 32 + k, hmem, by rw [hs]; omega, ?_⟩
    unfold win
    rw [qb_toQ, List.drop_append,
      List.drop_eq_nil_of_le (show a.toList.length ≤ 32 + k by rw [Vector.length_toList]; omega),
      List.nil_append, Vector.length_toList, Nat.add_sub_cancel_left]

/-! ## Merkle openings read the log's word -/

theorem dg_toList_append (d : Digest) (s : Bytes) : dg (d.toList ++ s) = d := by
  unfold dg
  ext i hi
  simp only [Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hi]

end Scheme

end Lvm.FS
end
-- ===== end of `LvmForest` =====

/-!
# Knowledge certificates

**`KCert S R`** for a scheme `S` and a relation `R` on contract statements and witnesses:

* `cert x : Cert (S.P x)`: leanVM's doom certificate for every statement, with every group's
  escape bound at most one constant `ε < 1` (needed only at reachable boundaries in doom);
* the **luck** predicate `B x` (BLUEPRINT §7.2): not lucky at `[]`; moves keep "not lucky"; from
  every boundary that is not lucky, a group ends lucky with probability at most `εB < 1`
  (`B_group`, on leanVM's `esc` with the predicate `¬ B`);
* **`extract`**: for a statement the header check accepts (`S.ok c x`), an accepting reachable
  history that is not lucky (at its end and at every boundary prefix) and is outside doom at every
  boundary prefix gives a witness: `R c (ext c x h)`. The extraction map may read the contract
  statement `c`. (Knowledge in the computational sense comes with the extractor program,
  `KState.congrE`: `ext` should read only the words and messages of `h`.)

`ε < 1` and `εB < 1` serve the groups with no challenge (openings right after a move): their
escape is `0` or `1`, so a bound below `1` makes it `0`.

`escR`: leanVM's `esc` with values in `ℝ≥0` (the potential's type); `coe_escR` is the bridge,
`escR_le_one` the bound, `escR_opens` its invariance under openings, `escR_sample` the average.
-/

namespace Lvm.FS

open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast
open scoped NNReal
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent logicalAnswer referenced)

/-- leanVM's `esc` in `ℝ≥0`. -/
noncomputable def escR (D : List Ev → Prop) : List Ev → VerifierProgram Bool → ℝ≥0
  | h, VerifierProgram.sample k
      => (Fintype.card E : ℝ≥0)⁻¹ * ∑ c : E, escR D (h ++ [Ev.sample c]) (k c)
  | h, VerifierProgram.query i ps k => match answer h i ps with
    | some rows => escR D (h ++ [Ev.query rows]) (k rows)
    | none => 0
  | _, VerifierProgram.fail => 0
  | _, VerifierProgram.ret false => 0
  | h, _ => by classical exact if D h then 0 else 1

/-- **The bridge** to leanVM's `esc`. -/
theorem coe_escR (D : List Ev → Prop) (h : List Ev) (p : VerifierProgram Bool) :
    (escR D h p : ENNReal) = esc D h p := by
  classical
  induction p generalizing h with
  | ret b => cases b <;> simp only [escR, esc] <;> (try split_ifs) <;> simp
  | fail => simp [escR, esc]
  | read k ih => simp only [escR, esc]; split_ifs <;> simp
  | grind b k ih => simp only [escR, esc]; split_ifs <;> simp
  | commit ht w k ih => simp only [escR, esc]; split_ifs <;> simp
  | sample k ih =>
    simp only [escR, esc]
    rw [ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum,
      ENNReal.coe_inv (by simp), ENNReal.coe_natCast]
    simp only [ih]
  | query i ps k ih =>
    simp only [escR, esc]
    cases answer h i ps with
    | none => simp
    | some rows => exact ih rows _

/-- At a challenge, the escape probability is the average over the challenge. -/
theorem escR_sample (D : List Ev → Prop) (h : List Ev) (k : E → VerifierProgram Bool) :
    escR D h (.sample k) = (Fintype.card E : ℝ≥0)⁻¹ * ∑ c : E, escR D (h ++ [Ev.sample c]) (k c) := by
  rw [escR]

end Lvm.FS
