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

/-- Bytes consumed by `.read` / `.commit` events since the last `.sample` in `h`. -/
def msgOffsetSinceSample (rw : ℕ → ℕ) (cb : ℕ → ℕ → ℕ) : List Ev → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | .sample _ :: rest, nr, _ => msgOffsetSinceSample rw cb rest nr 0
  | .read _ :: rest, nr, acc => msgOffsetSinceSample rw cb rest (nr + 1) (acc + rw nr)
  | .commit ht w _ :: rest, nr, acc => msgOffsetSinceSample rw cb rest nr (acc + cb ht w)
  | .query _ :: rest, nr, acc => msgOffsetSinceSample rw cb rest nr acc
  | .grind _ :: rest, nr, acc => msgOffsetSinceSample rw cb rest nr acc

theorem msgOffsetSinceSample_append (rw : ℕ → ℕ) (cb : ℕ → ℕ → ℕ) :
    ∀ (h₁ h₂ : List Ev) (nr acc : ℕ),
      msgOffsetSinceSample rw cb (h₁ ++ h₂) nr acc =
        msgOffsetSinceSample rw cb h₂ (nr + nReads h₁) (msgOffsetSinceSample rw cb h₁ nr acc)
  | [], h₂, nr, acc => by simp [msgOffsetSinceSample, nReads]
  | .sample _ :: rest, h₂, nr, acc => by
    simp only [List.cons_append, msgOffsetSinceSample, nReads, List.countP_cons, Bool.false_eq_true, ↓reduceIte]
    exact msgOffsetSinceSample_append rw cb rest h₂ nr 0
  | .read _ :: rest, h₂, nr, acc => by
    simp only [List.cons_append, msgOffsetSinceSample, nReads, List.countP_cons, ↓reduceIte]
    rw [msgOffsetSinceSample_append rw cb rest h₂ (nr + 1) (acc + rw nr)]
    congr 1; simp [nReads]; omega
  | .commit _ _ _ :: rest, h₂, nr, acc => by
    simp only [List.cons_append, msgOffsetSinceSample, nReads, List.countP_cons, Bool.false_eq_true, ↓reduceIte]
    exact msgOffsetSinceSample_append rw cb rest h₂ nr _
  | .query _ :: rest, h₂, nr, acc => by
    simp only [List.cons_append, msgOffsetSinceSample, nReads, List.countP_cons, Bool.false_eq_true, ↓reduceIte]
    exact msgOffsetSinceSample_append rw cb rest h₂ nr acc
  | .grind _ :: rest, h₂, nr, acc => by
    simp only [List.cons_append, msgOffsetSinceSample, nReads, List.countP_cons, Bool.false_eq_true, ↓reduceIte]
    exact msgOffsetSinceSample_append rw cb rest h₂ nr acc

/-- Structured cap-before-sample step: either a 1-digest (`lv = 0`) cap at a 32-byte-aligned head
offset `≤ 480` immediately before `.sample`/`.fail`, or a `lv = 0` cap followed by one 8-byte
`.read` and `.sample` (`commitPartB`). -/
def CapStepOK (ht w : ℕ) (k : VerifierProgram Bool) (h : List Ev) : Prop :=
  (S.capOf ht w = 0 ∧ (k = .fail ∨ ∃ k', k = .sample k') ∧
    msgOffsetSinceSample S.rw S.capBytes h 0 0 ∈ msgHeadOffsets) ∨
  (S.capOf ht w = 0 ∧ ∃ k₁, k = .read k₁ ∧ S.rw (nReads h) = 8 ∧ ∀ y, ∃ k', k₁ y = .sample k')

/-- Every reachable `.commit` of `S.P x` satisfies `(S.atS x).CapStepOK`. -/
def CapCommitOK : Prop :=
  ∀ x h ht w k, (S.P x).Reachable h → (S.P x).after h = some (.commit ht w k) →
    (S.atS x).CapStepOK ht w k h

/-- **One step of reading a message** (words of commitments by `W`). -/
inductive Step (W : CapI → Word) : PS × Bytes → PS × Bytes → Prop
  | read {k : E → VerifierProgram Bool} {h hb : List Ev} {caps : List CapI} {msg : Bytes} :
      S.rw (nReads h) ≤ msg.length →
      Step W (⟨.read k, h, hb, caps⟩, msg)
        (⟨k (S.decE (msg.take (S.rw (nReads h)))), h ++ [.read (S.decE (msg.take (S.rw (nReads h))))],
          h ++ [.read (S.decE (msg.take (S.rw (nReads h))))], caps⟩, msg.drop (S.rw (nReads h)))
  | commit {ht w : ℕ} {k : VerifierProgram Bool} {h hb : List Ev} {caps : List CapI} {msg : Bytes} :
      S.capBytes ht w ≤ msg.length →
      S.CapStepOK ht w k h →
      Step W (⟨.commit ht w k, h, hb, caps⟩, msg)
        (⟨k, h ++ [.commit ht w (W (S.capI ht w msg))], h ++ [.commit ht w (W (S.capI ht w msg))],
          caps ++ [S.capI ht w msg]⟩, msg.drop (S.capBytes ht w))
  | «open» {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram Bool} {h hb : List Ev}
      {caps : List CapI} {msg : Bytes} {rows : List (List K)} :
      answer h i ps = some rows →
      Step W (⟨.query i ps k, h, hb, caps⟩, msg) (⟨k rows, h ++ [.query rows], hb, caps⟩, msg)

/-- Reading a message: steps. -/
abbrev Steps (W : CapI → Word) : PS × Bytes → PS × Bytes → Prop :=
  Relation.ReflTransGen (S.Step W)

end Scheme

/-- One opening on a (program, history) pair. -/
inductive OpenStep : VerifierProgram Bool × List Ev → VerifierProgram Bool × List Ev → Prop
  | mk {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram Bool} {h : List Ev}
      {rows : List (List K)} :
      answer h i ps = some rows → OpenStep (.query i ps k, h) (k rows, h ++ [.query rows])

/-- Openings only. -/
abbrev Opens : VerifierProgram Bool × List Ev → VerifierProgram Bool × List Ev → Prop :=
  Relation.ReflTransGen OpenStep

namespace Scheme

variable (S : Scheme)

/-- **A node's state**: its statement and the interactive state after its challenge. -/
structure NI where
  x : S.Stmt
  st : PS

/-- The seed node of a statement. -/
def seedNI (x : S.Stmt) : S.NI := ⟨x, ⟨S.P x, [], [], []⟩⟩

/-- The child state: the challenge of the answer `a` taken at `sample k`. -/
def childNI (x : S.Stmt) (k : E → VerifierProgram Bool) (hs hb : List Ev) (caps : List CapI)
    (a : Digest) : S.NI :=
  ⟨x, ⟨k (S.chal a), hs ++ [.sample (S.chal a)], hb, caps⟩⟩

/-- **The nodes of a log** and their states. -/
inductive IsNode (L : Log) : ℕ → S.NI → Prop
  | seed {r j : ℕ} {a₀ st : Digest} (x : S.Stmt) : r < j → L[r]? = some (toQ S.q0, a₀) →
      L[j]? = some (S.seedQ a₀ x, st) → 32 + (S.enc x).length ≤ queryCap →
      IsNode L j (S.seedNI x)
  | child {i j : ℕ} {I : S.NI} {qi : ByteArray} {ai a : Digest} {msg : Bytes}
      {k : E → VerifierProgram Bool} {hs hb : List Ev} {caps : List CapI} :
      IsNode L i I → i < j → L[i]? = some (qi, ai) →
      L[j]? = some (toQ (ai.toList ++ msg), a) → 32 + msg.length ≤ queryCap →
      (S.atS I.x).Steps (S.wordOf L) (I.st, msg) (⟨.sample k, hs, hb, caps⟩, []) →
      IsNode L j (S.childNI I.x k hs hb caps a)

/-- The node continues its group: openings reach a challenge (its continuation query is its own
answer, the empty message). -/
def Cont (I : S.NI) : Prop := ∃ k hs, Opens (I.st.p, I.st.h) (.sample k, hs)

/-- **A seed query** of the old log: `q = a₀ ‖ enc x` after `(q₀, a₀)`. -/
def SeedQ (L : Log) (q : ByteArray) (x : S.Stmt) : Prop :=
  ∃ (r : ℕ) (a₀ : Digest), L[r]? = some (toQ S.q0, a₀) ∧ q = S.seedQ a₀ x ∧ 32 + (S.enc x).length ≤ queryCap

/-- **A child query** of a node `i` of the old log, read with the old log's words. -/
def ChildQ (L : Log) (q : ByteArray) (i : ℕ) (I : S.NI) (msg : Bytes)
    (k : E → VerifierProgram Bool) (hs hb : List Ev) (caps : List CapI) : Prop :=
  S.IsNode L i I ∧ (∃ (qi : ByteArray) (ai : Digest), L[i]? = some (qi, ai) ∧ q = toQ (ai.toList ++ msg)) ∧
    32 + msg.length ≤ queryCap ∧ (S.atS I.x).Steps (S.wordOf L) (I.st, msg) (⟨.sample k, hs, hb, caps⟩, [])

/-! ## Log helpers -/

/-- Indices of a log with no collision are determined by answers. -/
theorem idx_eq_of_snd {L : Log} (hn : (L.map Prod.snd).Nodup) {i j : ℕ}
    {e e' : ByteArray × Digest} (hi : L[i]? = some e) (hj : L[j]? = some e') (h : e.2 = e'.2) :
    i = j := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
  have := (List.Nodup.getElem_inj_iff hn (hi := by simpa using hi') (hj := by simpa using hj')).mp
    (by simpa using h)
  exact this

/-- Indices of a log with no repeated query are determined by queries. -/
theorem idx_eq_of_fst {L : Log} (hn : (L.map Prod.fst).Nodup) {i j : ℕ}
    {e e' : ByteArray × Digest} (hi : L[i]? = some e) (hj : L[j]? = some e') (h : e.1 = e'.1) :
    i = j := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact (List.Nodup.getElem_inj_iff hn (hi := by simpa using hi') (hj := by simpa using hj')).mp
    (by simpa using h)

theorem nodup_fst_of_not_bad {L : Log} (hb : ¬ Bad L) : (L.map Prod.fst).Nodup := by
  by_contra h; exact hb (Or.inl (Or.inl h))

theorem nodup_logical_of_not_bad {L : Log} (hb : ¬ Bad L) : (L.map logicalAnswer).Nodup := by
  by_contra h; exact hb (Or.inr (Or.inl h))

theorem nodup_snd_of_not_bad {L : Log} (hb : ¬ Bad L) : (L.map Prod.snd).Nodup := by
  by_contra h; exact hb (Or.inl (Or.inr (Or.inl h)))

/-- A window hit between an earlier-or-equal entry and a later one is bad. -/
theorem not_inWins_of_not_bad {L : Log} (hb : ¬ Bad L) {i j : ℕ} (hij : i ≤ j)
    {e e' : ByteArray × Digest} (hi : L[i]? = some e) (hj : L[j]? = some e') :
    ¬ InWins e'.2 e.1 := by
  intro hw
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact hb (Or.inl (Or.inr (Or.inr ⟨i, j, hij, hj', hw⟩)))

/-- No answer of a later block is a window of a query of the earlier block. -/
theorem noWin_append {L L₂ : Log} (hb : ¬ Bad (L ++ L₂)) :
    ∀ e' ∈ L₂, ∀ e ∈ L, ¬ InWins e'.2 e.1 := by
  intro e' he' e he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he'
  have hiL : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
  have hjL : j < L₂.length := (List.getElem?_eq_some_iff.mp hj).1
  refine not_inWins_of_not_bad hb (i := i) (j := L.length + j) (by (clear * - hiL; omega)) ?_ ?_
  · rw [List.getElem?_append_left hiL]; exact hi
  · rw [List.getElem?_append_right (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - L j; omega)))]; simpa using hj

/-- The first entry answering `v` is not changed by entries that do not answer `v`. -/
theorem findA_append {L L₂ : Log} {v : Digest} (h : ∀ e' ∈ L₂, e'.2 ≠ v) :
    findA (L ++ L₂) v = findA L v := by
  unfold findA
  rw [List.find?_append]
  cases hf : L.find? (fun e => decide (e.2 = v)) with
  | some e => rfl
  | none =>
    simp only [Option.none_or]
    exact List.find?_eq_none.mpr fun x hx => by simpa using h x hx

theorem findA_mem {L : Log} {v : Digest} {e : ByteArray × Digest} (h : findA L v = some e) :
    e ∈ L ∧ e.2 = v :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- With no collision, the first entry answering an entry's answer is the entry. -/
theorem findA_of_mem {L : Log} (hn : (L.map Prod.snd).Nodup) {e : ByteArray × Digest}
    (he : e ∈ L) : findA L e.2 = some e := by
  cases hf : findA L e.2 with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf e he
    simp at this
  | some e' =>
    obtain ⟨he', h2⟩ := findA_mem hf
    rw [List.inj_on_of_nodup_map hn he' he h2]

theorem findProjected_mem {L : Log} {v : Digest} {e : ByteArray × Digest}
    (h : findProjected L v = some e) :
    e ∈ L ∧ logicalAnswer e = v :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem findProjected_of_mem {L : Log} (hn : (L.map logicalAnswer).Nodup)
    {e : ByteArray × Digest} (he : e ∈ L) :
    findProjected L (trimDigest e.2) = some e := by
  have label : logicalAnswer e = trimDigest e.2 := rfl
  cases hf : findProjected L (trimDigest e.2) with
  | none =>
    have h := List.find?_eq_none.mp hf e he
    simp [label] at h
  | some e' =>
    have h := findProjected_mem hf
    rw [List.inj_on_of_nodup_map hn h.1 he (h.2.trans label.symm)]

theorem findProjected_append {L L₂ : Log} {v : Digest}
    (h : ∀ e ∈ L₂, logicalAnswer e ≠ v) :
    findProjected (L ++ L₂) v = findProjected L v := by
  unfold findProjected
  rw [List.find?_append]
  cases hf : L.find? (fun e => decide (logicalAnswer e = v)) with
  | some e => rfl
  | none =>
    simp only [Option.none_or]
    exact List.find?_eq_none.mpr fun e he => by simp [h e he]

theorem child_referenced {q : ByteArray} (h : q.size = 64) (b : Nat) :
    child q b ∈ referenced q := by
  simp only [referenced, ite_eq_left h, Finset.mem_insert, Finset.mem_singleton]
  by_cases hb : b = 0 <;> simp [child, hb]

theorem descendInner_append {L L₂ : Log}
    (hL : ∀ e' ∈ L₂, ∀ e ∈ L, logicalAnswer e' ∉ referenced e.1) :
    ∀ (n : Nat) (v : Digest) (q : Nat), (∀ e' ∈ L₂, logicalAnswer e' ≠ v) →
      descendInner (L ++ L₂) n v q = descendInner L n v q := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro v q hv
    rw [descendInner, descendInner, findProjected_append hv]
    cases hf : findProjected L v with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      by_cases h64 : e.1.size = 64
      · simp only [ite_eq_left h64]
        apply ih
        intro e' he' heq
        apply hL e' he' e (findProjected_mem hf).1
        rw [heq]
        exact child_referenced h64 _
      · simp [h64]

/-- A projected child label referenced by a query cannot first appear later. -/
theorem noChild_append {L L₂ : Log} (hb : ¬ Bad (L ++ L₂)) :
    ∀ e' ∈ L₂, ∀ e ∈ L, logicalAnswer e' ∉ referenced e.1 := by
  intro e' he' e he hit
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp he'
  have hiL := (List.getElem?_eq_some_iff.mp hi).1
  have hjL := (List.getElem?_eq_some_iff.mp hj).1
  have hpos : L.length + j < (L ++ L₂).length := by simp only [List.length_append]; omega
  have hbefore : i ≤ L.length + j := by omega
  have first : (L ++ L₂)[i]? = some e := by
    rw [List.getElem?_append_left hiL]
    exact hi
  have second : (L ++ L₂)[L.length+j]? = some e' := by
    rw [List.getElem?_append_right (show L.length ≤ L.length+j by omega), Nat.add_sub_cancel_left]
    exact hj
  have first' := (List.getElem?_eq_some_iff.mp first).2
  have second' := (List.getElem?_eq_some_iff.mp second).2
  refine hb (Or.inr (Or.inr ⟨i, L.length + j, hbefore, hpos, ?_⟩))
  rwa [first',second']

theorem descendInner_cases {L : Log} : ∀ (n : Nat) (v : Digest) (q : Nat) (d : Digest),
    descendInner L n v q = some d → d = v ∨ ∃ e ∈ L, d ∈ referenced e.1 := by
  intro n
  induction n with
  | zero => intro v q d run; exact Or.inl (Option.some.inj run).symm
  | succ n ih =>
    intro v q d run
    rw [descendInner] at run
    cases hf : findProjected L v with
    | none => simp [hf] at run
    | some e =>
      by_cases h64 : e.1.size = 64
      · simp only [hf, Option.bind_some, ite_eq_left h64] at run
        rcases ih _ q d run with rfl | prev
        · exact Or.inr ⟨e, (findProjected_mem hf).1, child_referenced h64 _⟩
        · exact Or.inr prev
      · simp [hf,h64] at run

theorem projected_leaf_append {L L₂ : Log}
    (hL : ∀ e' ∈ L₂, ∀ e ∈ L, logicalAnswer e' ∉ referenced e.1)
    {e : ByteArray × Digest} (he : e ∈ L) (h64 : e.1.size = 64) (b n q : Nat) :
    (descendInner (L ++ L₂) n (child e.1 b) q).bind (findProjected (L ++ L₂)) =
      (descendInner L n (child e.1 b) q).bind (findProjected L) := by
  rw [descendInner_append hL _ _ _ (fun e' he' eq =>
    hL e' he' e he (eq.symm ▸ child_referenced h64 b))]
  cases hw : descendInner L n (child e.1 b) q with
  | none => rfl
  | some d =>
    simp only [Option.bind_some]
    apply findProjected_append
    intro e' he' eq
    rcases descendInner_cases _ _ _ _ hw with rfl | ⟨prior,hprior,hit⟩
    · exact hL e' he' e he (eq.symm ▸ child_referenced h64 b)
    · exact hL e' he' prior hprior (eq.symm ▸ hit)

theorem wordOf_append' {L L₂ : Log}
    (hL : ∀ e' ∈ L₂, ∀ e ∈ L, logicalAnswer e' ∉ referenced e.1) (ci : CapI)
    (hci : ∀ v ∈ ci.cap, ∀ e' ∈ L₂, e'.2 ≠ v) : S.wordOf (L ++ L₂) ci = S.wordOf L ci := by
  funext p
  unfold wordOf leafBytes
  congr 1
  cases hv : ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    have noCap : ∀ e' ∈ L₂, e'.2 ≠ v := hci v (List.mem_of_getElem? hv)
    cases depth : ci.ht - ci.lv with
    | zero => simp [descend, findA_append noCap]
    | succ n =>
      simp only [descend, Nat.succ_ne_zero, ite_false, findA_append noCap]
      cases hf : findA L v with
      | none => rfl
      | some e =>
        by_cases h64 : e.1.size = 64
        · simp only [Option.bind_some, ite_eq_left h64, ← Option.map_bind]
          let b := p % 2 ^ ci.ht / 2 ^ n % 2
          let q := p % 2 ^ ci.ht
          have eq := projected_leaf_append hL (findA_mem hf).1 h64 b n q
          have mapped := congrArg (fun a : Option (ByteArray × Digest) => (a.map fun e => qb e.1).getD []) eq
          simpa only [Option.map_bind, Function.comp_def, b, q] using mapped
        · simp [h64]

/-- **The first-preimage words are stable**: without bad events in `L ++ L₂`, the word under caps
whose nodes are windows of queries of `L` is the same in both logs. -/
theorem wordOf_append {L L₂ : Log} (hb : ¬ Bad (L ++ L₂)) (ci : CapI)
    (hci : ∀ v ∈ ci.cap, ∃ e ∈ L, InWins v e.1) : S.wordOf (L ++ L₂) ci = S.wordOf L ci :=
  S.wordOf_append' (noChild_append hb) ci fun v hv e' he' heq => by
    obtain ⟨e, he, hw⟩ := hci v hv
    exact noWin_append hb e' he' e he (heq ▸ hw)

/-! ## Reading messages -/

/-- `v` is one of the structured 32-byte cap windows of message `m` (at `m.length - 40` for `L0`
`cap || nonce`, or at head-relative `k ∈ msgHeadOffsets` for `L1`/`L2` `E(fold) || cap`). -/
def InMsg (v : Digest) (m : Bytes) : Prop :=
  (40 ≤ m.length ∧ v = dg (m.drop (m.length - 40))) ∨
  (∃ k ∈ msgHeadOffsets, k + 32 ≤ m.length ∧ v = dg (m.drop k))

/-- `InMsg` shifted by `d` already-consumed prefix bytes of the enclosing message. -/
def InMsgAt (d : ℕ) (v : Digest) (m : Bytes) : Prop :=
  (40 ≤ m.length ∧ v = dg (m.drop (m.length - 40))) ∨
  (∃ k ∈ msgHeadOffsets, d ≤ k ∧ (k - d) + 32 ≤ m.length ∧ v = dg (m.drop (k - d)))

theorem inMsgAt_zero (v : Digest) (m : Bytes) : InMsgAt 0 v m ↔ InMsg v m := by
  simp [InMsgAt, InMsg]

theorem dg_take_drop (b : Bytes) (n i : ℕ) (h : 32 * i + 32 ≤ n) :
    dg ((b.take n).drop (32 * i)) = dg (b.drop (32 * i)) := by
  unfold dg
  congr 1
  funext j
  have hj := j.isLt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_drop, List.getElem?_take, ite_eq_left (show 32 * i + j.val < n by (clear * - i j n h hj; omega))]

/-- The cap node of a `lv = 0` commitment sitting at offset `d` in the enclosing message (`m.length = 32`
with `d ∈ msgHeadOffsets`, or `m.length = 40` before an 8-byte nonce) satisfies `InMsgAt d`. -/
theorem capI_inMsgAt_tail {d ht w : ℕ} {m : Bytes}
    (htail : (S.capOf ht w = 0 ∧ m.length = S.capBytes ht w ∧ d ∈ msgHeadOffsets) ∨
      (S.capOf ht w = 0 ∧ m.length = 40)) :
    ∀ v ∈ (S.capI ht w m).cap, InMsgAt d v m := by
  intro v hv
  simp only [capI, digestsOf, List.mem_map, List.mem_range] at hv
  obtain ⟨i, hi, rfl⟩ := hv
  have h1 : 32 * i + 32 ≤ S.capBytes ht w := by
    unfold capBytes; have := Nat.succ_le_of_lt hi; omega
  rcases htail with ⟨hlv, hlen, hd⟩ | ⟨hlv, hlen⟩
  · rw [hlv] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    right
    refine ⟨d, hd, le_rfl, ?_, ?_⟩
    · rw [Nat.sub_self, zero_add, hlen]; unfold capBytes; rw [hlv]; decide
    · rw [Nat.sub_self]; simpa using dg_take_drop m (S.capBytes ht w) 0 h1
  · rw [hlv] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    left
    refine ⟨by omega, ?_⟩
    rw [show m.length - 40 = 0 by omega]
    simpa using dg_take_drop m (S.capBytes ht w) 0 h1

theorem inMsgAt_drop {d₁ d₂ : ℕ} {v : Digest} {m : Bytes} (hd : d₂ ≤ m.length)
    (h : InMsgAt (d₁ + d₂) v (m.drop d₂)) : InMsgAt d₁ v m := by
  rcases h with ⟨hl, rfl⟩ | ⟨k, hk, hdk, hl, rfl⟩
  · simp only [List.length_drop] at hl
    left
    refine ⟨by omega, ?_⟩
    rw [List.drop_drop, List.length_drop, show d₂ + (m.length - d₂ - 40) = m.length - 40 by omega]
  · simp only [List.length_drop] at hl
    right
    refine ⟨k, hk, by omega, by omega, ?_⟩
    rw [List.drop_drop, show d₂ + (k - (d₁ + d₂)) = k - d₁ by omega]

/-- Reading consumes a prefix: every message on the way is a suffix. -/
theorem steps_suffix {W : CapI → Word} {m₀ : Bytes} {x y : PS × Bytes} (h : S.Steps W x y)
    (hx : ∃ d, x.2 = m₀.drop d) : ∃ d, y.2 = m₀.drop d := by
  induction h with
  | refl => exact hx
  | tail _ hst ih =>
    obtain ⟨d, hd⟩ := ih
    cases hst with
    | read hl => exact ⟨d + _, by simp only at hd ⊢; rw [hd, List.drop_drop]⟩
    | commit hl _ => exact ⟨d + S.capBytes _ _, by simp only at hd ⊢; rw [hd, List.drop_drop]⟩
    | «open» hr => exact ⟨d, hd⟩

private theorem not_step_sample_aux {W : CapI → Word} {k : E → VerifierProgram Bool} {h hb : List Ev}
    {caps : List CapI} {m : Bytes} {y : PS × Bytes} :
    ¬ S.Step W (⟨.sample k, h, hb, caps⟩, m) y := by
  intro hs; cases hs

/-- **Words agreeing on the structured caps a message holds read it to a `.sample` the same way.** -/
theorem steps_congrW' {W W' : CapI → Word} {m₀ : Bytes}
    (hW : ∀ ci, (∀ v ∈ ci.cap, InMsg v m₀) → W ci = W' ci) {s : PS}
    (hOff0 : msgOffsetSinceSample S.rw S.capBytes s.h 0 0 = 0)
    {k_end : E → VerifierProgram Bool} {hs' hb' : List Ev} {caps' : List CapI}
    (h : S.Steps W (s, m₀) (⟨.sample k_end, hs', hb', caps'⟩, [])) :
    S.Steps W' (s, m₀) (⟨.sample k_end, hs', hb', caps'⟩, []) := by
  have hgen : ∀ (x y : PS × Bytes), S.Steps W x y →
      (∃ k_e, y.1.p = .sample k_e) → y.2 = [] →
      ∀ d, msgOffsetSinceSample S.rw S.capBytes x.1.h 0 0 = d →
      (∀ ci, (∀ v ∈ ci.cap, InMsgAt d v x.2) → W ci = W' ci) →
      S.Steps W' x y := by
    intro x y hst
    induction hst using Relation.ReflTransGen.head_induction_on with
    | refl => intro _ _ _ _ _; exact Relation.ReflTransGen.refl
    | head hst1 hrest ih =>
      intro hyS hyNil d hd hWx
      cases hst1 with
      | @read k h_ev hb caps m₁ hl =>
        have hd' : msgOffsetSinceSample S.rw S.capBytes (h_ev ++ [.read (S.decE (m₁.take (S.rw (nReads h_ev))))]) 0 0 =
            d + S.rw (nReads h_ev) := by
          rw [msgOffsetSinceSample_append, hd, Nat.zero_add]; rfl
        refine Relation.ReflTransGen.head (Step.read hl) ?_
        exact ih hyS hyNil _ hd' (fun ci hci => hWx ci fun v hv => inMsgAt_drop hl (hci v hv))
      | @commit ht w k h_ev hb caps m₁ hl hcapOk =>
        have htail : (S.capOf ht w = 0 ∧ m₁.length = S.capBytes ht w ∧ d ∈ msgHeadOffsets) ∨
            (S.capOf ht w = 0 ∧ m₁.length = 40) := by
          rcases hcapOk with ⟨hlv, rfl | ⟨k', rfl⟩, hdMem⟩ | ⟨hlv, k₁, rfl, hrw8, hnext⟩
          · cases hrest using Relation.ReflTransGen.head_induction_on with
            | refl => obtain ⟨k_e, hk_e⟩ := hyS; simp at hk_e
            | head hst2 _ => cases hst2
          · cases hrest using Relation.ReflTransGen.head_induction_on with
            | refl =>
              simp only at hyNil
              have hle : m₁.length ≤ S.capBytes ht w := List.drop_eq_nil_iff.mp hyNil
              exact Or.inl ⟨hlv, by omega, hd ▸ hdMem⟩
            | head hst2 _ => exact absurd hst2 S.not_step_sample_aux
          · cases hrest using Relation.ReflTransGen.head_induction_on with
            | refl =>
              obtain ⟨k_e, hk_e⟩ := hyS; simp at hk_e
            | head hst2 hrest2 =>
              cases hst2 with
              | read hl2 =>
                have hnr : nReads (h_ev ++ [Ev.commit ht w (W (S.capI ht w m₁))]) = nReads h_ev :=
                  nReads_commit h_ev ht w _
                rw [hnr, hrw8] at hl2
                obtain ⟨k₂, hk₂⟩ := hnext (S.decE ((m₁.drop (S.capBytes ht w)).take (S.rw (nReads (h_ev ++ [Ev.commit ht w (W (S.capI ht w m₁))])))))
                rw [hk₂] at hrest2
                cases hrest2 using Relation.ReflTransGen.head_induction_on with
                | refl =>
                  simp only at hyNil
                  rw [hnr, hrw8, List.drop_drop] at hyNil
                  have hcb : S.capBytes ht w = 32 := by unfold capBytes; rw [hlv]; rfl
                  rw [hcb] at hyNil hl hl2
                  have hle : m₁.length ≤ 32 + 8 := List.drop_eq_nil_iff.mp hyNil
                  simp only [List.length_drop] at hl2
                  exact Or.inr ⟨hlv, by omega⟩
                | head hst3 _ => exact absurd hst3 S.not_step_sample_aux
        have heq : W (S.capI ht w m₁) = W' (S.capI ht w m₁) :=
          hWx (S.capI ht w m₁) (S.capI_inMsgAt_tail htail)
        have hd' : msgOffsetSinceSample S.rw S.capBytes (h_ev ++ [.commit ht w (W (S.capI ht w m₁))]) 0 0 =
            d + S.capBytes ht w := by
          rw [msgOffsetSinceSample_append, hd]; rfl
        have hst' : S.Step W' (⟨.commit ht w k, h_ev, hb, caps⟩, m₁)
            (⟨k, h_ev ++ [.commit ht w (W (S.capI ht w m₁))], h_ev ++ [.commit ht w (W (S.capI ht w m₁))],
              caps ++ [S.capI ht w m₁]⟩, m₁.drop (S.capBytes ht w)) := by
          rw [heq]; exact Step.commit hl hcapOk
        exact Relation.ReflTransGen.head hst'
          (ih hyS hyNil _ hd' (fun ci hci => hWx ci fun v hv => inMsgAt_drop hl (hci v hv)))
      | @«open» i ps k h_ev hb caps m₁ rows hr =>
        have hd' : msgOffsetSinceSample S.rw S.capBytes (h_ev ++ [.query rows]) 0 0 = d := by
          rw [msgOffsetSinceSample_append, hd]; rfl
        exact Relation.ReflTransGen.head (Step.open hr) (ih hyS hyNil d hd' hWx)
  exact hgen _ _ h ⟨k_end, rfl⟩ rfl 0 hOff0 (fun ci hci => hW ci fun v hv => (inMsgAt_zero v m₀).mp (hci v hv))

/-- An empty message reads openings only. -/
theorem steps_nil_iff (W : CapI → Word) (s t : PS) :
    S.Steps W (s, []) (t, []) ↔ Opens (s.p, s.h) (t.p, t.h) ∧ t.hb = s.hb ∧ t.caps = s.caps := by
  constructor
  · intro h
    have key : ∀ y : PS × Bytes, S.Steps W (s, []) y →
        y.2 = [] ∧ Opens (s.p, s.h) (y.1.p, y.1.h) ∧ y.1.hb = s.hb ∧ y.1.caps = s.caps := by
      intro y hy
      induction hy with
      | refl => exact ⟨rfl, Relation.ReflTransGen.refl, rfl, rfl⟩
      | tail _ hst ih =>
        obtain ⟨hm, ho, hhb, hc⟩ := ih
        cases hst with
        | read hl =>
          simp only at hm; subst hm; simp only [List.length_nil] at hl
          exact absurd hl (Nat.not_le.2 (S.rw_pos _))
        | commit hl _ =>
          simp only at hm; subst hm
          simp only [List.length_nil] at hl; unfold capBytes at hl; simp at hl
        | «open» hr => exact ⟨hm, ho.tail (OpenStep.mk hr), hhb, hc⟩
    obtain ⟨-, h1, h2, h3⟩ := key _ h
    exact ⟨h1, h2, h3⟩
  · rintro ⟨ho, hhb, hc⟩
    obtain ⟨tp, th, thb, tc⟩ := t
    simp only at hhb hc ho
    subst hhb hc
    have key : ∀ y : VerifierProgram Bool × List Ev, Opens (s.p, s.h) y →
        S.Steps W (s, []) (⟨y.1, y.2, s.hb, s.caps⟩, []) := by
      intro y hy
      induction hy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih =>
        cases hst with
        | mk hr => exact ih.tail (Step.open hr)
    exact key _ ho

/-- One reading step is deterministic. -/
theorem step_det {W : CapI → Word} {x y z : PS × Bytes} (h₁ : S.Step W x y) (h₂ : S.Step W x z) :
    y = z := by
  cases h₁ <;> cases h₂ <;> simp_all

/-- A challenge state has no reading step. -/
theorem not_step_sample {W : CapI → Word} {k : E → VerifierProgram Bool} {h hb : List Ev}
    {caps : List CapI} {m : Bytes} {y : PS × Bytes} :
    ¬ S.Step W (⟨.sample k, h, hb, caps⟩, m) y := by
  intro hs; cases hs

/-- **Reading to a challenge is deterministic.** -/
theorem steps_sample_unique {W : CapI → Word} {x : PS × Bytes} {k k' : E → VerifierProgram Bool}
    {h h' hb hb' : List Ev} {caps caps' : List CapI} {m m' : Bytes}
    (h₁ : S.Steps W x (⟨.sample k, h, hb, caps⟩, m))
    (h₂ : S.Steps W x (⟨.sample k', h', hb', caps'⟩, m')) :
    k = k' ∧ h = h' ∧ hb = hb' ∧ caps = caps' ∧ m = m' := by
  have hru : Relator.RightUnique (S.Step W) := fun _ _ _ a b => S.step_det a b
  rcases Relation.ReflTransGen.total_of_right_unique hru h₁ h₂ with h3 | h3
  · rcases h3.cases_head with h4 | ⟨_, h5, -⟩
    · simp only [Prod.mk.injEq, PS.mk.injEq, VerifierProgram.sample.injEq] at h4
      exact ⟨h4.1.1, h4.1.2.1, h4.1.2.2.1, h4.1.2.2.2, h4.2⟩
    · exact absurd h5 S.not_step_sample
  · rcases h3.cases_head with h4 | ⟨_, h5, -⟩
    · simp only [Prod.mk.injEq, PS.mk.injEq, VerifierProgram.sample.injEq] at h4
      exact ⟨h4.1.1.symm, h4.1.2.1.symm, h4.1.2.2.1.symm, h4.1.2.2.2.symm, h4.2.symm⟩
    · exact absurd h5 S.not_step_sample

/-! ## The forest -/

theorem seedQ_size (a₀ : Digest) (x : S.Stmt) : (S.seedQ a₀ x).size = 32 + (S.enc x).length := by
  simp [seedQ]

/-- A node's query has at least the 32 bytes of its state. -/
theorem isNode_size {L : Log} {j : ℕ} {I : S.NI} (h : S.IsNode L j I) :
    ∃ e, L[j]? = some e ∧ 32 ≤ e.1.size := by
  cases h with
  | seed x hr h0 hq hcap => exact ⟨_, hq, by rw [S.seedQ_size]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - S x; omega))⟩
  | child hI hij hi hq hcap hs => exact ⟨_, hq, by simp⟩

theorem toQ_append_inj {a a' : Digest} {m m' : Bytes} (h : toQ (a.toList ++ m) = toQ (a'.toList ++ m')) :
    a = a' ∧ m = m' := by
  have h' := congrArg qb h
  simp only [qb_toQ] at h'
  obtain ⟨h1, h2⟩ := List.append_inj h' (by simp)
  exact ⟨Vector.toList_inj.mp h1, h2⟩

/-- Without bad events a node has one state. -/
theorem isNode_unique {L : Log} (hb : ¬ Bad L) {j : ℕ} {I I' : S.NI} :
    S.IsNode L j I → S.IsNode L j I' → I = I' := by
  intro h
  induction h generalizing I' with
  | seed x hr h0 hq hcap =>
    intro h'
    cases h' with
    | seed x' hr' h0' hq' hcap' =>
      have hrr := idx_eq_of_fst (nodup_fst_of_not_bad hb) h0 h0' rfl
      subst hrr
      rw [h0] at h0'
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h0'
      subst h0'
      rw [hq] at hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have := (toQ_append_inj hq'.1).2
      rw [S.enc_inj this]
    | child hI' hij' hi' hq' hcap' hs' =>
      exfalso
      rw [hq] at hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have ha := (toQ_append_inj hq'.1).1
      have hri := idx_eq_of_snd (nodup_snd_of_not_bad hb) h0 hi' ha
      subst hri
      obtain ⟨e, he, hsz⟩ := S.isNode_size hI'
      rw [h0] at he
      simp only [Option.some.injEq] at he
      subst he
      simp only [size_toQ] at hsz
      have := S.q0_short
      (clear * - hsz this; omega)
  | child hI hij hi hq hcap hs ih =>
    intro h'
    cases h' with
    | seed x' hr' h0' hq' hcap' =>
      exfalso
      rw [hq] at hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have ha := (toQ_append_inj hq'.1).1
      have hri := idx_eq_of_snd (nodup_snd_of_not_bad hb) hi h0' ha
      subst hri
      obtain ⟨e, he, hsz⟩ := S.isNode_size hI
      rw [h0'] at he
      simp only [Option.some.injEq] at he
      subst he
      simp only [size_toQ] at hsz
      have := S.q0_short
      (clear * - hsz this; omega)
    | child hI' hij' hi' hq' hcap' hs' =>
      rw [hq] at hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      obtain ⟨ha, hm⟩ := toQ_append_inj hq'.1
      have hii := idx_eq_of_snd (nodup_snd_of_not_bad hb) hi hi' ha
      subst hii
      have hII := ih hI'
      subst hII hm
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := (S.atS _).steps_sample_unique hs hs'
      rw [hq'.2]

/-- Every node's history is empty or ends with `.sample`, so `msgOffsetSinceSample = 0`. -/
theorem isNode_msgOffset_zero {L : Log} {j : ℕ} {I : S.NI} (h : S.IsNode L j I) :
    msgOffsetSinceSample (S.atS I.x).rw (S.atS I.x).capBytes I.st.h 0 0 = 0 := by
  cases h with
  | seed _ _ _ _ _ => rfl
  | child _ _ _ _ _ _ =>
    change msgOffsetSinceSample _ _ (_ ++ [.sample _]) 0 0 = 0
    rw [msgOffsetSinceSample_append]; rfl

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

theorem isNode_append_aux {L L₂ : Log} {j : ℕ} {I : S.NI}
    (hW : ∀ (a : Digest) (m : Bytes) (e : ByteArray × Digest), e ∈ L →
      e.1 = toQ (a.toList ++ m) → 32 + m.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v m) → S.wordOf L ci = S.wordOf (L ++ L₂) ci) :
    S.IsNode (L ++ L₂) j I → j < L.length → S.IsNode L j I := by
  intro h
  induction h with
  | seed x hr h0 hq hcap =>
    intro hj
    rw [List.getElem?_append_left (by (clear * - hr hj; omega))] at h0
    rw [List.getElem?_append_left hj] at hq
    exact IsNode.seed x hr h0 hq hcap
  | child hI hij hi hq hcap hs ih =>
    intro hj
    have hi' := hi
    rw [List.getElem?_append_left (by (clear * - hij hj; omega))] at hi'
    rw [List.getElem?_append_left hj] at hq
    refine IsNode.child (ih (by (clear * - hij hj; omega))) hij hi' hq hcap ?_
    exact (S.atS _).steps_congrW' (fun ci hci =>
      (hW _ _ _ (List.mem_of_getElem? hq) rfl hcap ci hci).symm) (S.isNode_msgOffset_zero hI) hs

theorem isNode_append_aux' {L L₂ : Log} {j : ℕ} {I : S.NI}
    (hW : ∀ (a : Digest) (m : Bytes) (e : ByteArray × Digest), e ∈ L →
      e.1 = toQ (a.toList ++ m) → 32 + m.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v m) → S.wordOf L ci = S.wordOf (L ++ L₂) ci) :
    S.IsNode L j I → S.IsNode (L ++ L₂) j I := by
  intro h
  induction h with
  | @seed r j a₀ st x hr h0 hq hcap =>
    have hj : j < L.length := (List.getElem?_eq_some_iff.mp hq).1
    have h0' : (L ++ L₂)[r]? = some (toQ S.q0, a₀) := by
      rw [List.getElem?_append_left (by (clear * - hr hj; omega))]; exact h0
    have hq' : (L ++ L₂)[j]? = some (S.seedQ a₀ x, st) := by
      rw [List.getElem?_append_left hj]; exact hq
    exact IsNode.seed x hr h0' hq' hcap
  | @child i j I qi ai a msg k hs' hb' caps hI hij hi hq hcap hs ih =>
    have hj : j < L.length := (List.getElem?_eq_some_iff.mp hq).1
    have hi' : (L ++ L₂)[i]? = some (qi, ai) := by
      rw [List.getElem?_append_left (by (clear * - hij hj; omega))]; exact hi
    have hq' : (L ++ L₂)[j]? = some (toQ (ai.toList ++ msg), a) := by
      rw [List.getElem?_append_left hj]; exact hq
    exact IsNode.child ih hij hi' hq' hcap ((S.atS _).steps_congrW' (fun ci hci =>
        hW _ _ _ (List.mem_of_getElem? hq) rfl hcap ci hci) (S.isNode_msgOffset_zero hI) hs)

/-- **The nodes are stable**: below `|L|`, the nodes of `L ++ L₂` are those of `L`. -/
theorem isNode_append {L L₂ : Log} (hb : ¬ Bad (L ++ L₂)) {j : ℕ} (hj : j < L.length) (I : S.NI) :
    S.IsNode (L ++ L₂) j I ↔ S.IsNode L j I := by
  have hW : ∀ (a : Digest) (m : Bytes) (e : ByteArray × Digest), e ∈ L →
      e.1 = toQ (a.toList ++ m) → 32 + m.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v m) → S.wordOf L ci = S.wordOf (L ++ L₂) ci := by
    intro a m e he heq hcap ci hci
    refine (S.wordOf_append hb ci fun v hv => ⟨e, he, ?_⟩).symm
    rw [heq]; exact inWins_of_inMsg hcap (hci v hv)
  exact ⟨fun h => S.isNode_append_aux hW h hj, S.isNode_append_aux' hW⟩

/-- **The nodes at a fresh entry**: a seed or a child of an old node, with old words. -/
theorem isNode_new {L : Log} {q : ByteArray} {a : Digest} (hb : ¬ Bad (L ++ [(q, a)])) (I : S.NI) :
    S.IsNode (L ++ [(q, a)]) L.length I ↔
      (∃ x, S.SeedQ L q x ∧ I = S.seedNI x) ∨
      (∃ i I₀ msg k hs hb' caps, S.ChildQ L q i I₀ msg k hs hb' caps ∧
        I = S.childNI I₀.x k hs hb' caps a) := by
  have hself : ¬ InWins a q := by
    have := not_inWins_of_not_bad hb (i := L.length) (j := L.length) le_rfl
      List.getElem?_concat_length List.getElem?_concat_length
    simpa using this
  have hW : ∀ (m : Bytes), (∃ ai : Digest, q = toQ (ai.toList ++ m)) → 32 + m.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v m) → S.wordOf L ci = S.wordOf (L ++ [(q, a)]) ci := by
    rintro m ⟨ai, rfl⟩ hcap ci hci
    refine (S.wordOf_append' (noChild_append hb) ci fun v hv e' he' heq => ?_).symm
    simp only [List.mem_singleton] at he'
    subst he'
    simp only at heq
    apply hself
    rw [heq]
    exact inWins_of_inMsg hcap (hci v hv)
  constructor
  · intro h
    cases h with
    | seed x hr h0 hq hcap =>
      left
      rw [List.getElem?_append_left hr] at h0
      rw [List.getElem?_concat_length] at hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hq
      exact ⟨x, ⟨_, _, h0, hq.1, hcap⟩, rfl⟩
    | child hI hij hi hq hcap hs =>
      right
      rw [List.getElem?_concat_length] at hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨hq1, rfl⟩ := hq
      have hi' := hi
      rw [List.getElem?_append_left hij] at hi'
      refine ⟨_, _, _, _, _, _, _, ⟨(S.isNode_append hb hij _).mp hI, ⟨_, _, hi', hq1⟩, hcap,
        (S.atS _).steps_congrW' (fun ci hci => (hW _ ⟨_, hq1⟩ hcap ci hci).symm) (S.isNode_msgOffset_zero hI) hs⟩, rfl⟩
  · rintro (⟨x, ⟨r, a₀, h0, rfl, hcap⟩, rfl⟩ | ⟨i, I₀, msg, k, hs, hb', caps,
      ⟨hI, ⟨qi, ai, hi, rfl⟩, hcap, hst⟩, rfl⟩)
    · have hr : r < L.length := (List.getElem?_eq_some_iff.mp h0).1
      exact IsNode.seed x hr (by rw [List.getElem?_append_left hr]; exact h0)
        List.getElem?_concat_length hcap
    · have hi' : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
      exact IsNode.child ((S.isNode_append hb hi' _).mpr hI) hi'
        (by rw [List.getElem?_append_left hi']; exact hi) List.getElem?_concat_length hcap
        ((S.atS _).steps_congrW' (fun ci hci => hW _ ⟨_, rfl⟩ hcap ci hci) (S.isNode_msgOffset_zero hI) hst)

/-! ## Merkle openings read the log's word -/

theorem dg_toList_append (d : Digest) (s : Bytes) : dg (d.toList ++ s) = d := by
  unfold dg
  ext i hi
  simp only [Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hi]

theorem dg_toList (d : Digest) : dg d.toList = d := by
  have := dg_toList_append d []
  rwa [List.append_nil] at this

theorem dg_drop_append (d : Digest) (s : Bytes) (hs : s.length = 32) :
    dg ((s ++ d.toList).drop 32) = d := by
  rw [List.drop_left' hs, dg_toList]

@[simp] theorem pathQuery_child (d s : Digest) (b : Nat) :
    child (pathQuery d s b) b = trimDigest d := by
  unfold child pathQuery
  by_cases h : b = 0
  · rw [ite_eq_left h, ite_eq_left h, win, qb_toQ, List.drop_zero,
      dg_toList_append, trimDigest_idempotent]
  · rw [ite_eq_right h, ite_eq_right h, win, qb_toQ,
      dg_drop_append _ _ (by simp), trimDigest_idempotent]

def stepInner (L : Log) (v : Digest) (b : Nat) : Option Digest :=
  (findProjected L v).bind fun e => if e.1.size = 64 then some (child e.1 b) else none

theorem descendInner_bottom (L : Log) : ∀ (n : Nat) (v : Digest) (q : Nat),
    descendInner L (n + 1) v q =
      (descendInner L n v (q / 2)).bind fun d => stepInner L d (q % 2) := by
  intro n
  induction n with
  | zero => intros; simp [descendInner, stepInner]
  | succ n ih =>
    intro v q
    have hdiv : q / 2 / 2 ^ n = q / 2 ^ (n + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    conv_lhs => rw [descendInner]
    conv_rhs => rw [descendInner]
    rw [hdiv]
    cases findProjected L v with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      by_cases w : e.1.size = 64 <;> simp [w, ih]

theorem descend_bottom (L : Log) (n : Nat) (v : Digest) (q : Nat) :
    descend L (n + 2) v q =
      (descend L (n + 1) v (q / 2)).bind fun d => stepInner L d (q % 2) := by
  have hdiv : q / 2 / 2 ^ n = q / 2 ^ (n + 1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
  rw [descend, descend, hdiv]
  cases findA L v with
  | none => rfl
  | some e =>
    simp only [Option.bind_some]
    by_cases w : e.1.size = 64 <;> simp [w, descendInner_bottom]

theorem stepInner_path {L : Log} (hn : (L.map logicalAnswer).Nodup)
    {e : ByteArray × Digest} (he : e ∈ L) (d s : Digest) (b : Nat)
    (hq : e.1 = pathQuery d s b) :
    stepInner L (trimDigest e.2) b = some (trimDigest d) := by
  simp [stepInner, findProjected_of_mem hn he, hq]

theorem descend_path_one {L : Log} (hn : (L.map Prod.snd).Nodup)
    {e : ByteArray × Digest} (he : e ∈ L) (d s : Digest) (q : Nat)
    (hq : e.1 = pathQuery d s (q % 2)) :
    descend L 1 e.2 q = some (trimDigest d) := by
  simp [descend, findA_of_mem hn he, hq, descendInner]

def pathDown (tag : Bool) (L : Log) (n : Nat) (top : Digest) (q : Nat) : Option Digest :=
  if tag then descend L n top q else descendInner L n (trimDigest top) q

theorem climb_inverse {L : Log} (hn : (L.map Prod.snd).Nodup)
    (hp : (L.map logicalAnswer).Nodup) (tag : Bool) :
    ∀ (n : Nat) (d : Digest) (q : Nat) (body : Bytes) (top : Digest) (rest : Bytes),
      (climb (n + 1) d q body).runLog L = some (some (top, rest)) →
      pathDown tag L (n + 1) top q = some (trimDigest d) := by
  intro n
  induction n with
  | zero =>
    intro d q body top rest run
    rw [climb] at run
    split at run
    · simp [OProg.runLog] at run
    · simp only [OProg.runLog] at run
      let query := pathQuery d (dg body) (q % 2)
      change ((L.find? fun e => decide (e.1 = query)).bind fun e =>
        some (some (e.2, body.drop 32))) = some (some (top,rest)) at run
      cases h : L.find? (fun e => decide (e.1 = query)) with
      | none => simp [h] at run
      | some e =>
        simp only [h, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at run
        cases run.1
        have he := List.mem_of_find?_eq_some h
        have hq : e.1 = query := by simpa using List.find?_some h
        cases tag
        · simpa [pathDown, descendInner_bottom, descendInner, stepInner] using
            stepInner_path hp he d (dg body) (q % 2) hq
        · exact descend_path_one hn he d (dg body) q hq
  | succ n ih =>
    intro d q body top rest run
    rw [climb] at run
    split at run
    · simp [OProg.runLog] at run
    · simp only [OProg.runLog] at run
      let query := pathQuery d (dg body) (q % 2)
      change ((L.find? fun e => decide (e.1 = query)).bind fun e =>
        (climb (n + 1) e.2 (q / 2) (body.drop 32)).runLog L) =
        some (some (top, rest)) at run
      cases h : L.find? (fun e => decide (e.1 = query)) with
      | none => simp [h] at run
      | some e =>
        simp only [h, Option.bind_some] at run
        have read := ih e.2 (q / 2) (body.drop 32) top rest run
        have he := List.mem_of_find?_eq_some h
        have hq : e.1 = query := by simpa using List.find?_some h
        have step := stepInner_path hp he d (dg body) (q % 2) hq
        cases tag
        · simp only [pathDown, Bool.false_eq_true, ite_false] at read ⊢
          rw [descendInner_bottom, read, Option.bind_some, step]
        · simp only [pathDown, ite_true] at read ⊢
          rw [descend_bottom, read, Option.bind_some, step]

/-- **Merkle openings read the log's word**: one position. -/
theorem openOne_row {L : Log} (hc : (L.map Prod.snd).Nodup) (hp : (L.map logicalAnswer).Nodup) (ci : CapI) (p : ℕ)
    (body rest : Bytes) (row : List K)
    (h : (S.openOne ci p body).runLog L = some (some (row, rest))) :
    row = S.wordOf L ci (p % 2 ^ ci.ht) := by
  rw [openOne] at h
  by_cases hl : body.length < S.lb ci
  · rw [ite_eq_left hl] at h; exact absurd h (by simp [OProg.runLog])
  · rw [ite_eq_right hl, OProg.runLog] at h
    cases hf : L.find? (fun e => decide (e.1 = toQ (body.take (S.lb ci)))) with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some e =>
      rw [hf, Option.bind_some, OProgFacts.runLog_bind] at h
      have he : e ∈ L := List.mem_of_find?_eq_some hf
      have heq : e.1 = toQ (body.take (S.lb ci)) := by simpa using List.find?_some hf
      cases hcl : (climb (ci.ht - ci.lv) e.2 (p % 2 ^ ci.ht) (body.drop (S.lb ci))).runLog L with
      | none => rw [hcl] at h; exact absurd h (by simp)
      | some r =>
        rw [hcl, Option.bind_some] at h
        rcases r with _ | ⟨top, rest'⟩
        · exact absurd h (by simp [OProg.runLog])
        · simp only [OProg.runLog] at h
          by_cases hcap : ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? = some top
          · rw [ite_eq_left hcap, Option.some.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            unfold wordOf leafBytes
            rw [Nat.mod_mod, hcap, Option.bind_some]
            cases dep : ci.ht - ci.lv with
            | zero =>
              rw [dep, climb, OProg.runLog, Option.some.injEq, Option.some.injEq, Prod.mk.injEq] at hcl
              rw [descend, Option.bind_some, ite_eq_left rfl, ← hcl.1,
                findA_of_mem hc he, Option.map_some, Option.getD_some, heq, qb_toQ]
            | succ n =>
              rw [dep] at hcl
              have down := climb_inverse hc hp true _ _ _ _ _ _ hcl
              simp only [pathDown, ite_true] at down
              rw [down, Option.bind_some, ite_eq_right (Nat.succ_ne_zero n),
                findProjected_of_mem hp he, Option.map_some, Option.getD_some, heq, qb_toQ]
          · rw [ite_eq_right hcap] at h; exact absurd h (by simp)

/-- **Merkle openings read the log's word**: an opening the compiled verifier accepts on a log
with no collision gives, at each position, the row the log's word holds there. -/
theorem openAll_rows {L : Log} (hc : (L.map Prod.snd).Nodup) (hp : (L.map logicalAnswer).Nodup) (ci : CapI) : ∀ (ps : List ℕ)
    (body rest : Bytes) (rows : List (List K)),
    (S.openAll ci ps body).runLog L = some (some (rows, rest)) →
    rows = ps.map fun p => S.wordOf L ci (p % 2 ^ ci.ht) := by
  intro ps
  induction ps with
  | nil =>
    intro body rest rows h
    simp only [openAll, OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1]
  | cons p ps ih =>
    intro body rest rows h
    simp only [openAll] at h
    rw [OProgFacts.runLog_bind] at h
    cases h1 : (S.openOne ci p body).runLog L with
    | none => simp [h1] at h
    | some r =>
      rw [h1, Option.bind_some] at h
      rcases r with _ | ⟨row, rest₁⟩
      · simp [OProg.runLog] at h
      · simp only at h
        rw [OProgFacts.runLog_bind] at h
        cases h2 : (S.openAll ci ps rest₁).runLog L with
        | none => simp [h2] at h
        | some r' =>
          rw [h2, Option.bind_some] at h
          rcases r' with _ | ⟨rs, rest₂⟩
          · simp [OProg.runLog] at h
          · simp only [OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            rw [List.map_cons, S.openOne_row hc hp ci p body rest₁ row h1, ih rest₁ rest₂ rs h2]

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

theorem escR_le_one (D : List Ev → Prop) (h : List Ev) (p : VerifierProgram Bool) :
    escR D h p ≤ 1 := by
  classical
  induction p generalizing h with
  | ret b => cases b <;> simp only [escR] <;> (try split_ifs) <;> simp
  | fail => simp [escR]
  | read k ih => simp only [escR]; split_ifs <;> simp
  | grind b k ih => simp only [escR]; split_ifs <;> simp
  | commit ht w k ih => simp only [escR]; split_ifs <;> simp
  | sample k ih =>
    simp only [escR]
    have hc : (0 : ℝ≥0) < Fintype.card E := by exact_mod_cast Fintype.card_pos
    calc (Fintype.card E : ℝ≥0)⁻¹ * ∑ c : E, escR D (h ++ [Ev.sample c]) (k c)
        ≤ (Fintype.card E : ℝ≥0)⁻¹ * ∑ _c : E, (1 : ℝ≥0) := by gcongr with c; exact ih c _
      _ = 1 := by simp [Finset.card_univ]
  | query i ps k ih =>
    simp only [escR]
    cases answer h i ps with
    | none => simp
    | some rows => exact ih rows _

/-- Openings do not change the escape probability. -/
theorem escR_opens (D : List Ev → Prop) {s t : VerifierProgram Bool × List Ev} (h : Opens s t) :
    escR D s.2 s.1 = escR D t.2 t.1 := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    rw [ih]
    cases hst with
    | mk hr => simp only [escR, hr]

/-- Openings do not change the escape probability (components). -/
theorem escR_opens' (D : List Ev → Prop) {p p' : VerifierProgram Bool} {h h' : List Ev}
    (ho : Opens (p, h) (p', h')) : escR D h p = escR D h' p' := escR_opens D ho

/-- At a challenge, the escape probability is the average over the challenge. -/
theorem escR_sample (D : List Ev → Prop) (h : List Ev) (k : E → VerifierProgram Bool) :
    escR D h (.sample k) = (Fintype.card E : ℝ≥0)⁻¹ * ∑ c : E, escR D (h ++ [Ev.sample c]) (k c) := by
  rw [escR]

/-- **A knowledge certificate** for the scheme `S` and the relation `R`. -/
structure KCert (S : Scheme) (R : Digest → Wit → Prop) where
  /-- leanVM's doom certificate of every statement's program. -/
  cert : ∀ x : S.Stmt, Cert (S.P x)
  /-- The groups' escape bound. -/
  ε : ℝ≥0
  cert_ε : ∀ x h, (S.P x).Reachable h → Boundary h → (cert x).D h → (cert x).ε h ≤ ε
  ε_lt_one : ε < 1
  /-- Luck. -/
  B : S.Stmt → List Ev → Prop
  /-- The luck bound of a group. -/
  εB : ℝ≥0
  εB_lt_one : εB < 1
  B_nil : ∀ x, ¬ B x []
  B_read : ∀ {x h k} (y : E), (S.P x).Reachable h → (S.P x).after h = some (.read k) → ¬ B x h →
    ¬ B x (h ++ [Ev.read y])
  B_commit : ∀ {x h ht w k} (word : Word), (S.P x).Reachable h →
    (S.P x).after h = some (.commit ht w k) → WellShaped w word → ¬ B x h →
    ¬ B x (h ++ [Ev.commit ht w word])
  B_group : ∀ {x h p}, (S.P x).Reachable h → Boundary h → (S.P x).after h = some p →
    ((∃ k, p = .sample k) ∨ (∃ i ps k, p = .query i ps k)) → ¬ B x h →
    esc (fun h' => ¬ B x h') h p ≤ εB
  /-- The extraction map. -/
  ext : Digest → S.Stmt → List Ev → Wit
  /-- **Extraction** from an accepting history, not lucky, outside doom at every boundary. -/
  extract : ∀ {c x h}, S.ok c x = true → (S.P x).Reachable h →
    (S.P x).after h = some (.ret true) → ¬ B x h → (∀ h', h' <+: h → Boundary h' → ¬ B x h') →
    (∀ h', h' <+: h → Boundary h' → ¬ (cert x).D h') → R c (ext c x h)

end Lvm.FS
