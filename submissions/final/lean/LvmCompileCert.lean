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
* **`isNode_append`**: without bad events or cap hits in `L ++ L₂` (caps at the offsets of a
  `CapsOK` table), the nodes of `L` and their states are those of `L ++ L₂` below `|L|` (the
  first-preimage words are stable, `wordOf_append`).
* **`isNode_new`**: under the same conditions, the nodes at a fresh entry are seeds or children of
  nodes of the old log, read with the old log's words.
* **`openAll_rows`** (Merkle): an opening the compiled verifier accepts on the log reads the rows
  of the log's word (no collision suffices).
-/

namespace Lvm.FS

open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast
open scoped NNReal

/-- An interactive state: program, history, group start, commitments. -/
structure PS where
  p : VerifierProgram Bool
  h : List Ev
  hb : List Ev
  caps : List CapI

namespace Scheme

variable (S : Scheme)

/-- **One step of reading a message** (words of commitments by `W`). -/
inductive Step (W : CapI → Word) : PS × Bytes → PS × Bytes → Prop
  | read {k : E → VerifierProgram Bool} {h hb : List Ev} {caps : List CapI} {msg : Bytes} :
      S.rw (nReads h) ≤ msg.length →
      Step W (⟨.read k, h, hb, caps⟩, msg)
        (⟨k (S.decE (msg.take (S.rw (nReads h)))), h ++ [.read (S.decE (msg.take (S.rw (nReads h))))],
          h ++ [.read (S.decE (msg.take (S.rw (nReads h))))], caps⟩, msg.drop (S.rw (nReads h)))
  | commit {ht w : ℕ} {k : VerifierProgram Bool} {h hb : List Ev} {caps : List CapI} {msg : Bytes} :
      S.capBytes ht w ≤ msg.length →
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
  by_contra h; exact hb (Or.inl h)

theorem nodup_snd_of_not_bad {L : Log} (hb : ¬ Bad L) : (L.map Prod.snd).Nodup := by
  by_contra h; exact hb (Or.inr (Or.inl h))

/-- A target hit between an earlier-or-equal entry and a later one is bad. -/
theorem not_tgt_of_not_bad {L : Log} (hb : ¬ Bad L) {i j : ℕ} (hij : i ≤ j)
    {e e' : ByteArray × Digest} (hi : L[i]? = some e) (hj : L[j]? = some e') :
    ¬ InTgt e'.2 e.1 := by
  intro hw
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact hb (Or.inr (Or.inr ⟨i, j, hij, hj', hw⟩))

/-- No answer of the later block is a half of a 64-byte query of the earlier block. -/
def HalfFree (L L₂ : Log) : Prop :=
  ∀ e' ∈ L₂, ∀ e ∈ L, e.1.size = 64 → e'.2 ≠ win e.1 0 ∧ e'.2 ≠ win e.1 32

theorem halfFree_append {L L₂ : Log} (hb : ¬ Bad (L ++ L₂)) : HalfFree L L₂ := by
  intro e' he' e he h64
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he'
  have hiL : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
  have hnt := not_tgt_of_not_bad hb (i := i) (j := L.length + j) (by (clear * - hiL; omega))
    (by rw [List.getElem?_append_left hiL]; exact hi)
    (by rw [List.getElem?_append_right (by (clear * - L j; omega))]; simpa using hj)
  refine ⟨fun h => hnt (Or.inl ⟨by rw [h64]; norm_num, by rw [h64]; unfold queryCap; norm_num, h⟩),
    fun h => hnt (Or.inr ⟨h64, h⟩)⟩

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

/-- A descent of at least one level ends at a half of a 64-byte query of the log. -/
theorem descend_succ_half {L : Log} : ∀ (n : ℕ) (v : Digest) (q : ℕ) (d : Digest),
    descend L (n + 1) v q = some d → ∃ e ∈ L, e.1.size = 64 ∧ (d = win e.1 0 ∨ d = win e.1 32) := by
  intro n
  induction n with
  | zero =>
    intro v q d h
    rw [descend] at h
    cases hf : findA L v with
    | none => rw [hf, Option.bind_none] at h; exact absurd h (by simp)
    | some e =>
      rw [hf, Option.bind_some] at h
      by_cases h64 : e.1.size = 64
      · rw [ite_eq_left h64, descend, Option.some.injEq] at h
        refine ⟨e, (findA_mem hf).1, h64, ?_⟩
        subst h
        split_ifs <;> simp
      · rw [ite_eq_right h64] at h; exact absurd h (by simp)
  | succ n ih =>
    intro v q d h
    rw [descend] at h
    cases hf : findA L v with
    | none => rw [hf, Option.bind_none] at h; exact absurd h (by simp)
    | some e =>
      rw [hf, Option.bind_some] at h
      by_cases h64 : e.1.size = 64
      · rw [ite_eq_left h64] at h; exact ih _ q d h
      · rw [ite_eq_right h64] at h; exact absurd h (by simp)

/-- **Stability of the descent** from a digest no later entry answers. -/
theorem descend_append {L L₂ : Log} (hL : HalfFree L L₂) :
    ∀ (n : ℕ) (v : Digest) (q : ℕ), (∀ e' ∈ L₂, e'.2 ≠ v) →
      descend (L ++ L₂) n v q = descend L n v q := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro v q hv
    rw [descend, descend, findA_append hv]
    cases hf : findA L v with
    | none => rfl
    | some e =>
      rw [Option.bind_some, Option.bind_some]
      by_cases h64 : e.1.size = 64
      · rw [ite_eq_left h64, ite_eq_left h64]
        apply ih
        intro e' he' heq
        have := hL e' he' e (findA_mem hf).1 h64
        split_ifs at heq
        exacts [this.1 heq, this.2 heq]
      · rw [ite_eq_right h64, ite_eq_right h64]

/-- **Stability of a descent from a cap node** that no later 64-byte query answers. -/
theorem descend_append_succ {L L₂ : Log} (hL : HalfFree L L₂) (n : ℕ) (v : Digest) (q : ℕ)
    (hv : ∀ e' ∈ L₂, e'.2 = v → e'.1.size ≠ 64) :
    descend (L ++ L₂) (n + 1) v q = descend L (n + 1) v q := by
  rw [descend, descend]
  unfold findA
  rw [List.find?_append]
  cases hf : L.find? (fun e => decide (e.2 = v)) with
  | some e =>
    simp only [Option.some_or, Option.bind_some]
    by_cases h64 : e.1.size = 64
    · rw [ite_eq_left h64, ite_eq_left h64]
      apply descend_append hL
      intro e' he' heq
      have := hL e' he' e (List.mem_of_find?_eq_some hf) h64
      split_ifs at heq
      exacts [this.1 heq, this.2 heq]
    · rw [ite_eq_right h64, ite_eq_right h64]
  | none =>
    simp only [Option.none_or, Option.bind_none]
    cases hf₂ : L₂.find? (fun e => decide (e.2 = v)) with
    | none => rfl
    | some e' =>
      have hv' : e'.2 = v := by simpa using List.find?_some hf₂
      rw [Option.bind_some, ite_eq_right (hv e' (List.mem_of_find?_eq_some hf₂) hv')]

/-- **The first-preimage words are stable**: under a cap below its height whose nodes no later 64-byte
query answers, the word is the same in both logs. -/
theorem wordOf_append {L L₂ : Log} (hL : HalfFree L L₂) (ci : CapI) (hlt : ci.lv < ci.ht)
    (hci : ∀ v ∈ ci.cap, ∀ e' ∈ L₂, e'.2 = v → e'.1.size ≠ 64) :
    S.wordOf (L ++ L₂) ci = S.wordOf L ci := by
  funext p
  unfold wordOf leafBytes
  congr 1
  obtain ⟨n, hn⟩ : ∃ n, ci.ht - ci.lv = n + 1 := ⟨ci.ht - ci.lv - 1, by (clear * - hlt; omega)⟩
  cases hv : ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    rw [hn, descend_append_succ hL n v _ (hci v (List.mem_of_getElem? hv))]
    cases hd : descend L (n + 1) v (p % 2 ^ ci.ht) with
    | none => rfl
    | some d =>
      simp only [Option.bind_some]
      rw [findA_append]
      intro e' he' heq
      obtain ⟨e, he, h64, hd'⟩ := descend_succ_half _ _ _ _ hd
      have := hL e' he' e he h64
      rcases hd' with rfl | rfl
      exacts [this.1 heq, this.2 heq]

/-! ## Reading messages -/

theorem dg_take_drop (b : Bytes) (n i : ℕ) (h : 32 * i + 32 ≤ n) :
    dg ((b.take n).drop (32 * i)) = dg (b.drop (32 * i)) := by
  unfold dg
  congr 1
  funext j
  have hj := j.isLt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_drop, List.getElem?_take, ite_eq_left (show 32 * i + j.val < n by (clear * - i j n h hj; omega))]

/-- Reading only appends commitments. -/
theorem steps_caps {W : CapI → Word} {x y : PS × Bytes} (h : S.Steps W x y) :
    ∃ new, y.1.caps = x.1.caps ++ new := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | tail _ hst ih =>
    obtain ⟨new, hn⟩ := ih
    cases hst with
    | read hl => exact ⟨new, hn⟩
    | commit hl => exact ⟨new ++ [_], by simp only at hn ⊢; rw [hn, List.append_assoc]⟩
    | «open» hr => exact ⟨new, hn⟩

/-- **Words agreeing on the commitments a reading appends read it the same way.** -/
theorem steps_congrW {W W' : CapI → Word} {x y : PS × Bytes} (h : S.Steps W x y)
    (hW : ∀ ci ∈ y.1.caps.drop x.1.caps.length, W ci = W' ci) : S.Steps W' x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxy hyz ih =>
    obtain ⟨new, hn⟩ := S.steps_caps hxy
    obtain ⟨t, ht⟩ := S.steps_caps (Relation.ReflTransGen.single hyz)
    refine Relation.ReflTransGen.tail (ih fun ci hci => hW ci ?_) ?_
    · rw [ht, List.drop_append_of_le_length (by rw [hn]; simp)]
      exact List.mem_append_left _ hci
    · cases hyz with
      | read hl => exact Step.read hl
      | commit hl =>
        rename_i ht' w k h hb caps msg
        have heq : W (S.capI ht' w msg) = W' (S.capI ht' w msg) := by
          apply hW
          simp only at hn ⊢
          rw [hn, List.append_assoc, List.drop_left]
          simp
        rw [heq]; exact Step.commit hl
      | «open» hr => exact Step.open hr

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
        | commit hl =>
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

/-! ## Stability of the forest -/

theorem after_append {α : Type} (p : VerifierProgram α) (h l : List Ev) :
    p.after (h ++ l) = (p.after h).bind fun p' => p'.after l := by
  induction h generalizing p with
  | nil => simp [VerifierProgram.after]
  | cons e h ih =>
    cases p <;> cases e <;> simp only [List.cons_append, VerifierProgram.after, ih,
      Option.bind_none] <;> split_ifs <;> simp

theorem after_nil {α : Type} (p : VerifierProgram α) : p.after [] = some p := by
  cases p <;> rfl

theorem after_snoc {P p : VerifierProgram Bool} {h : List Ev} (hp : P.after h = some p) (e : Ev) :
    P.after (h ++ [e]) = p.after [e] := by
  rw [after_append, hp, Option.bind_some]

/-- Reading keeps the state's program the history's. -/
theorem steps_after {P : VerifierProgram Bool} {W : CapI → Word} {s : PS} {m : Bytes}
    (ha : P.after s.h = some s.p) : ∀ y : PS × Bytes, S.Steps W (s, m) y → P.after y.1.h = some y.1.p := by
  intro y hy
  induction hy with
  | refl => exact ha
  | tail hxy hst ih =>
    cases hst with
    | read hl =>
      rename_i k h hb caps msg
      have ha' := after_snoc ih (Ev.read (S.decE (msg.take (S.rw (nReads h)))))
      simp only [VerifierProgram.after] at ha'
      exact ha'
    | commit hl =>
      rename_i ht w k h hb caps msg
      have ha' := after_snoc ih (Ev.commit ht w (W (S.capI ht w msg)))
      simp only [VerifierProgram.after] at ha'
      exact ha'
    | «open» hr =>
      rename_i i ps k h hb caps msg rows
      have ha' := after_snoc ih (Ev.query rows)
      simp only [VerifierProgram.after] at ha'
      exact ha'

/-- A node's history: empty (a seed) or ending at its challenge. -/
def NodeHist (h : List Ev) : Prop := h = [] ∨ ∃ h' c, h = h' ++ [Ev.sample c]

/-- **A node's state** is its program's after its history, which is a node history. -/
theorem node_after {L : Log} {j : ℕ} {I : S.NI} (h : S.IsNode L j I) :
    (S.P I.x).after I.st.h = some I.st.p ∧ NodeHist I.st.h := by
  induction h with
  | seed x hr h0 hq hcap => exact ⟨after_nil _, Or.inl rfl⟩
  | child hI hij hi hq hcap hs ih =>
    rename_i i j I qi ai a msg k hs' hb caps
    have ha := (S.atS I.x).steps_after (P := S.P I.x) ih.1 _ hs
    have ha' := after_snoc ha (Ev.sample (S.chal a))
    simp only [VerifierProgram.after] at ha'
    exact ⟨ha', Or.inr ⟨_, _, rfl⟩⟩

/-- **The commitments a node's message appends** (`Fmt.capsOK`): below their height, with nodes at the
offsets `offs` of the message's length. -/
def CapsOK (offs : ℕ → List ℕ) : Prop :=
  ∀ {x : S.Stmt} {st : PS} {W : CapI → Word} {m : Bytes} {k : E → VerifierProgram Bool}
    {hs hb : List Ev} {caps : List CapI}, (S.P x).after st.h = some st.p → NodeHist st.h →
    (S.atS x).Steps W (st, m) (⟨.sample k, hs, hb, caps⟩, []) →
    ∀ ci ∈ caps.drop st.caps.length, ci.lv < ci.ht ∧ ∀ v ∈ ci.cap, ∃ o ∈ offs m.length, v = dg (m.drop o)

/-- A message's window at `o` is its query's at `32 + o`. -/
theorem win_toQ (a : Digest) (m : Bytes) (o : ℕ) : win (toQ (a.toList ++ m)) (32 + o) = dg (m.drop o) := by
  unfold win
  rw [qb_toQ, List.drop_append,
    List.drop_eq_nil_of_le (show a.toList.length ≤ 32 + o by rw [Vector.length_toList]; (clear * -; omega)),
    List.nil_append, Vector.length_toList, show 32 + o - 32 = o by (clear * -; omega)]

/-- **A node's message reads the same in both logs** when no later 64-byte query answers a cap node it
appends. -/
theorem steps_stable {offs : ℕ → List ℕ} (hC : S.CapsOK offs) {L L₂ : Log} (hH : HalfFree L L₂)
    {x : S.Stmt} {st : PS} {m : Bytes} {k : E → VerifierProgram Bool} {hs hb : List Ev} {caps : List CapI}
    (ha : (S.P x).after st.h = some st.p) (hn : NodeHist st.h)
    (hf : ∀ o ∈ offs m.length, ∀ e' ∈ L₂, e'.2 = dg (m.drop o) → e'.1.size ≠ 64) :
    (S.atS x).Steps (S.wordOf (L ++ L₂)) (st, m) (⟨.sample k, hs, hb, caps⟩, []) ↔
      (S.atS x).Steps (S.wordOf L) (st, m) (⟨.sample k, hs, hb, caps⟩, []) := by
  have key : ∀ ci, (ci.lv < ci.ht ∧ ∀ v ∈ ci.cap, ∃ o ∈ offs m.length, v = dg (m.drop o)) →
      S.wordOf (L ++ L₂) ci = S.wordOf L ci := by
    rintro ci ⟨hlt, hv⟩
    refine S.wordOf_append hH ci hlt fun v hv' e' he' heq => ?_
    obtain ⟨o, ho, rfl⟩ := hv v hv'
    exact hf o ho e' he' heq
  constructor
  · intro h
    exact (S.atS x).steps_congrW h fun ci hci => key ci (hC ha hn h ci hci)
  · intro h
    exact (S.atS x).steps_congrW h fun ci hci => (key ci (hC ha hn h ci hci)).symm

/-- An old node's cap nodes are answered by no 64-byte query of a later block without cap hits. -/
theorem capFree_append {offs : ℕ → List ℕ} {L L₂ : Log} (hc : ¬ CapHit offs (L ++ L₂)) {j : ℕ}
    {a ai : Digest} {m : Bytes} (hq : L[j]? = some (toQ (ai.toList ++ m), a)) :
    ∀ o ∈ offs m.length, ∀ e' ∈ L₂, e'.2 = dg (m.drop o) → e'.1.size ≠ 64 := by
  intro o ho e' he' heq h64
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp he'
  have hjL : j < L.length := (List.getElem?_eq_some_iff.mp hq).1
  have hj'L : j' < L₂.length := (List.getElem?_eq_some_iff.mp hj').1
  have e1 : (L ++ L₂)[L.length + j']'(by simp; (clear * - hj'L; omega)) = e' := by
    rw [List.getElem_append_right (by (clear * -; omega))]
    simpa using (List.getElem?_eq_some_iff.mp hj').2
  have e2 : (L ++ L₂)[j]'(by simp; (clear * - hjL; omega)) = (toQ (ai.toList ++ m), a) := by
    rw [List.getElem_append_left hjL]
    exact (List.getElem?_eq_some_iff.mp hq).2
  apply hc
  refine ⟨j, L.length + j', by (clear * - hjL; omega), by simp; (clear * - hj'L; omega), ?_, o, ?_, ?_⟩
  · rw [e1]; exact h64
  · rw [e2]; simpa using ho
  · rw [e1, e2, win_toQ]; exact heq

/-- A fresh child query's cap nodes are not its own answer without cap hits. -/
theorem capFree_new {offs : ℕ → List ℕ} {L : Log} {q : ByteArray} {a ai : Digest} {m : Bytes}
    (hc : ¬ CapHit offs (L ++ [(q, a)])) (hq : q = toQ (ai.toList ++ m)) :
    ∀ o ∈ offs m.length, ∀ e' ∈ [(q, a)], e'.2 = dg (m.drop o) → e'.1.size ≠ 64 := by
  intro o ho e' he' heq h64
  simp only [List.mem_singleton] at he'
  subst he'
  have e1 : (L ++ [(q, a)])[L.length]'(by simp) = (q, a) := List.getElem_concat_length rfl _
  apply hc
  refine ⟨L.length, L.length, le_rfl, by simp, ?_, o, ?_, ?_⟩
  · rw [e1]; exact h64
  · rw [e1]; subst hq; simpa using ho
  · rw [e1]; subst hq; rw [win_toQ]; exact heq

/-- **The nodes are stable**: below `|L|`, the nodes of `L ++ L₂` are those of `L`. -/
theorem isNode_append {offs : ℕ → List ℕ} (hC : S.CapsOK offs) {L L₂ : Log} (hb : ¬ Bad (L ++ L₂))
    (hc : ¬ CapHit offs (L ++ L₂)) {j : ℕ} (hj : j < L.length) (I : S.NI) :
    S.IsNode (L ++ L₂) j I ↔ S.IsNode L j I := by
  have hH := halfFree_append hb
  have h1 : ∀ {j I}, S.IsNode (L ++ L₂) j I → j < L.length → S.IsNode L j I := by
    intro j I h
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
      have hI' := ih (by (clear * - hij hj; omega))
      obtain ⟨ha, hn⟩ := S.node_after hI'
      exact IsNode.child hI' hij hi' hq hcap
        ((S.steps_stable hC hH ha hn (capFree_append hc hq)).mp hs)
  have h2 : ∀ {j I}, S.IsNode L j I → S.IsNode (L ++ L₂) j I := by
    intro j I h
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
      obtain ⟨ha, hn⟩ := S.node_after hI
      exact IsNode.child ih hij hi' hq' hcap
        ((S.steps_stable hC hH ha hn (capFree_append hc hq)).mpr hs)
  exact ⟨fun h => h1 h hj, h2⟩

/-- **The nodes at a fresh entry**: a seed or a child of an old node, with old words. -/
theorem isNode_new {offs : ℕ → List ℕ} (hC : S.CapsOK offs) {L : Log} {q : ByteArray} {a : Digest}
    (hb : ¬ Bad (L ++ [(q, a)])) (hc : ¬ CapHit offs (L ++ [(q, a)])) (I : S.NI) :
    S.IsNode (L ++ [(q, a)]) L.length I ↔
      (∃ x, S.SeedQ L q x ∧ I = S.seedNI x) ∨
      (∃ i I₀ msg k hs hb' caps, S.ChildQ L q i I₀ msg k hs hb' caps ∧
        I = S.childNI I₀.x k hs hb' caps a) := by
  have hH := halfFree_append hb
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
      have hIL := (S.isNode_append hC hb hc hij _).mp hI
      obtain ⟨ha, hn⟩ := S.node_after hIL
      refine ⟨_, _, _, _, _, _, _, ⟨hIL, ⟨_, _, hi', hq1⟩, hcap,
        (S.steps_stable hC hH ha hn (capFree_new hc hq1)).mp hs⟩, rfl⟩
  · rintro (⟨x, ⟨r, a₀, h0, rfl, hcap⟩, rfl⟩ | ⟨i, I₀, msg, k, hs, hb', caps,
      ⟨hI, ⟨qi, ai, hi, rfl⟩, hcap, hst⟩, rfl⟩)
    · have hr : r < L.length := (List.getElem?_eq_some_iff.mp h0).1
      exact IsNode.seed x hr (by rw [List.getElem?_append_left hr]; exact h0)
        List.getElem?_concat_length hcap
    · have hi' : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨ha, hn⟩ := S.node_after hI
      exact IsNode.child ((S.isNode_append hC hb hc hi' _).mpr hI) hi'
        (by rw [List.getElem?_append_left hi']; exact hi) List.getElem?_concat_length hcap
        ((S.steps_stable hC hH ha hn (capFree_new hc rfl)).mpr hst)

/-! ## Merkle openings read the log's word -/

/-- One level of descent, at the bottom. -/
def stepDown (L : Log) (d : Digest) (b : ℕ) : Option Digest :=
  (findA L d).bind fun e => if e.1.size = 64 then some (if b = 0 then win e.1 0 else win e.1 32)
    else none

/-- Peel the bottom level of a descent. -/
theorem descend_succ_bottom (L : Log) : ∀ (n : ℕ) (v : Digest) (q : ℕ),
    descend L (n + 1) v q = (descend L n v (q / 2)).bind fun d => stepDown L d (q % 2) := by
  intro n
  induction n with
  | zero =>
    intro v q
    simp only [descend, Option.bind_some, stepDown, pow_zero, Nat.div_one]
  | succ n ih =>
    intro v q
    have hdiv : q / 2 / 2 ^ n = q / 2 ^ (n + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    conv_lhs => rw [descend]
    conv_rhs => rw [descend]
    rw [hdiv]
    cases findA L v with
    | none => rfl
    | some e =>
      rw [Option.bind_some, Option.bind_some]
      by_cases h64 : e.1.size = 64
      · rw [ite_eq_left h64, ite_eq_left h64, ih]
      · rw [ite_eq_right h64, ite_eq_right h64]; rfl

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

/-- **The verifier's climb is the log's descent** (no collision). -/
theorem climb_descend {L : Log} (hc : (L.map Prod.snd).Nodup) : ∀ (n : ℕ) (d : Digest) (q : ℕ)
    (body : Bytes) (top : Digest) (rest : Bytes),
    (climb n d q body).runLog L = some (some (top, rest)) → descend L n top q = some d := by
  intro n
  induction n with
  | zero =>
    intro d q body top rest h
    rw [climb, OProg.runLog, Option.some.injEq, Option.some.injEq, Prod.mk.injEq] at h
    rw [descend, h.1]
  | succ n ih =>
    intro d q body top rest h
    rw [climb] at h
    by_cases hl : body.length < 32
    · rw [ite_eq_left hl] at h; exact absurd h (by simp [OProg.runLog])
    · rw [ite_eq_right hl, OProg.runLog] at h
      cases hf : L.find? (fun e => decide (e.1 = toQ (if q % 2 = 0 then d.toList ++ body.take 32
          else body.take 32 ++ d.toList))) with
      | none => rw [hf] at h; exact absurd h (by simp)
      | some e =>
        rw [hf, Option.bind_some] at h
        have he : e ∈ L := List.mem_of_find?_eq_some hf
        have heq : e.1 = toQ (if q % 2 = 0 then d.toList ++ body.take 32
            else body.take 32 ++ d.toList) := by simpa using List.find?_some hf
        have h1 := ih e.2 (q / 2) _ top rest h
        rw [descend_succ_bottom, h1, Option.bind_some]
        have hlen : (body.take 32).length = 32 := by simp; (clear * - hl; omega)
        have hsz : e.1.size = 64 := by
          rw [heq, size_toQ]
          by_cases hq : q % 2 = 0
          · rw [ite_eq_left hq, List.length_append, Vector.length_toList, hlen]
          · rw [ite_eq_right hq, List.length_append, Vector.length_toList, hlen]
        rw [stepDown, findA_of_mem hc he, Option.bind_some, ite_eq_left hsz]
        congr 1
        by_cases hq : q % 2 = 0
        · rw [ite_eq_left hq]; unfold win; rw [heq, ite_eq_left hq, qb_toQ, List.drop_zero]
          exact dg_toList_append d _
        · rw [ite_eq_right hq]; unfold win; rw [heq, ite_eq_right hq, qb_toQ]
          exact dg_drop_append d _ hlen

/-- **Merkle openings read the log's word**: one position. -/
theorem openOne_row {L : Log} (hc : (L.map Prod.snd).Nodup) (ci : CapI) (p : ℕ)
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
            have hd := climb_descend hc _ _ _ _ _ _ hcl
            unfold wordOf leafBytes
            rw [Nat.mod_mod, hcap, Option.bind_some, hd, Option.bind_some, findA_of_mem hc he,
              Option.map_some, Option.getD_some, heq, qb_toQ]
          · rw [ite_eq_right hcap] at h; exact absurd h (by simp)

/-- **Merkle openings read the log's word**: an opening the compiled verifier accepts on a log
with no collision gives, at each position, the row the log's word holds there. -/
theorem openAll_rows {L : Log} (hc : (L.map Prod.snd).Nodup) (ci : CapI) : ∀ (ps : List ℕ)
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
            rw [List.map_cons, S.openOne_row hc ci p body rest₁ row h1, ih rest₁ rest₂ rs h2]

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
