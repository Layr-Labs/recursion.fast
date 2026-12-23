import Lvm6NodeTail
import Lvm6NodeChildOk
import Lvm6QCRun
import Lvm6WhirFollow
import TerminalHorner10
import Lvm6QCFinB
import Lvm6QCFinE
import TerminalHorner
import Lvm6NodeDeploy
import Lvm6FormatP17

section
-- Lvm6NodeTailW
section
-- Lvm6NodeTailQ
-- New for lvm6 (WP N4-tail). `RunsO → afterV` with openings: the one check `replay` makes that `after` does not
-- (an opening value's commitment index and positions are the ones the program asks for), as `QAgree`.

/-!
# `afterV` with openings (WP N4-tail)

`after` on events never sees an opening's `(i, ps)` (the event `.query rows` carries the rows only), `afterV`
(`replay`) checks them against the value `.rows i ps r`. **`QAgree p vs`**: walking `p` along `vs`, every
opening value carries the index and positions of the program's query at that point. **`afterV_of_after_q`**:
`after` on the events plus `QAgree` gives `afterV`; **`afterV_of_runsO_q`**: CC's `RunsO` on matching values
with `QAgree` returns on them. `qAgree_of_noRows`, `qAgree_bind_append` and `qAgree_query` decompose
`QAgree` along a program's binds.
-/

set_option autoImplicit false

namespace Lvm6.Node

open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open LeanVM.Parameters

/-- **The opening values carry the program's queries**: walking `p` along `vs`, each `.rows i' ps' r` met at
a `.query i ps` has `i' = i` and `ps' = ps` (nothing is asked elsewhere). -/
def QAgree {α : Type} : VerifierProgram α → List V.Val → Prop
  | .read k, .e x :: tr => QAgree (k x) tr
  | .sample k, .c x :: tr => QAgree (k x) tr
  | .commit ht w k, .cap ht' w' :: tr => ht = ht' ∧ w = w' → QAgree k tr
  | .query i ps k, .rows i' ps' r :: tr => i = i' ∧ ps = ps' ∧ QAgree (k r) tr
  | _, _ => True

/-- **`after` on the events and `QAgree` give `afterV`.** -/
theorem afterV_of_after_q {α : Type} : ∀ (p : VerifierProgram α) (vs : List V.Val) {q : VerifierProgram α},
    QAgree p vs → p.after (vs.map toEv) = some q → afterV p vs = some q
  | p, [], _, _, h => by simpa [afterV, VerifierProgram.after] using h
  | p, v :: vs, _, hq, h => by
    cases p <;> cases v <;> simp only [List.map_cons, toEv, VerifierProgram.after, reduceCtorEq] at h
    all_goals first
      | exact afterV_of_after_q _ vs hq h
      | (split at h
         · rename_i hc
           simp only [afterV, hc, and_self, ↓reduceIte]
           exact afterV_of_after_q _ vs (hq hc) h
         · simp at h)
      | (obtain ⟨rfl, rfl, hq⟩ := hq
         simp only [afterV, and_self, ↓reduceIte]
         exact afterV_of_after_q _ vs hq h)

/-- **A phase that `RunsO` on its slots returns on matching values whose openings agree.** -/
theorem afterV_of_runsO_q {β : Type} {M : Mem} {lay : List QC.OEv} {p : VerifierProgram β} {P : β → Prop}
    (h : QC.RunsO M lay p P) (hp : QC.PowLayO M lay) {vs : List V.Val}
    (he : QC.OEvMatch M lay (vs.map toEv)) (hq : QAgree p vs) :
    ∃ out, afterV p vs = some (.ret out) ∧ P out := by
  obtain ⟨out, h1, h2⟩ := h hp _ he
  exact ⟨out, afterV_of_after_q p vs hq h1, h2⟩

/-- Without opening values, `QAgree` holds. -/
theorem qAgree_of_noRows {α : Type} : ∀ (p : VerifierProgram α) (vs : List V.Val), NoRows vs → QAgree p vs
  | p, [], _ => by cases p <;> trivial
  | p, v :: vs, hn => by
    have hn' : NoRows vs := fun w hw ↦ hn w (List.mem_cons_of_mem _ hw)
    cases v with
    | rows i ps r => exact absurd rfl (hn _ (by simp) i ps r)
    | _ => cases p <;> first | trivial | exact qAgree_of_noRows _ vs hn' |
        exact fun _ ↦ qAgree_of_noRows _ vs hn'

/-- An opening at the query's index and positions. -/
theorem qAgree_query {α : Type} {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α}
    {r : List (List K)} {tr : List V.Val} (h : QAgree (k r) tr) :
    QAgree (.query i ps k) (.rows i ps r :: tr) :=
  ⟨rfl, rfl, h⟩

/-- **`QAgree` along a bind**: on the first part up to a return, then on the continuation. -/
theorem qAgree_bind_append {α β : Type} (f : α → VerifierProgram β) : ∀ (p : VerifierProgram α)
    (l₁ l₂ : List V.Val) {a : α}, QAgree p l₁ → afterV p l₁ = some (.ret a) → QAgree (f a) l₂ →
      QAgree (p >>= f) (l₁ ++ l₂)
  | p, [], l₂, _, _, h, h2 => by
    simp only [afterV, Option.some.injEq] at h
    subst h
    exact h2
  | p, v :: l₁, l₂, _, h1, h, h2 => by
    cases p <;> cases v <;> simp only [afterV, reduceCtorEq] at h
    all_goals first
      | exact qAgree_bind_append f _ l₁ l₂ h1 h h2
      | (split at h
         · rename_i hc
           exact fun _ ↦ qAgree_bind_append f _ l₁ l₂ (h1 hc) h h2
         · simp at h)
      | (split at h
         · rename_i hc
           obtain ⟨rfl, rfl⟩ := hc
           exact ⟨rfl, rfl, qAgree_bind_append f _ l₁ l₂ h1.2.2 h h2⟩
         · simp at h)

/-! ## Query nodes asking for a function of the events -/

/-- **Every query node `p` reaches asks for `F` of the events so far** (`E` before `p`, then `l`). -/
def QN (F : List Ev → ℕ × List ℕ) {α : Type} (p : VerifierProgram α) (E : List Ev) : Prop :=
  ∀ l i ps k, p.after l = some (.query i ps k) → (i, ps) = F (E ++ l)

/-- **V1's opening values are `F`'s**: each `.rows i ps r` of `vs` carries `F` of the events before it. -/
def RowsF (F : List Ev → ℕ × List ℕ) (E : List Ev) (vs : List V.Val) : Prop :=
  ∀ pre i ps r post, vs = pre ++ V.Val.rows i ps r :: post → (i, ps) = F (E ++ pre.map toEv)

theorem rowsF_cons {F : List Ev → ℕ × List ℕ} {E : List Ev} {v : V.Val} {tr : List V.Val}
    (h : RowsF F E (v :: tr)) : RowsF F (E ++ [toEv v]) tr := by
  intro pre i ps r post he
  have := h (v :: pre) i ps r post (by rw [he]; rfl)
  rw [this, List.map_cons, List.append_assoc]
  rfl

theorem qn_step {F : List Ev → ℕ × List ℕ} {α : Type} {p q : VerifierProgram α} {E : List Ev} {e : Ev}
    (h : QN F p E) (hs : ∀ l, p.after (e :: l) = q.after l) : QN F q (E ++ [e]) := by
  intro l i ps k hq
  rw [← hs] at hq
  rw [h _ i ps k hq, List.append_assoc]
  rfl

/-- **`QAgree` from the program's and V1's sides** of the same `F`. -/
theorem qAgree_of_qn (F : List Ev → ℕ × List ℕ) {α : Type} :
    ∀ (p : VerifierProgram α) (vs : List V.Val) (E : List Ev), QN F p E → RowsF F E vs → QAgree p vs
  | p, [], _, _, _ => by cases p <;> trivial
  | p, v :: tr, E, hq, hr => by
    have hr' := rowsF_cons hr
    cases p <;> cases v
    all_goals first
      | trivial
      | exact qAgree_of_qn F _ tr _ (qn_step hq fun _ ↦ rfl) hr'
      | (intro hc
         obtain ⟨rfl, rfl⟩ := hc
         refine qAgree_of_qn F _ tr _ (qn_step hq fun l ↦ ?_) hr'
         simp [toEv, VerifierProgram.after])
      | (rename_i i ps k i' ps' r
         have e1 := hq [] i ps k rfl
         have e2 := hr [] i' ps' r tr rfl
         rw [List.map_nil, ← e1] at e2
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
         exact ⟨rfl, rfl, qAgree_of_qn F _ tr _ (qn_step hq fun _ ↦ rfl) hr'⟩)

/-- **`QN` along a bind.** -/
theorem qn_bind {F : List Ev → ℕ × List ℕ} {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {E : List Ev} (hp : QN F p E) (hf : ∀ l a, p.after l = some (.ret a) → QN F (f a) (E ++ l)) :
    QN F (p >>= f) E := by
  intro l i ps k h
  rcases VerifierProgram.after_bind_cases f h with ⟨q, hq, he⟩ | ⟨a, l₁, l₂, rfl, h1, -, h2⟩
  · cases q with
    | ret a =>
      have he' : VerifierProgram.query i ps k = f a := he
      exact (hf l a hq [] i ps k (by rw [← he']; rfl)).trans (by rw [List.append_nil])
    | query i' ps' k' =>
      simp only [VerifierProgram.bind, VerifierProgram.query.injEq] at he
      obtain ⟨rfl, rfl, -⟩ := he
      exact hp l _ _ k' hq
    | _ => simp [VerifierProgram.bind] at he
  · rw [hf l₁ a h1 l₂ i ps k h2, List.append_assoc]

/-- A program following operations without openings reaches no query. -/
theorem noQuery_of_follows {α : Type} : ∀ (p : VerifierProgram α) {os : List Op}, Follows p os →
    (∀ i, Op.opn i ∉ os) → ∀ l i ps k, p.after l ≠ some (.query i ps k)
  | .query i _ _, os, h, hno, [], _, _, _, _ => hno i (List.mem_of_mem_head? h.1)
  | .ret _, _, _, _, [], _, _, _, he => by simp [VerifierProgram.after] at he
  | .fail, _, _, _, [], _, _, _, he => by simp [VerifierProgram.after] at he
  | .grind _ _, _, h, _, _, _, _, _, _ => h.elim
  | .read _, _, _, _, [], _, _, _, he => by simp [VerifierProgram.after] at he
  | .sample _, _, _, _, [], _, _, _, he => by simp [VerifierProgram.after] at he
  | .commit _ _ _, _, _, _, [], _, _, _, he => by simp [VerifierProgram.after] at he
  | .ret _, _, _, _, _ :: _, _, _, _, he => by simp [VerifierProgram.after] at he
  | .fail, _, _, _, _ :: _, _, _, _, he => by simp [VerifierProgram.after] at he
  | .read k, os, h, hno, e :: l, i, ps, k', he => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at he
    exact noQuery_of_follows _ (h.2 _) (fun j hj ↦ hno j (List.mem_of_mem_tail hj)) l i ps k' he
  | .sample k, os, h, hno, e :: l, i, ps, k', he => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at he
    exact noQuery_of_follows _ (h.2 _) (fun j hj ↦ hno j (List.mem_of_mem_tail hj)) l i ps k' he
  | .commit _ _ k, os, h, hno, e :: l, i, ps, k', he => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at he
    split at he
    · exact noQuery_of_follows _ h.2 (fun j hj ↦ hno j (List.mem_of_mem_tail hj)) l i ps k' he
    · simp at he
  | .query i _ _, os, h, hno, _ :: _, _, _, _, _ => hno i (List.mem_of_mem_head? h.1)

/-- **No query node in a program without openings.** -/
theorem qn_of_follows (F : List Ev → ℕ × List ℕ) {α : Type} {p : VerifierProgram α} {os : List Op}
    (h : Follows p os) (hno : ∀ i, Op.opn i ∉ os) (E : List Ev) : QN F p E :=
  fun l i ps k he ↦ absurd he (noQuery_of_follows p h hno l i ps k)

end Lvm6.Node

end

-- New for lvm6 (WP N4-tail). The opening's query nodes: `whirP`'s `j`-th opening asks for commitment `j` at
-- the positions W1's level `j` computes from the draws just before it (`QN FDep`), so V1's openings agree
-- (`QAgree`) as soon as they carry the same (`RowsF FDep`).

/-!
# The opening's queries (WP N4-tail)

* `qcount`, `lastS`: the number of openings among the events, the values of the last `m` draws.
* `qcount_of_follows`: a run of a program following `os` to a return has as many openings as `os`.
* `grp6_after`: a ground group's run is the nonce, then its `k + 1` draws, and returns their values.
* **`FDep E = (qcount E, posAt (qcount E) E)`**: level `j`'s positions (`qPos` of `mid_j`, `fPos` of `finD`)
  of the last draws of its query group.
* **`qn_whirP : QN FDep (whirP cl) []`** (any `cl`): every query node of the opening asks for `FDep`.
-/

set_option autoImplicit false

namespace Lvm6.Node

open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open LeanVM.Parameters

/-! ## Counting openings, the last draws -/

def isQ : Ev → Bool
  | .query _ => true
  | _ => false

def isOpn : Op → Bool
  | .opn _ => true
  | _ => false

/-- The openings among the events. -/
def qcount (E : List Ev) : ℕ := E.countP fun e ↦ isQ e

def sampleVal : Ev → Option E
  | .sample c => some c
  | _ => none

/-- The values of the last `m` draws. -/
def lastS (E : List Ev) (m : ℕ) : List E2 :=
  (((E.filterMap sampleVal).reverse.take m).reverse).map e2OfE

theorem qcount_append (l₁ l₂ : List Ev) : qcount (l₁ ++ l₂) = qcount l₁ + qcount l₂ := by
  simp [qcount, List.countP_append]

/-- **A run to a return has the openings of the operations it follows.** -/
theorem qcount_of_follows {α : Type} : ∀ (p : VerifierProgram α) (os : List Op) (l : List Ev) {a : α},
    Follows p os → p.after l = some (.ret a) → qcount l = os.countP fun o ↦ isOpn o
  | .ret _, os, [], _, h, _ => by
    have h' : os = [] := h
    subst h'
    rfl
  | .ret _, _, _ :: _, _, _, he => by simp [VerifierProgram.after] at he
  | .fail, _, [], _, _, he => by simp [VerifierProgram.after] at he
  | .fail, _, _ :: _, _, _, he => by simp [VerifierProgram.after] at he
  | .grind _ _, _, _, _, h, _ => h.elim
  | .read _, _, [], _, _, he => by simp [VerifierProgram.after] at he
  | .sample _, _, [], _, _, he => by simp [VerifierProgram.after] at he
  | .commit _ _ _, _, [], _, _, he => by simp [VerifierProgram.after] at he
  | .query _ _ _, _, [], _, _, he => by simp [VerifierProgram.after] at he
  | .read k, os, e :: l, _, h, he => by
    obtain ⟨o, os', rfl⟩ : ∃ o os', os = o :: os' := by
      cases os with
      | nil => exact absurd h.1 (by simp)
      | cons o os' => exact ⟨o, os', rfl⟩
    obtain rfl : o = .rd := Option.some.inj h.1
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at he
    have := qcount_of_follows _ os' l (h.2 _) he
    simp only [qcount, List.countP_cons, isQ, isOpn] at this ⊢
    simpa using this
  | .sample k, os, e :: l, _, h, he => by
    obtain ⟨o, os', rfl⟩ : ∃ o os', os = o :: os' := by
      cases os with
      | nil => exact absurd h.1 (by simp)
      | cons o os' => exact ⟨o, os', rfl⟩
    obtain rfl : o = .smp := Option.some.inj h.1
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at he
    have := qcount_of_follows _ os' l (h.2 _) he
    simp only [qcount, List.countP_cons, isQ, isOpn] at this ⊢
    simpa using this
  | .commit ht w k, os, e :: l, _, h, he => by
    obtain ⟨o, os', rfl⟩ : ∃ o os', os = o :: os' := by
      cases os with
      | nil => exact absurd h.1 (by simp)
      | cons o os' => exact ⟨o, os', rfl⟩
    obtain rfl : o = .cap ht w := Option.some.inj h.1
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at he
    split at he
    · have := qcount_of_follows _ os' l h.2 he
      simp only [qcount, List.countP_cons, isQ, isOpn] at this ⊢
      simpa using this
    · simp at he
  | .query i ps k, os, e :: l, _, h, he => by
    obtain ⟨o, os', rfl⟩ : ∃ o os', os = o :: os' := by
      cases os with
      | nil => exact absurd h.1 (by simp)
      | cons o os' => exact ⟨o, os', rfl⟩
    obtain rfl : o = .opn i := Option.some.inj h.1
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at he
    have := qcount_of_follows _ os' l (h.2 _) he
    simp only [qcount, List.countP_cons, isQ, isOpn] at this ⊢
    simpa using this

/-! ## A ground group's run -/

theorem drawN_after {α : Type} : ∀ (n : ℕ) (f : List E → VerifierProgram α) (l : List Ev) {b : α},
    (Lvm6.drawN n f).after l = some (.ret b) →
      ∃ cs l₂, cs.length = n ∧ l = cs.map Ev.sample ++ l₂ ∧ (f cs).after l₂ = some (.ret b)
  | 0, f, l, _, h => ⟨[], l, rfl, rfl, h⟩
  | n + 1, f, [], _, h => by simp [Lvm6.drawN, VerifierProgram.after] at h
  | n + 1, f, e :: l, _, h => by
    cases e <;> simp only [Lvm6.drawN, VerifierProgram.after, reduceCtorEq] at h
    rename_i c
    obtain ⟨cs, l₂, hl, rfl, h2⟩ := drawN_after n _ l h
    exact ⟨c :: cs, l₂, by simp [hl], rfl, h2⟩

theorem ret_after_eq {α : Type} {a b : α} {l : List Ev} (h : (VerifierProgram.ret a).after l = some (.ret b)) :
    l = [] ∧ a = b := by
  cases l with
  | nil =>
    simp only [VerifierProgram.after, Option.some.injEq, VerifierProgram.ret.injEq] at h
    exact ⟨rfl, h⟩
  | cons e l => simp [VerifierProgram.after] at h

/-- **A ground group's run**: the nonce, then `k + 1` draws, whose values it returns. -/
theorem grp6_after {g k : ℕ} {l : List Ev} {qv : List E2} (h : (grp6 g k).after l = some (.ret qv)) :
    ∃ (x : E) (cs : List E), l = .read x :: cs.map Ev.sample ∧ cs.length = k + 1 ∧ qv = cs.map e2OfE := by
  have e : grp6 g k = .read fun _ ↦ draws6 g k := rfl
  rw [e] at h
  cases l with
  | nil => simp [VerifierProgram.after] at h
  | cons e l =>
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    rename_i x
    cases l with
    | nil => simp [draws6, VerifierProgram.after] at h
    | cons e l =>
      cases e <;> simp only [draws6, VerifierProgram.after, reduceCtorEq] at h
      rename_i c
      split at h
      · obtain ⟨cs, l₂, hl, rfl, h2⟩ := drawN_after k _ l h
        obtain ⟨rfl, rfl⟩ := ret_after_eq h2
        exact ⟨x, c :: cs, by simp, by simp [hl], by simp⟩
      · cases l <;> simp [VerifierProgram.after] at h

theorem lastS_grp (A : List Ev) (x : E) (cs : List E) :
    lastS (A ++ Ev.read x :: cs.map Ev.sample) cs.length = cs.map e2OfE := by
  have hf : (A ++ Ev.read x :: cs.map Ev.sample).filterMap sampleVal = A.filterMap sampleVal ++ cs := by
    rw [List.filterMap_append, List.filterMap_cons]
    simp only [sampleVal, List.filterMap_map, Function.comp_def]
    simp
  rw [lastS, hf, List.reverse_append, List.take_left' (List.length_reverse), List.reverse_reverse]

theorem qcount_grp (x : E) (cs : List E) : qcount (Ev.read x :: cs.map Ev.sample) = 0 := by
  simp [qcount, isQ]

/-! ## Query nodes of the pieces -/

theorem countP_opn_eq_zero {os : List Op} (hno : ∀ i, Op.opn i ∉ os) : os.countP (fun o ↦ isOpn o) = 0 :=
  List.countP_eq_zero.mpr fun o ho ↦ by
    cases o <;> simp [isOpn]
    exact hno _ ho

/-- `QN` along a bind whose first part has no openings. -/
theorem qn_bind_noq {F : List Ev → ℕ × List ℕ} {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {os : List Op} {E : List Ev} (hp : Follows p os) (hno : ∀ i, Op.opn i ∉ os)
    (hf : ∀ l a, p.after l = some (.ret a) → qcount l = 0 → QN F (f a) (E ++ l)) : QN F (p >>= f) E :=
  qn_bind (qn_of_follows F hp hno E) fun l a h ↦
    hf l a h ((qcount_of_follows p os l hp h).trans (countP_opn_eq_zero hno))

theorem qn_ret {F : List Ev → ℕ × List ℕ} {α : Type} (a : α) (E : List Ev) : QN F (VerifierProgram.ret a) E := by
  intro l i ps k h
  cases l <;> simp [VerifierProgram.after] at h

theorem qn_fail {F : List Ev → ℕ × List ℕ} {α : Type} (E : List Ev) : QN F (VerifierProgram.fail : VerifierProgram α) E := by
  intro l i ps k h
  cases l <;> simp [VerifierProgram.after] at h

theorem qn_ite {F : List Ev → ℕ × List ℕ} {α : Type} {c : Prop} [Decidable c] {p q : VerifierProgram α}
    {E : List Ev} (hp : c → QN F p E) (hq : ¬ c → QN F q E) : QN F (if c then p else q) E := by
  split
  · exact hp ‹_›
  · exact hq ‹_›

theorem qn_query {F : List Ev → ℕ × List ℕ} {i : ℕ} {ps : List ℕ} {E : List Ev} (h : F E = (i, ps)) :
    QN F (VerifierProgram.queryOpenings i ps) E := by
  intro l i' ps' k he
  cases l with
  | nil =>
    simp only [VerifierProgram.queryOpenings, VerifierProgram.after, Option.some.injEq,
      VerifierProgram.query.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    rw [List.append_nil, h]
  | cons e l =>
    cases e <;> simp only [VerifierProgram.queryOpenings, VerifierProgram.after,
      reduceCtorEq] at he
    cases l <;> simp [VerifierProgram.after] at he

theorem no_opn_replicate_rd (n : ℕ) : ∀ i, Op.opn i ∉ List.replicate n Op.rd := by
  intro i h
  simp [List.mem_replicate] at h

theorem no_opn_rounds (n : ℕ) : ∀ i, Op.opn i ∉ (List.replicate n Whir.roundOps).flatten := by
  intro i h
  simp [List.mem_flatten, List.mem_replicate, Whir.roundOps] at h

theorem no_opn_grp (k : ℕ) : ∀ i, Op.opn i ∉ (Op.rd :: List.replicate (k + 1) Op.smp) := by
  intro i h
  simp [List.mem_replicate] at h

theorem no_opn_sum (n : ℕ) : ∀ i, Op.opn i ∉ Whir.sumOps n := by
  intro i h
  simp [Whir.sumOps, List.mem_flatten, List.mem_replicate] at h

/-- **A level interface's query node** asks for commitment `i` at `qPos` of its query group's draws, when
`F` reads that off the events. -/
theorem qn_tailP {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (ht wd i gO gQ : ℕ)
    (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2) (F : List Ev → ℕ × List ℕ)
    (E : List Ev) (hF : ∀ l, qcount l = 0 →
      F (E ++ l) = (i, List.ofFn fun k ↦ (Whir.qPos L (lastS (E ++ l) (L.kq + 2)) k : ℕ))) :
    QN F (Whir.tailP L Whir.chalE2 ht wd i gO gQ vals) E := by
  unfold Whir.tailP
  refine qn_bind_noq (Whir.follows_readFs _) (no_opn_replicate_rd _) fun l1 _ _ c1 ↦ ?_
  refine qn_bind_noq (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (by simp) fun l1b _ _ c1b ↦ ?_
  refine qn_bind_noq (os := [.cap ht wd]) ⟨rfl, rfl⟩ (by simp) fun l2 _ _ c2 ↦ ?_
  refine qn_bind_noq (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (by simp) fun l3 _ _ c3 ↦ ?_
  refine qn_bind_noq (Whir.follows_grp _ _) (no_opn_grp _) fun l4 _ _ c4 ↦ ?_
  refine qn_bind_noq Whir.follows_readF (by simp) fun l5 _ _ c5 ↦ ?_
  refine qn_bind (qn_of_follows F (Whir.follows_grp _ _) (no_opn_grp _) _) fun l6 qv h6 ↦ ?_
  obtain ⟨x, cs, rfl, hcs, rfl⟩ := grp6_after (g := gQ) (k := L.kq + 1) h6
  refine qn_bind (qn_query ?_) fun _ _ _ ↦ qn_ret _ _
  have h := hF (l1 ++ l1b ++ l2 ++ l3 ++ l4 ++ l5 ++ Ev.read x :: cs.map Ev.sample)
    (by simp only [qcount_append, c1, c1b, c2, c3, c4, c5, qcount_grp])
  have hl := lastS_grp (E ++ l1 ++ l1b ++ l2 ++ l3 ++ l4 ++ l5) x cs
  simp only [List.append_assoc] at h hl ⊢
  rw [h, ← hcs, hl]

/-- **The final level's query node** (`finD`): commitment `2` at `fPos` of the position group's draws. -/
theorem qn_finD (F : List Ev → ℕ × List ℕ) (E : List Ev) (hF : ∀ l, qcount l = 0 →
      F (E ++ l)  = (2, List.ofFn fun k ↦ (Whir.fPos Whir.finD.Fv (lastS (E ++ l) (4 + 1)) k : ℕ)))
    (w : Whir.WtE.Wt (0 + 4)) (σ : E2) : QN F (Whir.ladP Whir.chalE2 (.fin Whir.finD) w σ) E := by
  rw [Whir.ladP]
  unfold Whir.finP
  refine qn_bind_noq (Whir.follows_roundsP 9 4) (no_opn_rounds _) fun l1 _ _ c1 ↦ ?_
  refine qn_bind_noq (Whir.follows_readFs 516) (no_opn_replicate_rd _) fun l2 _ _ c2 ↦ ?_
  refine qn_bind_noq (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (by simp) fun l2b _ _ c2b ↦ ?_
  refine qn_bind (qn_of_follows F (Whir.follows_grp 16 4) (no_opn_grp _) _) fun l3 qv h3 ↦ ?_
  obtain ⟨x, cs, rfl, hcs, rfl⟩ := grp6_after (g := 16) (k := 4) h3
  refine qn_bind (qn_query ?_) fun _ _ _ ↦ qn_ite
    (fun _ ↦ qn_of_follows F (Whir.follows_sumP 2 _ _ 9 [] _) (no_opn_sum 9) _) fun _ ↦ qn_fail _
  have h := hF (l1 ++ l2 ++ l2b ++ Ev.read x :: cs.map Ev.sample)
    (by simp only [qcount_append, c1, c2, c2b, qcount_grp])
  have hl := lastS_grp (E ++ l1 ++ l2 ++ l2b) x cs
  simp only [List.append_assoc] at h hl ⊢
  rw [h, ← hcs, hl]
  rfl

/-- **A level with a next one**: its interface's query node asks for `F`'s level positions, the rest's
after one more opening. -/
theorem qn_mid {n ℓ n' ℓ' : ℕ} (M : Whir.MidLv E2 Whir.WtE n ℓ n' ℓ') (rest : Whir.Lad E2 Whir.WtE n' ℓ')
    (F : List Ev → ℕ × List ℕ) (E : List Ev) (hF : ∀ l, qcount l = 0 →
      F (E ++ l) = (M.i, List.ofFn fun k ↦ (Whir.qPos M.L (lastS (E ++ l) (M.L.kq + 2)) k : ℕ)))
    (hrest : ∀ l w σ, qcount l = 1 → QN F (Whir.ladP Whir.chalE2 rest w σ) (E ++ l))
    (w : Whir.WtE.Wt (0 + ℓ)) (σ : E2) : QN F (Whir.ladP Whir.chalE2 (.mid M rest) w σ) E := by
  rw [Whir.ladP]
  refine qn_bind_noq (Whir.follows_roundsP _ _) (no_opn_rounds _) fun l1 rs _ c1 ↦ ?_
  refine qn_bind (qn_tailP _ _ _ _ _ _ _ F _ fun l hl ↦ ?_) fun l2 o h2 ↦ ?_
  · have h := hF (l1 ++ l) (by rw [qcount_append, c1, hl])
    simpa only [List.append_assoc] using h
  · have c2 := qcount_of_follows _ _ l2 (Whir.follows_tailP _ _ _ _ _ _ _) h2
    have h := hrest (l1 ++ l2) (M.wGlue (Whir.wFolds Whir.WtE ℓ rs w) o)
      (Whir.gluedC (Whir.foldsC ℓ rs σ) o.y o.lam o.c) (by
      rw [qcount_append, c1, c2]
      simp [Whir.tailOps, isOpn, List.countP_append, List.countP_replicate])
    simpa only [List.append_assoc] using h

/-! ## The opening at `P17` -/

/-- Level `j`'s positions of the last draws of the events (`qPos` of `mid_j`, then `fPos` of `finD`). -/
noncomputable def posAt : ℕ → List Ev → List ℕ
  | 0, E => List.ofFn fun k ↦ (Whir.qPos Whir.mid0.L (lastS E (Whir.mid0.L.kq + 2)) k : ℕ)
  | 1, E => List.ofFn fun k ↦ (Whir.qPos Whir.mid1.L (lastS E (Whir.mid1.L.kq + 2)) k : ℕ)
  | _, E => List.ofFn fun k ↦ (Whir.fPos Whir.finD.Fv (lastS E (4 + 1)) k : ℕ)

/-- **What the `j`-th opening asks for**: commitment `j` (`j` openings before it) at level `j`'s positions
of the draws just before it. -/
noncomputable def FDep (E : List Ev) : ℕ × List ℕ := (qcount E, posAt (qcount E) E)

/-- **Every query node of the deployed opening asks for `FDep`** (any weight and claim). -/
theorem qn_whirP (w : Whir.WtE.Wt (0 + 5)) (σ : E2) : QN FDep (Whir.ladP Whir.chalE2 Whir.ladD w σ) [] := by
  refine qn_mid Whir.mid0 _ FDep [] (fun l hl ↦ ?_) (fun l1 w1 σ1 h1 ↦ ?_) w σ
  · simp only [FDep, List.nil_append, hl]
    rfl
  refine qn_mid Whir.mid1 _ FDep _ (fun l hl ↦ ?_) (fun l2 w2 σ2 h2 ↦ ?_) w1 σ1
  · simp only [FDep, List.nil_append, qcount_append, h1, hl]
    rfl
  refine qn_finD FDep _ (fun l hl ↦ ?_) w2 σ2
  simp only [FDep, List.nil_append, qcount_append, h1, h2, hl]
  rfl

/-- **The opening's `(i, ps)` agreement**: V1's openings that carry `FDep` agree with `whirP`'s queries. -/
theorem qAgree_whirP (cl : (List E2 → E2) × E2) {vo : List V.Val} (h : RowsF FDep [] vo) :
    QAgree (Whir.whirP cl) vo :=
  qAgree_of_qn FDep _ vo [] (qn_whirP _ _) h

end Lvm6.Node

end

section
-- Lvm6NodeWFin
-- New for lvm6 (WP NODE3, item 1, last part). The weight cell of the final WHIR level composed (NODE §6a, CC8
-- second slice): `wBatchG` (level 0's batched stack claim), then `glueGW` for levels 0–3 at `P17`'s parameters,
-- then CC-8 at `finD` (`finHarE`) with that weight gadget.

/-!
# `wFinG` at `P17` (WP NODE3)

* **`wFinG_at`**: given one `ClaimAt Pre` gadget per stack claim, a cell holding `λ₀` and `MA 24` of the
  rotated batch (`wBatchHar`'s inputs), the four glue steps (`glueHarW`, levels `(ko, ℓ, t, h)` = `(17, 6, 110,
  20)`, `(13, 4, 45, 19)`, `(9, 4, 28, 18)`, `(5, 4, 21, 17)` of `ladD` at `P17`, `Ŵ` cells `ko + 2` per position
  from `valsGenW`) meet `WAt` of the glued weight on the memories where every level's rounds, interface and `Ŵ`
  cells are represented. The admissibility `wokE` of each level's weight is W1's `hglue_E`, from level 0's
  `⟨rfl, MA⟩`.
* **`finG_har`**: CC-8 at `finD` (`κ ℓ h kq t c = 2 4 16 2 18 8`) with that weight gadget: on those memories,
  where `σc` holds the claim, the final level returns `true`.

INT3 (padded `w₀`, `WAt` at `τ.length = w.1`): level 0's `wokE` is `MA_ofFn_getD` of `hma` (W1's `w₀` reads
`padD` of the point); `finHarE`'s `w.1 = κ` is `rfl` (the last glue's `κ' = 2`). Statements unchanged.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level)

/-- The compiled final weight, after gluing the two intermediate levels. -/
def wFinG (Gs : List (List C2 → Cell → BM C2)) (lc : C2) (rc0 rc1 : List RndC)
    (oc0 oc1 : TailOutC) (wss0 wss1 : List (List C2)) : List RndC → List C2 → Cell → BM C2 :=
  glueGW (glueGW (wBatchG Gs lc) rc0 oc0 wss0) rc1 oc1 wss1

noncomputable def wFin (lam : E2) (cs : List Ring.Claim) (rs0 rs1 : List (Whir.Rnd E2))
    (o0 : Whir.TailOut E2 16 74 (2 ^ 20)) (o1 : Whir.TailOut E2 12 45 (2 ^ 18)) :
    Whir.WtE.Wt (0 + 4) :=
  Whir.wGlueE 9 4 12 45 18 (Whir.wFolds Whir.WtE 4 rs1
    (Whir.wGlueE 13 4 16 74 20 (Whir.wFolds Whir.WtE 5 rs0 (Whir.w₀ (Ring.batch lam cs))) o0)) o1

def LevRep (M : Mem) (rc0 rc1 : List RndC) (rs0 rs1 : List (Whir.Rnd E2))
    (oc0 oc1 : TailOutC) (o0 : Whir.TailOut E2 16 74 (2 ^ 20)) (o1 : Whir.TailOut E2 12 45 (2 ^ 18))
    (wss0 wss1 : List (List C2)) : Prop :=
  (RndsRep M rc0 rs0 ∧ TailRep M oc0 o0 ∧ WsRep M oc0.ps wss0 18) ∧
    (RndsRep M rc1 rs1 ∧ TailRep M oc1 o1 ∧ WsRep M oc1.ps wss1 14)

theorem wFinG_at (cs : List Ring.Claim) (Gs : List (List C2 → Cell → BM C2)) (lam : E2) (lc : C2)
    (Pre : Mem → Prop) (hGs : List.Forall₂ (fun G cl ↦ ClaimAt Pre cl G) Gs cs)
    (hlc : ∀ M, Pre M → ev2 M lc = lam)
    (hma : Whir.MA 22 (fun y ↦ (Ring.batch lam cs).1 (y.drop 5 ++ y.take 5)))
    (rc0 rc1 : List RndC) (rs0 rs1 : List (Whir.Rnd E2)) (oc0 oc1 : TailOutC)
    (o0 : Whir.TailOut E2 16 74 (2 ^ 20)) (o1 : Whir.TailOut E2 12 45 (2 ^ 18))
    (wss0 wss1 : List (List C2))
    (hl0 : rs0.length = 5) (hl1 : rs1.length = 4) :
    WAt (fun M ↦ Pre M ∧ LevRep M rc0 rc1 rs0 rs1 oc0 oc1 o0 o1 wss0 wss1)
      (wFin lam cs rs0 rs1 o0 o1) (wFinG Gs lc rc0 rc1 oc0 oc1 wss0 wss1) := by
  have h0 := wBatchHar cs Gs lam lc Pre hGs hlc hma
  have hw0 : Whir.wokE 17 5 (Whir.w₀ (Ring.batch lam cs)) := ⟨rfl, MA_ofFn_getD 22 _ hma⟩
  have g0 := glueHarW 13 4 16 74 20 5 18 (by norm_num) (by norm_num) _ Pre _ hw0 h0 rc0 rs0 oc0 o0 wss0 hl0
  have hw1 := Whir.hglue_E (κ' := 13) (ℓ' := 4) (by norm_num) _ hw0 rs0 o0
  have g1 := glueHarW 9 4 12 45 18 4 14 (by norm_num) (by norm_num) _ _ _ hw1 g0 rc1 rs1 oc1 o1 wss1 hl1
  intro c M hP
  exact g1 c M ⟨⟨hP.1, hP.2.1⟩, hP.2.2⟩

/-- The final gadget replays the terminal polynomial, openings and sumcheck. -/
theorem finG_har (B : ℕ) (cs : List Ring.Claim) (Gs : List (List C2 → Cell → BM C2)) (lam : E2) (lc : C2)
    (Pre : Mem → Prop) (hGs : List.Forall₂ (fun G cl ↦ ClaimAt Pre cl G) Gs cs)
    (hlc : ∀ M, Pre M → ev2 M lc = lam)
    (hma : Whir.MA 22 (fun y ↦ (Ring.batch lam cs).1 (y.drop 5 ++ y.take 5)))
    (rc0 rc1 : List RndC) (rs0 rs1 : List (Whir.Rnd E2)) (oc0 oc1 : TailOutC)
    (o0 : Whir.TailOut E2 16 74 (2 ^ 20)) (o1 : Whir.TailOut E2 12 45 (2 ^ 18))
    (wss0 wss1 : List (List C2)) (hl0 : rs0.length = 5) (hl1 : rs1.length = 4)
    (g gq gT i : ℕ) (hg : g ≤ 64) (hgq : gq ≤ 64) (hgT : gT ≤ 64) (lev : Level) (wdI a : ℕ) (σ : E2) (σc : C2)
    (gate : Cell) :
    HarO gate (finGen 516 29 (posGen B 17 7 4 29) (fun rc ↦ fvGen 17 4 9 rc) fpGenHorner10
        (wFinG Gs lc rc0 rc1 oc0 oc1 wss0 wss1) g gT 9 4 lev wdI a σc gate)
      (Whir.finP Whir.WtE Whir.chalE2 (Whir.finE2 9 4 17 4 29 7 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)) g gq i 4
        (Whir.fvE false 17 4 (by norm_num)) (Whir.chkE gT 9) (wFin lam cs rs0 rs1 o0 o1) σ)
      (layFin 516 4 29 9 lev wdI g gq gT 4 a)
      fun M _ out ↦ (Pre M ∧ LevRep M rc0 rc1 rs0 rs1 oc0 oc1 o0 o1 wss0 wss1
      ) → ev2 M σc = σ → out = true :=
  finHar (Whir.finE2 9 4 17 4 29 7 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (Whir.fvE false 17 4 (by norm_num))
    (posGen B 17 7 4 29) (fun rc ↦ fvGen 17 4 9 rc) fpGenHorner10 4 _ _ _
    (posE2Har B 17 7 4 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fvGen_ok 17 4 9 (by norm_num))
    (fpGenHorner10_ok 17 4 29 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (wFinG_at cs Gs lam lc Pre hGs hlc hma rc0 rc1 rs0 rs1 oc0 oc1 o0 o1 wss0 wss1 hl0 hl1)
    g gq gT i 9 hg hgq hgT rfl lev wdI a σ σc gate

end Lvm6.QC

end

section
-- TerminalCircuitParts
open Lvm6

def terminalL3 : Shape := P17

theorem terminalL3_counts :
    qSOf terminalL3 = terminalL3.qS ∧ piLenOf terminalL3 = terminalL3.piLen := by decide +kernel

theorem terminalL3_geometry :
    fsLenOK terminalL3 = true ∧ shapeOK terminalL3 = true ∧ stackOK terminalL3 = true := by decide +kernel

theorem terminalL3_query :
    let l := Params17.levels.getD 2 (0, 0, 0, 0, [])
    Params17.queryOK l 29 0 16 = true := by decide +kernel

theorem terminalL3_ledger :
    let l := Params17.levels.take 3
    (List.range l.length).all (fun i =>
      let level := l.getD i (0, 0, 0, 0, [])
      let nextList := if i + 1 < l.length then Params17.listOf (l.getD (i + 1) (0, 0, 0, 0, [])) else 0
      Params17.levelRoundsOK level (Params17.foldGrind.getD i 0) &&
      Params17.listOK (i == 0) level (Params17.oodGrind.getD i 0) &&
      Params17.queryOK level (Params17.queries.getD i 0) nextList (Params17.queryGrind.getD i 0)) = true ∧
    Params17.admits 2 2 = true ∧
    3 * terminalL3.qS / 2 ≤ Params17.qV := by decide +kernel

open Lvm6.Q Lvm6.QC Lvm6.Node.Dep Lvm.Loop Lvm.Loop.Build Lvm.Q2

def terminalCc (I : Inp) (B : ℕ) (gate : Cell) : BM Unit := ccGI I B gate

def terminalPlan := planOf terminalL3

def terminalOpens := opens6 (lvOf terminalL3) (itsOf terminalL3)

def terminalProgram := Lvm.VF.toProgramF nK 0 (terminalCc inpD ccbC gateC)

def originalProgram := Lvm.VF.toProgramF nK 0 (ccGI inpD ccbC gateC)

def reportProgram (p : Program) : Nat × Nat :=
  (p.blocks.length, (p.blocks.map fun b => b.tpl.length).sum)

end

-- New for lvm6 (WP N4-tail). The opening of `dec_of_runs`'s `htail`: `whirP` runs on the CC levels' slots
-- (CC-4 `levelHarW` per mid level, the claim chain `claimGlueHar`, NODE3's `finG_har`), and returns `true`
-- on V1's values (`afterV`) when their openings carry `FDep`; then `htail` itself.

/-!
# The opening and `htail` (WP N4-tail)

* `ladP_mid_eq`: a ladder level is `levelP` (CC-4's program) followed by the rest.
* **`fin_hsA`**: NODE3's `finG_har` at a memory, for every round and interface output at once.
* **`whir_runsO`**: `whirP (batch λ cs)` runs on `lay₀ ++ … ++ lay₃ ++ layF` to `true`, from the four
  levels' runs (their `LevelRep`/`WsRep`), the claim chain's cells (`claimGlueHar`'s conclusion), the value
  cell of the ring phase holding the claim's value, and the final level's run.
* **`whir_afterV`**: on V1's values matching those slots, whose openings carry `FDep` (`RowsF`), the opening
  returns `true` (`afterV_of_runsO_q`, `qAgree_whirP`).
* **`htail_of_cc`**: `dec_of_runs`'s `htail` (`J₀`, ring, opening) at the represented outputs.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Lvm6.Node

open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.QK
open LeanVM.Parameters

/-! ## A level as `levelP` -/

theorem bind_pair {α β γ : Type} (p : VerifierProgram α) (q : α → VerifierProgram β)
    (k : α × β → VerifierProgram γ) :
    (p >>= fun a ↦ q a >>= fun b ↦ pure (a, b)) >>= k = p >>= fun a ↦ q a >>= fun b ↦ k (a, b) := by
  show (p.bind _).bind k = p.bind _
  rw [VerifierProgram.bind_assoc]
  congr 1
  funext a
  show ((q a).bind _).bind k = (q a).bind _
  rw [VerifierProgram.bind_assoc]
  rfl

theorem ladP_mid_eq {n ℓ n' ℓ' : ℕ} (M : Whir.MidLv E2 Whir.WtE n ℓ n' ℓ') (rest : Whir.Lad E2 Whir.WtE n' ℓ')
    (w : Whir.WtE.Wt (0 + ℓ)) (σ : E2) :
    Whir.ladP Whir.chalE2 (.mid M rest) w σ =
      Whir.levelP Whir.chalE2 M.L M.g M.gO M.gQ M.ht M.wd M.i ℓ M.vals >>= fun ro ↦
        Whir.ladP Whir.chalE2 rest (M.wGlue (Whir.wFolds Whir.WtE ℓ ro.1 w) ro.2)
          (Whir.gluedC (Whir.foldsC ℓ ro.1 σ) ro.2.y ro.2.lam ro.2.c) := by
  rw [Whir.ladP, Whir.levelP]
  exact (bind_pair (Whir.roundsP Whir.chalE2 M.g ℓ)
    (fun rs ↦ Whir.tailP M.L Whir.chalE2 M.ht M.wd M.i M.gO M.gQ (M.vals rs))
    (fun ro ↦ Whir.ladP Whir.chalE2 rest (M.wGlue (Whir.wFolds Whir.WtE ℓ ro.1 w) ro.2)
      (Whir.gluedC (Whir.foldsC ℓ ro.1 σ) ro.2.y ro.2.lam ro.2.c))).symm

/-- `finD`'s step of the ladder is CC-8's program at `finE2 9 4 17 4 29 7`. -/
theorem ladP_finD (w : Whir.WtE.Wt (0 + 4)) (σ : E2) :
    Whir.ladP Whir.chalE2 (.fin Whir.finD) w σ =
      Whir.finP Whir.WtE Whir.chalE2 (Whir.finE2 9 4 17 4 29 7 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)) 9 16 2 4
        (Whir.fvE false 17 4 (by norm_num)) (Whir.chkE 2 9) w σ := rfl

/-! ## The final level at a memory -/

/-- **NODE3's `finG_har` at a memory**: where the final level's rows and assertions hold, it re-executes
`finD` (`ladP`'s last step) with the glued weight `wFin`, for every rounds and interface outputs. -/
theorem fin_hsA {c : Ctx} {M : Mem} (B : ℕ) (cs : List Ring.Claim) (Gs : List (List C2 → Cell → BM C2))
    (lam : E2) (lc : C2) (Pre : Mem → Prop) (hGs : List.Forall₂ (fun G cl ↦ QC.ClaimAt Pre cl G) Gs cs)
    (hlc : ∀ M, Pre M → ev2 M lc = lam)
    (hma : Whir.MA 22 (fun y ↦ (Ring.batch lam cs).1 (y.drop 5 ++ y.take 5)))
    (rc0 rc1 : List QC.RndC) (oc0 oc1 : QC.TailOutC) (wss0 wss1 : List (List C2))
    (lev : Level) (wdI a : ℕ) (σc : C2) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (QC.finGen 516 29 (QC.posGen B 17 7 4 29) (fun rc ↦ QC.fvGen 17 4 9 rc) QC.fpGenHorner10
        (QC.wFinG Gs lc rc0 rc1 oc0 oc1 wss0 wss1) 9 2 9 4 lev wdI a σc gate)
      fun _ ↦ ∀ (rs0 rs1 : List (Whir.Rnd E2)) (o0 : Whir.TailOut E2 16 74 (2 ^ 20))
        (o1 : Whir.TailOut E2 12 45 (2 ^ 18)), rs0.length = 5 → rs1.length = 4 → ∀ σ : E2,
        QC.RunsO M (QC.layFin 516 4 29 9 lev wdI 9 16 2 4 a)
          (Whir.ladP Whir.chalE2 (.fin Whir.finD) (QC.wFin lam cs rs0 rs1 o0 o1) σ)
          fun out ↦ (Pre M ∧ QC.LevRep M rc0 rc1 rs0 rs1 oc0 oc1 o0 o1 wss0 wss1) → ev2 M σc = σ → out = true := by
  refine QC.hsA_pi fun rs0 ↦ QC.hsA_pi fun rs1 ↦ QC.hsA_pi fun o0 ↦
    QC.hsA_pi fun o1 ↦ QC.hsA_pi fun hl0 ↦ QC.hsA_pi fun hl1 ↦
    QC.hsA_pi fun σ ↦ ?_
  rw [ladP_finD]
  exact QC.finG_har B cs Gs lam lc Pre hGs hlc hma rc0 rc1 rs0 rs1 oc0 oc1 o0 o1
    wss0 wss1 hl0 hl1 9 16 2 2 (by norm_num) (by norm_num) (by norm_num) lev wdI a σ σc gate
    c M hg

/-! ## The opening runs -/

/-- The claim chain's step (`claimGlueHar`'s conclusion at the level's cells). -/
def GlueStep {ko t n : ℕ} (M : Mem) (s s' : C2) (rc : List QC.RndC) (oc : QC.TailOutC) : Prop :=
  ∀ (rs : List (Whir.Rnd E2)) (o : Whir.TailOut E2 ko t n), QC.RndsRep M rc rs → QC.TailRep M oc o →
    ev2 M s' = Whir.gluedC (Whir.foldsC rs.length rs (ev2 M s)) o.y o.lam o.c

/-- **The opening runs to `true`** on the levels' slots and the final level's, for the batch of `cs` at `λ`. -/
theorem whir_runsO {M : Mem} (lam : E2) (cs : List Ring.Claim) (Pre : Mem → Prop) (hPre : Pre M)
    (rc0 rc1 : List QC.RndC) (oc0 oc1 : QC.TailOutC) (wss0 wss1 : List (List C2))
    (hr0 : rc0.length = 5) (hr1 : rc1.length = 4)
    (lay0 lay1 layF : List QC.OEv)
    (h0 : QC.RunsO M lay0 (Whir.levelP Whir.chalE2 Whir.mid0.L Whir.mid0.g Whir.mid0.gO Whir.mid0.gQ Whir.mid0.ht
      Whir.mid0.wd Whir.mid0.i 5 Whir.mid0.vals) fun out ↦ QC.LevelRep M (rc0, oc0) out ∧ QC.WsRep M oc0.ps wss0 18)
    (h1 : QC.RunsO M lay1 (Whir.levelP Whir.chalE2 Whir.mid1.L Whir.mid1.g Whir.mid1.gO Whir.mid1.gQ Whir.mid1.ht
      Whir.mid1.wd Whir.mid1.i 4 Whir.mid1.vals) fun out ↦ QC.LevelRep M (rc1, oc1) out ∧ QC.WsRep M oc1.ps wss1 14)
    (s0 s1 s2 : C2) (hs0 : ev2 M s0 = (Ring.batch lam cs).2)
    (g0 : GlueStep (ko := 16) (t := 74) (n := 2 ^ 20) M s0 s1 rc0 oc0)
    (g1 : GlueStep (ko := 12) (t := 45) (n := 2 ^ 18) M s1 s2 rc1 oc1)
    (hF : ∀ (rs0 rs1 : List (Whir.Rnd E2)) (o0 : Whir.TailOut E2 16 74 (2 ^ 20))
        (o1 : Whir.TailOut E2 12 45 (2 ^ 18)), rs0.length = 5 → rs1.length = 4 → ∀ σ : E2,
        QC.RunsO M layF
          (Whir.ladP Whir.chalE2 (.fin Whir.finD) (QC.wFin lam cs rs0 rs1 o0 o1) σ)
          fun out ↦ (Pre M ∧ QC.LevRep M rc0 rc1 rs0 rs1 oc0 oc1 o0 o1 wss0 wss1) → ev2 M s2 = σ → out = true) :
    QC.RunsO M (lay0 ++ (lay1 ++ layF)) (Whir.whirP (Ring.batch lam cs))
      fun b ↦ b = true := by
  show QC.RunsO M _ (Whir.ladP Whir.chalE2 (.mid Whir.mid0 _) _ _) _
  rw [ladP_mid_eq]
  refine QC.runsO_bind h0 fun ro0 hro0 ↦ ?_
  rw [ladP_mid_eq]
  refine QC.runsO_bind h1 fun ro1 hro1 ↦ ?_
  obtain ⟨⟨r0, t0⟩, w0⟩ := hro0
  obtain ⟨⟨r1, t1⟩, w1⟩ := hro1
  have l0 : ro0.1.length = 5 := r0.length_eq.symm.trans hr0
  have l1 : ro1.1.length = 4 := r1.length_eq.symm.trans hr1
  refine QC.runsO_mono (hF ro0.1 ro1.1 ro0.2 ro1.2 l0 l1 _) fun b hb ↦
    hb ⟨hPre, ⟨r0, t0, w0⟩, ⟨r1, t1, w1⟩⟩ ?_
  rw [g1 _ _ r1 t1, g0 _ _ r0 t0, hs0, l0, l1]
  rfl

/-- **The opening returns `true` on V1's values** matching the slots, whose openings carry `FDep`. -/
theorem whir_afterV {M : Mem} {lay : List QC.OEv} {cl : StackClaim6}
    (h : QC.RunsO M lay (Whir.whirP cl) fun b ↦ b = true) (hp : QC.PowLayO M lay) {vo : List V.Val}
    (he : QC.OEvMatch M lay (vo.map toEv)) (hq : RowsF FDep [] vo) :
    afterV (Whir.whirP cl) vo = some (.ret true) := by
  obtain ⟨out, h1, rfl⟩ := afterV_of_runsO_q h hp he (qAgree_whirP cl hq)
  exact h1

/-! ## `htail` -/

/-- **`dec_of_runs`'s `htail` from CC** (with V1c's phases: `ringPhase6`, `whirP`), at the represented
outputs: the ring gadget's run (`ringPhase_runs`), the opening's run (`whir_runsO`) for the claim the ring
phase hands on, the slots' grinds and events, V1's openings carrying `FDep`; per output tuple, the slice points'
lengths, at most 7 typed claims, and the cells holding the slice values and the stacked claims' values. -/
theorem htail_of_cc {M : Mem} {h : Digest} {c0 : StackClaim6} {Pt : K.TreeOut → Prop} {Ps : K.SpOut → Prop}
    {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop} {o : QC.RingPhC} {svT svS vs : List C2} {aR : ℕ}
    (hR : ∀ (sl : List SliceClaim) (st : List StackClaim6), ringOK P17 sl → st.length + 2 ≤ P17.J₀ →
      QC.RunsO M (QC.layRing6 P17.gRing aR) (ringPhase6 P17 sl st) fun out ↦
        sl.map (fun c ↦ List.ofFn c.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
          st.map (·.2) = vs.map (ev2 M) → QC.RingPhRep sl st M o out)
    (hpR : QC.PowLayO M (QC.layRing6 P17.gRing aR)) {vr : List V.Val} (hnR : NoRows vr)
    (heR : QC.OEvMatch M (QC.layRing6 P17.gRing aR) (vr.map toEv))
    {layW : List QC.OEv} (hpW : QC.PowLayO M layW) {vo : List V.Val} (heW : QC.OEvMatch M layW (vo.map toEv))
    (hqW : RowsF FDep [] vo)
    (hsh : ∀ ot os, Pt ot → Ps os → ot.en.pt.length = 18 + 4 ∧ os.2.2.2.pt.length = 12 + 8)
    (hty : ∀ oy, Py oy → (Lvm6.Ty.claimsOnStack oy).length ≤ 7)
    (hval : ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      [List.ofFn (K.toS 18 h ot).slices.s, List.ofFn (SP.spS os lk).slices.s] =
          [svT.map (ev2 M), svS.map (ev2 M)] ∧
        (stackedOf c0 (K.toS 18 h ot) (SP.spS os lk) (Lvm6.Ty.claimsOnStack oy)).map (·.2) = vs.map (ev2 M))
    (hW : ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy → ∀ cl,
      QC.RingPhRep [(K.toS 18 h ot).slices, (SP.spS os lk).slices]
        (stackedOf c0 (K.toS 18 h ot) (SP.spS os lk) (Lvm6.Ty.claimsOnStack oy)) M o cl →
      QC.RunsO M layW (Whir.whirP cl) fun b ↦ b = true) :
    ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      let t := K.toS 18 h ot; let s := SP.spS os lk; let ty := Lvm6.Ty.claimsOnStack oy
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17.J₀ ∧
      ∃ cl, afterV (ringPhase6 P17 [t.slices, s.slices] (stackedOf c0 t s ty)) vr = some (.ret cl) ∧
        afterV (Whir.whirP cl) vo = some (.ret true) := by
  intro ot os lk oy hot hos hlk hoy
  obtain ⟨hpt, hps⟩ := hsh ot os hot hos
  obtain ⟨h1, h2⟩ := hval ot os lk oy hot hos hlk hoy
  obtain ⟨hJ, cl, hcl, hrep⟩ := tail_ring hR hpR hnR heR c0 h ot os lk _ (hty oy hoy) hpt hps h1 h2
  exact ⟨hJ, cl, hcl, whir_afterV (hW ot os lk oy hot hos hlk hoy cl hrep) hpW heW hqW⟩

/-! ## The mid levels at a memory (CC-4 with shared `Ŵ`, at `levCall`'s generator) -/

/-- **`levelHarW` at a memory** for a ladder level `Mv`. -/
theorem lev_hsA {c : Ctx} {M : Mem} {n ℓ n' ℓ' : ℕ} (Mv : Whir.MidLv E2 Whir.WtE n ℓ n' ℓ')
    (posG : (Fin (Mv.L.kq + 1) → C2) → Cell → BM (List Cell))
    (valsGW : List QC.RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2 × List (List C2)))
    (nw : ℕ) (hpos : QC.PosOK Mv.L.pos posG)
    (hvals : ∀ c M rc rs, QC.RndsRep M rc rs → QC.ValsWAt c M (Mv.vals rs) nw (valsGW rc))
    (hg10 : Mv.g ≤ 64) (hgO : Mv.gO ≤ 64) (hgQ : Mv.gQ ≤ 64) (lev : Level) (wdI lvN a : ℕ) (gate : Cell)
    (hg : gate.val M = 1) :
    HsA c M (QC.levelGenW Mv.L.nh Mv.L.ko Mv.L.t posG valsGW Mv.g ℓ lev wdI lvN a gate) fun o ↦
      QC.RunsO M (QC.layRounds Mv.g ℓ a ++ QC.layTail Mv.L.nh Mv.L.ko Mv.L.kq Mv.L.t lev wdI Mv.ht Mv.wd lvN
          Mv.gO Mv.gQ (a + 27 * ℓ))
        (Whir.levelP Whir.chalE2 Mv.L Mv.g Mv.gO Mv.gQ Mv.ht Mv.wd Mv.i ℓ Mv.vals)
        fun out ↦ QC.LevelRep M (o.1, o.2.1) out ∧ QC.WsRep M o.2.1.ps o.2.2 nw :=
  QC.levelHarW Mv.L nw Mv.vals posG valsGW hpos hvals Mv.g Mv.ht Mv.wd Mv.i Mv.gO Mv.gQ ℓ hg10 hgO hgQ lev wdI
    lvN a gate c M hg

/-- Level 0 of the deployed circuit (`levCall … 0`) runs `mid0`'s `levelP`. -/
theorem lev0_hsA {c : Ctx} {M : Mem} (I : Dep.Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (Dep.levCall I B 0 gate) fun o ↦
      QC.RunsO M (QC.layRounds (P17.lvl 0).gFold 5 (I.aL 0) ++ QC.layTail 5 16 12 74 (P17.lvl 0) (QC.wdOf 0) Whir.mid0.ht
          Whir.mid0.wd (P17.lvl 1).lv Whir.mid0.gO Whir.mid0.gQ (I.aL 0 + 27 * 5))
        (Whir.levelP Whir.chalE2 Whir.mid0.L Whir.mid0.g Whir.mid0.gO Whir.mid0.gQ Whir.mid0.ht Whir.mid0.wd
          Whir.mid0.i 5 Whir.mid0.vals)
        fun out ↦ QC.LevelRep M (o.1, o.2.1) out ∧ QC.WsRep M o.2.1.ps o.2.2 18 :=
  lev_hsA Whir.mid0 _ _ 18 (QC.posE2Har (Dep.bOf B 0) 20 6 12 74 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun c M rc rs h ↦ QC.valsGenW_ok true 20 5 17 (by norm_num) 74 c M rc rs h)
    (by decide) (by decide) (by decide) _ _ _ _ gate hg

/-- Level 1 of the deployed circuit (`levCall … 1`) runs `mid1`'s `levelP`. -/
theorem lev1_hsA {c : Ctx} {M : Mem} (I : Dep.Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (Dep.levCall I B 1 gate) fun o ↦
      QC.RunsO M (QC.layRounds (P17.lvl 1).gFold 4 (I.aL 1) ++ QC.layTail 4 12 6 45 (P17.lvl 1) (QC.wdOf 1) Whir.mid1.ht
          Whir.mid1.wd (P17.lvl 2).lv Whir.mid1.gO Whir.mid1.gQ (I.aL 1 + 27 * 4))
        (Whir.levelP Whir.chalE2 Whir.mid1.L Whir.mid1.g Whir.mid1.gO Whir.mid1.gQ Whir.mid1.ht Whir.mid1.wd
          Whir.mid1.i 4 Whir.mid1.vals)
        fun out ↦ QC.LevelRep M (o.1, o.2.1) out ∧ QC.WsRep M o.2.1.ps o.2.2 14 :=
  lev_hsA Whir.mid1 _ _ 14 (QC.posE2Har (Dep.bOf B 1) 18 7 6 45 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun c M rc rs h ↦ QC.valsGenW_ok false 18 4 13 (by norm_num) 45 c M rc rs h)
    (by decide) (by decide) (by decide) _ _ _ _ gate hg

/-! ## The deployed CC part at a memory -/

theorem hsA_and {c : Ctx} {M : Mem} {α : Type} {m : BM α} {P Q : α → Prop} (h1 : HsA c M m P)
    (h2 : HsA c M m Q) : HsA c M m fun o ↦ P o ∧ Q o :=
  fun p hh ha ↦ ⟨h1 p hh ha, h2 p hh ha⟩

/-- A level gadget hands out `ℓ` round cells. -/
theorem levelGenW_len {c : Ctx} {M : Mem} {kq : ℕ} (nh ko t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (valsGW : List QC.RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2 × List (List C2)))
    (g ℓ : ℕ) (lev : Level) (wdI lvN a : ℕ) (gate : Cell) :
    HsA c M (QC.levelGenW nh ko t posG valsGW g ℓ lev wdI lvN a gate) fun o ↦ o.1.length = ℓ := by
  unfold QC.levelGenW
  rw [QC.roundsGen_eq]
  refine hsA_bind (hsA_pure (P := fun rc ↦ rc = QC.roundsCells ℓ a) rfl) fun rc hrc ↦
    hsA_bind (P := fun _ ↦ True) (fun _ _ _ ↦ trivial) fun _ _ ↦
      hsA_bind (P := fun _ ↦ True) (fun _ _ _ ↦ trivial) fun _ _ ↦ hsA_pure ?_
  rw [hrc]
  simp [QC.roundsCells]


/-- The claim chain's step at a memory (`claimGlueHar` for every rounds and interface). -/
theorem glue_hsA {c : Ctx} {M : Mem} {ko t n : ℕ} (σc : C2) (rc : List QC.RndC) (oc : QC.TailOutC) :
    HsA c M (QC.claimGlueG σc rc oc) fun s ↦ GlueStep (ko := ko) (t := t) (n := n) M σc s rc oc :=
  QC.hsA_pi fun rs ↦ QC.hsA_pi fun o ↦ QC.hsA_pi fun hr ↦ QC.hsA_pi fun ho ↦
    QC.claimGlueHar c M σc rc rs oc o hr ho

/-- **The CC part of the node circuit (`ccGI I B`) at a memory**: where its rows and assertions hold, the ring
gadget runs `ringPhase6` (`ringPhase_runs`), the three levels run `mid_j`'s `levelP`, the claim chain glues, and
the final level runs `finD` with the glued weight of the claim gadgets `claimGs I rp` (for any claims they
compute: `ClaimAt`, the `λ₀` cell, `MA 24`). These are `whir_runsO`'s hypotheses. -/
theorem ccG_tail {c : Ctx} {M : Mem} (I : Dep.Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (terminalCc I B gate) fun _ ↦ ∃ (rp : QC.RingPhC) (l0 l1 : List QC.RndC × QC.TailOutC ×
        List (List C2)) (s1 s2 : C2),
      (∀ (sl : List SliceClaim) (st : List StackClaim6), ringOK P17 sl → st.length + 2 ≤ P17.J₀ →
        QC.RunsO M (QC.layRing6 P17.gRing I.aRing) (ringPhase6 P17 sl st) fun out ↦
          sl.map (fun c ↦ List.ofFn c.s) = [I.svT.map (ev2 M), I.svS.map (ev2 M)] →
            st.map (·.2) = I.vs.map (ev2 M) → QC.RingPhRep sl st M rp out) ∧
      QC.RunsO M (QC.layRounds (P17.lvl 0).gFold 5 (I.aL 0) ++ QC.layTail 5 16 12 74 (P17.lvl 0) (QC.wdOf 0) Whir.mid0.ht Whir.mid0.wd (P17.lvl 1).lv Whir.mid0.gO Whir.mid0.gQ (I.aL 0 + 27 * 5))
        (Whir.levelP Whir.chalE2 Whir.mid0.L Whir.mid0.g Whir.mid0.gO Whir.mid0.gQ Whir.mid0.ht Whir.mid0.wd Whir.mid0.i 5 Whir.mid0.vals)
        (fun out ↦ QC.LevelRep M (l0.1, l0.2.1) out ∧ QC.WsRep M l0.2.1.ps l0.2.2 18) ∧ l0.1.length = 5 ∧
      QC.RunsO M (QC.layRounds (P17.lvl 1).gFold 4 (I.aL 1) ++ QC.layTail 4 12 6 45 (P17.lvl 1) (QC.wdOf 1) Whir.mid1.ht Whir.mid1.wd (P17.lvl 2).lv Whir.mid1.gO Whir.mid1.gQ (I.aL 1 + 27 * 4))
        (Whir.levelP Whir.chalE2 Whir.mid1.L Whir.mid1.g Whir.mid1.gO Whir.mid1.gQ Whir.mid1.ht Whir.mid1.wd Whir.mid1.i 4 Whir.mid1.vals)
        (fun out ↦ QC.LevelRep M (l1.1, l1.2.1) out ∧ QC.WsRep M l1.2.1.ps l1.2.2 14) ∧ l1.1.length = 4 ∧
      GlueStep (ko := 16) (t := 74) (n := 2 ^ 20) M rp.val s1 l0.1 l0.2.1 ∧
      GlueStep (ko := 12) (t := 45) (n := 2 ^ 18) M s1 s2 l1.1 l1.2.1 ∧
      ∀ (cs : List Ring.Claim) (Pre : Mem → Prop) (lam : E2),
        List.Forall₂ (fun G cl ↦ QC.ClaimAt Pre cl G) (Dep.claimGs I rp) cs → (∀ M, Pre M → ev2 M rp.lam = lam) →
        Whir.MA 22 (fun y ↦ (Ring.batch lam cs).1 (y.drop 5 ++ y.take 5)) →
        ∀ (rs0 rs1 : List (Whir.Rnd E2)) (o0 : Whir.TailOut E2 16 74 (2 ^ 20))
          (o1 : Whir.TailOut E2 12 45 (2 ^ 18)), rs0.length = 5 → rs1.length = 4 → ∀ σ : E2,
          QC.RunsO M (QC.layFin 516 4 29 9 (P17.lvl 2) 32 9 16 2 4 (I.aL 2))
            (Whir.ladP Whir.chalE2 (.fin Whir.finD) (QC.wFin lam cs rs0 rs1 o0 o1) σ)
            fun out ↦ (Pre M ∧ QC.LevRep M l0.1 l1.1 rs0 rs1 l0.2.1 l1.2.1 o0 o1 l0.2.2 l1.2.2) → ev2 M s2 = σ → out = true := by
  unfold terminalCc Dep.ccGI
  refine hsA_bind (ringPhase_runs I.svT I.svS I.vs I.aRing gate hg) fun rp hrp ↦ ?_
  refine hsA_bind (hsA_and (lev0_hsA I B gate hg) (levelGenW_len (c := c) _ _ _ _ _ _ _ _ _ _ _ gate)) fun l0 h0 ↦ ?_
  refine hsA_bind (hsA_and (lev1_hsA I B gate hg) (levelGenW_len (c := c) _ _ _ _ _ _ _ _ _ _ _ gate)) fun l1 h1 ↦ ?_
  refine hsA_bind (glue_hsA (ko := 16) (t := 74) (n := 2 ^ 20) rp.val l0.1 l0.2.1) fun s1 g1 ↦ ?_
  refine hsA_bind (glue_hsA (ko := 12) (t := 45) (n := 2 ^ 18) s1 l1.1 l1.2.1) fun s2 g2 ↦ ?_
  refine hsA_bind (QC.hsA_pi fun cs ↦ QC.hsA_pi fun Pre ↦ QC.hsA_pi fun lam ↦ QC.hsA_pi fun hGs ↦
    QC.hsA_pi fun hlc ↦ QC.hsA_pi fun hma ↦ fin_hsA (Dep.bOf B 2) cs (Dep.claimGs I rp) lam rp.lam Pre hGs hlc
      hma l0.1 l1.1 l0.2.1 l1.2.1 l0.2.2 l1.2.2 (P17.lvl 2) 32 (I.aL 2) s2
      gate hg) fun _ hf ↦ hsA_pure ⟨rp, l0, l1, s1, s2, hrp, h0.1, h0.2, h1.1, h1.2, g1, g2, hf⟩

/-- **The opening runs for the claim the ring phase hands on** (`RingPhRep`): `whir_runsO` at `λ₀` of the ring
cells and the placed claims, the claim chain starting at the ring phase's value cell. -/
theorem whir_of_ring {M : Mem} {sl : List SliceClaim} {st : List StackClaim6} {rp : QC.RingPhC} {cl : StackClaim6}
    (hrep : QC.RingPhRep sl st M rp cl) (Pre : Mem → Prop) (hPre : Pre M)
    (rc0 rc1 : List QC.RndC) (oc0 oc1 : QC.TailOutC) (wss0 wss1 : List (List C2))
    (hr0 : rc0.length = 5) (hr1 : rc1.length = 4)
    (lay0 lay1 layF : List QC.OEv)
    (h0 : QC.RunsO M lay0 (Whir.levelP Whir.chalE2 Whir.mid0.L Whir.mid0.g Whir.mid0.gO Whir.mid0.gQ Whir.mid0.ht
      Whir.mid0.wd Whir.mid0.i 5 Whir.mid0.vals) fun out ↦ QC.LevelRep M (rc0, oc0) out ∧ QC.WsRep M oc0.ps wss0 18)
    (h1 : QC.RunsO M lay1 (Whir.levelP Whir.chalE2 Whir.mid1.L Whir.mid1.g Whir.mid1.gO Whir.mid1.gQ Whir.mid1.ht
      Whir.mid1.wd Whir.mid1.i 4 Whir.mid1.vals) fun out ↦ QC.LevelRep M (rc1, oc1) out ∧ QC.WsRep M oc1.ps wss1 14)
    (s1 s2 : C2)
    (g0 : GlueStep (ko := 16) (t := 74) (n := 2 ^ 20) M rp.val s1 rc0 oc0)
    (g1 : GlueStep (ko := 12) (t := 45) (n := 2 ^ 18) M s1 s2 rc1 oc1)
    (hF : ∀ (rs0 rs1 : List (Whir.Rnd E2)) (o0 : Whir.TailOut E2 16 74 (2 ^ 20))
        (o1 : Whir.TailOut E2 12 45 (2 ^ 18)), rs0.length = 5 → rs1.length = 4 → ∀ σ : E2,
        QC.RunsO M layF
          (Whir.ladP Whir.chalE2 (.fin Whir.finD) (QC.wFin (ev2 M rp.lam)
            (placeRing (ringOf (sl.getD 0 ⟨[], 0⟩) (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)))
              (ringOf (sl.getD 1 ⟨[], 0⟩) (rp.fs.map (ev2 M)) (rp.gs.map (ev2 M))) st)
            rs0 rs1 o0 o1) σ)
          fun out ↦ (Pre M ∧ QC.LevRep M rc0 rc1 rs0 rs1 oc0 oc1 o0 o1 wss0 wss1) → ev2 M s2 = σ → out = true) :
    QC.RunsO M (lay0 ++ (lay1 ++ layF)) (Whir.whirP cl) fun b ↦ b = true := by
  obtain ⟨rfl, hv⟩ := hrep
  exact whir_runsO _ _ Pre hPre rc0 rc1 oc0 oc1 wss0 wss1 hr0 hr1
    lay0 lay1 layF h0 h1 rp.val s1 s2 hv g0 g1 hF

end Lvm6.Node
