import PackedBundle0059

section BroadLvmSpecRulesBasic
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Compile/SpecRules/Basic.lean` (formal rev 40f877dc) as `LvmSpecRulesBasic` for lvm (WP-2).
/-
  LeanVM.Protocol.Compile.SpecRules.Basic

  Runs of a sequenced verifier program: where a run of `p.bind f` leaves `p`, the program and the
  local runs of a `bind` in terms of those of its parts, and the local runs from the empty
  history as the interactive runs.
-/


-- ===== merged from `LvmDslSpec` (GOLF module merge: `LvmDslSpec.lean` is now a stub importing `LvmSpecRulesBasic`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Compile/Spec.lean` (formal rev 40f877dc) as `LvmDslSpec` for lvm (WP-2).
/-
  LeanVM.Protocol.Compile.Spec

  A compositional calculus for doom certificates: specifications of sub-programs of the verifier
  language with a doom predicate and an escape potential, composed through `bind`, and the
  doom certificate of a whole program they yield.
-/

/-!
# Specifications of verifier programs

A `Cert` (`LeanVM.Protocol.Compile.VerifierProgram`) is stated on whole histories of a whole
program. The
leanVM verifier is a long `do`-block of sub-programs (sumcheck rounds, the bus, the WHIR levels),
and its groups of challenges straddle sub-programs (the ring-switching challenges and the
opening's batching challenge; the query positions and the level's `λ`). `Spec` is a
specification of a sub-program, run after any history `h₀`, that composes through `bind` and
gives a `Cert` for the whole program (`Spec.toCert`).

A specification `Spec p Pre Post εmax L T` carries

* `D h₀ l`, a doom predicate on the local history `l` of a run of `p` after `h₀`, meaningful at
  boundaries (after a prover move), before moves, and where `p` returns;
* `V h₀ l ≤ 1`, an *escape potential*: an upper bound on the probability, over the challenges
  still to come in the current group, that the group ends outside doom, *including* the lead of
  whatever runs after `p` when `p` returns within the group. It is a supermartingale over
  challenges (`sample`), does not grow at openings (`query`), is `1` wherever doom fails at the
  end of a group or at a return (`moveEnd`, `retEnd`), is at least the follower's lead `T`
  (capped at `1`) at a return in doom (`retDoom`), and at every boundary in doom, discounted by
  the proof of work just passed, is at most `εmax` (`bound`);
* the lead `L`, the potential at the start under `Pre`.

`Pre` makes doom hold at the start; `Post` holds where `p` returns in doom. The fields other than
the start conditions hold for every `h₀`: a specification sets `V := 1` where its assumptions
fail.

Composition (`Spec.bind`): from `Spec p Pre Post εmax Lp Lf` and `Spec (f a) (Post a) Q εmax Lf T`
for every `a`, `Spec (p.bind f) Pre Q εmax Lp T`: inside `p` the potential is `p`'s, at a return
of `p` in doom it is `f`'s start (at most `Lf`, hence at most `p`'s by `retDoom`), and after it
`f`'s. An earlier formulation charged the follower's lead through a return probability in
`bound`; it double-counted returns outside doom and its `bind` rule was false (a checked
counterexample is recorded in the branch's notes). The leaves: `ret`, `fail`, a read, a sample
(with its bad-challenge count), a proof of work (whose boundary discounts the follower's lead), a
commitment, an opening, and a joint bound for a sub-program with no prover move
(`Spec.ofNoMove`), which is how the query positions of a WHIR level get their product bound.
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters

section

variable {α β : Type}

/-! ## Local runs -/

namespace VerifierProgram

/-- The node is a prover move: a read, a proof of work or a commitment. -/
def IsMove : VerifierProgram α → Prop
  | read _ => True
  | grind _ _ => True
  | commit _ _ _ => True
  | _ => False

/-- The runs of `p` started after the history `h₀`: local histories, every opening answered from
the words committed in `h₀` and before it in the run. -/
inductive Reach (p : VerifierProgram α) (h₀ : List Ev) : List Ev → Prop where
  | nil : Reach p h₀ []
  | read {l k} (x : E) : Reach p h₀ l → p.after l = some (read k) →
      Reach p h₀ (l ++ [Ev.read x])
  | sample {l k} (c : E) : Reach p h₀ l → p.after l = some (sample k) →
      Reach p h₀ (l ++ [Ev.sample c])
  | grind {l b k} : Reach p h₀ l → p.after l = some (grind b k) →
      Reach p h₀ (l ++ [Ev.grind b])
  | commit {l ht w k} (word : Word) : Reach p h₀ l → p.after l = some (commit ht w k) →
      WellShaped w word → Reach p h₀ (l ++ [Ev.commit ht w word])
  | query {l i ps k rows} : Reach p h₀ l → p.after l = some (query i ps k) →
      answer (h₀ ++ l) i ps = some rows → Reach p h₀ (l ++ [Ev.query rows])

end VerifierProgram

/-- A local history ends with a prover move. -/
def EndsMove (l : List Ev) : Prop :=
  match l.getLast? with
  | some (Ev.read _) => True
  | some (Ev.grind _) => True
  | some (Ev.commit _ _ _) => True
  | _ => False

/-! ## Specifications -/

/-- A **specification** of the sub-program `p`: see the module docstring. -/
structure Spec (p : VerifierProgram α) (Pre : List Ev → Prop) (Post : α → List Ev → Prop)
    (εmax L T : ENNReal) where
  /-- Doom, on the local history after `h₀`. -/
  D : List Ev → List Ev → Prop
  /-- The escape potential. -/
  V : List Ev → List Ev → ENNReal
  /-- The potential is a probability bound. -/
  le_one : ∀ h₀ l, V h₀ l ≤ 1
  /-- Doom at the start. -/
  start_D : ∀ h₀, Pre h₀ → D h₀ []
  /-- The lead. -/
  start_V : ∀ h₀, Pre h₀ → V h₀ [] ≤ L
  /-- A scalar keeps doom. -/
  read : ∀ {h₀ l k} (x : E), p.Reach h₀ l → p.after l = some (.read k) → D h₀ l →
    D h₀ (l ++ [Ev.read x])
  /-- A proof of work keeps doom. -/
  grind : ∀ {h₀ l b k}, p.Reach h₀ l → p.after l = some (.grind b k) → D h₀ l →
    D h₀ (l ++ [Ev.grind b])
  /-- A well-shaped commitment keeps doom. -/
  commit : ∀ {h₀ l ht w k} (word : Word), p.Reach h₀ l → p.after l = some (.commit ht w k) →
    WellShaped w word → D h₀ l → D h₀ (l ++ [Ev.commit ht w word])
  /-- The potential is a supermartingale over a challenge. -/
  sample : ∀ {h₀ l k}, p.Reach h₀ l → p.after l = some (.sample k) →
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, V h₀ (l ++ [Ev.sample c]) ≤ V h₀ l
  /-- An opening does not raise the potential. -/
  query : ∀ {h₀ l i ps k rows}, p.Reach h₀ l → p.after l = some (.query i ps k) →
    answer (h₀ ++ l) i ps = some rows → V h₀ (l ++ [Ev.query rows]) ≤ V h₀ l
  /-- Before a prover move outside doom, the potential is `1`. -/
  moveEnd : ∀ {h₀ l q}, p.Reach h₀ l → p.after l = some q → q.IsMove → ¬ D h₀ l → 1 ≤ V h₀ l
  /-- At a return outside doom, the potential is `1`. -/
  retEnd : ∀ {h₀ l a}, p.Reach h₀ l → p.after l = some (.ret a) → ¬ D h₀ l → 1 ≤ V h₀ l
  /-- At a return in doom, the potential covers the follower's lead. -/
  retDoom : ∀ {h₀ l a}, p.Reach h₀ l → p.after l = some (.ret a) → D h₀ l → min 1 T ≤ V h₀ l
  /-- Returning in doom gives the postcondition. -/
  post : ∀ {h₀ l a}, p.Reach h₀ l → p.after l = some (.ret a) → D h₀ l → Post a (h₀ ++ l)
  /-- At a boundary in doom, the discounted potential is at most `εmax`. -/
  bound : ∀ {h₀ l}, p.Reach h₀ l → l ≠ [] → EndsMove l → D h₀ l →
    (2 : ENNReal)⁻¹ ^ grindBits l * V h₀ l ≤ εmax

end
end LeanVM.Protocol.Compile
end
-- ===== end of `LvmDslSpec` =====

/-!
# Runs of a sequenced program

A run of `p.bind f` is a run of `p` until `p` returns a value `a`, then a run of `f a`.
`VerifierProgram.retSplit p l` finds the point at which `p` returns along the history `l`: it is
`some (a, l₁, l₂)` exactly when `l = l₁ ++ l₂` and `p` returns `a` after `l₁`
(`retSplit_eq_some_iff`), and otherwise `p` has not returned along `l` and `p.bind f` is at
`p`'s node, followed by `f` (`after_bind_of_retSplit_eq_none`).

## Main results

* `VerifierProgram.after_bind_of_after`, `VerifierProgram.after_bind_append`,
  `VerifierProgram.after_bind_cases`: the program after a history of `p.bind f`, inside `p`, after a
  return of `p`, and the converse decomposition.
* `Prog.reach_bind_cases`: a local run of `p.bind f` is a run of `p`, or a run of `p` to a
  return at `l₁` followed by a run of `f a` after `h₀ ++ l₁`.
* `VerifierProgram.reach_nil_iff`: the local runs from the empty history are the interactive runs.
* `endsMove_iff_boundary`: a nonempty history ends with a prover move exactly when it is a
  boundary.
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters

section

variable {α β : Type}

/-! ## Following a history in pieces

Moved here from leanVM's `LeanVM.Protocol.Compile.Prover` (the honest prover, which lvm does not
port), names and proofs kept. -/

/-- Following a history in two pieces. -/
theorem VerifierProgram.after_append {α : Type} :
    ∀ (P : VerifierProgram α) (h h' : List Ev), P.after (h ++ h') = (P.after h).bind fun p ↦
        p.after h'
  | _, [], _ => by simp [VerifierProgram.after]
  | P, e :: es, h' => by
    cases P <;> cases e <;> simp only [List.cons_append, VerifierProgram.after,
        Option.bind_none] <;>
      first
      | exact VerifierProgram.after_append _ es h'
      | (split <;> simp [VerifierProgram.after_append _ es h'])

/-- One more event, after a history that leads to `p`, is read by `p`. -/
theorem VerifierProgram.after_append_single {α : Type} {P p : VerifierProgram α} {h : List Ev}
    (e : Ev)
    (ha : P.after h = some p) : P.after (h ++ [e]) = p.after [e] := by
  rw [VerifierProgram.after_append, ha, Option.bind_some]

namespace VerifierProgram

/-! ## Where a run leaves `p` -/

/-- The point at which `p` returns along the history `l`: the value returned, the history up to
the return, and the rest; `none` if `p` does not return along `l`. -/
def retSplit : VerifierProgram α → List Ev → Option (α × List Ev × List Ev)
  | ret a, l => some (a, [], l)
  | read k, Ev.read x :: es =>
    ((k x).retSplit es).map fun s ↦ (s.1, Ev.read x :: s.2.1, s.2.2)
  | sample k, Ev.sample c :: es =>
    ((k c).retSplit es).map fun s ↦ (s.1, Ev.sample c :: s.2.1, s.2.2)
  | grind b k, Ev.grind b' :: es =>
    if b = b' then (k.retSplit es).map fun s ↦ (s.1, Ev.grind b' :: s.2.1, s.2.2) else none
  | commit h w k, Ev.commit h' w' word :: es =>
    if h = h' ∧ w = w' then
      (k.retSplit es).map fun s ↦ (s.1, Ev.commit h' w' word :: s.2.1, s.2.2)
    else none
  | query _ _ k, Ev.query rows :: es =>
    ((k rows).retSplit es).map fun s ↦ (s.1, Ev.query rows :: s.2.1, s.2.2)
  | _, _ => none

/-- `retSplit` finds a return of `p`. -/
theorem retSplit_spec : ∀ (p : VerifierProgram α) (l : List Ev) {a : α} {l₁ l₂ : List Ev},
    p.retSplit l = some (a, l₁, l₂) → l = l₁ ++ l₂ ∧ p.after l₁ = some (ret a)
  | ret _, l, _, _, _, h => by
    simp only [retSplit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [after]
  | fail, l, _, _, _, h => by cases l <;> simp [retSplit] at h
  | read k, [], _, _, _, h => by simp [retSplit] at h
  | sample k, [], _, _, _, h => by simp [retSplit] at h
  | grind _ k, [], _, _, _, h => by simp [retSplit] at h
  | commit _ _ k, [], _, _, _, h => by simp [retSplit] at h
  | query _ _ k, [], _, _, _, h => by simp [retSplit] at h
  | read k, e :: es, _, _, _, h => by
    cases e <;> simp only [retSplit, Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨⟨a', m₁, m₂⟩, hs, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨rfl, h2⟩ := retSplit_spec _ es hs
    exact ⟨rfl, by simpa [after] using h2⟩
  | sample k, e :: es, _, _, _, h => by
    cases e <;> simp only [retSplit, Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨⟨a', m₁, m₂⟩, hs, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨rfl, h2⟩ := retSplit_spec _ es hs
    exact ⟨rfl, by simpa [after] using h2⟩
  | query _ _ k, e :: es, _, _, _, h => by
    cases e <;> simp only [retSplit, Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨⟨a', m₁, m₂⟩, hs, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨rfl, h2⟩ := retSplit_spec _ es hs
    exact ⟨rfl, by simpa [after] using h2⟩
  | grind b k, e :: es, _, _, _, h => by
    cases e <;> simp only [retSplit, reduceCtorEq] at h
    rename_i b'
    split at h
    · subst b'
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨a', m₁, m₂⟩, hs, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨rfl, h2⟩ := retSplit_spec _ es hs
      exact ⟨rfl, by simpa [after] using h2⟩
    · simp at h
  | commit ht w k, e :: es, _, _, _, h => by
    cases e <;> simp only [retSplit, reduceCtorEq] at h
    rename_i ht' w' word
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨a', m₁, m₂⟩, hs, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨rfl, h2⟩ := retSplit_spec _ es hs
      exact ⟨rfl, by simpa [after] using h2⟩
    · simp at h

/-- A return of `p` is the one `retSplit` finds. -/
theorem retSplit_of_after : ∀ (p : VerifierProgram α) (l₁ l₂ : List Ev) {a : α},
    p.after l₁ = some (ret a) → p.retSplit (l₁ ++ l₂) = some (a, l₁, l₂)
  | p, [], l₂, _, h => by
    simp only [after, Option.some.injEq] at h
    subst h
    rfl
  | p, e :: es, l₂, _, h => by
    cases p <;> cases e <;> simp only [after, reduceCtorEq] at h
    all_goals first
      | (simp only [List.cons_append, retSplit, retSplit_of_after _ es l₂ h, Option.map_some])
      | (split at h
         · rename_i hc
           simp only [List.cons_append, retSplit, hc, and_self, ↓reduceIte,
             retSplit_of_after _ es l₂ h, Option.map_some]
         · simp at h)

/-- `retSplit` characterised. -/
theorem retSplit_eq_some_iff {p : VerifierProgram α} {l : List Ev} {a : α} {l₁ l₂ : List Ev} :
    p.retSplit l = some (a, l₁, l₂) ↔ l = l₁ ++ l₂ ∧ p.after l₁ = some (ret a) :=
  ⟨retSplit_spec p l, fun ⟨h1, h2⟩ ↦ h1 ▸ retSplit_of_after p l₁ l₂ h2⟩

/-- Where `retSplit` finds nothing, `p` is not at a return. -/
theorem after_ne_ret_of_retSplit_eq_none {p : VerifierProgram α} {l : List Ev}
    (hs : p.retSplit l = none) (a : α) : p.after l ≠ some (ret a) := fun h ↦ by
  simpa [hs] using retSplit_of_after p l [] h

/-- Extending a history past a return of `p` extends the rest. -/
theorem retSplit_append {p : VerifierProgram α} {l : List Ev} {a : α} {l₁ l₂ : List Ev} (l' :
    List Ev)
    (hs : p.retSplit l = some (a, l₁, l₂)) : p.retSplit (l ++ l') = some (a, l₁, l₂ ++ l') := by
  obtain ⟨rfl, h⟩ := retSplit_eq_some_iff.1 hs
  exact retSplit_eq_some_iff.2 ⟨by simp, h⟩

/-- One event after a history along which `p` has not returned: if `p` returns now, it returns
at the new history. -/
theorem retSplit_concat {p : VerifierProgram α} {l : List Ev} {e : Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = none) (hs' : p.retSplit (l ++ [e]) = some (a, l₁, l₂)) :
    l₁ = l ++ [e] ∧ l₂ = [] := by
  obtain ⟨he, h⟩ := retSplit_eq_some_iff.1 hs'
  rcases List.eq_nil_or_concat l₂ with rfl | ⟨L, e', rfl⟩
  · simpa using he.symm
  · rw [List.concat_eq_append, ← List.append_assoc] at he
    obtain ⟨rfl, -⟩ := List.append_inj' he rfl
    simp [retSplit_of_after p l₁ L h] at hs

/-- One more event after a history that leads to `p` is read by `p`. -/
theorem after_snoc {P p : VerifierProgram α} {l : List Ev} (e : Ev) (ha : P.after l = some p) :
    P.after (l ++ [e]) = p.after [e] :=
  after_append_single e ha

/-! ## The program after a history of a `bind` -/

/-- Inside `p`, `p.bind f` is at `p`'s node followed by `f`. -/
theorem after_bind_of_after (f : α → VerifierProgram β) :
    ∀ (p : VerifierProgram α) (l : List Ev) {q : VerifierProgram α}, p.after l = some q →
      (p.bind f).after l = some (q.bind f)
  | p, [], _, h => by simp only [after, Option.some.injEq] at h; simp [after, h]
  | p, e :: es, _, h => by
    cases p <;> cases e <;> simp only [after, reduceCtorEq] at h
    all_goals first
      | exact after_bind_of_after f _ es h
      | (split at h
         · rename_i hc
           simp only [bind, after, hc, and_self, ↓reduceIte]
           exact after_bind_of_after f _ es h
         · simp at h)

/-- After a return of `p` at `l₁`, `p.bind f` runs `f a`. -/
theorem after_bind_append (f : α → VerifierProgram β) {p : VerifierProgram α} {l₁ : List Ev} {a : α}
    (h : p.after l₁ = some (ret a)) (l₂ : List Ev) :
    (p.bind f).after (l₁ ++ l₂) = (f a).after l₂ := by
  rw [VerifierProgram.after_append, after_bind_of_after f p l₁ h]
  rfl

/-- Where `retSplit` finds the return of `p`, `p.bind f` runs `f`. -/
theorem after_bind_of_retSplit_eq_some (f : α → VerifierProgram β) {p : VerifierProgram α} {l : List
    Ev} {a : α}
    {l₁ l₂ : List Ev} (hs : p.retSplit l = some (a, l₁, l₂)) :
    (p.bind f).after l = (f a).after l₂ := by
  obtain ⟨rfl, h⟩ := retSplit_eq_some_iff.1 hs
  exact after_bind_append f h l₂

/-- Where `retSplit` finds nothing, `p.bind f` is at `p`'s node, followed by `f`. -/
theorem after_bind_of_retSplit_eq_none (f : α → VerifierProgram β) :
    ∀ (p : VerifierProgram α) (l : List Ev), p.retSplit l = none →
      (p.bind f).after l = (p.after l).map fun q ↦ q.bind f
  | p, [], _ => by simp [after]
  | ret a, e :: es, h => by simp [retSplit] at h
  | fail, e :: es, _ => by simp [bind, after]
  | p, e :: es, h => by
    cases p <;> cases e <;> simp only [retSplit, reduceCtorEq, Option.map_eq_none_iff] at h <;>
      simp only [bind, after, Option.map_none]
    all_goals first
      | exact after_bind_of_retSplit_eq_none f _ es h
      | (split at h
         · rename_i hc
           simp only [hc, and_self, ↓reduceIte]
           exact after_bind_of_retSplit_eq_none f _ es (Option.map_eq_none_iff.1 h)
         · rename_i hc
           simp [hc])

/-- The converse decomposition: a node of `p.bind f` is `p`'s followed by `f`, or `f a`'s after
a return of `p` and at least one more event. -/
theorem after_bind_cases (f : α → VerifierProgram β) {p : VerifierProgram α} {l : List Ev} {r :
    VerifierProgram β}
    (h : (p.bind f).after l = some r) :
    (∃ q, p.after l = some q ∧ r = q.bind f) ∨
      ∃ a l₁ l₂, l = l₁ ++ l₂ ∧ p.after l₁ = some (ret a) ∧ l₂ ≠ [] ∧ (f a).after l₂ = some r := by
  rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · rw [after_bind_of_retSplit_eq_none f p l hs] at h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨q, hq, rfl⟩
  · obtain ⟨rfl, h1⟩ := retSplit_eq_some_iff.1 hs
    rw [after_bind_append f h1] at h
    by_cases h2 : l₂ = []
    · subst h2
      simp only [after, Option.some.injEq] at h
      exact .inl ⟨ret a, by simpa using h1, h.symm⟩
    · exact .inr ⟨a, l₁, l₂, rfl, h1, h2, h⟩

/-- A node of `p.bind f` inside `p` is `p`'s node followed by `f`: of the same kind, unless `p`
returns. -/
theorem bind_isMove {q : VerifierProgram α} {f : α → VerifierProgram β} (hq : ∀ a, q ≠ ret a) :
    (q.bind f).IsMove ↔ q.IsMove := by
  cases q with
  | ret a => exact absurd rfl (hq a)
  | _ => simp [bind, IsMove]

/-! ## Local runs of a `bind` -/

/-- A local run reaches a node. -/
theorem Reach.after_isSome {p : VerifierProgram α} {h₀ l : List Ev} (hl : p.Reach h₀ l) :
    ∃ q, p.after l = some q := by
  induction hl with
  | nil => simp [after]
  | read _ _ ha | sample _ _ ha | grind _ ha | commit _ _ ha | query _ ha =>
    rw [after_append_single _ ha]
    simp [after]

/-- The two cases of a local run of `p.bind f`. -/
private def BindRun (p : VerifierProgram α) (f : α → VerifierProgram β) (h₀ l : List Ev) : Prop :=
  (p.retSplit l = none → p.Reach h₀ l) ∧
    ∀ a l₁ l₂, p.retSplit l = some (a, l₁, l₂) → p.Reach h₀ l₁ ∧ (f a).Reach (h₀ ++ l₁) l₂

private theorem bindRun_step {p : VerifierProgram α} {f : α → VerifierProgram β} {h₀ l : List Ev}
    (e : Ev)
    (ih : BindRun p f h₀ l)
    (hp : p.Reach h₀ l → p.retSplit l = none → p.Reach h₀ (l ++ [e]))
    (hf : ∀ a l₁ l₂, l = l₁ ++ l₂ → (f a).Reach (h₀ ++ l₁) l₂ →
      (f a).after l₂ = (p.bind f).after l → (f a).Reach (h₀ ++ l₁) (l₂ ++ [e])) :
    BindRun p f h₀ (l ++ [e]) := by
  rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · have hr := hp (ih.1 hs) hs
    refine ⟨fun _ ↦ hr, fun a l₁ l₂ hs' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := retSplit_concat hs hs'
    exact ⟨hr, .nil⟩
  · obtain ⟨h1, h2⟩ := ih.2 a l₁ l₂ hs
    have hs' := retSplit_append [e] hs
    refine ⟨fun h ↦ by simp [h] at hs', fun a' l₁' l₂' h ↦ ?_⟩
    rw [hs'] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨h1, hf a l₁ l₂ (retSplit_eq_some_iff.1 hs).1 h2
      (after_bind_of_retSplit_eq_some f hs).symm⟩

private theorem bindRun {p : VerifierProgram α} {f : α → VerifierProgram β} {h₀ l : List Ev}
    (hl : (p.bind f).Reach h₀ l) : BindRun p f h₀ l := by
  induction hl with
  | nil => exact ⟨fun _ ↦ .nil, fun a l₁ l₂ h ↦ by
      obtain ⟨he, h1⟩ := retSplit_eq_some_iff.1 h
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he.symm
      exact ⟨.nil, .nil⟩⟩
  | @read l k x _ ha ih =>
    refine bindRun_step _ ih (fun hr hs ↦ ?_) (fun a l₁ l₂ _ hf he ↦ .read x hf (he.trans ha))
    obtain ⟨q, hq⟩ := hr.after_isSome
    rw [after_bind_of_retSplit_eq_none f p l hs, hq] at ha
    simp only [Option.map_some, Option.some.injEq] at ha
    cases q <;> simp [bind] at ha
    · exact absurd hq (after_ne_ret_of_retSplit_eq_none hs _)
    · exact .read x hr hq
  | @sample l k c _ ha ih =>
    refine bindRun_step _ ih (fun hr hs ↦ ?_) (fun a l₁ l₂ _ hf he ↦ .sample c hf (he.trans ha))
    obtain ⟨q, hq⟩ := hr.after_isSome
    rw [after_bind_of_retSplit_eq_none f p l hs, hq] at ha
    simp only [Option.map_some, Option.some.injEq] at ha
    cases q <;> simp [bind] at ha
    · exact absurd hq (after_ne_ret_of_retSplit_eq_none hs _)
    · exact .sample c hr hq
  | @grind l b k _ ha ih =>
    refine bindRun_step _ ih (fun hr hs ↦ ?_) (fun a l₁ l₂ _ hf he ↦ .grind hf (he.trans ha))
    obtain ⟨q, hq⟩ := hr.after_isSome
    rw [after_bind_of_retSplit_eq_none f p l hs, hq] at ha
    simp only [Option.map_some, Option.some.injEq] at ha
    cases q <;> simp [bind] at ha
    · exact absurd hq (after_ne_ret_of_retSplit_eq_none hs _)
    · obtain ⟨rfl, -⟩ := ha
      exact .grind hr hq
  | @commit l ht w k word _ ha hw ih =>
    refine bindRun_step _ ih (fun hr hs ↦ ?_)
      (fun a l₁ l₂ _ hf he ↦ .commit word hf (he.trans ha) hw)
    obtain ⟨q, hq⟩ := hr.after_isSome
    rw [after_bind_of_retSplit_eq_none f p l hs, hq] at ha
    simp only [Option.map_some, Option.some.injEq] at ha
    cases q <;> simp [bind] at ha
    · exact absurd hq (after_ne_ret_of_retSplit_eq_none hs _)
    · obtain ⟨rfl, rfl, -⟩ := ha
      exact .commit word hr hq hw
  | @query l i ps k rows _ ha hans ih =>
    refine bindRun_step _ ih (fun hr hs ↦ ?_) (fun a l₁ l₂ hl hf he ↦
      .query hf (he.trans ha) (by rw [List.append_assoc, ← hl]; exact hans))
    obtain ⟨q, hq⟩ := hr.after_isSome
    rw [after_bind_of_retSplit_eq_none f p l hs, hq] at ha
    simp only [Option.map_some, Option.some.injEq] at ha
    cases q <;> simp [bind] at ha
    · exact absurd hq (after_ne_ret_of_retSplit_eq_none hs _)
    · obtain ⟨rfl, rfl, -⟩ := ha
      exact .query hr hq hans

/-- A local run of `p.bind f` along which `p` has not returned is a run of `p`. -/
theorem reach_of_reach_bind {p : VerifierProgram α} {f : α → VerifierProgram β} {h₀ l : List Ev}
    (hl : (p.bind f).Reach h₀ l) (hs : p.retSplit l = none) : p.Reach h₀ l :=
  (bindRun hl).1 hs

/-- A local run of `p.bind f` past a return of `p` is a run of `p` to the return followed by a
run of `f a`. -/
theorem reach_of_reach_bind_of_retSplit {p : VerifierProgram α} {f : α → VerifierProgram β} {h₀ l :
    List Ev}
    {a : α} {l₁ l₂ : List Ev} (hl : (p.bind f).Reach h₀ l) (hs : p.retSplit l = some (a, l₁, l₂)) :
    p.Reach h₀ l₁ ∧ (f a).Reach (h₀ ++ l₁) l₂ :=
  (bindRun hl).2 a l₁ l₂ hs

/-! ## Runs from the empty history -/

/-- The local runs from the empty history are the interactive runs. -/
theorem reach_nil_iff {P : VerifierProgram α} {l : List Ev} : P.Reach [] l ↔ P.Reachable l := by
  constructor
  · intro hl
    induction hl with
    | nil => exact .nil
    | read x _ ha ih => exact .read x ih ha
    | sample c _ ha ih => exact .sample c ih ha
    | grind _ ha ih => exact .grind ih ha
    | commit word _ ha hw ih => exact .commit word ih ha hw
    | query _ ha hans ih => exact .query ih ha (by simpa using hans)
  · intro hl
    induction hl with
    | nil => exact .nil
    | read x _ ha ih => exact .read x ih ha
    | sample c _ ha ih => exact .sample c ih ha
    | grind _ ha ih => exact .grind ih ha
    | commit word _ ha hw ih => exact .commit word ih ha hw
    | query _ ha hans ih => exact .query ih ha (by simpa using hans)

end VerifierProgram

/-! ## Boundaries -/

/-- A nonempty history ends with a prover move exactly when it is a boundary. -/
theorem endsMove_iff_boundary {l : List Ev} (hl : l ≠ []) : EndsMove l ↔ Boundary l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons e es => rfl

/-- Ending with a prover move is decided by a nonempty suffix. -/
theorem endsMove_append {l₁ l₂ : List Ev} (h : l₂ ≠ []) : EndsMove (l₁ ++ l₂) ↔ EndsMove l₂ := by
  unfold EndsMove
  rw [List.getLast?_append_of_ne_nil _ h]

/-- The proof-of-work bits ending a history are decided by a nonempty suffix. -/
theorem grindBits_append {l₁ l₂ : List Ev} (h : l₂ ≠ []) : grindBits (l₁ ++ l₂) = grindBits l₂ := by
  unfold grindBits
  rw [List.getLast?_append_of_ne_nil _ h]

end
end LeanVM.Protocol.Compile
end BroadLvmSpecRulesBasic

section BroadPackedBundle0095
section ScopeLvmSpecRulesBind
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Compile/SpecRules/Bind.lean` (formal rev 40f877dc) as `LvmSpecRulesBind` for lvm (WP-2).
/-
  LeanVM.Protocol.Compile.SpecRules.Bind

  The structural rules of the specification calculus: consequence, sequencing (`Spec.bind`),
  and case splits on values.
-/




/-!
# Structural rules for specifications

* `Spec.mono`: strengthen the precondition, weaken the postcondition, raise `εmax` and the
  lead, lower the follower's allowance.
* `Spec.bind`: from `S : Spec p Pre Post εmax Lp Lf` and `F : ∀ a, Spec (f a) (Post a) Q εmax
  Lf T`, a specification `Spec (p.bind f) Pre Q εmax Lp T`. Its doom (`Spec.bindD`) and potential
  (`Spec.bindV`) are `p`'s strictly inside `p`; at a return of `p` at `l₁` the doom is `p`'s and
  `f a`'s start's, the potential `f a`'s start's in `p`'s doom and `1` outside it; after the
  return, `f a`'s. The potential at a return in doom is at most `Lf` (`f`'s lead) and so at most
  `p`'s (`retDoom` of `S`), which is what makes `p`'s supermartingale and bound carry over.
* `Spec.bind'`: the same for `p >>= f`; `Spec.ite`, `Spec.congr`: case splits; `Spec.dead`: any
  program from an unsatisfiable precondition.
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters VerifierProgram

section

variable {α β : Type}

/-- The average of a function into `[0, 1]` over the challenges is at most `1`. -/
theorem avg_le_one (g : E → ENNReal) (hg : ∀ c, g c ≤ 1) :
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, g c ≤ 1 := by
  calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, g c
      ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ _c : E, (1 : ENNReal) := by gcongr with c; exact hg c
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact ENNReal.inv_mul_cancel (by simp) (by simp)

namespace VerifierProgram

/-- A local run of `p.bind f` is strictly inside `p`, at `p`'s node followed by `f`, or at or
after a return of `p`, in a run of `f a`. -/
theorem reach_bind_pos {p : VerifierProgram α} {f : α → VerifierProgram β} {h₀ l : List Ev}
    (hl : (p.bind f).Reach h₀ l) :
    (p.retSplit l = none ∧ p.Reach h₀ l ∧ ∃ q, p.after l = some q ∧ (∀ a, q ≠ ret a) ∧
        (p.bind f).after l = some (q.bind f)) ∨
      ∃ a l₁ l₂, p.retSplit l = some (a, l₁, l₂) ∧ l = l₁ ++ l₂ ∧ p.Reach h₀ l₁ ∧
        p.after l₁ = some (ret a) ∧ (f a).Reach (h₀ ++ l₁) l₂ ∧
        (p.bind f).after l = (f a).after l₂ := by
  rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · have hr := reach_of_reach_bind hl hs
    obtain ⟨q, hq⟩ := hr.after_isSome
    refine .inl ⟨rfl, hr, q, hq, fun a h ↦ after_ne_ret_of_retSplit_eq_none hs a (h ▸ hq), ?_⟩
    rw [after_bind_of_retSplit_eq_none f p l hs, hq]
    rfl
  · obtain ⟨h1, h2⟩ := reach_of_reach_bind_of_retSplit hl hs
    obtain ⟨he, ha⟩ := retSplit_eq_some_iff.1 hs
    exact .inr ⟨a, l₁, l₂, rfl, he, h1, ha, h2, after_bind_of_retSplit_eq_some f hs⟩

/-- `p` at a return is found by `retSplit` there. -/
theorem retSplit_self {p : VerifierProgram α} {l : List Ev} {a : α} (h : p.after l = some (ret a)) :
    p.retSplit l = some (a, l, []) := by
  simpa using retSplit_of_after p l [] h

end VerifierProgram

namespace Spec

variable {p : VerifierProgram α} {Pre Pre' : List Ev → Prop} {Post Post' : α → List Ev → Prop}
  {εmax εmax' L L' T T' : ENNReal}

/-! ## Consequence -/

/-- **Consequence**: a stronger precondition, a weaker postcondition, a larger `εmax` and lead,
a smaller follower's allowance. -/
def mono (S : Spec p Pre Post εmax L T) (hPre : ∀ h, Pre' h → Pre h)
    (hPost : ∀ a h, Post a h → Post' a h) (hε : εmax ≤ εmax') (hL : L ≤ L') (hT : T' ≤ T) :
    Spec p Pre' Post' εmax' L' T' where
  D := S.D
  V := S.V
  le_one := S.le_one
  start_D h hp := S.start_D h (hPre h hp)
  start_V h hp := (S.start_V h (hPre h hp)).trans hL
  read := S.read
  grind := S.grind
  commit := S.commit
  sample := S.sample
  query := S.query
  moveEnd := S.moveEnd
  retEnd := S.retEnd
  retDoom hl ha hD := le_trans (min_le_min_left 1 hT) (S.retDoom hl ha hD)
  post hl ha hD := hPost _ _ (S.post hl ha hD)
  bound hl hne hm hD := (S.bound hl hne hm hD).trans hε

/-- **A dead branch**: any program from an unsatisfiable precondition, with any lead (doom never
holds and the potential is `1`). -/
def dead : Spec p (fun _ ↦ False) Post εmax L T where
  D _ _ := False
  V _ _ := 1
  le_one _ _ := le_rfl
  start_D _ h := h
  start_V _ h := h.elim
  read := by intros; contradiction
  grind := by intros; contradiction
  commit := by intros; contradiction
  sample := by intros; exact avg_le_one _ fun _ ↦ le_rfl
  query := by intros; exact le_rfl
  moveEnd := by intros; exact le_rfl
  retEnd := by intros; exact le_rfl
  retDoom := by intros; contradiction
  post := by intros; contradiction
  bound := by intros; contradiction

open Classical in
/-- **An existential precondition**: a family of specifications, one per witness `i` of the
precondition, is a specification from `∃ i, Pre i`, the witness chosen from the start history
(doom and potential depend on the start history only through it). -/
noncomputable def exPre {ι : Type} {Pre : ι → List Ev → Prop}
    (S : ∀ i, Spec p (Pre i) Post εmax L T) : Spec p (fun h ↦ ∃ i, Pre i h) Post εmax L T where
  D h₀ l := if h : ∃ i, Pre i h₀ then (S h.choose).D h₀ l else False
  V h₀ l := if h : ∃ i, Pre i h₀ then (S h.choose).V h₀ l else 1
  le_one h₀ l := by split_ifs <;> first | exact (S _).le_one _ _ | exact le_rfl
  start_D h₀ h := by rw [dite_eq_left h]; exact (S _).start_D h₀ h.choose_spec
  start_V h₀ h := by rw [dite_eq_left h]; exact (S _).start_V h₀ h.choose_spec
  read x hl ha hD := by
    split_ifs at hD ⊢ with h
    exact (S _).read x hl ha hD
  grind hl ha hD := by
    split_ifs at hD ⊢ with h
    exact (S _).grind hl ha hD
  commit word hl ha hw hD := by
    split_ifs at hD ⊢ with h
    exact (S _).commit word hl ha hw hD
  sample hl ha := by
    split_ifs with h
    · exact (S _).sample hl ha
    · exact avg_le_one _ fun _ ↦ le_rfl
  query hl ha hq := by
    split_ifs with h
    · exact (S _).query hl ha hq
    · exact le_rfl
  moveEnd hl ha hm hD := by
    split_ifs at hD ⊢ with h
    · exact (S _).moveEnd hl ha hm hD
    · exact le_rfl
  retEnd hl ha hD := by
    split_ifs at hD ⊢ with h
    · exact (S _).retEnd hl ha hD
    · exact le_rfl
  retDoom hl ha hD := by
    split_ifs at hD ⊢ with h
    exact (S _).retDoom hl ha hD
  post hl ha hD := by
    split_ifs at hD with h
    exact (S _).post hl ha hD
  bound hl hne hm hD := by
    split_ifs at hD ⊢ with h
    exact (S _).bound hl hne hm hD

/-- Transport along an equality of programs (for a `match` or a definitional unfolding). -/
def congr {p' : VerifierProgram α} (h : p = p') (S : Spec p Pre Post εmax L T) :
    Spec p' Pre Post εmax L T := h ▸ S

/-- **Case split** on a decidable proposition. -/
def ite {c : Prop} [Decidable c] {p₁ p₂ : VerifierProgram α} (S₁ : c → Spec p₁ Pre Post εmax L T)
    (S₂ : ¬ c → Spec p₂ Pre Post εmax L T) : Spec (if c then p₁ else p₂) Pre Post εmax L T :=
  if h : c then (S₁ h).congr (by simp [h]) else (S₂ h).congr (by simp [h])

/-! ## Sequencing -/

section Bind

variable {f : α → VerifierProgram β} {Q : β → List Ev → Prop} {Lp Lf : ENNReal}
  (S : Spec p Pre Post εmax Lp Lf) (F : ∀ a, Spec (f a) (Post a) Q εmax Lf T)

/-- Doom of `p.bind f`: `p`'s strictly inside `p`; at a return of `p`, `p`'s and the start doom
of `f a`; after it, `f a`'s. -/
def bindD (h₀ l : List Ev) : Prop :=
  match p.retSplit l with
  | none => S.D h₀ l
  | some (a, l₁, l₂) => (l₂ = [] → S.D h₀ l₁) ∧ (F a).D (h₀ ++ l₁) l₂

open Classical in
/-- The potential of `p.bind f`: `p`'s strictly inside `p`; at a return of `p`, the start
potential of `f a` in `p`'s doom and `1` outside it; after it, `f a`'s. -/
noncomputable def bindV (h₀ l : List Ev) : ENNReal :=
  match p.retSplit l with
  | none => S.V h₀ l
  | some (a, l₁, l₂) => if l₂ = [] ∧ ¬ S.D h₀ l₁ then 1 else (F a).V (h₀ ++ l₁) l₂

variable {S F}

theorem bindD_none {h₀ l : List Ev} (hs : p.retSplit l = none) :
    bindD S F h₀ l ↔ S.D h₀ l := by
  unfold bindD; rw [hs]

theorem bindD_some {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) :
    bindD S F h₀ l ↔ (l₂ = [] → S.D h₀ l₁) ∧ (F a).D (h₀ ++ l₁) l₂ := by
  unfold bindD; rw [hs]

theorem bindV_none {h₀ l : List Ev} (hs : p.retSplit l = none) :
    bindV S F h₀ l = S.V h₀ l := by
  unfold bindV; rw [hs]

open Classical in
theorem bindV_some {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) :
    bindV S F h₀ l = if l₂ = [] ∧ ¬ S.D h₀ l₁ then 1 else (F a).V (h₀ ++ l₁) l₂ := by
  unfold bindV; rw [hs]

theorem bindD_after {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hne : l₂ ≠ []) :
    bindD S F h₀ l ↔ (F a).D (h₀ ++ l₁) l₂ := by
  rw [bindD_some hs]; simp [hne]

theorem bindV_after {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hne : l₂ ≠ []) :
    bindV S F h₀ l = (F a).V (h₀ ++ l₁) l₂ := by
  rw [bindV_some hs]; simp [hne]

/-- At a return of `p` in doom, `f a` starts in doom with a potential at most `p`'s. -/
theorem ret_doom {h₀ l₁ : List Ev} {a : α} (hp : p.Reach h₀ l₁)
    (ha : p.after l₁ = some (ret a)) (hD : S.D h₀ l₁) :
    (F a).D (h₀ ++ l₁) [] ∧ (F a).V (h₀ ++ l₁) [] ≤ S.V h₀ l₁ := by
  have hpost := S.post hp ha hD
  exact ⟨(F a).start_D _ hpost,
    le_trans (le_min ((F a).le_one _ _) ((F a).start_V _ hpost)) (S.retDoom hp ha hD)⟩

/-- At a return of `p`, the potential of the composite is at most `p`'s. -/
theorem bindV_le_at_ret {h₀ l₁ : List Ev} {a : α} (hp : p.Reach h₀ l₁)
    (ha : p.after l₁ = some (ret a)) : bindV S F h₀ l₁ ≤ S.V h₀ l₁ := by
  rw [bindV_some (retSplit_self ha)]
  by_cases hD : S.D h₀ l₁
  · simpa [hD] using (ret_doom hp ha hD).2
  · simpa [hD] using S.retEnd hp ha hD

/-- At a return of `p` in doom, the composite is in doom. -/
theorem bindD_at_ret {h₀ l₁ : List Ev} {a : α} (hp : p.Reach h₀ l₁)
    (ha : p.after l₁ = some (ret a)) (hD : S.D h₀ l₁) : bindD S F h₀ l₁ :=
  (bindD_some (retSplit_self ha)).2 ⟨fun _ ↦ hD, (ret_doom hp ha hD).1⟩

/-- One event past a history strictly inside `p`: the composite's potential is at most `p`'s. -/
theorem bindV_le_child {h₀ l : List Ev} {e : Ev} (hs : p.retSplit l = none)
    (hp : p.Reach h₀ (l ++ [e])) : bindV S F h₀ (l ++ [e]) ≤ S.V h₀ (l ++ [e]) := by
  rcases hs' : p.retSplit (l ++ [e]) with _ | ⟨a, l₁, l₂⟩
  · rw [bindV_none hs']
  · obtain ⟨rfl, rfl⟩ := retSplit_concat hs hs'
    exact bindV_le_at_ret hp (by simpa using (retSplit_eq_some_iff.1 hs').2)

/-- One event past a history strictly inside `p`: `p`'s doom gives the composite's. -/
theorem bindD_child {h₀ l : List Ev} {e : Ev} (hs : p.retSplit l = none)
    (hp : p.Reach h₀ (l ++ [e])) (hD : S.D h₀ (l ++ [e])) : bindD S F h₀ (l ++ [e]) := by
  rcases hs' : p.retSplit (l ++ [e]) with _ | ⟨a, l₁, l₂⟩
  · exact (bindD_none hs').2 hD
  · obtain ⟨rfl, rfl⟩ := retSplit_concat hs hs'
    exact bindD_at_ret hp (by simpa using (retSplit_eq_some_iff.1 hs').2) hD

/-- A prover move keeps the composite's doom, given that it keeps `p`'s and `f a`'s. -/
theorem bindD_keep {h₀ l : List Ev} (e : Ev) (hl : (p.bind f).Reach h₀ l) (hD : bindD S F h₀ l)
    (hp : ∀ q, p.Reach h₀ l → p.after l = some q → (∀ a, q ≠ ret a) →
      (p.bind f).after l = some (q.bind f) → S.D h₀ l →
        p.Reach h₀ (l ++ [e]) ∧ S.D h₀ (l ++ [e]))
    (hf : ∀ a l₁ l₂, (f a).Reach (h₀ ++ l₁) l₂ → (f a).after l₂ = (p.bind f).after l →
      (F a).D (h₀ ++ l₁) l₂ → (F a).D (h₀ ++ l₁) (l₂ ++ [e])) :
    bindD S F h₀ (l ++ [e]) := by
  rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
  · obtain ⟨hr', hD'⟩ := hp q hr hq hnr hb ((bindD_none hs).1 hD)
    exact bindD_child hs hr' hD'
  · rw [bindD_after (retSplit_append [e] hs) (by simp)]
    exact hf a l₁ l₂ h2 hb.symm ((bindD_some hs).1 hD).2

/-- Outside the composite's doom past a return of `p`: the potential is `1`, or `f a`'s outside
`f a`'s doom. -/
theorem bindV_of_not_bindD {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hD : ¬ bindD S F h₀ l) :
    1 ≤ bindV S F h₀ l ∨ (bindV S F h₀ l = (F a).V (h₀ ++ l₁) l₂ ∧ ¬ (F a).D (h₀ ++ l₁) l₂) := by
  rw [bindD_some hs] at hD
  rw [bindV_some hs]
  by_cases hc : l₂ = [] ∧ ¬ S.D h₀ l₁
  · exact .inl (by simp [hc])
  · refine .inr ⟨by simp [hc], fun hF ↦ hD ⟨fun h ↦ ?_, hF⟩⟩
    by_contra hn
    exact hc ⟨h, hn⟩

/-- In the composite's doom past a return of `p`, the potential is `f a`'s. -/
theorem bindV_of_bindD {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hD : bindD S F h₀ l) :
    bindV S F h₀ l = (F a).V (h₀ ++ l₁) l₂ ∧ (F a).D (h₀ ++ l₁) l₂ := by
  rw [bindD_some hs] at hD
  rw [bindV_some hs]
  refine ⟨?_, hD.2⟩
  have : ¬ (l₂ = [] ∧ ¬ S.D h₀ l₁) := fun ⟨h1, h2⟩ ↦ h2 (hD.1 h1)
  simp only [this, ite_false]

variable (S F)

/-- **Sequencing.** `p` specified with the follower's allowance `Lf`, `f a` from `Post a` with
lead `Lf`, give `p.bind f` from `Pre` with `p`'s lead. -/
noncomputable def bind : Spec (p.bind f) Pre Q εmax Lp T where
  D := bindD S F
  V := bindV S F
  le_one h₀ l := by
    unfold bindV
    split
    · exact S.le_one _ _
    · split_ifs
      · exact le_rfl
      · exact (F _).le_one _ _
  start_D h₀ hPre := by
    rcases hs : p.retSplit [] with _ | ⟨a, l₁, l₂⟩
    · exact (bindD_none hs).2 (S.start_D h₀ hPre)
    · obtain ⟨he, ha⟩ := retSplit_eq_some_iff.1 hs
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he.symm
      exact bindD_at_ret .nil ha (S.start_D h₀ hPre)
  start_V h₀ hPre := by
    rcases hs : p.retSplit [] with _ | ⟨a, l₁, l₂⟩
    · rw [bindV_none hs]; exact S.start_V h₀ hPre
    · obtain ⟨he, ha⟩ := retSplit_eq_some_iff.1 hs
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he.symm
      exact (bindV_le_at_ret .nil ha).trans (S.start_V h₀ hPre)
  read := by
    intro h₀ l k x hl ha hD
    refine bindD_keep _ hl hD (fun q hr hq hnr hb hD ↦ ?_)
      (fun a _ _ hr he hD ↦ (F a).read x hr (he.trans ha) hD)
    rw [ha] at hb
    cases q with
    | ret a => exact absurd rfl (hnr a)
    | read k' => exact ⟨.read x hr hq, S.read x hr hq hD⟩
    | _ => simp [VerifierProgram.bind] at hb
  grind := by
    intro h₀ l b k hl ha hD
    refine bindD_keep _ hl hD (fun q hr hq hnr hb hD ↦ ?_)
      (fun a _ _ hr he hD ↦ (F a).grind hr (he.trans ha) hD)
    rw [ha] at hb
    cases q with
    | ret a => exact absurd rfl (hnr a)
    | grind b' k' =>
      simp only [VerifierProgram.bind, Option.some.injEq, VerifierProgram.grind.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact ⟨.grind hr hq, S.grind hr hq hD⟩
    | _ => simp [VerifierProgram.bind] at hb
  commit := by
    intro h₀ l ht w k word hl ha hw hD
    refine bindD_keep _ hl hD (fun q hr hq hnr hb hD ↦ ?_)
      (fun a _ _ hr he hD ↦ (F a).commit word hr (he.trans ha) hw hD)
    rw [ha] at hb
    cases q with
    | ret a => exact absurd rfl (hnr a)
    | commit ht' w' k' =>
      simp only [VerifierProgram.bind, Option.some.injEq, VerifierProgram.commit.injEq] at hb
      obtain ⟨rfl, rfl, -⟩ := hb
      exact ⟨.commit word hr hq hw, S.commit word hr hq hw hD⟩
    | _ => simp [VerifierProgram.bind] at hb
  sample := by
    intro h₀ l k hl ha
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | sample k' =>
        rw [bindV_none hs]
        calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, bindV S F h₀ (l ++ [Ev.sample c])
            ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, S.V h₀ (l ++ [Ev.sample c]) := by
              gcongr with c
              exact bindV_le_child hs (.sample c hr hq)
          _ ≤ S.V h₀ l := S.sample hr hq
      | _ => simp [VerifierProgram.bind] at hb
    · have hfa : (f a).after l₂ = some (.sample k) := hb.symm.trans ha
      have hc : ∀ c, bindV S F h₀ (l ++ [Ev.sample c]) = (F a).V (h₀ ++ l₁) (l₂ ++ [Ev.sample c]) :=
        fun c ↦ bindV_after (retSplit_append [Ev.sample c] hs) (by simp)
      simp only [hc]
      rw [bindV_some hs]
      split_ifs
      · exact avg_le_one _ fun c ↦ (F a).le_one _ _
      · exact (F a).sample h2 hfa
  query := by
    intro h₀ l i ps k rows hl ha hans
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, he, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | query i' ps' k' =>
        simp only [VerifierProgram.bind, Option.some.injEq, VerifierProgram.query.injEq] at hb
        obtain ⟨rfl, rfl, -⟩ := hb
        rw [bindV_none hs]
        exact (bindV_le_child hs (.query hr hq hans)).trans (S.query hr hq hans)
      | _ => simp [VerifierProgram.bind] at hb
    · have hfa : (f a).after l₂ = some (.query i ps k) := hb.symm.trans ha
      rw [bindV_after (retSplit_append [Ev.query rows] hs) (by simp), bindV_some hs]
      split_ifs
      · exact (F a).le_one _ _
      · exact (F a).query h2 hfa (by rw [List.append_assoc, ← he]; exact hans)
  moveEnd := by
    intro h₀ l q' hl ha hm hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha, Option.some.injEq] at hb
      subst hb
      rw [bindV_none hs]
      exact S.moveEnd hr hq ((bind_isMove hnr).1 hm) (fun h ↦ hD ((bindD_none hs).2 h))
    · rcases bindV_of_not_bindD hs hD with h | ⟨h, hn⟩
      · exact h
      · rw [h]; exact (F a).moveEnd h2 (hb.symm.trans ha) hm hn
  retEnd := by
    intro h₀ l b hl ha hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | _ => simp [VerifierProgram.bind] at hb
    · rcases bindV_of_not_bindD hs hD with h | ⟨h, hn⟩
      · exact h
      · rw [h]; exact (F a).retEnd h2 (hb.symm.trans ha) hn
  retDoom := by
    intro h₀ l b hl ha hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | _ => simp [VerifierProgram.bind] at hb
    · obtain ⟨h, hF⟩ := bindV_of_bindD hs hD
      rw [h]; exact (F a).retDoom h2 (hb.symm.trans ha) hF
  post := by
    intro h₀ l b hl ha hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, he, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | _ => simp [VerifierProgram.bind] at hb
    · have := (F a).post h2 (hb.symm.trans ha) (bindV_of_bindD hs hD).2
      rwa [List.append_assoc, ← he] at this
  bound := by
    intro h₀ l hl hne hm hD
    rcases reach_bind_pos hl with ⟨hs, hr, -, -, -, -⟩ | ⟨a, l₁, l₂, hs, he, h1, ha1, h2, hb⟩
    · rw [bindV_none hs]
      exact S.bound hr hne hm ((bindD_none hs).1 hD)
    · obtain ⟨hV, hF⟩ := bindV_of_bindD hs hD
      rw [hV]
      by_cases h₂ : l₂ = []
      · subst h₂
        simp only [List.append_nil] at he
        subst he
        have hD₁ := ((bindD_some hs).1 hD).1 rfl
        exact le_trans (by gcongr; exact (ret_doom h1 ha1 hD₁).2) (S.bound h1 hne hm hD₁)
      · subst he
        rw [grindBits_append h₂]
        exact (F a).bound h2 h₂ ((endsMove_append h₂).1 hm) hF

/-- The doom of a sequence. -/
theorem bind_D : (S.bind F).D = bindD S F := rfl

/-- **Sequencing** in `do`-notation. -/
noncomputable def bind' : Spec (p >>= f) Pre Q εmax Lp T := S.bind F

end Bind

end Spec

end
end LeanVM.Protocol.Compile

end ScopeLvmSpecRulesBind

section ScopeLvmCertSFrame
-- WP-14 (ASM). `Spec.frame`, `Spec.retInv`, `Spec.congr_D`: ported from leanVM
-- `formal/lean_vm/LeanVM/Protocol/EndToEnd/Sound/Frame.lean` (formal rev 40f877dc), unchanged
-- statements and proofs (namespace `LeanVM.Protocol.Compile`); `Spec.orStable` is new for lvm (two
-- commitments opened one after the other, BLUEPRINT A16).


/-!
# Frame rules for the assembly

* `Spec.frame` (leanVM): an invariant `J` of the history that the sub-program's runs keep is
  carried from the precondition to the postcondition.
* `Spec.retInv` (leanVM): a property of every value the program can return is added to the
  postcondition.
* **`Spec.orStable`** (new): a sub-program specified from `A` with postcondition `False` (it never
  returns in doom: a stacked opening), and a predicate `M` its runs keep (it commits nothing that
  `M` reads), give a specification from `A ∨ M` with postcondition `M`. Doom is `A`'s where `A`
  holds at the start, else `M`, kept to the return; the potential there is the follower's
  allowance. This is how `C_main`'s opening precondition is carried across `C_rec`'s opening
  (WP-7 hand-off a): the doom before the openings is "`C_rec`'s claims fail or `C_main`'s fail".
* **`Spec.or`** (new): two specifications of one program give one whose doom is the union (the
  potential is the smaller of the two). `P_S`'s certificate is the union of the statement's doom
  (`psSpec`) and the residual's doom (`LvmCertSRes`): not doomed at every boundary then gives both
  a good candidate pair and a residual that is the fold of `C_rec`'s candidate (the decoder's input).
* **`Spec.atRet`** (new): a program of prover moves only (`MovesOnly`, e.g. `readScalars n`), from no
  doom, whose doom is created at its return (`Post` there), as `Spec.commitP` creates it at a
  commitment.
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters

section

variable {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop} {Post : α → List Ev → Prop}
  {εmax L T : ENNReal}

namespace Spec

open Classical in
/-- **The frame rule** (leanVM): an invariant `J` of the history that every run of `p` keeps is
carried from the precondition to the postcondition. -/
noncomputable def frame (S : Spec p Pre Post εmax L T) (J : List Ev → Prop)
    (hJ : ∀ h₀ l, p.Reach h₀ l → J h₀ → J (h₀ ++ l)) :
    Spec p (fun h ↦ Pre h ∧ J h) (fun a h ↦ Post a h ∧ J h) εmax L T where
  D h₀ l := J h₀ ∧ S.D h₀ l
  V h₀ l := if J h₀ then S.V h₀ l else 1
  le_one h₀ l := by split_ifs; exacts [S.le_one _ _, le_rfl]
  start_D h₀ h := ⟨h.2, S.start_D h₀ h.1⟩
  start_V h₀ h := by simp only [h.2, ↓reduceIte]; exact S.start_V h₀ h.1
  read x hl ha hD := ⟨hD.1, S.read x hl ha hD.2⟩
  grind hl ha hD := ⟨hD.1, S.grind hl ha hD.2⟩
  commit word hl ha hw hD := ⟨hD.1, S.commit word hl ha hw hD.2⟩
  sample {h₀ _ _} hl ha := by
    by_cases hJ0 : J h₀
    · simp only [hJ0, ↓reduceIte]; exact S.sample hl ha
    · simp only [hJ0, ↓reduceIte]; exact avg_le_one _ fun _ ↦ le_rfl
  query {h₀ _ _ _ _ _} hl ha hans := by
    by_cases hJ0 : J h₀
    · simp only [hJ0, ↓reduceIte]; exact S.query hl ha hans
    · simp [hJ0]
  moveEnd {h₀ _ _} hl ha hm hD := by
    by_cases hJ0 : J h₀
    · simp only [hJ0, ↓reduceIte]; exact S.moveEnd hl ha hm fun h ↦ hD ⟨hJ0, h⟩
    · simp [hJ0]
  retEnd {h₀ _ _} hl ha hD := by
    by_cases hJ0 : J h₀
    · simp only [hJ0, ↓reduceIte]; exact S.retEnd hl ha fun h ↦ hD ⟨hJ0, h⟩
    · simp [hJ0]
  retDoom hl ha hD := by simp only [hD.1, ↓reduceIte]; exact S.retDoom hl ha hD.2
  post hl ha hD := ⟨S.post hl ha hD.2, hJ _ _ hl hD.1⟩
  bound hl hne hm hD := by simp only [hD.1, ↓reduceIte]; exact S.bound hl hne hm hD.2

/-- The doom of a framed specification. -/
theorem frame_D (S : Spec p Pre Post εmax L T) (J : List Ev → Prop)
    (hJ : ∀ h₀ l, p.Reach h₀ l → J h₀ → J (h₀ ++ l)) (h₀ l : List Ev) :
    (S.frame J hJ).D h₀ l ↔ J h₀ ∧ S.D h₀ l := Iff.rfl

/-- **A return invariant** (leanVM): a property of every value `p` returns is added to the
postcondition. -/
def retInv (S : Spec p Pre Post εmax L T) (Q : α → Prop)
    (hQ : ∀ l a, p.after l = some (.ret a) → Q a) :
    Spec p Pre (fun a h ↦ Post a h ∧ Q a) εmax L T where
  D := S.D
  V := S.V
  le_one := S.le_one
  start_D := S.start_D
  start_V := S.start_V
  read := S.read
  grind := S.grind
  commit := S.commit
  sample := S.sample
  query := S.query
  moveEnd := S.moveEnd
  retEnd := S.retEnd
  retDoom := S.retDoom
  post hl ha hD := ⟨S.post hl ha hD, hQ _ _ ha⟩
  bound := S.bound

/-- The doom of a specification transported along an equality of programs is unchanged. -/
theorem congr_D {p' : VerifierProgram α} (h : p = p') (S : Spec p Pre Post εmax L T) :
    (S.congr h).D = S.D := by
  subst h; rfl

/-- The average of a constant over the challenges is the constant. -/
theorem avg_const (k : ENNReal) : (Fintype.card E : ENNReal)⁻¹ * ∑ _c : E, k = k := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

open Classical in
/-- **Carry a stable predicate across a sub-program that never returns in doom** (new): from
`A ∨ M`, doom is `S`'s where `A` holds at the start, otherwise `M`, which every run keeps; the
postcondition is `M`. The lead is the larger of `S`'s and the follower's allowance. -/
noncomputable def orStable {A M : List Ev → Prop} (S : Spec p A (fun _ _ ↦ False) εmax L T)
    (hM : ∀ h₀ l, p.Reach h₀ l → M h₀ → M (h₀ ++ l)) (hT : T ≤ εmax) :
    Spec p (fun h ↦ A h ∨ M h) (fun _ h ↦ M h) εmax (max L T) T where
  D h₀ l := if A h₀ then S.D h₀ l else M h₀
  V h₀ l := if A h₀ then S.V h₀ l else if M h₀ then min 1 T else 1
  le_one h₀ l := by split_ifs; exacts [S.le_one _ _, min_le_left _ _, le_rfl]
  start_D h₀ h := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact S.start_D h₀ hA
    · simp only [hA, ↓reduceIte]; exact h.resolve_left hA
  start_V h₀ h := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact (S.start_V h₀ hA).trans (le_max_left _ _)
    · simp only [hA, h.resolve_left hA, ↓reduceIte]
      exact (min_le_right _ _).trans (le_max_right _ _)
  read {h₀ _ _} x hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.read x hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; exact hD
  grind {h₀ _ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.grind hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; exact hD
  commit {h₀ _ _ _ _} word hl ha hw hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.commit word hl ha hw hD
    · simp only [hA, ↓reduceIte] at hD ⊢; exact hD
  sample {h₀ _ _} hl ha := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact S.sample hl ha
    · by_cases hM0 : M h₀
      · simp only [hA, hM0, ↓reduceIte, avg_const, le_refl]
      · simp only [hA, hM0, ↓reduceIte]; exact avg_le_one _ fun _ ↦ le_rfl
  query {h₀ _ _ _ _ _} hl ha hans := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact S.query hl ha hans
    · simp only [hA, ↓reduceIte]; exact le_rfl
  moveEnd {h₀ _ _} hl ha hm hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.moveEnd hl ha hm hD
    · simp only [hA, ↓reduceIte] at hD ⊢; simp [hD]
  retEnd {h₀ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.retEnd hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; simp [hD]
  retDoom {h₀ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.retDoom hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; simp [hD]
  post {h₀ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD; exact (S.post hl ha hD).elim
    · simp only [hA, ↓reduceIte] at hD; exact hM _ _ hl hD
  bound {h₀ _} hl hne hm hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.bound hl hne hm hD
    · simp only [hA, ↓reduceIte] at hD ⊢
      simp only [hD, ↓reduceIte]
      calc (2 : ENNReal)⁻¹ ^ grindBits _ * min 1 T ≤ 1 * min 1 T := by
            gcongr; exact pow_le_one₀ (by simp) (ENNReal.inv_le_one.2 (by norm_num))
        _ ≤ εmax := by rw [one_mul]; exact (min_le_right _ _).trans hT

open Classical in
/-- **Carry a predicate across a sub-program that never returns in doom, changing it at the
return** (new for lvm2, `orStable` with the carried predicate checked only at the returns): from
`A ∨ M`, doom is `S`'s where `A` holds at the start, otherwise `M` (of the start); the
postcondition is `M'`, which every completed run turns `M` into. `C_main`'s opening precondition
crosses `C_rec`'s two-level opening this way: that opening adds exactly one commitment. -/
noncomputable def orStableRet {A M M' : List Ev → Prop} (S : Spec p A (fun _ _ ↦ False) εmax L T)
    (hM : ∀ h₀ l a, p.Reach h₀ l → p.after l = some (.ret a) → M h₀ → M' (h₀ ++ l))
    (hT : T ≤ εmax) :
    Spec p (fun h ↦ A h ∨ M h) (fun _ h ↦ M' h) εmax (max L T) T where
  D h₀ l := if A h₀ then S.D h₀ l else M h₀
  V h₀ l := if A h₀ then S.V h₀ l else if M h₀ then min 1 T else 1
  le_one h₀ l := by split_ifs; exacts [S.le_one _ _, min_le_left _ _, le_rfl]
  start_D h₀ h := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact S.start_D h₀ hA
    · simp only [hA, ↓reduceIte]; exact h.resolve_left hA
  start_V h₀ h := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact (S.start_V h₀ hA).trans (le_max_left _ _)
    · simp only [hA, h.resolve_left hA, ↓reduceIte]
      exact (min_le_right _ _).trans (le_max_right _ _)
  read {h₀ _ _} x hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.read x hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; exact hD
  grind {h₀ _ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.grind hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; exact hD
  commit {h₀ _ _ _ _} word hl ha hw hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.commit word hl ha hw hD
    · simp only [hA, ↓reduceIte] at hD ⊢; exact hD
  sample {h₀ _ _} hl ha := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact S.sample hl ha
    · by_cases hM0 : M h₀
      · simp only [hA, hM0, ↓reduceIte, avg_const, le_refl]
      · simp only [hA, hM0, ↓reduceIte]; exact avg_le_one _ fun _ ↦ le_rfl
  query {h₀ _ _ _ _ _} hl ha hans := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact S.query hl ha hans
    · simp only [hA, ↓reduceIte]; exact le_rfl
  moveEnd {h₀ _ _} hl ha hm hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.moveEnd hl ha hm hD
    · simp only [hA, ↓reduceIte] at hD ⊢; simp [hD]
  retEnd {h₀ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.retEnd hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; simp [hD]
  retDoom {h₀ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.retDoom hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; simp [hD]
  post {h₀ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD; exact (S.post hl ha hD).elim
    · simp only [hA, ↓reduceIte] at hD; exact hM _ _ _ hl ha hD
  bound {h₀ _} hl hne hm hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.bound hl hne hm hD
    · simp only [hA, ↓reduceIte] at hD ⊢
      simp only [hD, ↓reduceIte]
      calc (2 : ENNReal)⁻¹ ^ grindBits _ * min 1 T ≤ 1 * min 1 T := by
            gcongr; exact pow_le_one₀ (by simp) (ENNReal.inv_le_one.2 (by norm_num))
        _ ≤ εmax := by rw [one_mul]; exact (min_le_right _ _).trans hT

open Classical in
/-- **The union of two dooms** (new): doom is either's, the potential the smaller one. -/
noncomputable def or {Pre₁ Pre₂ : List Ev → Prop} {Post₁ Post₂ : α → List Ev → Prop}
    (S₁ : Spec p Pre₁ Post₁ εmax L T) (S₂ : Spec p Pre₂ Post₂ εmax L T) :
    Spec p (fun h ↦ Pre₁ h ∨ Pre₂ h) (fun a h ↦ Post₁ a h ∨ Post₂ a h) εmax L T where
  D h₀ l := S₁.D h₀ l ∨ S₂.D h₀ l
  V h₀ l := min (S₁.V h₀ l) (S₂.V h₀ l)
  le_one h₀ l := (min_le_left _ _).trans (S₁.le_one _ _)
  start_D h₀ h := h.imp (S₁.start_D h₀) (S₂.start_D h₀)
  start_V h₀ h := h.elim (fun h ↦ (min_le_left _ _).trans (S₁.start_V h₀ h))
    (fun h ↦ (min_le_right _ _).trans (S₂.start_V h₀ h))
  read x hl ha hD := hD.imp (S₁.read x hl ha) (S₂.read x hl ha)
  grind hl ha hD := hD.imp (S₁.grind hl ha) (S₂.grind hl ha)
  commit word hl ha hw hD := hD.imp (S₁.commit word hl ha hw) (S₂.commit word hl ha hw)
  sample {h₀ l _} hl ha := le_min
    (le_trans (by gcongr with c; exact min_le_left _ _) (S₁.sample hl ha))
    (le_trans (by gcongr with c; exact min_le_right _ _) (S₂.sample hl ha))
  query hl ha hans := min_le_min (S₁.query hl ha hans) (S₂.query hl ha hans)
  moveEnd hl ha hm hD := le_min (S₁.moveEnd hl ha hm fun h ↦ hD (.inl h))
    (S₂.moveEnd hl ha hm fun h ↦ hD (.inr h))
  retEnd hl ha hD := le_min (S₁.retEnd hl ha fun h ↦ hD (.inl h))
    (S₂.retEnd hl ha fun h ↦ hD (.inr h))
  retDoom {h₀ l _} hl ha _ := le_min
    (if h1 : S₁.D h₀ l then S₁.retDoom hl ha h1 else (min_le_left _ _).trans (S₁.retEnd hl ha h1))
    (if h2 : S₂.D h₀ l then S₂.retDoom hl ha h2 else (min_le_left _ _).trans (S₂.retEnd hl ha h2))
  post hl ha hD := hD.imp (S₁.post hl ha) (S₂.post hl ha)
  bound hl hne hm hD := hD.elim
    (fun h ↦ le_trans (by gcongr; exact min_le_left _ _) (S₁.bound hl hne hm h))
    (fun h ↦ le_trans (by gcongr; exact min_le_right _ _) (S₂.bound hl hne hm h))

/-- The doom of a union. -/
theorem or_D {Pre₁ Pre₂ : List Ev → Prop} {Post₁ Post₂ : α → List Ev → Prop}
    (S₁ : Spec p Pre₁ Post₁ εmax L T) (S₂ : Spec p Pre₂ Post₂ εmax L T) (h₀ l : List Ev) :
    (S₁.or S₂).D h₀ l ↔ S₁.D h₀ l ∨ S₂.D h₀ l := Iff.rfl

end Spec

/-! ## Programs of prover moves only -/

namespace VerifierProgram

/-- **`p` has no challenge and no opening** (only prover moves, returns and rejections). -/
def MovesOnly : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, MovesOnly (k x)
  | .sample _ => False
  | .grind _ k => MovesOnly k
  | .commit _ _ k => MovesOnly k
  | .query _ _ _ => False

variable {β : Type}

theorem MovesOnly.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : p.MovesOnly)
    (hf : ∀ a, (f a).MovesOnly) : (p.bind f).MovesOnly := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact hp.elim
  | grind b k ih => exact ih hp
  | commit ht w k ih => exact ih hp
  | query i ps k ih => exact hp.elim

theorem MovesOnly.after {p q : VerifierProgram α} (hp : p.MovesOnly) {l : List Ev}
    (h : p.after l = some q) : q.MovesOnly := by
  induction l generalizing p with
  | nil => cases p <;> (cases h; exact hp)
  | cons e es ih =>
    cases p <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    all_goals first
      | exact ih (hp _) h
      | exact hp.elim
      | (refine ih ?_ h; exact hp)
      | (split_ifs at h; refine ih ?_ h; exact hp)

theorem movesOnly_readScalars : ∀ n, (readScalars n).MovesOnly
  | 0 => trivial
  | n + 1 => MovesOnly.bind (p := readScalar) (fun _ ↦ trivial) fun _ ↦
      MovesOnly.bind (movesOnly_readScalars n) fun _ ↦ trivial

end VerifierProgram

namespace Spec

open Classical in
/-- **Doom created at the return** of a program of prover moves only (new): from no doom, doom is
`Post` at the return; the boundary there carries the follower's allowance. -/
noncomputable def atRet {Post : α → List Ev → Prop} (hp : p.MovesOnly) (hT : T ≤ εmax) :
    Spec p (fun _ ↦ False) Post εmax 0 T where
  D h₀ l := ∃ a, p.after l = some (.ret a) ∧ Post a (h₀ ++ l)
  V h₀ l := if ∃ a, p.after l = some (.ret a) ∧ Post a (h₀ ++ l) then min 1 T else 1
  le_one h₀ l := by split_ifs <;> simp
  start_D _ h := h.elim
  start_V _ h := h.elim
  read := by
    rintro _ _ _ _ - ha ⟨a, ha', -⟩; rw [ha] at ha'; cases ha'
  grind := by
    rintro _ _ _ _ - ha ⟨a, ha', -⟩; rw [ha] at ha'; cases ha'
  commit := by
    rintro _ _ _ _ _ _ - ha - ⟨a, ha', -⟩; rw [ha] at ha'; cases ha'
  sample := by
    intro _ _ _ _ ha; exact ((hp.after ha : VerifierProgram.MovesOnly (.sample _)) : False).elim
  query := by
    intro _ _ _ _ _ _ _ ha; exact ((hp.after ha : VerifierProgram.MovesOnly (.query _ _ _)) : False).elim
  moveEnd := by intro _ _ _ _ _ _ hD; simp [hD]
  retEnd := by intro _ _ _ _ _ hD; simp [hD]
  retDoom := by intro _ _ _ _ _ hD; simp [hD]
  post := by
    rintro _ _ a - ha ⟨a', ha', hP⟩
    rw [ha] at ha'; cases ha'; exact hP
  bound := by
    intro _ _ _ _ _ hD
    simp only [hD, ↓reduceIte]
    calc (2 : ENNReal)⁻¹ ^ grindBits _ * min 1 T ≤ 1 * min 1 T := by
          gcongr; exact pow_le_one₀ (by simp) (ENNReal.inv_le_one.2 (by norm_num))
      _ ≤ εmax := by rw [one_mul]; exact (min_le_right _ _).trans hT

/-- The doom of `atRet`. -/
theorem atRet_D {Post : α → List Ev → Prop} (hp : p.MovesOnly) (hT : T ≤ εmax) (h₀ l : List Ev) :
    (atRet (Post := Post) hp hT).D h₀ l ↔ ∃ a, p.after l = some (.ret a) ∧ Post a (h₀ ++ l) :=
  Iff.rfl

end Spec

/-! ## Programs with no commitment and no proof of work -/

namespace VerifierProgram

/-- **`p` commits nothing** (every node reachable in `p` is not a commitment). -/
def NoCommit : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, NoCommit (k x)
  | .sample k => ∀ c, NoCommit (k c)
  | .grind _ k => NoCommit k
  | .commit _ _ _ => False
  | .query _ _ k => ∀ r, NoCommit (k r)

/-- **`p` asks no proof of work.** -/
def NoGrind : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, NoGrind (k x)
  | .sample k => ∀ c, NoGrind (k c)
  | .grind _ _ => False
  | .commit _ _ k => NoGrind k
  | .query _ _ k => ∀ r, NoGrind (k r)

variable {β : Type}

theorem commits_app (h l : List Ev) : commits (h ++ l) = commits h ++ commits l := by
  induction h with
  | nil => rfl
  | cons e es ih => cases e <;> simp [commits, ih]

theorem NoCommit.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : p.NoCommit)
    (hf : ∀ a, (f a).NoCommit) : (p.bind f).NoCommit := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind b k ih => exact ih hp
  | commit ht w k ih => exact hp.elim
  | query i ps k ih => exact fun r ↦ ih r (hp r)

theorem NoGrind.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : p.NoGrind)
    (hf : ∀ a, (f a).NoGrind) : (p.bind f).NoGrind := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind b k ih => exact hp.elim
  | commit ht w k ih => exact ih hp
  | query i ps k ih => exact fun r ↦ ih r (hp r)

theorem NoCommit.after {p q : VerifierProgram α} (hp : p.NoCommit) {l : List Ev}
    (h : p.after l = some q) : q.NoCommit := by
  induction l generalizing p with
  | nil => cases p <;> (cases h; exact hp)
  | cons e es ih =>
    cases p <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    all_goals first
      | exact ih (hp _) h
      | exact hp.elim
      | (refine ih ?_ h; exact hp)
      | (split_ifs at h; refine ih ?_ h; exact hp)

theorem NoGrind.after {p q : VerifierProgram α} (hp : p.NoGrind) {l : List Ev}
    (h : p.after l = some q) : q.NoGrind := by
  induction l generalizing p with
  | nil => cases p <;> (cases h; exact hp)
  | cons e es ih =>
    cases p <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    all_goals first
      | exact ih (hp _) h
      | exact hp.elim
      | (refine ih ?_ h; exact hp)
      | (split_ifs at h; refine ih ?_ h; exact hp)

/-- **The runs of a program that commits nothing have no commitment.** -/
theorem NoCommit.reach_commits {p : VerifierProgram α} (hp : p.NoCommit) {h₀ l : List Ev}
    (hl : p.Reach h₀ l) : commits l = [] := by
  induction hl with
  | nil => rfl
  | read x _ _ ih | sample x _ _ ih => simp [commits_app, ih, commits]
  | grind _ _ ih => simp [commits_app, ih, commits]
  | query _ _ _ ih => simp [commits_app, ih, commits]
  | commit word _ ha _ ih => exact ((hp.after ha) : False).elim

end VerifierProgram

end
end LeanVM.Protocol.Compile

end ScopeLvmCertSFrame

section ScopeLvmCertSNoGen
-- lvm6 A2: the generic part of `LvmCertSNo` (season 1's `P_S` group error `εS = 7·2^-131` and the commitment
-- count `CommitsN`), cut verbatim out of it so that the Keccak GKR caller specs (`LvmE2VGkrSpec`, `LvmE2VSpecTape`)
-- build without season 1's `P_S` (whose `LvmCertS` half is parked).


set_option autoImplicit false

namespace Lvm.ASM

open scoped NNReal ENNReal

/-- The per-group error of `P_S` (lvm2 JB-VQP, J1: the exact budget, JB-L §1): `7·2^-131 = 2^-128 − 2^-131`.
`C_main`'s Johnson query groups reach `2^-128.30`; the luck (`2^-132`) and the hash term (`2^-139`) fit the
margin `2^-131`. Every other group is at most `2^-129` (`pow129_le_εS`). -/
noncomputable abbrev εS : ℝ≥0∞ := 25 * (2 : ℝ≥0∞)⁻¹ ^ 133

theorem inv_pow_133_ne_top : (2 : ℝ≥0∞)⁻¹ ^ 133 ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)

theorem inv_pow_131_ne_top : (2 : ℝ≥0∞)⁻¹ ^ 131 ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)

theorem inv_pow_add2 (k : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ k = (2 : ℝ≥0∞)⁻¹ ^ (k + 2) * 4 := by
  rw [pow_add, mul_assoc, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← mul_pow,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]

/-- Every group bounded by `2^-129` is within `εS`. -/
theorem pow129_le_εS : (2 : ℝ≥0∞)⁻¹ ^ 129 ≤ εS := by
  rw [inv_pow_add2 129, inv_pow_add2 131]
  show (2 : ℝ≥0∞)⁻¹ ^ 133 * 4 * 4 ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133
  rw [show (2 : ℝ≥0∞)⁻¹ ^ 133 * 4 * 4 = 16 * (2 : ℝ≥0∞)⁻¹ ^ 133 by ring]
  exact mul_le_mul' (by norm_num) le_rfl

/-- `2^-128 = 25·2^-133 + 7·2^-133`. -/
theorem inv_pow_128_eq : (2 : ℝ≥0∞)⁻¹ ^ 128 = 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 + 7 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  rw [inv_pow_add2 128, inv_pow_add2 130, inv_pow_add2 132, show 128 + 2 + 2 + 2 = 133 + 1 from rfl]
  rw [show (2 : ℝ≥0∞)⁻¹ ^ (133 + 1) * 4 * 4 * 4 = (2 : ℝ≥0∞)⁻¹ ^ (133 + 1) * 2 * 32 by ring,
    pow_succ, mul_assoc ((2 : ℝ≥0∞)⁻¹ ^ 133), ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  ring

/-- `x + 7·2^-133 ≤ 2^-128` gives `x ≤ εS`. -/
theorem le_εS_of_margin {x : ℝ≥0∞} (h : x + 7 * (2 : ℝ≥0∞)⁻¹ ^ 133 ≤ (2 : ℝ≥0∞)⁻¹ ^ 128) : x ≤ εS := by
  rw [inv_pow_128_eq] at h
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by norm_num) inv_pow_133_ne_top)).1 h

theorem εS_le_128 : εS ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 := le_self_add.trans_eq inv_pow_128_eq.symm

end Lvm.ASM

namespace LeanVM.Protocol.Compile.VerifierProgram

variable {α β : Type}

/-- **Every completed run of `p` commits exactly `n` words.** -/
def CommitsN : VerifierProgram α → ℕ → Prop
  | .ret _, n => n = 0
  | .fail, _ => True
  | .read k, n => ∀ x, CommitsN (k x) n
  | .sample k, n => ∀ c, CommitsN (k c) n
  | .grind _ k, n => CommitsN k n
  | .commit _ _ _, 0 => False
  | .commit _ _ k, n + 1 => CommitsN k n
  | .query _ _ k, n => ∀ r, CommitsN (k r) n

theorem CommitsN.bind {p : VerifierProgram α} {f : α → VerifierProgram β} {m n : ℕ}
    (hp : p.CommitsN m) (hf : ∀ a, (f a).CommitsN n) : (p.bind f).CommitsN (m + n) := by
  induction p generalizing m with
  | ret a =>
    have hm : m = 0 := hp
    subst hm; rw [Nat.zero_add]; exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind b k ih => exact ih hp
  | commit ht w k ih =>
    cases m with
    | zero => exact hp.elim
    | succ m =>
      rw [show m + 1 + n = (m + n) + 1 by omega]
      exact ih hp
  | query i ps k ih => exact fun r ↦ ih r (hp r)

theorem CommitsN.bind' {p : VerifierProgram α} {f : α → VerifierProgram β} {m n k : ℕ}
    (hp : p.CommitsN m) (hf : ∀ a, (f a).CommitsN n) (hk : m + n = k) : (p.bind f).CommitsN k :=
  hk ▸ CommitsN.bind hp hf

theorem CommitsN.of_noCommit {p : VerifierProgram α} (hp : p.NoCommit) : p.CommitsN 0 := by
  induction p with
  | ret a => rfl
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind b k ih => exact ih hp
  | commit ht w k ih => exact (hp : False).elim
  | query i ps k ih => exact fun r ↦ ih r (hp r)

/-- **A completed run of `p` commits `n` words.** -/
theorem CommitsN.after_ret {p : VerifierProgram α} {n : ℕ} {l : List Ev} {a : α}
    (hp : p.CommitsN n) (h : p.after l = some (.ret a)) : (commits l).length = n := by
  induction l generalizing p n with
  | nil =>
    simp only [VerifierProgram.after, Option.some.injEq] at h
    subst h
    exact (hp : n = 0).symm
  | cons e es ih =>
    cases p <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    · exact ih (hp _) h
    · exact ih (hp _) h
    · split_ifs at h
      refine ih ?_ h; exact hp
    · split_ifs at h
      cases n with
      | zero => exact (hp : False).elim
      | succ n =>
        simp only [commits, List.length_cons, Nat.add_right_cancel_iff]
        refine ih ?_ h; exact hp
    · exact ih (hp _) h

end LeanVM.Protocol.Compile.VerifierProgram

end ScopeLvmCertSNoGen
end BroadPackedBundle0095

section BroadLvmSpecRulesLeaves
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Compile/SpecRules/Leaves.lean` (formal rev 40f877dc) as `LvmSpecRulesLeaves` for lvm (WP-2).
/-
  LeanVM.Protocol.Compile.SpecRules.Leaves

  The leaves of the specification calculus: a return, a rejection, a scalar read, a challenge,
  a proof of work, a commitment, an opening, a `require`, and a joint bound for a sub-program
  with no prover move.
-/




-- (GOLF2: 3 declarations that `certified` does not use moved verbatim to `LvmE2VMidSpecFOff`, outside its import closure.)

/-!
# Leaf specifications

Each leaf is a specification `Spec p Pre Post εmax L T` whose lead `L` already contains the
follower's allowance `T` wherever `p` returns within the group:

| leaf | lead | side condition |
| --- | --- | --- |
| `Spec.ret a` | `T` | |
| `Spec.fail` | `0` | |
| `Spec.readE`, `Spec.commitP` | `0` | `T ≤ εmax` (the boundary after the move) |
| `Spec.grindP b` | `0` | `2⁻¹ ^ b * T ≤ εmax` (the proof of work discounts the follower) |
| `Spec.sampleE e` | `e + T` | at most a fraction `e` of the challenges break `Post` |
| `Spec.queryP` | `T` | `Post` holds of the rows the words give |
| `Spec.require` | `T` | |
| `Spec.ofNoMove` | `e + T` | no prover move, `escRet ≤ e < 1` |

`VerifierProgram.escRet Post h₀ l q` is the probability, over the remaining challenges, that the
program returns a value breaking `Post`; it is the expectation `VerifierProgram.retExp` of the
indicator of a bad return.
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters VerifierProgram

section

variable {α : Type}

/-! ## Expectations over the remaining challenges -/

namespace VerifierProgram

/-- The expectation of `g` at the return, over the challenges up to the first prover move:
`g a h` at a return of `a` after the whole history `h`, `0` at a rejection, a prover move, or an
opening of a missing commitment. -/
noncomputable def retExp (g : α → List Ev → ENNReal) (h₀ : List Ev) : List Ev → VerifierProgram α →
    ENNReal
  | l, sample k => (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, retExp g h₀ (l ++ [Ev.sample c]) (k c)
  | l, query i ps k => match answer (h₀ ++ l) i ps with
    | some rows => retExp g h₀ (l ++ [Ev.query rows]) (k rows)
    | none => 0
  | l, ret a => g a (h₀ ++ l)
  | _, _ => 0

open Classical in
/-- The probability, over the remaining challenges, of a return breaking `Post`. -/
noncomputable def escRet (Post : α → List Ev → Prop) (h₀ : List Ev) (l : List Ev) (q :
    VerifierProgram α) :
    ENNReal :=
  retExp (fun a h ↦ if Post a h then 0 else 1) h₀ l q

/-- An expectation of a function into `[0, 1]` is at most `1`. -/
theorem retExp_le_one {g : α → List Ev → ENNReal} (hg : ∀ a h, g a h ≤ 1) (h₀ : List Ev) :
    ∀ (q : VerifierProgram α) (l : List Ev), retExp g h₀ l q ≤ 1
  | ret a, l => by simpa [retExp] using hg a _
  | fail, l => by simp [retExp]
  | read k, l => by simp [retExp]
  | grind b k, l => by simp [retExp]
  | commit ht w k, l => by simp [retExp]
  | sample k, l => by
    simp only [retExp]
    exact avg_le_one _ fun c ↦ retExp_le_one hg h₀ (k c) _
  | query i ps k, l => by
    simp only [retExp]
    split
    · exact retExp_le_one hg h₀ _ _
    · exact zero_le_one

/-- The average of a function plus a constant. -/
theorem avg_add_const (g : E → ENNReal) (T : ENNReal) :
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, (g c + T) =
      (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, g c + T := by
  rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- An expectation of `g ≤ g' + T` is at most that of `g'` plus `T`. -/
theorem retExp_le_add {g g' : α → List Ev → ENNReal} {T : ENNReal}
    (hg : ∀ a h, g a h ≤ g' a h + T) (h₀ : List Ev) :
    ∀ (q : VerifierProgram α) (l : List Ev), retExp g h₀ l q ≤ retExp g' h₀ l q + T
  | ret a, l => by simpa [retExp] using hg a _
  | fail, l => by simp [retExp]
  | read k, l => by simp [retExp]
  | grind b k, l => by simp [retExp]
  | commit ht w k, l => by simp [retExp]
  | sample k, l => by
    simp only [retExp]
    rw [← avg_add_const]
    gcongr with c
    exact retExp_le_add hg h₀ (k c) _
  | query i ps k, l => by
    simp only [retExp]
    split
    · exact retExp_le_add hg h₀ _ _
    · simp

end VerifierProgram

namespace Spec

variable {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {εmax T : ENNReal}

/-! ## Return and rejection -/

private theorem reach_ret {a : α} {h₀ l : List Ev} (hl : (ret a).Reach h₀ l) : l = [] := by
  induction hl with
  | nil => rfl
  | read _ _ ha ih | sample _ _ ha ih | grind _ ha ih | commit _ _ ha _ ih | query _ ha _ ih =>
    subst ih; simp [after] at ha

private theorem reach_fail {h₀ l : List Ev} (hl : (fail : VerifierProgram α).Reach h₀ l) : l =
    [] := by
  induction hl with
  | nil => rfl
  | read _ _ ha ih | sample _ _ ha ih | grind _ ha ih | commit _ _ ha _ ih | query _ ha _ ih =>
    subst ih; simp [after] at ha

open Classical in
/-- **Return**: the postcondition must hold at the start; the lead is the follower's. -/
noncomputable def ret (a : α) : Spec (VerifierProgram.ret a) (Post a) Post εmax T T where
  D h₀ _ := Post a h₀
  V h₀ _ := if Post a h₀ then min 1 T else 1
  le_one _ _ := by split_ifs <;> simp
  start_D _ h := h
  start_V _ h := by simp [h]
  read := by intro _ _ _ _ hl ha; obtain rfl := reach_ret hl; simp [after] at ha
  grind := by intro _ _ _ _ hl ha; obtain rfl := reach_ret hl; simp [after] at ha
  commit := by intro _ _ _ _ _ _ hl ha; obtain rfl := reach_ret hl; simp [after] at ha
  sample := by intro _ _ _ hl ha; obtain rfl := reach_ret hl; simp [after] at ha
  query := by intro _ _ _ _ _ _ hl ha; obtain rfl := reach_ret hl; simp [after] at ha
  moveEnd := by
    intro _ _ _ hl ha hm; obtain rfl := reach_ret hl
    simp only [after, Option.some.injEq] at ha; subst ha; simp [IsMove] at hm
  retEnd := by intro _ _ _ _ _ hD; simp [hD]
  retDoom := by intro _ _ _ _ _ hD; simp [hD]
  post := by
    intro _ _ _ hl ha hD; obtain rfl := reach_ret hl
    simp only [after, Option.some.injEq, VerifierProgram.ret.injEq] at ha; subst ha; simpa using hD
  bound := by intro _ _ hl hne; exact absurd (reach_ret hl) hne

/-- **Rejection**: anything, with lead `0`. -/
def fail : Spec (VerifierProgram.fail : VerifierProgram α) Pre Post εmax 0 T where
  D _ _ := True
  V _ _ := 0
  le_one _ _ := zero_le_one
  start_D _ _ := trivial
  start_V _ _ := le_rfl
  read := by intros; trivial
  grind := by intros; trivial
  commit := by intros; trivial
  sample := by intro _ _ _ hl ha; obtain rfl := reach_fail hl; simp [after] at ha
  query := by intro _ _ _ _ _ _ hl ha; obtain rfl := reach_fail hl; simp [after] at ha
  moveEnd := by intro _ _ _ _ _ _ hD; exact absurd trivial hD
  retEnd := by intro _ _ _ _ _ hD; exact absurd trivial hD
  retDoom := by intro _ _ _ hl ha; obtain rfl := reach_fail hl; simp [after] at ha
  post := by intro _ _ _ hl ha; obtain rfl := reach_fail hl; simp [after] at ha
  bound := by intro _ _ hl hne; exact absurd (reach_fail hl) hne

/-! ## Prover moves -/

private theorem reach_readE {h₀ l : List Ev} (hl : readScalar.Reach h₀ l) :
    l = [] ∨ ∃ x, l = [Ev.read x] := by
  induction hl with
  | nil => exact .inl rfl
  | read x _ ha ih =>
    rcases ih with rfl | ⟨y, rfl⟩
    · exact .inr ⟨x, rfl⟩
    · simp [readScalar, after] at ha
  | sample _ _ ha ih | grind _ ha ih | commit _ _ ha _ ih | query _ ha _ ih =>
    rcases ih with rfl | ⟨y, rfl⟩ <;> simp [readScalar, after] at ha

open Classical in
/-- **Read** a scalar: `Post` after every scalar; the boundary after the read carries the
follower's lead. -/
noncomputable def readE {Post : E → List Ev → Prop}
    (h : ∀ h₀ x, Pre h₀ → Post x (h₀ ++ [Ev.read x])) (hT : T ≤ εmax) :
    Spec VerifierProgram.readScalar Pre Post εmax 0 T where
  D h₀ l := match l with
    | [] => Pre h₀
    | [Ev.read x] => Post x (h₀ ++ [Ev.read x])
    | _ => True
  V h₀ l := match l with
    | [] => if Pre h₀ then 0 else 1
    | [Ev.read x] => if Post x (h₀ ++ [Ev.read x]) then min 1 T else 1
    | _ => 1
  le_one h₀ l := by
    split
    · split_ifs <;> simp
    · split_ifs <;> simp
    · exact le_rfl
  start_D _ h := h
  start_V _ h := by simp [h]
  read := by
    intro h₀ l k x hl ha hD
    rcases reach_readE hl with rfl | ⟨y, rfl⟩
    · exact h h₀ x hD
    · simp [VerifierProgram.readScalar, after] at ha
  grind := by
    intro _ _ _ _ hl ha
    rcases reach_readE hl with rfl | ⟨y, rfl⟩ <;> simp [VerifierProgram.readScalar, after] at ha
  commit := by
    intro _ _ _ _ _ _ hl ha
    rcases reach_readE hl with rfl | ⟨y, rfl⟩ <;> simp [VerifierProgram.readScalar, after] at ha
  sample := by
    intro _ _ _ hl ha; rcases reach_readE hl with rfl | ⟨y, rfl⟩ <;> simp [VerifierProgram.readScalar, after] at ha
  query := by
    intro _ _ _ _ _ _ hl ha
    rcases reach_readE hl with rfl | ⟨y, rfl⟩ <;> simp [VerifierProgram.readScalar, after] at ha
  moveEnd := by
    intro h₀ l q hl ha hm hD
    rcases reach_readE hl with rfl | ⟨y, rfl⟩
    · simp [hD]
    · simp only [VerifierProgram.readScalar, after, Option.some.injEq] at ha; subst ha; simp
        [IsMove] at hm
  retEnd := by
    intro h₀ l a hl ha hD
    rcases reach_readE hl with rfl | ⟨y, rfl⟩
    · simp [VerifierProgram.readScalar, after] at ha
    · simp only at hD ⊢; simp [hD]
  retDoom := by
    intro h₀ l a hl ha hD
    rcases reach_readE hl with rfl | ⟨y, rfl⟩
    · simp [VerifierProgram.readScalar, after] at ha
    · simp only at hD ⊢; simp [hD]
  post := by
    intro h₀ l a hl ha hD
    rcases reach_readE hl with rfl | ⟨y, rfl⟩
    · simp [VerifierProgram.readScalar, after] at ha
    · simp only [VerifierProgram.readScalar, after, Option.some.injEq, VerifierProgram.ret.injEq] at ha; subst ha; exact hD
  bound := by
    intro h₀ l hl hne hm hD
    rcases reach_readE hl with rfl | ⟨y, rfl⟩
    · exact absurd rfl hne
    · simp only at hD ⊢
      simp only [hD, ite_true, grindBits, List.getLast?_singleton, pow_zero, one_mul]
      exact (min_le_right _ _).trans hT

private theorem reach_commitP {ht w : ℕ} {h₀ l : List Ev} (hl : (readCommitment ht w).Reach h₀ l) :
    l = [] ∨ ∃ word, WellShaped w word ∧ l = [Ev.commit ht w word] := by
  induction hl with
  | nil => exact .inl rfl
  | commit word _ ha hw ih =>
    rcases ih with rfl | ⟨y, -, rfl⟩
    · simp only [readCommitment, after, Option.some.injEq, VerifierProgram.commit.injEq] at ha
      obtain ⟨rfl, rfl, -⟩ := ha
      exact .inr ⟨word, hw, rfl⟩
    · simp [readCommitment, after] at ha
  | read _ _ ha ih | sample _ _ ha ih | grind _ ha ih | query _ ha _ ih =>
    rcases ih with rfl | ⟨y, -, rfl⟩ <;> simp [readCommitment, after] at ha

open Classical in
/-- **Commit** a matrix: `Post` after every well-shaped word; the boundary after the commitment
carries the follower's lead. -/
noncomputable def commitP {Post : Unit → List Ev → Prop} (ht w : ℕ)
    (h : ∀ h₀ word, Pre h₀ → WellShaped w word → Post () (h₀ ++ [Ev.commit ht w word]))
    (hT : T ≤ εmax) : Spec (VerifierProgram.readCommitment ht w) Pre Post εmax 0 T where
  D h₀ l := match l with
    | [] => Pre h₀
    | [e] => Post () (h₀ ++ [e])
    | _ => True
  V h₀ l := match l with
    | [] => if Pre h₀ then 0 else 1
    | [e] => if Post () (h₀ ++ [e]) then min 1 T else 1
    | _ => 1
  le_one h₀ l := by
    split
    · split_ifs <;> simp
    · split_ifs <;> simp
    · exact le_rfl
  start_D _ h := h
  start_V _ h := by simp [h]
  read := by
    intro _ _ _ _ hl ha
    rcases reach_commitP hl with
        rfl | ⟨y, -, rfl⟩ <;> simp [VerifierProgram.readCommitment, after] at ha
  grind := by
    intro _ _ _ _ hl ha
    rcases reach_commitP hl with
        rfl | ⟨y, -, rfl⟩ <;> simp [VerifierProgram.readCommitment, after] at ha
  commit := by
    intro h₀ l ht' w' k word hl ha hw hD
    rcases reach_commitP hl with rfl | ⟨y, -, rfl⟩
    · simp only [VerifierProgram.readCommitment, after, Option.some.injEq,
        VerifierProgram.commit.injEq] at ha
      obtain ⟨rfl, rfl, -⟩ := ha
      exact h h₀ word hD hw
    · simp [VerifierProgram.readCommitment, after] at ha
  sample := by
    intro _ _ _ hl ha
    rcases reach_commitP hl with
        rfl | ⟨y, -, rfl⟩ <;> simp [VerifierProgram.readCommitment, after] at ha
  query := by
    intro _ _ _ _ _ _ hl ha
    rcases reach_commitP hl with
        rfl | ⟨y, -, rfl⟩ <;> simp [VerifierProgram.readCommitment, after] at ha
  moveEnd := by
    intro h₀ l q hl ha hm hD
    rcases reach_commitP hl with rfl | ⟨y, -, rfl⟩
    · simp [hD]
    · simp [VerifierProgram.readCommitment, after] at ha; subst ha
      simp [IsMove] at hm
  retEnd := by
    intro h₀ l a hl ha hD
    rcases reach_commitP hl with rfl | ⟨y, -, rfl⟩
    · simp [VerifierProgram.readCommitment, after] at ha
    · simp only at hD ⊢; simp [hD]
  retDoom := by
    intro h₀ l a hl ha hD
    rcases reach_commitP hl with rfl | ⟨y, -, rfl⟩
    · simp [VerifierProgram.readCommitment, after] at ha
    · simp only at hD ⊢; simp [hD]
  post := by
    intro h₀ l a hl ha hD
    rcases reach_commitP hl with rfl | ⟨y, -, rfl⟩
    · simp [VerifierProgram.readCommitment, after] at ha
    · exact hD
  bound := by
    intro h₀ l hl hne hm hD
    rcases reach_commitP hl with rfl | ⟨y, -, rfl⟩
    · exact absurd rfl hne
    · simp only at hD ⊢
      simp only [hD, ite_true, grindBits, List.getLast?_singleton, pow_zero, one_mul]
      exact (min_le_right _ _).trans hT

private theorem reach_grindP {b : ℕ} {h₀ l : List Ev} (hl : (grindProofOfWork b).Reach h₀ l) :
    l = [] ∨ l = [Ev.grind b] := by
  induction hl with
  | nil => exact .inl rfl
  | grind _ ha ih =>
    rcases ih with rfl | rfl
    · simp only [grindProofOfWork, after, Option.some.injEq, VerifierProgram.grind.injEq] at ha
      obtain ⟨rfl, -⟩ := ha
      exact .inr rfl
    · simp [grindProofOfWork, after] at ha
  | read _ _ ha ih | sample _ _ ha ih | commit _ _ ha _ ih | query _ ha _ ih =>
    rcases ih with rfl | rfl <;> simp [grindProofOfWork, after] at ha

open Classical in
/-- **Proof of work** of `b` bits: `Post` after it; the boundary after it carries the follower's
lead discounted by `2⁻¹ ^ b`. -/
noncomputable def grindP {Post : Unit → List Ev → Prop} (b : ℕ)
    (h : ∀ h₀, Pre h₀ → Post () (h₀ ++ [Ev.grind b]))
    (hT : (2 : ENNReal)⁻¹ ^ b * T ≤ εmax) : Spec (VerifierProgram.grindProofOfWork b) Pre Post εmax
        0 T where
  D h₀ l := match l with
    | [] => Pre h₀
    | [e] => Post () (h₀ ++ [e])
    | _ => True
  V h₀ l := match l with
    | [] => if Pre h₀ then 0 else 1
    | [e] => if Post () (h₀ ++ [e]) then min 1 T else 1
    | _ => 1
  le_one h₀ l := by
    split
    · split_ifs <;> simp
    · split_ifs <;> simp
    · exact le_rfl
  start_D _ h := h
  start_V _ h := by simp [h]
  read := by
    intro _ _ _ _ hl ha; rcases reach_grindP hl with rfl | rfl <;> simp [VerifierProgram.grindProofOfWork, after] at ha
  grind := by
    intro h₀ l b' k hl ha hD
    rcases reach_grindP hl with rfl | rfl
    · simp only [VerifierProgram.grindProofOfWork, after, Option.some.injEq,
        VerifierProgram.grind.injEq] at ha
      obtain ⟨rfl, -⟩ := ha
      exact h h₀ hD
    · simp [VerifierProgram.grindProofOfWork, after] at ha
  commit := by
    intro _ _ _ _ _ _ hl ha
    rcases reach_grindP hl with rfl | rfl <;> simp [VerifierProgram.grindProofOfWork, after] at ha
  sample := by
    intro _ _ _ hl ha; rcases reach_grindP hl with rfl | rfl <;> simp [VerifierProgram.grindProofOfWork, after] at ha
  query := by
    intro _ _ _ _ _ _ hl ha
    rcases reach_grindP hl with rfl | rfl <;> simp [VerifierProgram.grindProofOfWork, after] at ha
  moveEnd := by
    intro h₀ l q hl ha hm hD
    rcases reach_grindP hl with rfl | rfl
    · simp [hD]
    · simp [VerifierProgram.grindProofOfWork, after] at ha; subst ha; simp [IsMove] at hm
  retEnd := by
    intro h₀ l a hl ha hD
    rcases reach_grindP hl with rfl | rfl
    · simp [VerifierProgram.grindProofOfWork, after] at ha
    · simp only at hD ⊢; simp [hD]
  retDoom := by
    intro h₀ l a hl ha hD
    rcases reach_grindP hl with rfl | rfl
    · simp [VerifierProgram.grindProofOfWork, after] at ha
    · simp only at hD ⊢; simp [hD]
  post := by
    intro h₀ l a hl ha hD
    rcases reach_grindP hl with rfl | rfl
    · simp [VerifierProgram.grindProofOfWork, after] at ha
    · exact hD
  bound := by
    intro h₀ l hl hne hm hD
    rcases reach_grindP hl with rfl | rfl
    · exact absurd rfl hne
    · simp only at hD ⊢
      simp only [hD, ite_true, grindBits, List.getLast?_singleton]
      exact le_trans (by gcongr; exact min_le_right _ _) hT

/-! ## Challenges and openings -/

private theorem reach_sampleE {h₀ l : List Ev} (hl : sampleChallenge.Reach h₀ l) :
    l = [] ∨ ∃ c, l = [Ev.sample c] := by
  induction hl with
  | nil => exact .inl rfl
  | sample c _ ha ih =>
    rcases ih with rfl | ⟨y, rfl⟩
    · exact .inr ⟨c, rfl⟩
    · simp [sampleChallenge, after] at ha
  | read _ _ ha ih | grind _ ha ih | commit _ _ ha _ ih | query _ ha _ ih =>
    rcases ih with rfl | ⟨y, rfl⟩ <;> simp [sampleChallenge, after] at ha

/-- The doom of `Spec.sampleE`. -/
def sampleD (Pre : List Ev → Prop) (Post : E → List Ev → Prop) (h₀ l : List Ev) : Prop :=
  match l with
  | [] => Pre h₀
  | [Ev.sample c] => Post c (h₀ ++ [Ev.sample c])
  | _ => True

open Classical in
/-- The potential of `Spec.sampleE` after the challenge. -/
noncomputable def sampleG (Pre : List Ev → Prop) (Post : E → List Ev → Prop) (T : ENNReal)
    (h₀ l : List Ev) : ENNReal :=
  if sampleD Pre Post h₀ l then min 1 T else 1

theorem sampleG_le_one {Pre : List Ev → Prop} {Post : E → List Ev → Prop} {T : ENNReal}
    (h₀ l : List Ev) : sampleG Pre Post T h₀ l ≤ 1 := by
  unfold sampleG; split_ifs <;> simp

open Classical in
/-- **Sample** a challenge: at most a fraction `e` of the challenges break `Post`; the lead is
`e` plus the follower's. -/
noncomputable def sampleE {Post : E → List Ev → Prop} (e : ENNReal)
    (h : ∀ h₀, Pre h₀ → (Fintype.card E : ENNReal)⁻¹ *
      ((Finset.univ.filter fun c ↦ ¬ Post c (h₀ ++ [Ev.sample c])).card : ENNReal) ≤ e) :
    Spec VerifierProgram.sampleChallenge Pre Post εmax (e + T) T where
  D := sampleD Pre Post
  V h₀ l := match l with
    | [] => (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, sampleG Pre Post T h₀ [Ev.sample c]
    | _ => sampleG Pre Post T h₀ l
  le_one h₀ l := by
    split
    · exact avg_le_one _ fun c ↦ sampleG_le_one _ _
    · exact sampleG_le_one _ _
  start_D _ h := h
  start_V h₀ hPre := by
    simp only
    have hg : ∀ c, sampleG Pre Post T h₀ [Ev.sample c] ≤
        (if ¬ Post c (h₀ ++ [Ev.sample c]) then 1 else 0) + T := by
      intro c
      unfold sampleG sampleD
      by_cases hc : Post c (h₀ ++ [Ev.sample c])
      · simp [hc]
      · simp [hc]
    calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, sampleG Pre Post T h₀ [Ev.sample c]
        ≤ (Fintype.card E : ENNReal)⁻¹ *
            ∑ c : E, ((if ¬ Post c (h₀ ++ [Ev.sample c]) then 1 else 0) + T) := by
          gcongr with c; exact hg c
      _ = (Fintype.card E : ENNReal)⁻¹ *
            ((Finset.univ.filter fun c ↦ ¬ Post c (h₀ ++ [Ev.sample c])).card : ENNReal) + T := by
          rw [avg_add_const, Finset.sum_boole]
      _ ≤ e + T := by gcongr; exact h h₀ hPre
  read := by
    intro _ _ _ _ hl ha
    rcases reach_sampleE hl with
        rfl | ⟨y, rfl⟩ <;> simp [VerifierProgram.sampleChallenge, after] at ha
  grind := by
    intro _ _ _ _ hl ha
    rcases reach_sampleE hl with
        rfl | ⟨y, rfl⟩ <;> simp [VerifierProgram.sampleChallenge, after] at ha
  commit := by
    intro _ _ _ _ _ _ hl ha
    rcases reach_sampleE hl with
        rfl | ⟨y, rfl⟩ <;> simp [VerifierProgram.sampleChallenge, after] at ha
  sample := by
    intro h₀ l k hl ha
    rcases reach_sampleE hl with rfl | ⟨y, rfl⟩
    · simp
    · simp [VerifierProgram.sampleChallenge, after] at ha
  query := by
    intro _ _ _ _ _ _ hl ha
    rcases reach_sampleE hl with
        rfl | ⟨y, rfl⟩ <;> simp [VerifierProgram.sampleChallenge, after] at ha
  moveEnd := by
    intro h₀ l q hl ha hm
    rcases reach_sampleE hl with rfl | ⟨y, rfl⟩
    · simp only [VerifierProgram.sampleChallenge, after, Option.some.injEq] at ha; subst ha; simp [IsMove] at hm
    · simp only [VerifierProgram.sampleChallenge, after, Option.some.injEq] at ha; subst ha; simp [IsMove] at hm
  retEnd := by
    intro h₀ l a hl ha hD
    rcases reach_sampleE hl with rfl | ⟨y, rfl⟩
    · simp [VerifierProgram.sampleChallenge, after] at ha
    · simp [sampleG, hD]
  retDoom := by
    intro h₀ l a hl ha hD
    rcases reach_sampleE hl with rfl | ⟨y, rfl⟩
    · simp [VerifierProgram.sampleChallenge, after] at ha
    · simp [sampleG, hD]
  post := by
    intro h₀ l a hl ha hD
    rcases reach_sampleE hl with rfl | ⟨y, rfl⟩
    · simp [VerifierProgram.sampleChallenge, after] at ha
    · simp only [VerifierProgram.sampleChallenge, after, Option.some.injEq, VerifierProgram.ret.injEq] at ha; subst ha; exact hD
  bound := by
    intro h₀ l hl hne hm
    rcases reach_sampleE hl with rfl | ⟨y, rfl⟩
    · exact absurd rfl hne
    · simp [EndsMove] at hm

/-- **Require** `c`: from a precondition under which `c` gives the postcondition; the lead is the
follower's. -/
noncomputable def require {c : Prop} [Decidable c] {Post : Unit → List Ev → Prop}
    (h : ∀ h₀, Pre h₀ → c → Post () h₀) : Spec (VerifierProgram.require c) Pre Post εmax T T :=
  Spec.ite (fun hc ↦ (Spec.ret ()).mono (fun h₀ hp ↦ h h₀ hp hc) (fun _ _ h ↦ h) le_rfl le_rfl
    le_rfl)
    (fun _ ↦ Spec.fail.mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl zero_le le_rfl)

/-! ## A sub-program with no prover move -/

open Classical in
/-- The potential of `Spec.ofNoMove`: the expectation of `1` at a return breaking `Post`, the
follower's lead (capped) at one keeping it. -/
noncomputable def noMoveV (p : VerifierProgram α) (Post : α → List Ev → Prop) (T : ENNReal) (h₀ l :
    List Ev) :
    ENNReal :=
  match p.after l with
  | some q => retExp (fun a h ↦ if Post a h then min 1 T else 1) h₀ l q
  | none => 1

/-- The doom of `Spec.ofNoMove`: `Post` at the returns. -/
def noMoveD (p : VerifierProgram α) (Post : α → List Ev → Prop) (h₀ l : List Ev) : Prop :=
  match p.after l with
  | some (VerifierProgram.ret a) => Post a (h₀ ++ l)
  | _ => True

open Classical in
/-- **A sub-program with no prover move**: a joint bound `e < 1` on the probability of a return
breaking `Post` gives the lead `e` plus the follower's. -/
noncomputable def ofNoMove {p : VerifierProgram α} {e : ENNReal}
    (hnm : ∀ {h₀ l q}, p.Reach h₀ l → p.after l = some q → ¬ q.IsMove)
    (he : e < 1) (h : ∀ h₀, Pre h₀ → escRet Post h₀ [] p ≤ e) :
    Spec p Pre Post εmax (e + T) T where
  D := noMoveD p Post
  V := noMoveV p Post T
  le_one h₀ l := by
    unfold noMoveV
    split
    · exact retExp_le_one (fun _ _ ↦ by split_ifs <;> simp) _ _ _
    · exact le_rfl
  start_D h₀ hPre := by
    unfold noMoveD
    split
    · rename_i a ha
      simp only [after, Option.some.injEq] at ha
      subst ha
      have := (h h₀ hPre).trans_lt he
      simp only [escRet, retExp, List.append_nil] at this ⊢
      split_ifs at this with hc
      · exact hc
      · exact absurd this (lt_irrefl _)
    · trivial
  start_V h₀ hPre := by
    have hp : p.after [] = some p := by simp [after]
    change noMoveV p Post T h₀ [] ≤ e + T
    rw [noMoveV, hp]
    refine le_trans (retExp_le_add (g' := fun a h ↦ if Post a h then 0 else 1) ?_ h₀ p [])
      (by gcongr; exact h h₀ hPre)
    intro a h'
    by_cases hc : Post a h' <;> simp [hc]
  read := by intro _ _ _ _ hl ha; exact absurd trivial (hnm hl ha)
  grind := by intro _ _ _ _ hl ha; exact absurd trivial (hnm hl ha)
  commit := by intro _ _ _ _ _ _ hl ha; exact absurd trivial (hnm hl ha)
  sample := by
    intro h₀ l k hl ha
    have hc : ∀ c, noMoveV p Post T h₀ (l ++ [Ev.sample c]) =
        retExp (fun a h ↦ if Post a h then min 1 T else 1) h₀ (l ++ [Ev.sample c]) (k c) := by
      intro c
      simp [noMoveV, after_snoc _ ha, after]
    simp only [hc]
    simp only [noMoveV, ha, retExp]
    exact le_rfl
  query := by
    intro h₀ l i ps k rows hl ha hans
    simp [noMoveV, after_snoc _ ha, after, ha, retExp, hans]
  moveEnd := by intro _ _ _ hl ha hm; exact absurd hm (hnm hl ha)
  retEnd := by
    intro h₀ l a hl ha hD
    simp only [noMoveD, ha] at hD
    simp [noMoveV, ha, retExp, hD]
  retDoom := by
    intro h₀ l a hl ha hD
    simp only [noMoveD, ha] at hD
    simp [noMoveV, ha, retExp, hD]
  post := by
    intro h₀ l a hl ha hD
    simpa only [noMoveD, ha] using hD
  bound := by
    intro h₀ l hl hne hm
    cases hl with
    | nil => exact absurd rfl hne
    | read _ hl' ha | grind hl' ha | commit _ hl' ha _ => exact absurd trivial (hnm hl' ha)
    | sample | query => simp [EndsMove] at hm

end Spec

end
end LeanVM.Protocol.Compile
end BroadLvmSpecRulesLeaves

section BroadLvmFrontMech
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/FlockMech.lean` (formal rev 40f877dc) as `LvmFrontMech` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.FlockMech

  The mechanism of the front phases' specifications: doom as "no candidate is alive", prover
  moves keeping it, a challenge escaping it with the union bound over the candidates, and the
  loops of reads and samples of the verifier program.
-/



-- ===== merged from `LvmFrontEscape` (GOLF module merge: `LvmFrontEscape.lean` is now a stub importing `LvmFrontMech`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/PubEscape.lean` (formal rev 40f877dc) as `LvmFrontEscape` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.PubEscape

  The probability that one uniform challenge escapes the doom of a front phase, in the form the
  calculus of verifier programs states it: an average over `E`, bounded by a worst-case
  round-by-round error of an ArkLib phase and a union bound over the candidates.
-/

/-!
# Escape averages of front phases

The calculus of verifier programs (`LeanVM.Protocol.Compile.Spec`) states the probability of an
event over one challenge as an average, `|E|⁻¹ · Σ_c [p c]` (`avgE`, `indE`). A front phase's
security on ArkLib's typed framework states it as `Pr{let c ← $ᵗ E}[p c] ≤ ε` for one statement
and one stack, at every verifier prefix (`IsLocallyBounded`). The front phases' doom
quantifies over the candidates of the level-0 commitment, a finite set of stacks, so a challenge
escapes it when it escapes for one candidate:

* `avgE_indE_le_of_prEvent`: the probability bounds the average;
* `avgE_indE_exists_le`: the union bound, `L₀` times the per-candidate bound for at most `L₀`
  candidates;
* `avgE_le_one`, `avgE_indE_le_one`: an average of probabilities is one.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters
open scoped ENNReal NNReal

section

/-- Stacks of a given height are finitely many: the candidates of a commitment are a finite set. -/
instance instFiniteColumn (n : ℕ) : Finite (Column n) :=
  Finite.of_injective (fun c : Column n ↦ fun i : Fin (2 ^ n) ↦ c.values[i]) fun a b h ↦ by
    obtain ⟨va⟩ := a
    obtain ⟨vb⟩ := b
    congr 1
    exact Vector.ext fun i hi ↦ congrFun h ⟨i, hi⟩

/-- Stacks of a given height are finitely many. -/
theorem finite_column (n : ℕ) : Finite (Column n) := instFiniteColumn n

/-- The indicator of a proposition, `1` if it holds and `0` otherwise. -/
noncomputable def indE (p : Prop) : ℝ≥0∞ := by classical exact if p then 1 else 0

/-- The average of a function over one uniform challenge, as the calculus writes it. -/
noncomputable def avgE (f : E → ℝ≥0∞) : ℝ≥0∞ := (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ c : E, f c

/-- An indicator is at most one. -/
theorem indE_le_one (p : Prop) : indE p ≤ 1 := by
  unfold indE
  split_ifs <;> simp

/-- The indicator of a false proposition is zero. -/
theorem indE_of_not {p : Prop} (h : ¬ p) : indE p = 0 := by
  simp [indE, h]

/-- The indicator of a true proposition is one. -/
theorem indE_of {p : Prop} (h : p) : indE p = 1 := by
  simp [indE, h]

/-- The indicator grows with the proposition. -/
theorem indE_mono {p q : Prop} (h : p → q) : indE p ≤ indE q := by
  by_cases hp : p
  · rw [indE_of hp, indE_of (h hp)]
  · rw [indE_of_not hp]
    exact zero_le

private theorem card_E_ne_zero : (Fintype.card E : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- An average of values at most `c` is at most `c`. -/
theorem avgE_le_of_le {f : E → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x, f x ≤ c) : avgE f ≤ c := by
  unfold avgE
  calc (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ x : E, f x
      ≤ (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ _x : E, c := by gcongr with x; exact h x
    _ = c := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel card_E_ne_zero (ENNReal.natCast_ne_top _), one_mul]

/-- An average of values at most one is at most one. -/
theorem avgE_le_one {f : E → ℝ≥0∞} (h : ∀ x, f x ≤ 1) : avgE f ≤ 1 := avgE_le_of_le h

/-- An average of indicators is at most one. -/
theorem avgE_indE_le_one (p : E → Prop) : avgE (fun x ↦ indE (p x)) ≤ 1 :=
  avgE_le_one fun x ↦ indE_le_one (p x)

/-- The average grows with the function. -/
theorem avgE_mono {f g : E → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : avgE f ≤ avgE g := by
  unfold avgE
  gcongr with x
  exact h x

/-- The average of the indicator of an event is its uniform probability, as a count (lvm: leanVM
states it as VCVio's `Pr{let c ← $ᵗ E}[p c]`; the count is that probability's
`SampleableType.prEvent_uniformSample` form). -/
theorem avgE_indE_eq_card (p : E → Prop) [DecidablePred p] :
    avgE (fun x ↦ indE (p x)) =
      ((Finset.univ.filter p).card : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  rw [avgE, div_eq_mul_inv, mul_comm]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  unfold indE
  by_cases h : p c <;> simp [h]

/-- The average is additive over a finite sum. -/
private theorem avgE_finset_sum {β : Type} (s : Finset β) (f : β → E → ℝ≥0∞) :
    avgE (fun x ↦ ∑ b ∈ s, f b x) = ∑ b ∈ s, avgE (f b) := by
  unfold avgE
  rw [Finset.sum_comm, Finset.mul_sum]

/-- **The union bound over candidates.** If each of at most `L₀` candidates satisfies an event
with average at most `ε`, some candidate satisfies it with average at most `L₀ · ε`. -/
theorem avgE_indE_exists_le {β : Type} {C : Set β} (hfin : C.Finite) {L₀ : ℕ}
    (hcard : C.ncard ≤ L₀) {P : β → E → Prop} {ε : ℝ≥0∞}
    (h : ∀ q ∈ C, avgE (fun x ↦ indE (P q x)) ≤ ε) :
    avgE (fun x ↦ indE (∃ q ∈ C, P q x)) ≤ L₀ * ε := by
  classical
  let s := hfin.toFinset
  have hpt : ∀ x, indE (∃ q ∈ C, P q x) ≤ ∑ q ∈ s, indE (P q x) := fun x ↦ by
    by_cases hx : ∃ q ∈ C, P q x
    · obtain ⟨q, hq, hP⟩ := hx
      rw [indE_of ⟨q, hq, hP⟩]
      calc (1 : ℝ≥0∞) = indE (P q x) := (indE_of hP).symm
        _ ≤ ∑ q ∈ s, indE (P q x) :=
          Finset.single_le_sum (f := fun q ↦ indE (P q x)) (fun _ _ ↦ zero_le)
            (hfin.mem_toFinset.mpr hq)
    · rw [indE_of_not hx]
      exact zero_le
  calc avgE (fun x ↦ indE (∃ q ∈ C, P q x))
      ≤ avgE (fun x ↦ ∑ q ∈ s, indE (P q x)) := avgE_mono hpt
    _ = ∑ q ∈ s, avgE (fun x ↦ indE (P q x)) := avgE_finset_sum s _
    _ ≤ ∑ _q ∈ s, ε := Finset.sum_le_sum fun q hq ↦ h q (hfin.mem_toFinset.mp hq)
    _ = s.card * ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L₀ * ε := by
      gcongr
      rw [← Set.ncard_eq_toFinset_card C hfin]
      exact_mod_cast hcard

end
end LeanVM.Protocol.EndToEnd.Front
end
-- ===== end of `LvmFrontEscape` =====

/-!
# Doom over candidates

The front phases' doom is that no candidate of the level-0 commitment is *alive*: no candidate is
in the phase's ArkLib knowledge state at the decoded transcript (`Doomed C A h`, `C h` the
candidates the history `h` binds). Along a phase's local run the history gains no commitment, and
the candidates do not change (`Stable`).

* `doomRead`, `doomReadN`: a prover's scalars keep doom, with the alive predicate unchanged (the
  ArkLib phase's `toFun_next` is applied where the next challenge is bounded, not at the read).
* `doomSample`: a challenge escapes doom with average at most `L₀ · e` when it escapes for each
  candidate with average at most `e` (the ArkLib phase's worst-case per-challenge bound) and there
  are at most `L₀` candidates.
* `doomSampleN`: `n` challenges in a row, the alive predicate on the challenges so far, with
  per-challenge bounds `e i`: lead `Σ_i L₀ · e i` plus the follower's.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol.Compile
open scoped ENNReal

section

variable {β : Type}

/-- No candidate the history binds is alive. -/
def Doomed (C : List Ev → Set β) (A : β → Prop) (h : List Ev) : Prop := ∀ q ∈ C h, ¬ A q

/-- The candidates a history binds do not change along a run with no commitment. -/
def Stable (C : List Ev → Set β) : Prop := ∀ h₀ l, commits l = [] → C (h₀ ++ l) = C h₀

/-- Doom for a predicate gives doom for a stronger one. -/
theorem Doomed.mono {C : List Ev → Set β} {A A' : β → Prop} {h : List Ev}
    (hd : Doomed C A h) (hA : ∀ q, A' q → A q) : Doomed C A' h :=
  fun q hq ha ↦ hd q hq (hA q ha)

/-- Doom is the same after a run with no commitment. -/
theorem Doomed.append {C : List Ev → Set β} (hst : Stable C) {A : β → Prop} {h₀ l : List Ev}
    (hl : commits l = []) : Doomed C A (h₀ ++ l) ↔ Doomed C A h₀ := by
  unfold Doomed
  rw [hst h₀ l hl]

/-- The average over a challenge of the indicator of an event, as the calculus counts it. -/
theorem card_filter_eq_avgE (p : E → Prop) [DecidablePred p] :
    (Fintype.card E : ℝ≥0∞)⁻¹ * ((Finset.univ.filter p).card : ℝ≥0∞) =
      avgE fun c ↦ indE (p c) := by
  rw [avgE_indE_eq_card, div_eq_mul_inv, mul_comm]

variable {C : List Ev → Set β} {εmax T : ℝ≥0∞}

/-! ## Reads -/

/-- A prover's scalar keeps doom. -/
noncomputable def doomRead (hst : Stable C) (A : β → Prop) (hT : T ≤ εmax) :
    Spec VerifierProgram.readScalar (Doomed C A) (fun _ h ↦ Doomed C A h) εmax 0 T :=
  Spec.readE (fun _ _ hd ↦ (Doomed.append hst rfl).mpr hd) hT

/-- `n` prover scalars keep doom; the lead is `0` after at least one. -/
noncomputable def doomReadN (hst : Stable C) (A : β → Prop) (hT : T ≤ εmax) :
    (n : ℕ) → Spec (VerifierProgram.readScalars (n + 1)) (Doomed C A)
      (fun xs h ↦ xs.length = n + 1 ∧ Doomed C A h) εmax 0 T
  | 0 => (doomRead hst A hT).bind' fun x ↦
      (Spec.ret (Post := fun xs h ↦ xs = [] ∧ Doomed C A h) []).mono
        (fun _ hd ↦ ⟨rfl, hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind' fun xs ↦
          (Spec.ret (x :: xs)).mono (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl
            le_rfl le_rfl
  | n + 1 => (doomRead hst A (zero_le.trans (zero_le.trans le_rfl))).mono (fun _ h ↦ h)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind' fun x ↦
        (doomReadN hst A hT n).bind' fun xs ↦
          (Spec.ret (x :: xs)).mono (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl
            le_rfl le_rfl

/-! ## Samples -/

variable [Finite β] {L₀ : ℕ}

/-- **A challenge escapes doom** with average at most `L₀ · e`: for each candidate not alive, the
challenge makes it alive with average at most `e`. -/
noncomputable def doomSample (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (A : β → Prop) (A' : E → β → Prop) (e : ℝ≥0∞)
    (hesc : ∀ q, ¬ A q → avgE (fun c ↦ indE (A' c q)) ≤ e) :
    Spec VerifierProgram.sampleChallenge (Doomed C A) (fun c h ↦ Doomed C (A' c) h) εmax (L₀ * e +
        T) T := by
  classical
  refine Spec.sampleE (L₀ * e) fun h₀ hd ↦ ?_
  rw [card_filter_eq_avgE]
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
    (avgE_indE_exists_le (Set.toFinite (C h₀)) (hcard h₀) (P := fun q c ↦ A' c q)
      fun q hq ↦ hesc q (hd q hq))
  rw [Doomed.append hst rfl] at hc
  by_contra hn
  exact hc fun q hq ha ↦ hn ⟨q, hq, ha⟩

/-- **`n` challenges in a row**, the alive predicate on the challenges drawn so far after `acc`:
each challenge escapes with average at most `e` of the number drawn before it. -/
noncomputable def doomSampleN (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (A : List E → β → Prop) (e : ℕ → ℝ≥0∞)
    (hesc : ∀ acc q, ¬ A acc q → avgE (fun c ↦ indE (A (acc ++ [c]) q)) ≤ e acc.length) :
    (n : ℕ) → (acc : List E) →
      Spec (VerifierProgram.sampleChallenges n) (Doomed C (A acc))
        (fun l h ↦ l.length = n ∧ Doomed C (A (acc ++ l)) h) εmax
        ((∑ i ∈ Finset.range n, L₀ * e (acc.length + i)) + T) T
  | 0, acc => (Spec.ret []).mono (fun _ h ↦ ⟨rfl, by simpa using h⟩) (fun _ _ h ↦ h) le_rfl
      (by simp) le_rfl
  | n + 1, acc =>
    ((doomSample (εmax := εmax) (T := (∑ i ∈ Finset.range n, L₀ * e (acc.length + 1 + i)) + T)
        hst hcard (A acc) (fun c ↦ A (acc ++ [c])) (e acc.length)
        (fun q hq ↦ hesc acc q hq)).bind' fun c ↦
      (doomSampleN hst hcard A e hesc n (acc ++ [c])).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
        (by simp [add_assoc]) le_rfl |>.bind' fun cs ↦
          (Spec.ret (c :: cs)).mono (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
      (by
        rw [Finset.sum_range_succ', add_zero, ← add_assoc, add_comm (L₀ * e acc.length)]
        gcongr with i hi
        exact le_of_eq (by rw [add_assoc, add_comm 1 i]))
      le_rfl

end
end LeanVM.Protocol.EndToEnd.Front
end BroadLvmFrontMech
