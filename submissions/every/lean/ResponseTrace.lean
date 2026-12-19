import RecursionFast.Library.Trace

namespace ResponseOpening
open RecursionFast

theorem query_runSeq_iff {α : Type} {q : ByteArray} {k : Digest → OProg α}
    {tr : Trace} {out : α} :
    (OProg.query q k).runSeq tr = some out ↔
      ∃ a tail, tr = (q, a) :: tail ∧ (k a).runSeq tail = some out := by
  constructor
  · intro h
    cases tr with
    | nil => simp [OProg.runSeq] at h
    | cons y ys =>
      rcases y with ⟨q', a⟩
      simp only [OProg.runSeq] at h
      split at h
      · rename_i eq
        subst q'
        exact ⟨a, ys, rfl, h⟩
      · simp at h
  · rintro ⟨a, tr, rfl, h⟩
    simpa only [OProg.runSeq, if_true] using h

theorem seq_bind_iff {α β : Type} (p : OProg α) (k : α → OProg β) (tr : Trace) (b : β) :
    (p.bind k).runSeq tr = some b ↔
      ∃ first last a, tr = first ++ last ∧ p.runSeq first = some a ∧ (k a).runSeq last = some b := by
  induction p generalizing tr with
  | ret a =>
    constructor
    · intro h
      exact ⟨[], tr, a, rfl, rfl, h⟩
    · rintro ⟨first, last, x, rfl, hp, hk⟩
      cases first with
      | nil => simp only [OProg.runSeq, Option.some.injEq] at hp; subst x; exact hk
      | cons y ys => simp [OProg.runSeq] at hp
  | query q p ih =>
    constructor
    · intro h
      rw [OProg.bind, query_runSeq_iff] at h
      obtain ⟨d, tail, rfl, hp⟩ := h
      obtain ⟨first, last, a, rfl, hr, hk⟩ := (ih d _).mp hp
      exact ⟨(q, d) :: first, last, a, rfl, query_runSeq_iff.mpr ⟨d, first, rfl, hr⟩, hk⟩
    · rintro ⟨first, last, a, rfl, hfirst, hlast⟩
      obtain ⟨d, tail, rfl, htail⟩ := query_runSeq_iff.mp hfirst
      rw [OProg.bind, query_runSeq_iff]
      exact ⟨d, tail ++ last, rfl, (ih d _).mpr ⟨tail, last, a, rfl, htail, hlast⟩⟩

/-- Every query was answered by the first matching entry of the given log. -/
def agrees (log : Log) (trace : Trace) : Prop :=
  ∀ q a, (q, a) ∈ trace → (log.find? fun e => decide (e.1 = q)).map Prod.snd = some a

theorem log_seq_iff {α : Type} (p : OProg α) (log : Log) (out : α) :
    p.runLog log = some out ↔ ∃ tr, p.runSeq tr = some out ∧ agrees log tr := by
  induction p with
  | ret a =>
    simp only [OProg.runLog, Option.some.injEq]
    constructor
    · intro h; subst out; exact ⟨[], rfl, fun q d mem => (List.not_mem_nil mem).elim⟩
    · rintro ⟨tr, h, _⟩
      cases tr <;> simp_all [OProg.runSeq]
  | query q k ih =>
    constructor
    · intro h
      simp only [OProg.runLog, Option.bind_eq_some_iff] at h
      obtain ⟨⟨q', a⟩, found, hr⟩ := h
      obtain ⟨tr, good, hA⟩ := (ih a).mp hr
      refine ⟨(q, a) :: tr, query_runSeq_iff.mpr ⟨a, tr, rfl, good⟩, ?_⟩
      intro r b h
      rcases List.mem_cons.mp h with hh | hh
      · cases hh
        rw [found]
        rfl
      · exact hA r b hh
    · rintro ⟨tr, good, hA⟩
      obtain ⟨a, tail, rfl, hg⟩ := query_runSeq_iff.mp good
      have hFound := hA q a (List.mem_cons_self)
      obtain ⟨⟨q', v⟩, eq, hv⟩ := Option.map_eq_some_iff.mp hFound
      have hRest : agrees log tail := fun r b h => hA r b (List.mem_cons_of_mem _ h)
      have hreplay := (ih a).mpr ⟨tail, hg, hRest⟩
      cases hv
      rw [OProg.runLog, eq]
      exact hreplay

end ResponseOpening
