import SmallCapsTransportLog
import ResponseTrace

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast RecursionFast.Multiproof
open ResponseOpening (query_runSeq_iff)

/-- Evaluate a program against proposed answers, recording the queries it
actually requests. Success requires consuming the entire answer list. -/
def predict {α : Type} : OProg α → List Digest → Option (α × Trace)
  | .ret x, [] => some (x, [])
  | .ret _, _::_ => none
  | .query _ _, [] => none
  | .query q k, a::as => (predict (k a) as).map fun (r,tr) => (r, (q,a)::tr)

theorem predict_of_seq {α : Type} (p : OProg α) {tr : Trace} {value : α}
    (h : p.runSeq tr = some value) : predict p (tr.map Prod.snd) = some (value,tr) := by
  induction p generalizing tr with
  | ret x =>
    cases tr <;> simp [OProg.runSeq, predict] at h ⊢
    exact h
  | query q k ih =>
    obtain ⟨a, tail, rfl, ht⟩ := query_runSeq_iff.mp h
    simp only [List.map_cons, predict, ih a ht, Option.map_some]

theorem predict_seq {α : Type} (p : OProg α) {as : List Digest} {tr : Trace} {value : α}
    (h : predict p as = some (value,tr)) :
    p.runSeq tr = some value ∧ tr.length = as.length := by
  induction p generalizing as tr with
  | ret x =>
    cases as <;> simp [predict] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | query q k ih =>
    cases as with
    | nil => simp [predict] at h
    | cons a as =>
      rw [predict, Option.map_eq_some_iff] at h
      obtain ⟨⟨result, tail⟩, hit, eq⟩ := h
      cases eq
      obtain ⟨rest, n⟩ := ih a hit
      exact ⟨query_runSeq_iff.mpr ⟨a,tail,rfl,rest⟩, by simp [n]⟩

def compareAnswers : Trace → OProg Bool
  | [] => .ret true
  | (q,a)::tr => .query q fun seen =>
    if seen = a then compareAnswers tr else .ret false

theorem compareAnswers_seq (tr : Trace) : (compareAnswers tr).runSeq tr = some true := by
  induction tr with
  | nil => rfl
  | cons e tr ih =>
    obtain ⟨q,a⟩ := e
    exact query_runSeq_iff.mpr ⟨a,tr,rfl,by simp [ih]⟩

theorem compareAnswers_count (tr : Trace) (H : ByteArray → Digest) :
    ((compareAnswers tr).queries H).length ≤ tr.length := by
  induction tr with
  | nil => rfl
  | cons p tr ih =>
    obtain ⟨q,a⟩ := p
    simp only [compareAnswers, OProg.queries, List.length_cons]
    split
    · omega
    · simp [OProg.queries]

def agrees (log : Log) (tr : Trace) : Prop := ∀ e ∈ tr, logDigest log e.1 = some e.2

theorem compareAnswers_agrees {log : Log} {tr : Trace}
    (h : (compareAnswers tr).runLog log = some true) : agrees log tr := by
  induction tr with
  | nil => simp [agrees]
  | cons e tr ih =>
    obtain ⟨q,a⟩ := e
    rw [compareAnswers, log_query, Option.bind_eq_some_iff] at h
    obtain ⟨b, got, rest⟩ := h
    split at rest
    · rename_i same
      subst b
      intro e he
      rcases List.mem_cons.mp he with rfl | tail
      · exact got
      · exact ih rest _ tail
    · simp [OProg.runLog] at rest

theorem runLog_of_matching_seq {α : Type} (p : OProg α) {log : Log} {tr : Trace} {value : α}
    (h : p.runSeq tr = some value) (agree : agrees log tr) :
    p.runLog log = some value := by
  induction p generalizing tr with
  | ret x =>
    cases tr <;> simpa [OProg.runSeq, OProg.runLog] using h
  | query q k ih =>
    obtain ⟨a, tail, rfl, done⟩ := query_runSeq_iff.mp h
    have first := agree (q,a) (by simp)
    rw [log_query, first]
    exact ih a done (fun e hm => agree e (by simp [hm]))

end Multiproof.SmallCaps
