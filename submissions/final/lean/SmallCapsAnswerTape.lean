import RecursionFast.Library.Trace
import SmallCapsTransportLog

-- ResponseTrace.lean
section
namespace ResponseOpening
open RecursionFast
theorem query_runSeq_iff {α:Type} {q:ByteArray} {k:Digest→OProg α}
    {tr:Trace} {out:α} :
    (OProg.query q k).runSeq tr=some out ↔
      ∃ a tail,tr=(q,a) :: tail∧(k a).runSeq tail=some out:=by
  constructor
  · intro h
    cases tr with
    | nil => simp [OProg.runSeq] at h
    | cons y ys =>
      rcases y with ⟨q',a⟩
      simp only [OProg.runSeq] at h
      split at h
      · rename_i eq
        subst q'
        exact ⟨a,ys,rfl,h⟩
      · simp at h
  · rintro ⟨a,tr,rfl,h⟩
    simpa only [OProg.runSeq,if_true] using h
theorem seq_bind_iff {α β:Type} (p:OProg α) (k:α→OProg β) (tr:Trace) (b:β) :
    (p.bind k).runSeq tr=some b ↔
      ∃ first last a,tr=first ++ last∧p.runSeq first=some a∧(k a).runSeq last=some b:=by
  induction p generalizing tr with
  | ret a =>
    constructor
    · intro h
      exact ⟨[],tr,a,rfl,rfl,h⟩
    · rintro ⟨first,last,x,rfl,hp,hk⟩
      cases first with
      | nil => simp only [OProg.runSeq,Option.some.injEq] at hp; subst x; exact hk
      | cons y ys => simp [OProg.runSeq] at hp
  | query q p ih =>
    constructor
    · intro h
      rw [OProg.bind,query_runSeq_iff] at h
      obtain ⟨d,tail,rfl,hp⟩:=h
      obtain ⟨first,last,a,rfl,hr,hk⟩:=(ih d _).mp hp
      exact ⟨(q,d) :: first,last,a,rfl,query_runSeq_iff.mpr ⟨d,first,rfl,hr⟩,hk⟩
    · rintro ⟨first,last,a,rfl,hfirst,hlast⟩
      obtain ⟨d,tail,rfl,htail⟩:=query_runSeq_iff.mp hfirst
      rw [OProg.bind,query_runSeq_iff]
      exact ⟨d,tail ++ last,rfl,(ih d _).mpr ⟨tail,last,a,rfl,htail,hlast⟩⟩
def agrees (log:Log) (trace:Trace):Prop :=
  ∀ q a,(q,a)∈trace→(log.find? fun e => decide (e.1=q)).map Prod.snd=some a
theorem log_seq_iff {α:Type} (p:OProg α) (log:Log) (out:α) :
    p.runLog log=some out ↔ ∃ tr,p.runSeq tr=some out∧agrees log tr:=by
  induction p with
  | ret a =>
    simp only [OProg.runLog,Option.some.injEq]
    constructor
    · intro h; subst out; exact ⟨[],rfl,fun q d mem => (List.not_mem_nil mem).elim⟩
    · rintro ⟨tr,h,_⟩
      cases tr <;> simp_all [OProg.runSeq]
  | query q k ih =>
    constructor
    · intro h
      simp only [OProg.runLog,Option.bind_eq_some_iff] at h
      obtain ⟨⟨q',a⟩,found,hr⟩:=h
      obtain ⟨tr,good,hA⟩:=(ih a).mp hr
      refine ⟨(q,a) :: tr,query_runSeq_iff.mpr ⟨a,tr,rfl,good⟩,?_⟩
      intro r b h
      rcases List.mem_cons.mp h with hh | hh
      · cases hh
        rw [found]
        rfl
      · exact hA r b hh
    · rintro ⟨tr,good,hA⟩
      obtain ⟨a,tail,rfl,hg⟩:=query_runSeq_iff.mp good
      have hFound:=hA q a (List.mem_cons_self)
      obtain ⟨⟨q',v⟩,eq,hv⟩:=Option.map_eq_some_iff.mp hFound
      have hRest:agrees log tail:=fun r b h => hA r b (List.mem_cons_of_mem _ h)
      have hreplay:=(ih a).mpr ⟨tail,hg,hRest⟩
      cases hv
      rw [OProg.runLog,eq]
      exact hreplay
end ResponseOpening
end

-- SmallCapsAnswerTape.lean
section
set_option autoImplicit false
namespace Multiproof.SmallCaps
open RecursionFast RecursionFast.Multiproof
open ResponseOpening (query_runSeq_iff)
def predict {α:Type}:OProg α→List Digest→Option (α × Trace)
  | .ret x,[] => some (x,[])
  | .ret _,_::_ => none
  | .query _ _,[] => none
  | .query q k,a::as => (predict (k a) as).map fun (r,tr) => (r,(q,a)::tr)
theorem predict_of_seq {α:Type} (p:OProg α) {tr:Trace} {value:α}
    (h:p.runSeq tr=some value):predict p (tr.map Prod.snd)=some (value,tr):=by
  induction p generalizing tr with
  | ret x =>
    cases tr <;> simp [OProg.runSeq,predict] at h ⊢
    exact h
  | query q k ih =>
    obtain ⟨a,tail,rfl,ht⟩:=query_runSeq_iff.mp h
    simp only [List.map_cons,predict,ih a ht,Option.map_some]
theorem predict_seq {α:Type} (p:OProg α) {as:List Digest} {tr:Trace} {value:α}
    (h:predict p as=some (value,tr)) :
    p.runSeq tr=some value∧tr.length=as.length:=by
  induction p generalizing as tr with
  | ret x =>
    cases as <;> simp [predict] at h
    obtain ⟨rfl,rfl⟩:=h
    exact ⟨rfl,rfl⟩
  | query q k ih =>
    cases as with
    | nil => simp [predict] at h
    | cons a as =>
      rw [predict,Option.map_eq_some_iff] at h
      obtain ⟨⟨result,tail⟩,hit,eq⟩:=h
      cases eq
      obtain ⟨rest,n⟩:=ih a hit
      exact ⟨query_runSeq_iff.mpr ⟨a,tail,rfl,rest⟩,by simp [n]⟩
def compareAnswers:Trace→OProg Bool
  | [] => .ret true
  | (q,a)::tr => .query q fun seen =>
    if seen=a then compareAnswers tr else .ret false
theorem compareAnswers_seq (tr:Trace):(compareAnswers tr).runSeq tr=some true:=by
  induction tr with
  | nil => rfl
  | cons e tr ih =>
    obtain ⟨q,a⟩:=e
    exact query_runSeq_iff.mpr ⟨a,tr,rfl,by simp [ih]⟩
theorem compareAnswers_count (tr:Trace) (H:ByteArray→Digest) :
    ((compareAnswers tr).queries H).length≤tr.length:=by
  induction tr with
  | nil => rfl
  | cons p tr ih =>
    obtain ⟨q,a⟩:=p
    simp only [compareAnswers,OProg.queries,List.length_cons]
    split
    · omega
    · simp [OProg.queries]
def agrees (log:Log) (tr:Trace):Prop := ∀ e∈tr,logDigest log e.1=some e.2
theorem compareAnswers_agrees {log:Log} {tr:Trace}
    (h:(compareAnswers tr).runLog log=some true):agrees log tr:=by
  induction tr with
  | nil => simp [agrees]
  | cons e tr ih =>
    obtain ⟨q,a⟩:=e
    rw [compareAnswers,log_query,Option.bind_eq_some_iff] at h
    obtain ⟨b,got,rest⟩:=h
    split at rest
    · rename_i same
      subst b
      intro e he
      rcases List.mem_cons.mp he with rfl | tail
      · exact got
      · exact ih rest _ tail
    · simp [OProg.runLog] at rest
theorem runLog_of_matching_seq {α:Type} (p:OProg α) {log:Log} {tr:Trace} {value:α}
    (h:p.runSeq tr=some value) (agree:agrees log tr) :
    p.runLog log=some value:=by
  induction p generalizing tr with
  | ret x =>
    cases tr <;> simpa [OProg.runSeq,OProg.runLog] using h
  | query q k ih =>
    obtain ⟨a,tail,rfl,done⟩:=query_runSeq_iff.mp h
    have first:=agree (q,a) (by simp)
    rw [log_query,first]
    exact ih a done (fun e hm => agree e (by simp [hm]))
end Multiproof.SmallCaps
end
