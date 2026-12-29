import Lvm6NodeChildOk
import Lvm6QCRun
import Lvm6WhirFollow

-- Lvm6NodeTailQ.lean
section
set_option autoImplicit false
namespace Lvm6.Node
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open LeanVM.Parameters
def QAgree {α:Type}:VerifierProgram α→List V.Val→Prop
  | .read k,.e x :: tr => QAgree (k x) tr
  | .sample k,.c x :: tr => QAgree (k x) tr
  | .commit ht w k,.cap ht' w' :: tr => ht=ht'∧w=w'→QAgree k tr
  | .query i ps k,.rows i' ps' r :: tr => i=i'∧ps=ps'∧QAgree (k r) tr
  | _,_ => True
theorem afterV_of_after_q {α:Type} : ∀ (p:VerifierProgram α) (vs:List V.Val) {q:VerifierProgram α},
    QAgree p vs→p.after (vs.map toEv)=some q→afterV p vs=some q
  | p,[],_,_,h => by simpa [afterV,VerifierProgram.after] using h
  | p,v :: vs,_,hq,h => by
    cases p <;> cases v <;> simp only [List.map_cons,toEv,VerifierProgram.after,reduceCtorEq] at h
    all_goals first
      | exact afterV_of_after_q _ vs hq h
      | (split at h
         · rename_i hc
           simp only [afterV,hc,and_self,↓reduceIte]
           exact afterV_of_after_q _ vs (hq hc) h
         · simp at h)
      | (obtain ⟨rfl,rfl,hq⟩:=hq
         simp only [afterV,and_self,↓reduceIte]
         exact afterV_of_after_q _ vs hq h)
theorem afterV_of_runsO_q {β:Type} {M:Mem} {lay:List QC.OEv} {p:VerifierProgram β} {P:β→Prop}
    (h:QC.RunsO M lay p P) (hp:QC.PowLayO M lay) {vs:List V.Val}
    (he:QC.OEvMatch M lay (vs.map toEv)) (hq:QAgree p vs) :
    ∃ out,afterV p vs=some (.ret out)∧P out:=by
  obtain ⟨out,h1,h2⟩:=h hp _ he
  exact ⟨out,afterV_of_after_q p vs hq h1,h2⟩
theorem qAgree_of_noRows {α:Type} : ∀ (p:VerifierProgram α) (vs:List V.Val),NoRows vs→QAgree p vs
  | p,[],_ => by cases p <;> trivial
  | p,v :: vs,hn => by
    have hn':NoRows vs:=fun w hw ↦ hn w (List.mem_cons_of_mem _ hw)
    cases v with
    | rows i ps r => exact absurd rfl (hn _ (by simp) i ps r)
    | _ => cases p <;> first | trivial | exact qAgree_of_noRows _ vs hn' |
        exact fun _ ↦ qAgree_of_noRows _ vs hn'
theorem qAgree_query {α:Type} {i:ℕ} {ps:List ℕ} {k:List (List K)→VerifierProgram α}
    {r:List (List K)} {tr:List V.Val} (h:QAgree (k r) tr) :
    QAgree (.query i ps k) (.rows i ps r :: tr) :=
  ⟨rfl,rfl,h⟩
theorem qAgree_bind_append {α β:Type} (f:α→VerifierProgram β) : ∀ (p:VerifierProgram α)
    (l₁ l₂:List V.Val) {a:α},QAgree p l₁→afterV p l₁=some (.ret a)→QAgree (f a) l₂ →
      QAgree (p >>= f) (l₁ ++ l₂)
  | p,[],l₂,_,_,h,h2 => by
    simp only [afterV,Option.some.injEq] at h
    subst h
    exact h2
  | p,v :: l₁,l₂,_,h1,h,h2 => by
    cases p <;> cases v <;> simp only [afterV,reduceCtorEq] at h
    all_goals first
      | exact qAgree_bind_append f _ l₁ l₂ h1 h h2
      | (split at h
         · rename_i hc
           exact fun _ ↦ qAgree_bind_append f _ l₁ l₂ (h1 hc) h h2
         · simp at h)
      | (split at h
         · rename_i hc
           obtain ⟨rfl,rfl⟩:=hc
           exact ⟨rfl,rfl,qAgree_bind_append f _ l₁ l₂ h1.2.2 h h2⟩
         · simp at h)
def QN (F:List Ev→ℕ × List ℕ) {α:Type} (p:VerifierProgram α) (E:List Ev):Prop :=
  ∀ l i ps k,p.after l=some (.query i ps k)→(i,ps)=F (E ++ l)
def RowsF (F:List Ev→ℕ × List ℕ) (E:List Ev) (vs:List V.Val):Prop :=
  ∀ pre i ps r post,vs=pre ++ V.Val.rows i ps r :: post→(i,ps)=F (E ++ pre.map toEv)
theorem rowsF_cons {F:List Ev→ℕ × List ℕ} {E:List Ev} {v:V.Val} {tr:List V.Val}
    (h:RowsF F E (v :: tr)):RowsF F (E ++ [toEv v]) tr:=by
  intro pre i ps r post he
  have:=h (v :: pre) i ps r post (by rw [he]; rfl)
  rw [this,List.map_cons,List.append_assoc]
  rfl
theorem qn_step {F:List Ev→ℕ × List ℕ} {α:Type} {p q:VerifierProgram α} {E:List Ev} {e:Ev}
    (h:QN F p E) (hs : ∀ l,p.after (e :: l)=q.after l):QN F q (E ++ [e]):=by
  intro l i ps k hq
  rw [← hs] at hq
  rw [h _ i ps k hq,List.append_assoc]
  rfl
theorem qAgree_of_qn (F:List Ev→ℕ × List ℕ) {α:Type} :
    ∀ (p:VerifierProgram α) (vs:List V.Val) (E:List Ev),QN F p E→RowsF F E vs→QAgree p vs
  | p,[],_,_,_ => by cases p <;> trivial
  | p,v :: tr,E,hq,hr => by
    have hr':=rowsF_cons hr
    cases p <;> cases v
    all_goals first
      | trivial
      | exact qAgree_of_qn F _ tr _ (qn_step hq fun _ ↦ rfl) hr'
      | (intro hc
         obtain ⟨rfl,rfl⟩:=hc
         refine qAgree_of_qn F _ tr _ (qn_step hq fun l ↦ ?_) hr'
         simp [toEv,VerifierProgram.after])
      | (rename_i i ps k i' ps' r
         have e1:=hq [] i ps k rfl
         have e2:=hr [] i' ps' r tr rfl
         rw [List.map_nil,← e1] at e2
         obtain ⟨rfl,rfl⟩:=Prod.mk.inj e2
         exact ⟨rfl,rfl,qAgree_of_qn F _ tr _ (qn_step hq fun _ ↦ rfl) hr'⟩)
theorem qn_bind {F:List Ev→ℕ × List ℕ} {α β:Type} {p:VerifierProgram α} {f:α→VerifierProgram β}
    {E:List Ev} (hp:QN F p E) (hf : ∀ l a,p.after l=some (.ret a)→QN F (f a) (E ++ l)) :
    QN F (p >>= f) E:=by
  intro l i ps k h
  rcases VerifierProgram.after_bind_cases f h with ⟨q,hq,he⟩ | ⟨a,l₁,l₂,rfl,h1,-,h2⟩
  · cases q with
    | ret a =>
      have he':VerifierProgram.query i ps k=f a:=he
      exact (hf l a hq [] i ps k (by rw [← he']; rfl)).trans (by rw [List.append_nil])
    | query i' ps' k' =>
      simp only [VerifierProgram.bind,VerifierProgram.query.injEq] at he
      obtain ⟨rfl,rfl,-⟩:=he
      exact hp l _ _ k' hq
    | _ => simp [VerifierProgram.bind] at he
  · rw [hf l₁ a h1 l₂ i ps k h2,List.append_assoc]
theorem noQuery_of_follows {α:Type} : ∀ (p:VerifierProgram α) {os:List Op},Follows p os →
    (∀ i,Op.opn i∉os) → ∀ l i ps k,p.after l≠some (.query i ps k)
  | .query i _ _,os,h,hno,[],_,_,_,_ => hno i (List.mem_of_mem_head? h.1)
  | .ret _,_,_,_,[],_,_,_,he => by simp [VerifierProgram.after] at he
  | .fail,_,_,_,[],_,_,_,he => by simp [VerifierProgram.after] at he
  | .grind _ _,_,h,_,_,_,_,_,_ => h.elim
  | .read _,_,_,_,[],_,_,_,he => by simp [VerifierProgram.after] at he
  | .sample _,_,_,_,[],_,_,_,he => by simp [VerifierProgram.after] at he
  | .commit _ _ _,_,_,_,[],_,_,_,he => by simp [VerifierProgram.after] at he
  | .ret _,_,_,_,_ :: _,_,_,_,he => by simp [VerifierProgram.after] at he
  | .fail,_,_,_,_ :: _,_,_,_,he => by simp [VerifierProgram.after] at he
  | .read k,os,h,hno,e :: l,i,ps,k',he => by
    cases e <;> simp only [VerifierProgram.after,reduceCtorEq] at he
    exact noQuery_of_follows _ (h.2 _) (fun j hj ↦ hno j (List.mem_of_mem_tail hj)) l i ps k' he
  | .sample k,os,h,hno,e :: l,i,ps,k',he => by
    cases e <;> simp only [VerifierProgram.after,reduceCtorEq] at he
    exact noQuery_of_follows _ (h.2 _) (fun j hj ↦ hno j (List.mem_of_mem_tail hj)) l i ps k' he
  | .commit _ _ k,os,h,hno,e :: l,i,ps,k',he => by
    cases e <;> simp only [VerifierProgram.after,reduceCtorEq] at he
    split at he
    · exact noQuery_of_follows _ h.2 (fun j hj ↦ hno j (List.mem_of_mem_tail hj)) l i ps k' he
    · simp at he
  | .query i _ _,os,h,hno,_ :: _,_,_,_,_ => hno i (List.mem_of_mem_head? h.1)
theorem qn_of_follows (F:List Ev→ℕ × List ℕ) {α:Type} {p:VerifierProgram α} {os:List Op}
    (h:Follows p os) (hno : ∀ i,Op.opn i∉os) (E:List Ev):QN F p E :=
  fun l i ps k he ↦ absurd he (noQuery_of_follows p h hno l i ps k)
end Lvm6.Node
end

-- Lvm6NodeTailW.lean
section
set_option autoImplicit false
namespace Lvm6.Node
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open LeanVM.Parameters
def isQ:Ev→Bool
  | .query _ => true
  | _ => false
def isOpn:Op→Bool
  | .opn _ => true
  | _ => false
def qcount (E:List Ev):ℕ:=E.countP fun e ↦ isQ e
def sampleVal:Ev→Option E
  | .sample c => some c
  | _ => none
def lastS (E:List Ev) (m:ℕ):List E2 :=
  (((E.filterMap sampleVal).reverse.take m).reverse).map e2OfE
theorem qcount_append (l₁ l₂:List Ev):qcount (l₁ ++ l₂)=qcount l₁ + qcount l₂:=by
  simp [qcount,List.countP_append]
theorem qcount_of_follows {α:Type} : ∀ (p:VerifierProgram α) (os:List Op) (l:List Ev) {a:α},
    Follows p os→p.after l=some (.ret a)→qcount l=os.countP fun o ↦ isOpn o
  | .ret _,os,[],_,h,_ => by
    have h':os=[]:=h
    subst h'
    rfl
  | .ret _,_,_ :: _,_,_,he => by simp [VerifierProgram.after] at he
  | .fail,_,[],_,_,he => by simp [VerifierProgram.after] at he
  | .fail,_,_ :: _,_,_,he => by simp [VerifierProgram.after] at he
  | .grind _ _,_,_,_,h,_ => h.elim
  | .read _,_,[],_,_,he => by simp [VerifierProgram.after] at he
  | .sample _,_,[],_,_,he => by simp [VerifierProgram.after] at he
  | .commit _ _ _,_,[],_,_,he => by simp [VerifierProgram.after] at he
  | .query _ _ _,_,[],_,_,he => by simp [VerifierProgram.after] at he
  | .read k,os,e :: l,_,h,he => by
    obtain ⟨o,os',rfl⟩ : ∃ o os',os=o :: os':=by
      cases os with
      | nil => exact absurd h.1 (by simp)
      | cons o os' => exact ⟨o,os',rfl⟩
    obtain rfl:o = .rd:=Option.some.inj h.1
    cases e <;> simp only [VerifierProgram.after,reduceCtorEq] at he
    have:=qcount_of_follows _ os' l (h.2 _) he
    simp only [qcount,List.countP_cons,isQ,isOpn] at this ⊢
    simpa using this
  | .sample k,os,e :: l,_,h,he => by
    obtain ⟨o,os',rfl⟩ : ∃ o os',os=o :: os':=by
      cases os with
      | nil => exact absurd h.1 (by simp)
      | cons o os' => exact ⟨o,os',rfl⟩
    obtain rfl:o = .smp:=Option.some.inj h.1
    cases e <;> simp only [VerifierProgram.after,reduceCtorEq] at he
    have:=qcount_of_follows _ os' l (h.2 _) he
    simp only [qcount,List.countP_cons,isQ,isOpn] at this ⊢
    simpa using this
  | .commit ht w k,os,e :: l,_,h,he => by
    obtain ⟨o,os',rfl⟩ : ∃ o os',os=o :: os':=by
      cases os with
      | nil => exact absurd h.1 (by simp)
      | cons o os' => exact ⟨o,os',rfl⟩
    obtain rfl:o = .cap ht w:=Option.some.inj h.1
    cases e <;> simp only [VerifierProgram.after,reduceCtorEq] at he
    split at he
    · have:=qcount_of_follows _ os' l h.2 he
      simp only [qcount,List.countP_cons,isQ,isOpn] at this ⊢
      simpa using this
    · simp at he
  | .query i ps k,os,e :: l,_,h,he => by
    obtain ⟨o,os',rfl⟩ : ∃ o os',os=o :: os':=by
      cases os with
      | nil => exact absurd h.1 (by simp)
      | cons o os' => exact ⟨o,os',rfl⟩
    obtain rfl:o = .opn i:=Option.some.inj h.1
    cases e <;> simp only [VerifierProgram.after,reduceCtorEq] at he
    have:=qcount_of_follows _ os' l (h.2 _) he
    simp only [qcount,List.countP_cons,isQ,isOpn] at this ⊢
    simpa using this
theorem drawN_after {α:Type} : ∀ (n:ℕ) (f:List E→VerifierProgram α) (l:List Ev) {b:α},
    (Lvm6.drawN n f).after l=some (.ret b) →
      ∃ cs l₂,cs.length=n∧l=cs.map Ev.sample ++ l₂∧(f cs).after l₂=some (.ret b)
  | 0,f,l,_,h => ⟨[],l,rfl,rfl,h⟩
  | n + 1,f,[],_,h => by simp [Lvm6.drawN,VerifierProgram.after] at h
  | n + 1,f,e :: l,_,h => by
    cases e <;> simp only [Lvm6.drawN,VerifierProgram.after,reduceCtorEq] at h
    rename_i c
    obtain ⟨cs,l₂,hl,rfl,h2⟩:=drawN_after n _ l h
    exact ⟨c :: cs,l₂,by simp [hl],rfl,h2⟩
theorem ret_after_eq {α:Type} {a b:α} {l:List Ev} (h:(VerifierProgram.ret a).after l=some (.ret b)) :
    l=[]∧a=b:=by
  cases l with
  | nil =>
    simp only [VerifierProgram.after,Option.some.injEq,VerifierProgram.ret.injEq] at h
    exact ⟨rfl,h⟩
  | cons e l => simp [VerifierProgram.after] at h
theorem grp6_after {g k:ℕ} {l:List Ev} {qv:List E2} (h:(grp6 g k).after l=some (.ret qv)) :
    ∃ (x:E) (cs:List E),l = .read x :: cs.map Ev.sample∧cs.length=k + 1∧qv=cs.map e2OfE:=by
  have e:grp6 g k = .read fun _ ↦ draws6 g k:=rfl
  rw [e] at h
  cases l with
  | nil => simp [VerifierProgram.after] at h
  | cons e l =>
    cases e <;> simp only [VerifierProgram.after,reduceCtorEq] at h
    rename_i x
    cases l with
    | nil => simp [draws6,VerifierProgram.after] at h
    | cons e l =>
      cases e <;> simp only [draws6,VerifierProgram.after,reduceCtorEq] at h
      rename_i c
      split at h
      · obtain ⟨cs,l₂,hl,rfl,h2⟩:=drawN_after k _ l h
        obtain ⟨rfl,rfl⟩:=ret_after_eq h2
        exact ⟨x,c :: cs,by simp,by simp [hl],by simp⟩
      · cases l <;> simp [VerifierProgram.after] at h
theorem lastS_grp (A:List Ev) (x:E) (cs:List E) :
    lastS (A ++ Ev.read x :: cs.map Ev.sample) cs.length=cs.map e2OfE:=by
  have hf:(A ++ Ev.read x :: cs.map Ev.sample).filterMap sampleVal=A.filterMap sampleVal ++ cs:=by
    rw [List.filterMap_append,List.filterMap_cons]
    simp only [sampleVal,List.filterMap_map,Function.comp_def]
    simp
  rw [lastS,hf,List.reverse_append,List.take_left' (List.length_reverse),List.reverse_reverse]
theorem qcount_grp (x:E) (cs:List E):qcount (Ev.read x :: cs.map Ev.sample)=0:=by
  simp [qcount,isQ]
theorem countP_opn_eq_zero {os:List Op} (hno : ∀ i,Op.opn i∉os):os.countP (fun o ↦ isOpn o)=0 :=
  List.countP_eq_zero.mpr fun o ho ↦ by
    cases o <;> simp [isOpn]
    exact hno _ ho
theorem qn_bind_noq {F:List Ev→ℕ × List ℕ} {α β:Type} {p:VerifierProgram α} {f:α→VerifierProgram β}
    {os:List Op} {E:List Ev} (hp:Follows p os) (hno : ∀ i,Op.opn i∉os)
    (hf : ∀ l a,p.after l=some (.ret a)→qcount l=0→QN F (f a) (E ++ l)):QN F (p >>= f) E :=
  qn_bind (qn_of_follows F hp hno E) fun l a h ↦
    hf l a h ((qcount_of_follows p os l hp h).trans (countP_opn_eq_zero hno))
theorem qn_ret {F:List Ev→ℕ × List ℕ} {α:Type} (a:α) (E:List Ev):QN F (VerifierProgram.ret a) E:=by
  intro l i ps k h
  cases l <;> simp [VerifierProgram.after] at h
theorem qn_fail {F:List Ev→ℕ × List ℕ} {α:Type} (E:List Ev):QN F (VerifierProgram.fail:VerifierProgram α) E:=by
  intro l i ps k h
  cases l <;> simp [VerifierProgram.after] at h
theorem qn_ite {F:List Ev→ℕ × List ℕ} {α:Type} {c:Prop} [Decidable c] {p q:VerifierProgram α}
    {E:List Ev} (hp:c→QN F p E) (hq : ¬ c→QN F q E):QN F (if c then p else q) E:=by
  split
  · exact hp ‹_›
  · exact hq ‹_›
theorem qn_query {F:List Ev→ℕ × List ℕ} {i:ℕ} {ps:List ℕ} {E:List Ev} (h:F E=(i,ps)) :
    QN F (VerifierProgram.queryOpenings i ps) E:=by
  intro l i' ps' k he
  cases l with
  | nil =>
    simp only [VerifierProgram.queryOpenings,VerifierProgram.after,Option.some.injEq,
      VerifierProgram.query.injEq] at he
    obtain ⟨rfl,rfl,-⟩:=he
    rw [List.append_nil,h]
  | cons e l =>
    cases e <;> simp only [VerifierProgram.queryOpenings,VerifierProgram.after,
      reduceCtorEq] at he
    cases l <;> simp [VerifierProgram.after] at he
theorem no_opn_replicate_rd (n:ℕ) : ∀ i,Op.opn i∉List.replicate n Op.rd:=by
  intro i h
  simp [List.mem_replicate] at h
theorem no_opn_rounds (n:ℕ) : ∀ i,Op.opn i∉(List.replicate n Whir.roundOps).flatten:=by
  intro i h
  simp [List.mem_flatten,List.mem_replicate,Whir.roundOps] at h
theorem no_opn_grp (k:ℕ) : ∀ i,Op.opn i∉(Op.rd :: List.replicate (k + 1) Op.smp):=by
  intro i h
  simp [List.mem_replicate] at h
theorem no_opn_sum (n:ℕ) : ∀ i,Op.opn i∉Whir.sumOps n:=by
  intro i h
  simp [Whir.sumOps,List.mem_flatten,List.mem_replicate] at h
theorem qn_tailP {n n' m':ℕ} (L:Whir.TailIface E2 n n' m') (ht wd i gO gQ:ℕ)
    (vals:List E2→(Fin L.t→Fin n)→List (List K)→Fin L.t→E2) (F:List Ev→ℕ × List ℕ)
    (E:List Ev) (hF : ∀ l,qcount l=0 →
      F (E ++ l)=(i,List.ofFn fun k ↦ (Whir.qPos L (lastS (E ++ l) (L.kq + 2)) k:ℕ))) :
    QN F (Whir.tailP L Whir.chalE2 ht wd i gO gQ vals) E:=by
  unfold Whir.tailP
  refine qn_bind_noq (Whir.follows_readFs _) (no_opn_replicate_rd _) fun l1 _ _ c1 ↦ ?_
  refine qn_bind_noq (os:=[.smp]) ⟨rfl,fun _ ↦ rfl⟩ (by simp) fun l1b _ _ c1b ↦ ?_
  refine qn_bind_noq (os:=[.cap ht wd]) ⟨rfl,rfl⟩ (by simp) fun l2 _ _ c2 ↦ ?_
  refine qn_bind_noq (os:=[.smp]) ⟨rfl,fun _ ↦ rfl⟩ (by simp) fun l3 _ _ c3 ↦ ?_
  refine qn_bind_noq (Whir.follows_grp _ _) (no_opn_grp _) fun l4 _ _ c4 ↦ ?_
  refine qn_bind_noq Whir.follows_readF (by simp) fun l5 _ _ c5 ↦ ?_
  refine qn_bind (qn_of_follows F (Whir.follows_grp _ _) (no_opn_grp _) _) fun l6 qv h6 ↦ ?_
  obtain ⟨x,cs,rfl,hcs,rfl⟩:=grp6_after (g:=gQ) (k:=L.kq + 1) h6
  refine qn_bind (qn_query ?_) fun _ _ _ ↦ qn_ret _ _
  have h:=hF (l1 ++ l1b ++ l2 ++ l3 ++ l4 ++ l5 ++ Ev.read x :: cs.map Ev.sample)
    (by simp only [qcount_append,c1,c1b,c2,c3,c4,c5,qcount_grp])
  have hl:=lastS_grp (E ++ l1 ++ l1b ++ l2 ++ l3 ++ l4 ++ l5) x cs
  simp only [List.append_assoc] at h hl ⊢
  rw [h,← hcs,hl]
theorem qn_finD (F:List Ev→ℕ × List ℕ) (E:List Ev) (hF : ∀ l,qcount l=0 →
      F (E ++ l)  = (2,List.ofFn fun k ↦ (Whir.fPos Whir.finD.Fv (lastS (E ++ l) (4 + 1)) k:ℕ)))
    (w:Whir.WtE.Wt (0 + 4)) (σ:E2):QN F (Whir.ladP Whir.chalE2 (.fin Whir.finD) w σ) E:=by
  rw [Whir.ladP]
  unfold Whir.finP
  refine qn_bind_noq (Whir.follows_roundsP 9 4) (no_opn_rounds _) fun l1 _ _ c1 ↦ ?_
  refine qn_bind_noq (Whir.follows_readFs 516) (no_opn_replicate_rd _) fun l2 _ _ c2 ↦ ?_
  refine qn_bind_noq (os:=[.smp]) ⟨rfl,fun _ ↦ rfl⟩ (by simp) fun l2b _ _ c2b ↦ ?_
  refine qn_bind (qn_of_follows F (Whir.follows_grp 16 4) (no_opn_grp _) _) fun l3 qv h3 ↦ ?_
  obtain ⟨x,cs,rfl,hcs,rfl⟩:=grp6_after (g:=16) (k:=4) h3
  refine qn_bind (qn_query ?_) fun _ _ _ ↦ qn_ite
    (fun _ ↦ qn_of_follows F (Whir.follows_sumP 2 _ _ 9 [] _) (no_opn_sum 9) _) fun _ ↦ qn_fail _
  have h:=hF (l1 ++ l2 ++ l2b ++ Ev.read x :: cs.map Ev.sample)
    (by simp only [qcount_append,c1,c2,c2b,qcount_grp])
  have hl:=lastS_grp (E ++ l1 ++ l2 ++ l2b) x cs
  simp only [List.append_assoc] at h hl ⊢
  rw [h,← hcs,hl]
  rfl
theorem qn_mid {n ℓ n' ℓ':ℕ} (M:Whir.MidLv E2 Whir.WtE n ℓ n' ℓ') (rest:Whir.Lad E2 Whir.WtE n' ℓ')
    (F:List Ev→ℕ × List ℕ) (E:List Ev) (hF : ∀ l,qcount l=0 →
      F (E ++ l)=(M.i,List.ofFn fun k ↦ (Whir.qPos M.L (lastS (E ++ l) (M.L.kq + 2)) k:ℕ)))
    (hrest : ∀ l w σ,qcount l=1→QN F (Whir.ladP Whir.chalE2 rest w σ) (E ++ l))
    (w:Whir.WtE.Wt (0 + ℓ)) (σ:E2):QN F (Whir.ladP Whir.chalE2 (.mid M rest) w σ) E:=by
  rw [Whir.ladP]
  refine qn_bind_noq (Whir.follows_roundsP _ _) (no_opn_rounds _) fun l1 rs _ c1 ↦ ?_
  refine qn_bind (qn_tailP _ _ _ _ _ _ _ F _ fun l hl ↦ ?_) fun l2 o h2 ↦ ?_
  · have h:=hF (l1 ++ l) (by rw [qcount_append,c1,hl])
    simpa only [List.append_assoc] using h
  · have c2:=qcount_of_follows _ _ l2 (Whir.follows_tailP _ _ _ _ _ _ _) h2
    have h:=hrest (l1 ++ l2) (M.wGlue (Whir.wFolds Whir.WtE ℓ rs w) o)
      (Whir.gluedC (Whir.foldsC ℓ rs σ) o.y o.lam o.c) (by
      rw [qcount_append,c1,c2]
      simp [Whir.tailOps,isOpn,List.countP_append,List.countP_replicate])
    simpa only [List.append_assoc] using h
noncomputable def posAt:ℕ→List Ev→List ℕ
  | 0,E => List.ofFn fun k ↦ (Whir.qPos Whir.mid0.L (lastS E (Whir.mid0.L.kq + 2)) k:ℕ)
  | 1,E => List.ofFn fun k ↦ (Whir.qPos Whir.mid1.L (lastS E (Whir.mid1.L.kq + 2)) k:ℕ)
  | _,E => List.ofFn fun k ↦ (Whir.fPos Whir.finD.Fv (lastS E (4 + 1)) k:ℕ)
noncomputable def FDep (E:List Ev):ℕ × List ℕ:=(qcount E,posAt (qcount E) E)
theorem qn_whirP (w:Whir.WtE.Wt (0 + 5)) (σ:E2):QN FDep (Whir.ladP Whir.chalE2 Whir.ladD w σ) []:=by
  refine qn_mid Whir.mid0 _ FDep [] (fun l hl ↦ ?_) (fun l1 w1 σ1 h1 ↦ ?_) w σ
  · simp only [FDep,List.nil_append,hl]
    rfl
  refine qn_mid Whir.mid1 _ FDep _ (fun l hl ↦ ?_) (fun l2 w2 σ2 h2 ↦ ?_) w1 σ1
  · simp only [FDep,List.nil_append,qcount_append,h1,hl]
    rfl
  refine qn_finD FDep _ (fun l hl ↦ ?_) w2 σ2
  simp only [FDep,List.nil_append,qcount_append,h1,h2,hl]
  rfl
theorem qAgree_whirP (cl:(List E2→E2) × E2) {vo:List V.Val} (h:RowsF FDep [] vo) :
    QAgree (Whir.whirP cl) vo :=
  qAgree_of_qn FDep _ vo [] (qn_whirP _ _) h
end Lvm6.Node
end
