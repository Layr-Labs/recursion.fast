import ProjectedOrigin
import ProjectedTerminalBank
import ProjectedTerminalStamp
import ProjectedTerminalMeter

-- ProjectedTerminalLabel.lean
section
namespace Lvm6.ProjectedTerminalLabel
open RecursionFast ProjectedTranscript ProjectedOrigin ProjectedLedger
open ProjectedPending ProjectedParser
open Lvm.FS (Bytes)
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
variable {L P:Log} {q:ByteArray} {i:Fin L.length} {e:ProjectedParser.Event}
  {pub:Public} {d f:Digest} {t:Ticket} {n:ℕ}
theorem prev_index (hb : ¬Bad L) (he:(q,previous L[i.val].1)∈L) :
    ∃ j:Fin L.length,j < i∧L[j.val]=(q,previous L[i.val].1):=by
  obtain ⟨j,hj,hq⟩:=List.getElem_of_mem he
  refine ⟨⟨j,hj⟩,earlier hb i.isLt hj ?_,hq⟩
  rw [hq]
  exact mem_base _ (previous_mem _)
theorem prev_mem (hb : ¬Bad L) (he:(q,previous L[i.val].1)∈L) :
    (q,previous L[i.val].1)∈L.take i.val:=by
  obtain ⟨j,hj,hq⟩:=prev_index hb he
  have h:j.val < (L.take i.val).length:=by
    rw [List.length_take,Nat.min_eq_left i.isLt.le]
    exact hj
  exact List.mem_iff_getElem.mpr ⟨_,h,by rw [List.getElem_take,hq]⟩
theorem before (hb : ¬Bad L) {r:Origin} (h:Anchor L r n d)
    (he:previous L[i.val].1=d):Anchor (L.take i.val) r n d:=by
  induction h generalizing i with
  | start h =>
    rw [← he] at h ⊢
    exact .start (prev_mem hb h)
  | @nonce k a t x p h hf =>
    rw [← he] at h ⊢
    obtain ⟨j,hj,hk⟩:=prev_index hb h
    refine .nonce (prev:=x) (p:=p) (prev_mem hb h) ?_
    obtain ⟨hp,lo,hi,s,c,hc,rfl,hs⟩:=hf
    refine ⟨hp,lo,hi,s,c,hc,rfl,?_⟩
    have hd:previous L[j.val].1=s:=by rw [hk]; exact previous_coin ..
    rw [← hd] at hs ⊢
    have hsub:L.take j.val <+: L.take i.val :=
      by
        have hu:=List.take_prefix j.val (L.take i.val)
        rwa [List.take_take,Nat.min_eq_left (show j.val≤ i.val from hj.le)] at hu
    exact hsub.subset (prev_mem hb hs)
  | @next r n k a old h hq ih =>
    rw [← he] at h ⊢
    obtain ⟨j,hj,hk⟩:=prev_index hb h
    have h':=ih (i:=j) (by rw [hk])
    have hsub:L.take j.val <+: L.take i.val:=by
        have hu:=List.take_prefix j.val (L.take i.val)
        rwa [List.take_take,Nat.min_eq_left (show j.val≤ i.val from hj.le)] at hu
    exact .next (h'.mono (fun _ hm => hsub.subset hm)) (prev_mem hb h) hq
theorem coin_anchor (h:Valid L pub d t e) (hp:e.payload.length < 2^64) :
    Anchor L (.nonce t) 0 e.draw :=
  .nonce (prev:=d) (p:=e.payload) h.nonce
    ⟨hp,pub.lo,pub.hi,e.seed,e.nonce,h.small,rfl,h.seed⟩
theorem final_fixed {ts:List Ticket} {es:List ProjectedParser.Event}
    (h:Fixed L pub d ts es f) (he:ts.getLast? = some t) :
    Anchor L (.nonce t) 0 f:=by
  induction ts generalizing d es with
  | nil => contradiction
  | cons x xs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨hv,hl,hf⟩:=h
      cases xs with
      | nil =>
        have hxt:x=t:=Option.some.inj he
        subst t
        cases es with
        | cons => contradiction
        | nil =>
          change e.draw=f at hf
          subst f
          exact coin_anchor hv (by rw [hl]; cases x <;> decide)
      | cons => exact ih hf he
def Labels (L:Log) (t:Ticket) (n:ℕ) (is:List (Fin L.length)):Prop :=
  ∀ j g,is[j]? = some g→terminal (L.take g.val) L[g.val].1 t (n+j)
theorem trace_labels {ps:List Bytes} {is:List (Fin L.length)} (hb : ¬Bad L)
    (ha:Anchor L (.nonce t) n d) (h:rustTrace L d ps is f)
    (hl : ∀ p∈ps,32+p.length∈terminalLengths ++ continuationLengths) :
    Labels L t n is:=by
  induction ps generalizing is d n with
  | nil =>
    cases is with
    | nil => simp [Labels]
    | cons => contradiction
  | cons p ps ih =>
    cases is with
    | nil => contradiction
    | cons i is =>
      obtain ⟨hi,ht⟩:=h
      have hs:select L[i.val].1 = .chain:=chain_select (by
        rw [hi,rust_size]
        exact hl p (by simp))
      have hd:previous L[i.val].1=d:=by
        rw [hi] at hs ⊢
        exact previous_rust _ hs
      intro j g hg
      cases j with
      | zero =>
        have he:i=g:=Option.some.inj hg
        subst g
        exact ⟨hs,hd.symm ▸ before hb ha hd⟩
      | succ j =>
        have hh:Anchor L (.nonce t) (n+1) L[i.val].2 :=
          .next (hd.symm ▸ ha) (List.getElem_mem _) hs
        rw [show n+j.succ=n+1+j by omega]
        exact ih hh ht (fun p hp => hl p (List.mem_cons_of_mem _ hp)) j g hg
theorem Labels.fresh {is:List (Fin L.length)} {j:ℕ}
    (h:Labels L t n is) (ht:t = .middleB3∨t = .middleCarry)
    (hi:is[j]? = some i) (hq:32 < L[i.val].1.size) :
    ProjectedTerminalBank.allowed (L.take i.val) L[i.val].1 :=
  ⟨hq,t,n+j,ht,h _ _ hi⟩
variable {prev:Digest} {o:Opening} {packet:ByteArray}
theorem header_labels {r:CompactB.Reader} {is:List (Fin L.length)}
    (hb : ¬Bad L)
    (h₀:Fixed L pub o.core.first.carry.draw middleTickets o.core.middle d)
    (hs:SampleLog L d r o.core.samples)
    (ht:rustTrace L d (terminalPayloads o.core.samples.root o.core.samples.values)
      is o.core.samples.binding):Labels L .middleB3 0 is:=by
  exact trace_labels hb (final_fixed h₀ rfl) ht (by
    intro p hmem
    apply List.mem_append_left
    rw [← terminal_sizes o.core.samples.root hs.size]
    exact List.mem_map_of_mem hmem)
theorem suffix_labels {is:List (Fin L.length)} (hb : ¬Bad L)
    (h:ParsedLog L pub prev packet o) (hp:o.core.second.carry.payload.length < 2^64)
    (ht:rustTrace L o.core.second.carry.draw (tailPayloads o.core.suffix) is f) :
    Labels L .middleCarry 0 is:=by
  obtain ⟨_,_,_,_,ho⟩:=h.core.stage
  exact trace_labels hb (coin_anchor ho.last hp) ht (by
    intro p hmem
    apply List.mem_append_right
    rw [← tail_lengths o.core.suffix]
    exact List.mem_map_of_mem hmem)
end Lvm6.ProjectedTerminalLabel
end

-- ProjectedTerminalClaims.lean
section
namespace Lvm6.ProjectedTerminalClaims
open RecursionFast
open Lvm.FS (Scheme)
open LeanVM.Parameters
open LeanVM.Protocol.Compile (Ev VerifierProgram EndsMove)
open Lvm6.Whir Lvm6.Params17BS Lvm6.ProjectedTerminalSnap Lvm6.ProjectedTerminalSpec
open ProjectedTranscript ProjectedTerminalReceipt ProjectedTerminalIssue ProjectedPending
open ProjectedTerminalBank
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
variable {S:Scheme} {P L M T:Log} {q:ByteArray} {f:Plan S}
  {R:Label S P} {G:Group} {t:Cursor} {d a:Digest}
def Assigned (f:Plan S) (L:Log) (q:ByteArray) (R:Label S P) (G:Group) :=
  ∃ z,f P q=some z∧z.label=R ∧
    ∀ v,ProjectedSetup.agrees (earlierKeys P) L v→z.choose v=some G
theorem paid (ha:allowed P q) (he:Assigned f L q R G)
    (hl:L=P ++ (q,d)::T) (hb:bank f L < 1) (hv:valid L)
    (ho:R.ok L) (hs:G.start (R.θ P) P) :
    G.price (R.θ L) (G.scan R d L) < 1:=by
  subst L
  obtain ⟨z,hz,hr,hg⟩:=he
  obtain ⟨v,hv',ht⟩:=witness ha hz hb hv
  simpa only [Receipt.term,hg v hv',hr,Group.cost,ho,hs,and_self,ite_true] using ht
theorem wait (hl:P.length < M.length) (h:G.scan R d M=t)
    (hn:rustKey t.anchor []∉T.map Prod.fst) :
    G.scan R d (M ++ T)=t:=by
  induction T using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton T e ih =>
    obtain ⟨k,c⟩:=e
    simp only [List.map_append,List.map_singleton,List.mem_append,List.mem_singleton,
      not_or] at hn
    rw [← List.append_assoc,G.scan_step R d (by simp; omega),ih hn.1,Group.next]
    exact ite_eq_right (fun hd => hn.2 hd.1.symm)
theorem stopped (hl:P.length < M.length) (h:G.scan R d M=t)
    (he : ¬ ∃ k,G.p.after t.l=some (.sample k)) :
    G.scan R d (M ++ T)=t:=by
  induction T using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton T e ih =>
    obtain ⟨k,c⟩:=e
    rw [← List.append_assoc,G.scan_step R d (by simp; omega),ih,Group.next]
    exact ite_eq_right (fun hd => he hd.2.1)
theorem resume (hl:P.length < M.length) (h:G.scan R d M=t)
    (hh:((M ++ T ++ [(rustKey t.anchor [],a)]).map Prod.fst).Nodup)
    (he:G.eligible (R.θ (M ++ T)) (M ++ T) t) :
    G.scan R d (M ++ T ++ [(rustKey t.anchor [],a)])=push t (G.snap (M ++ T)) a:=by
  rw [List.map_append,List.nodup_append] at hh
  have hn:rustKey t.anchor []∉T.map Prod.fst:=by
    intro hm
    exact hh.2.2 _ (by rw [List.map_append]; exact List.mem_append_right _ hm)
      (rustKey t.anchor []) (by simp) rfl
  rw [G.scan_step R d (by simp; omega),wait hl h hn,Group.next,ite_eq_left ⟨rfl,he⟩]
def Active (f:Plan S) (L M:Log) (G:Group) (Θ:Log→Amb) (t:Cursor):Prop :=
  ∃ (P:Log) (q:ByteArray) (d:Digest) (R:Label S P) (T:Log),
    allowed P q∧Assigned f L q R G∧L=P ++ (q,d)::T ∧
    R.ok L∧G.start (R.θ P) P∧R.θ=Θ∧P.length < M.length ∧
    G.scan R d M=t
theorem activate {i:Fin L.length} (ha:allowed (L.take i.val) L[i.val].1)
    {R:Label S (L.take i.val)} (he:Assigned f L L[i.val].1 R G)
    (ho:R.ok L) (hs:G.start (R.θ (L.take i.val)) (L.take i.val)) :
    Active f L (L.take (i.val+1)) G R.θ (G.first (L.take i.val) L[i.val].2):=by
  refine ⟨_,_,L[i.val].2,R,L.drop (i.val+1),ha,he,?_,ho,hs,rfl,?_,?_⟩
  · rw [Prod.mk.eta,← List.drop_eq_getElem_cons i.isLt,List.take_append_drop]
  · have:=i.isLt
    rw [List.length_take,List.length_take]
    omega
  · rw [List.take_add_one,List.getElem?_eq_getElem i.isLt]
    exact Group.scan_initial G R L[i.val].2 L[i.val].1
theorem get_bound {Θ:Log→Amb} (h:Active f L M G Θ t) (hb:bank f L < 1) (hv:valid L)
    (hm:M <+: L) (he : ¬ ∃ k,G.p.after t.l=some (.sample k)) :
    G.price (Θ L) t < 1:=by
  obtain ⟨P,q,d,R,T,ha,hh,hl,ho,hs,rfl,hle,ht⟩:=h
  have hp:=paid ha hh hl hb hv ho hs
  obtain ⟨B,hB⟩:=hm
  have hu:G.scan R d L=t:=by rw [← hB]; exact stopped hle ht he
  rwa [hu] at hp
theorem step {Θ:Log→Amb} {i:Fin L.length} (h:Active f L M G Θ t)
    (hc : ¬Bad L) (hm:M <+: L.take i.val)
    (hx:L[i.val].1=rustKey t.anchor [])
    (he:G.eligible (Θ (L.take i.val)) (L.take i.val) t) :
    Active f L (L.take (i.val+1)) G Θ (push t (G.snap (L.take i.val)) L[i.val].2):=by
  obtain ⟨P,q,d,R,T,ha,hh,hl,ho,hs,hθ,hle,ht⟩:=h
  refine ⟨P,q,d,R,T,ha,hh,hl,ho,hs,hθ,?_,?_⟩
  · have hm':=hm.length_le
    have:=i.isLt
    simp only [List.length_take] at hm' ⊢
    omega
  have hn:(L.map Prod.fst).Nodup:=by by_contra h; exact hc (.inl h)
  have hh':((L.take (i.val+1)).map Prod.fst).Nodup:=by
    rw [List.map_take]
    exact hn.take
  have hy:G.eligible (R.θ (L.take i.val)) (L.take i.val) t:=by rwa [hθ]
  have heq:L.take (i.val+1)=L.take i.val ++ [(rustKey t.anchor [],L[i.val].2)]:=by
    rw [List.take_add_one,List.getElem?_eq_getElem i.isLt,← hx,Prod.mk.eta]
    rfl
  rw [heq] at hh' ⊢
  obtain ⟨T',hT'⟩:=hm
  rw [← hT'] at hy hh' ⊢
  exact resume hle ht hh' hy
end
end Lvm6.ProjectedTerminalClaims
end

-- ProjectedTerminalGroups.lean
section
namespace Lvm6.ProjectedTerminalGroups
open RecursionFast
open Lvm.FS (Scheme Bytes chalOf)
open LeanVM.Parameters
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile (Ev VerifierProgram EndsMove)
open Lvm6.Whir Lvm6.Params17BS Lvm6.ProjectedTerminalSnap Lvm6.ProjectedTerminalSpec
open ProjectedTranscript ProjectedTerminalReceipt ProjectedTerminalIssue
open ProjectedTerminalBank ProjectedTerminalClaims
open scoped NNReal ENNReal Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
variable {S:Scheme} {L:Log} {f:Plan S} {Θ:Log→Amb}
variable {α:Type} {p:VerifierProgram α} {Pre:List Ev→Prop}
  {Post:α→List Ev→Prop} (A:ASpecFam p Pre Post εIB_enn)
  (h₀:List Ev)
def record (l:List Ev) (snap:Log→Snap):Group :=
  ⟨α,p,Pre,Post,A,h₀,l,snap⟩
def Issued (f:Plan S) (L:Log) (Θ:Log→Amb) (i:Fin L.length)
    (l:List Ev) (snap:Log→Snap):Prop :=
  allowed (L.take i.val) L[i.val].1 ∧ ∃ R:Label S (L.take i.val),
    Assigned f L L[i.val].1 R (record A h₀ l snap)∧R.ok L∧R.θ=Θ
inductive State (f:Plan S) (L:Log) (Θ:Log→Amb):List Ev→Digest→Prop
  | init (d) (h:Pre h₀):State f L Θ [] d
  | ready {l d} (hn:l≠[]) (he:EndsMove l) (ht:trail l=[])
      (hd:(A.S (Θ L)).D h₀ l []):State f L Θ l d
  | live {l d} (i:Fin L.length) (hd:L[i.val].2=d) (hne : ¬ EndsMove l) (b:List Ev)
      (ht:Active f L (L.take (i.val+1)) (record A h₀ b (fun _ => blank)) Θ
        ⟨l,trail l,d⟩):State f L Θ l d
variable {A h₀} {l:List Ev} {d:Digest}
theorem State.at_move {u:VerifierProgram α} (h:State A h₀ f L Θ l d)
    (hb:bank f L < 1) (hv:valid L) (hq : ∀ e∈l,quiet e)
    (ha:p.after l=some u) (hm:u.IsMove):(A.S (Θ L)).D h₀ l (trail l):=by
  cases h with
  | init _ h => exact (A.S _).start_D _ _ h
  | ready _ _ ht hd => rwa [ht]
  | live i hd _ b ht =>
    have hlt:potential A (Θ L) h₀ l (trail l) < 1:=by
      refine get_bound ht hb hv (List.take_prefix ..) ?_
      change ¬ ∃ k,p.after l=some (.sample k)
      rintro ⟨k,hk⟩
      rw [ha] at hk
      cases hk
      exact hm
    by_contra hn
    have hge:=(A.S _).moveEnd (quiet_reach _ h₀ hq ha) ha hm hn
    exact (ne_of_lt hlt) (by rw [potential,le_antisymm ((A.S _).le_one ..) hge,
      ENNReal.toNNReal_one])
theorem State.read {k} (h:State A h₀ f L Θ l d) (hb:bank f L < 1) (hv:valid L)
    (hq : ∀ e∈l,quiet e) (ha:p.after l=some (.read k)) (x:E) :
    State A h₀ f L Θ (l ++ [.read x]) d :=
  .ready (by simp) (by simp [EndsMove]) (by simp [trail])
    ((A.S _).read x (quiet_reach _ h₀ hq ha) ha (h.at_move hb hv hq ha trivial))
theorem State.commit {k ht w} {W:Compile.Word} (h:State A h₀ f L Θ l d)
    (hb:bank f L < 1) (hv:valid L) (hq : ∀ e∈l,quiet e)
    (ha:p.after l=some (.commit ht w k)) (hw:Compile.WellShaped w W) :
    State A h₀ f L Θ (l ++ [.commit ht w W]) d :=
  .ready (by simp) (by simp [EndsMove]) (by simp [trail])
    ((A.S _).commit W (quiet_reach _ h₀ hq ha) ha hw (h.at_move hb hv hq ha trivial))
theorem State.begin_draw {k} {i:Fin L.length} {snap:Log→Snap}
    (h:State A h₀ f L Θ l d) (he:EndsMove l)
    (hi:Issued A h₀ f L Θ i l snap)
    (hq : ∀ e∈l,quiet e) (ha:p.after l=some (.sample k))
    (hs:SnapOKθ (Θ (L.take i.val)) (h₀ ++ l) (snap (L.take i.val))) :
    Active f L (L.take (i.val+1)) (record A h₀ l snap) Θ
      ⟨l ++ [.sample (chalOf L[i.val].2)],[snap (L.take i.val)],L[i.val].2⟩:=by
  obtain ⟨hl,R,hA,ho,rfl⟩:=hi
  have hne:l≠[]:=by intro hl'; rw [hl'] at he; exact he
  have hm:(A.S (R.θ L)).D h₀ l (trail l):=by
    cases h with
    | init _ _ => exact False.elim (hne rfl)
    | ready _ _ ht hd => rwa [ht]
    | live i hd hn b ht => exact False.elim (hn he)
  have ht:trail l=[]:=by
    cases h with
    | init _ _ => rfl
    | ready _ _ ht _ => exact ht
    | live i hd hn b ht => exact False.elim (hn he)
  have hr:=quiet_reach (R.θ (L.take i.val)) h₀ hq ha
  rw [ht] at hr hm
  rw [A.D_eq (R.θ L) (R.θ (L.take i.val))] at hm
  exact activate hl hA ho ⟨⟨⟨_,ha⟩,hr,hs⟩,hne,he,hm⟩
theorem cont_order {i j:Fin L.length} (hb : ¬Bad L) (hd:L[i.val].2=d)
    (hk:L[j.val].1=rustKey d []) :
    L.take (i.val + 1) <+: L.take j.val:=by
  have hprev:previous L[j.val].1=d:=by
    rw [hk,previous_rust d (rust_roles d (by simp))]
  have hlt:i.val < j.val :=
    earlier hb j.isLt i.isLt (mem_base _ (by rw [hd,← hprev]; exact previous_mem _))
  have h:=List.take_prefix (i.val+1) (L.take j.val)
  rwa [List.take_take,Nat.min_eq_left hlt] at h
theorem State.draw {k} {i:Fin L.length}
    (h:State A h₀ f L Θ l d) (hb : ¬Bad L) (hn:l≠[])
    (hi:EndsMove l→Issued A h₀ f L Θ i l (fun _ => blank))
    (hx : ¬EndsMove l→ L[i.val].1=rustKey d [])
    (hq : ∀ e∈l,quiet e) (ha:p.after l=some (.sample k)) :
    State A h₀ f L Θ (l ++ [.sample (chalOf L[i.val].2)]) L[i.val].2:=by
  have hne : ¬ EndsMove (l ++ [.sample (chalOf L[i.val].2)]):=by simp [EndsMove]
  by_cases hL:EndsMove l
  · have hz:=h.begin_draw hL (hi hL) hq ha (blank_ok _ _)
    have ht:trail l=[]:=by
      cases h with
      | init _ _ => rfl
      | ready _ _ ht _ => exact ht
      | live _ _ hm _ _ => exact False.elim (hm hL)
    refine .live i rfl hne l ?_
    have htrail (c:E):trail (l ++ [.sample c])=trail l ++ [blank]:=by
      simp [trail]
    rw [htrail,ht]
    exact hz
  · cases h with
    | init _ _ => exact False.elim (hn rfl)
    | ready _ he _ _ => exact False.elim (hL he)
    | live j hd _ b ht =>
      have he:(record A h₀ b (fun _ => blank)).eligible (Θ (L.take i.val)) (L.take i.val)
          ⟨l,trail l,d⟩ :=
        ⟨⟨_,ha⟩,quiet_reach _ h₀ hq ha,blank_ok _ _⟩
      have hu:=ProjectedTerminalClaims.step ht hb (cont_order hb hd (hx hL)) (hx hL) he
      refine .live i rfl hne b ?_
      have htrail (c:E):trail (l ++ [.sample c])=trail l ++ [blank]:=by
        simp [trail]
      rw [htrail]
      exact hu
theorem State.finish {x:α} (h:State A h₀ f L Θ l d)
    (hb:bank f L < 1) (hv:valid L) (hq : ∀ e∈l,quiet e)
    (ha:p.after l=some (.ret x)):Post x (h₀ ++ l):=by
  have hr:=quiet_reach (Θ L) h₀ hq ha
  apply (A.S _).post hr ha
  cases h with
  | init _ h => exact (A.S _).start_D _ _ h
  | ready _ _ ht hd => rwa [ht]
  | live i hd _ b ht =>
    have hlt:potential A (Θ L) h₀ l (trail l) < 1:=by
      refine get_bound ht hb hv (List.take_prefix ..) ?_
      change ¬ ∃ k,p.after l=some (.sample k)
      simp [ha]
    by_contra hn
    have hge:=(A.S _).retEnd hr ha hn
    exact (ne_of_lt hlt) (by rw [potential,le_antisymm ((A.S _).le_one ..) hge,
      ENNReal.toNNReal_one])
end
end Lvm6.ProjectedTerminalGroups
end

-- ProjectedTerminalTrace.lean
section
namespace Lvm6.ProjectedTerminalTrace
open RecursionFast
open Lvm.FS (Scheme Bytes chalOf)
open Lvm.Replay (bl)
open LeanVM.Parameters
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile (Ev VerifierProgram EndsMove)
open Lvm6.Whir Lvm6.Params17BS Lvm6.ProjectedTerminalSnap Lvm6.ProjectedTerminalSpec
open ProjectedTranscript ProjectedTerminalReceipt ProjectedTerminalIssue
open ProjectedTerminalBank ProjectedTerminalClaims ProjectedTerminalGroups
open ProjectedTerminalWire Lvm6.V
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def good:NV→Prop
  | .rd _ w => 0 < w∧w < 32
  | .cap h w => h=22∧w=32
  | .draw _ => True
  | .rows .. => False
def render (W:CommittedWord):Spans→List Digest→Bytes→List Ev
  | [],_,_ => []
  | none::_,[],_ => []
  | none::ss,a::ds,bs => .sample (chalOf a) :: render W ss ds bs
  | some (_,w)::ss,ds,bs =>
    (if w=32 then .commit 22 32 W else .read (Lvm.FS.eOfBytes (bs.take w))) ::
      render W ss ds (bs.drop w)
def Matches (W:CommittedWord) (all ss:Spans) (past:List Digest)
    (txt:Bytes) (l:List Ev):Prop :=
  ∀ ds bs,render W all (past ++ ds) (txt ++ bs)=l ++ render W ss ds bs
variable {W:CommittedWord} {all ss:Spans} {past:List Digest} {txt:Bytes}
  {l:List Ev} {d:Digest} {o w:ℕ}
theorem Matches.rd (h:Matches W all (some (o,w)::ss) past txt l)
    {b:Bytes} (hl:b.length=w) (hw:w < 32) :
    Matches W all ss past (txt ++ b) (l ++ [.read (Lvm.FS.eOfBytes b)]):=by
  intro ds bs
  rw [List.append_assoc,h,render,ite_eq_right (ne_of_lt hw),
    List.take_left' hl,List.drop_left' hl,List.append_assoc,List.singleton_append]
theorem Matches.cap (h:Matches W all (some (o,32)::ss) past txt l)
    {b:Bytes} (hl:b.length=32) :
    Matches W all ss past (txt ++ b) (l ++ [.commit 22 32 W]):=by
  intro ds bs
  rw [List.append_assoc,h,render,ite_eq_left rfl,List.drop_left' hl,
    List.append_assoc,List.singleton_append]
theorem Matches.draw (h:Matches W all (none::ss) past txt l) (d:Digest) :
    Matches W all ss (past ++ [d]) txt (l ++ [.sample (chalOf d)]):=by
  intro ds bs
  rw [List.append_assoc,List.singleton_append,h,render,List.append_assoc,List.singleton_append]
theorem Matches.now (h:Matches W all (none::ss) past txt l) :
    render W all past txt=l:=by simpa only [List.append_nil,render] using h [] []
theorem Matches.begin (W:CommittedWord) (all:Spans) :
    Matches W all all [] [] []:=by intro ds bs; simp
variable {L:Log} {ps us:List Bytes} {is js:List (Fin L.length)}
  {init last:Digest}
theorem extend (h:rustTrace L init ps is d) {i:Fin L.length} {b:Bytes}
    (he:L[i.val].1=rustKey d b):rustTrace L init (ps ++ [b]) (is ++ [i]) L[i.val].2:=by
  induction ps generalizing is init with
  | nil =>
    cases is with
    | nil => change init=d at h; subst init; exact ⟨he,rfl⟩
    | cons => exact False.elim h
  | cons p ps ih =>
    cases is with
    | nil => exact False.elim h
    | cons j js => exact ⟨h.1,ih h.2⟩
def Frame (L:Log) (i:Fin L.length) (init:Digest) (payloads:List Bytes)
    (W:CommittedWord) (shape:Spans) (n:ℕ) (l:List Ev):Prop :=
  ∃ (ps:List Bytes) (b:Bytes) (us:List Bytes) (is:List (Fin L.length)) (d:Digest),
    payloads=ps ++ b::us∧ps.length=n∧rustTrace L init ps is d ∧
    L[i.val].1=rustKey d b ∧
    render W shape (ProjectedParser.answers L is) ((ps.flatten ++ b).drop 8)=l
variable {S:Scheme} {f:Plan S} {Θ:Log→Amb}
  {α:Type} {p:VerifierProgram α} {Pre:List Ev→Prop} {Post:α→List Ev→Prop}
  (A:ASpecFam p Pre Post εIB_enn) (h₀:List Ev)
structure Context (L:Log) where
  init:Digest
  last:Digest
  W:CommittedWord
  π:ByteArray
  suffix:Bytes
  payloads:List Bytes
  indices:List (Fin L.length)
  shape:Spans
  limit:ℕ
structure Progress (f:Plan S) (Θ:Log→Amb) (C:Context L)
    (tr:List NV) (ss:Spans) (ds:List Digest) (l:List Ev) (d:Digest)
    (off:ℕ) (b:Bytes) (ps us:List Bytes) (is js:List (Fin L.length)):Prop where
  state:State A h₀ f L Θ l d
  pieces:C.payloads=ps ++ us
  path:C.indices=is ++ js
  prior:rustTrace L C.init ps is d
  future:rustTrace L d us js C.last
  draws:tr.filterMap draw? ++ ds=ProjectedParser.answers L js
  lengths:fits (tr.filterMap span? ++ ss) off b.length (us.map fun p => 32+p.length)=true
  bytes:b ++ (bl C.π).drop off=us.flatten ++ C.suffix
  mode:l≠[]→(EndsMove l↔b≠[])
  first:l=[] → ∀ a tr',tr ≠ .draw a :: tr'
  shape:Matches C.W C.shape (tr.filterMap span? ++ ss) (ProjectedParser.answers L is)
    ((ps.flatten ++ b).drop 8) l
  separator:8≤(ps.flatten ++ b).length
  left:ps.length + (tr.filterMap draw?).length=C.limit
variable {A h₀} {C:Context L} {tr:List NV} {ds:List Digest}
  {off:ℕ} {b:Bytes}
theorem clear_move {i:Fin L.length} {u:Bytes} {us:List Bytes}
    (hp:C.payloads=ps ++ u::us) (hR:rustTrace L C.init ps is d)
    (hq:L[i.val].1=rustKey d u)
    (hc:Matches C.W C.shape (none::ss) (ProjectedParser.answers L is)
      ((ps.flatten ++ u).drop 8) l) :
    Frame L i C.init C.payloads C.W C.shape ps.length l :=
  ⟨ps,u,us,is,d,hp,rfl,hR,hq,hc.now⟩
theorem front {b p:Bytes} {π:ByteArray} {us:List Bytes} {suffix:Bytes}
    (hh:b ++ (bl π).drop off=(p::us).flatten ++ suffix)
    (hw:b.length+w+32≤32+p.length) :
    let a:=((bl π).drop off).take w
    a.length=w∧b ++ a ++ (bl π).drop (off+w)=(p::us).flatten ++ suffix:=by
  have hlen:=congrArg List.length hh
  simp only [List.flatten_cons,List.length_append] at hlen
  refine ⟨by rw [List.length_take,Nat.min_eq_left (by omega)],?_⟩
  rw [List.append_assoc,← List.drop_drop,List.take_append_drop,hh]
theorem after_head {q:VerifierProgram α} {tail:List Ev} {e:Ev}
    (ha:p.after (l ++ e::tail)=some q) :
    ∃ v,p.after l=some v∧v.after [e]≠none:=by
  rw [VerifierProgram.after_append] at ha
  cases hl:p.after l with
  | none => simp [hl] at ha
  | some v =>
    refine ⟨v,rfl,?_⟩
    rw [hl,Option.bind_some,← List.singleton_append,VerifierProgram.after_append] at ha
    intro hn
    rw [hn] at ha
    contradiction
theorem after_push {q:VerifierProgram α} {tr:List NV} {e:NV}
    (ha:p.after (l ++ events W C.π (e::tr))=some q) :
    p.after ((l ++ [event W (e.val C.π)]) ++ events W C.π tr)=some q:=by
  rw [List.append_assoc,List.singleton_append]
  exact ha
theorem Progress.feed {e:NV} {x:Ev}
    (h:Progress A h₀ f Θ C (e::tr) ss ds l d off b ps us is js)
    (he:span? e=some (some (o,w))) (hn:draw? e=none) (hw:0 < w)
    (hm:EndsMove (l ++ [x])) (hx:State A h₀ f L Θ (l ++ [x]) d)
    (step : ∀ {all:Spans} {past:List Digest} {txt:Bytes} {a:Bytes},
      Matches C.W C.shape (some (o,w)::all) past txt l→a.length=w →
        a=((bl C.π).drop o).take w →
        Matches C.W C.shape all past (txt ++ a) (l ++ [x])) :
    Progress A h₀ f Θ C tr ss ds (l ++ [x]) d (o+w)
      (b ++ ((bl C.π).drop o).take w) ps us is js:=by
  have hs:=h.lengths
  have hh:=h.shape
  have hl:=h.left
  have hd:=h.draws
  simp only [List.filterMap_cons,he,List.cons_append] at hs hh
  simp only [List.filterMap_cons,hn] at hd hl
  cases us with
  | nil => simp [fits] at hs
  | cons u us =>
    simp only [List.map_cons,fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_iff] at hs
    obtain ⟨⟨rfl,hu⟩,hs⟩:=hs
    obtain ⟨ha,ht⟩:=front h.bytes hu
    refine ⟨hx,h.pieces,h.path,h.prior,h.future,hd,?_,ht,?_,?_,?_,?_,hl⟩
    · rw [List.length_append,ha]
      exact hs
    · intro _
      simp [hm,List.ne_nil_of_length_pos (ha.symm ▸ hw)]
    · simp
    · rw [← List.append_assoc,List.drop_append_of_le_length h.separator]
      exact step hh ha rfl
    · rw [← List.append_assoc,List.length_append]
      exact h.separator.trans (Nat.le_add_right ..)
theorem Progress.read {q:VerifierProgram α}
    (h:Progress A h₀ f Θ C (.rd o w::tr) ss ds l d off b ps us is js)
    (hb:bank f L < 1) (hv:valid L)
    (ha:p.after (l ++ events C.W C.π (.rd o w::tr))=some q)
    (hq : ∀ e∈l,quiet e) (hw:0 < w∧w < 32) :
    Progress A h₀ f Θ C tr ss ds
      (l ++ [event C.W ((NV.rd o w).val C.π)]) d (o+w)
      (b ++ ((bl C.π).drop o).take w) ps us is js:=by
  change p.after (l ++ .read _ :: events C.W C.π tr)=_ at ha
  obtain ⟨v,ha,hv'⟩:=after_head ha
  cases v <;> try exact False.elim (hv' rfl)
  exact h.feed (o:=o) (w:=w) rfl rfl hw.1 (by simp [EndsMove,NV.val,event])
    (h.state.read hb hv hq ha _) (fun ht hl he => by rw [he] at hl ⊢; exact ht.rd hl hw.2)
theorem Progress.cap {q:VerifierProgram α}
    (h:Progress A h₀ f Θ C (.cap 22 32::tr) ss ds l d off b ps us is js)
    (hb:bank f L < 1) (hv:valid L)
    (ha:p.after (l ++ events C.W C.π (.cap 22 32::tr))=some q)
    (hq : ∀ e∈l,quiet e) (hw:Compile.WellShaped 32 C.W) :
    Progress A h₀ f Θ C tr ss ds
      (l ++ [event C.W ((NV.cap 22 32).val C.π)]) d 32
      (b ++ ((bl C.π).drop 0).take 32) ps us is js:=by
  change p.after (l ++ .commit 22 32 C.W :: events C.W C.π tr)=_ at ha
  obtain ⟨v,ha,hv'⟩:=after_head ha
  cases v <;> try exact False.elim (hv' rfl)
  simp only [VerifierProgram.after] at hv'
  split at hv'
  · rename_i hz
    obtain ⟨rfl,rfl⟩:=hz
    exact h.feed (o:=0) (w:=32) rfl rfl (by decide) (by simp [EndsMove,NV.val,event])
      (h.state.commit hb hv hq ha hw) (fun ht hl _ => ht.cap hl)
  · contradiction
def Scheduled (A:ASpecFam p Pre Post εIB_enn) (h₀:List Ev) (f:Plan S)
    (Θ:Log→Amb) (C:Context L):Prop :=
  ∀ i n l,n < C.limit→C.indices[n]? = some i →
    Frame L i C.init C.payloads C.W C.shape n l→32 < L[i.val].1.size →
      Issued A h₀ f L Θ i l (fun _ => blank)
theorem Progress.draw {q:VerifierProgram α} {a:Digest}
    (h:Progress A h₀ f Θ C (.draw a::tr) ss ds l d off b ps us is js)
    (hc : ¬Bad L) (hz:Scheduled A h₀ f Θ C)
    (ha:p.after (l ++ events C.W C.π (.draw a::tr))=some q)
    (hq : ∀ e∈l,quiet e) :
    ∃ ps' us' is' js',Progress A h₀ f Θ C tr ss ds
      (l ++ [.sample (chalOf a)]) a off [] ps' us' is' js':=by
  have hs:=h.lengths
  have hm:=h.shape
  have hl:=h.left
  have hd:=h.draws
  have hu:=h.future
  have he:=h.bytes
  simp only [List.filterMap_cons,span?,List.cons_append] at hs hm
  simp only [List.filterMap_cons,draw?,List.cons_append,List.length_cons] at hd hl
  cases us with
  | nil => simp [fits] at hs
  | cons u us =>
    cases js with
    | nil => exact False.elim hu
    | cons i js =>
      simp only [List.map_cons,fits,Bool.and_eq_true,beq_iff_eq] at hs
      rw [List.flatten_cons,List.append_assoc] at he
      obtain ⟨rfl,hb⟩:=List.append_inj he (by omega)
      simp only [ProjectedParser.answers,List.map_cons,List.cons.injEq] at hd
      obtain ⟨rfl,hd⟩:=hd
      have hi:C.indices[ps.length]? = some i:=by
        have hlen:=rustTrace_length h.prior
        rw [h.path,← hlen,List.getElem?_append_right (by simp),Nat.sub_self]
        rfl
      have hn:l≠[]:=fun hn => h.first hn _ _ rfl
      have hx : ¬ EndsMove l→ L[i.val].1=rustKey d []:=by
        intro hn'
        have he:=not_congr (h.mode hn)
        have ht:b=[]:=not_not.mp (he.mp hn')
        rw [hu.1,ht]
      have hI (he:EndsMove l):=hz i _ _ (by omega:ps.length < C.limit) hi
        (clear_move (C:=C) h.pieces h.prior hu.1 hm) (by
          rw [hu.1,rust_size]
          exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr ((h.mode hn).mp he)))
      change p.after (l ++ .sample (chalOf L[i.val].2) :: events C.W C.π tr)=_ at ha
      obtain ⟨v,ha,hv'⟩:=after_head ha
      cases v <;> try exact False.elim (hv' rfl)
      refine ⟨ps ++ [b],us,is ++ [i],js,
        h.state.draw hc hn hI hx hq ha,?_,?_,extend h.prior hu.1,hu.2,hd,
        hs.2,hb,?_,?_,?_,?_,?_⟩
      · rw [List.append_assoc,List.singleton_append,h.pieces]
      · rw [List.append_assoc,List.singleton_append,h.path]
      · simp [EndsMove]
      · simp
      · simp only [ProjectedParser.answers,List.map_append,List.map_singleton,List.flatten_append,
          List.flatten_singleton,List.append_nil]
        exact hm.draw _
      · simpa only [List.flatten_append,List.flatten_singleton,List.append_nil] using h.separator
      · simp only [List.length_append,List.length_singleton]
        omega
theorem Progress.finish {q:VerifierProgram α}
    (h:Progress A h₀ f Θ C tr ss ds l d off b ps us is js)
    (hc : ¬Bad L) (hz:Scheduled A h₀ f Θ C)
    (hb:bank f L < 1) (hv:valid L)
    (ha:p.after (l ++ events C.W C.π tr)=some q)
    (hq : ∀ e∈l ++ events C.W C.π tr,quiet e)
    (hg : ∀ e∈tr,good e) :
    ∃ d' off' b' ps' us' is' js',Progress A h₀ f Θ C [] ss ds
      (l ++ events C.W C.π tr) d' off' b' ps' us' is' js':=by
  induction tr generalizing l d off b ps us is js with
  | nil => exact ⟨d,off,b,ps,us,is,js,by simpa only [events,List.map_nil,List.append_nil]⟩
  | cons e tr ih =>
    have ha':=after_push (C:=C) (W:=C.W) (e:=e) (tr:=tr) ha
    have hl : ∀ u∈l,quiet u:=fun u hu => hq u (List.mem_append_left _ hu)
    have hq' : ∀ u∈(l ++ [event C.W (e.val C.π)]) ++ events C.W C.π tr,quiet u:=by
      rw [List.append_assoc,List.singleton_append]
      exact hq
    have hk:=hg e (List.mem_cons_self ..)
    have hg':=fun u hu => hg u (List.mem_cons_of_mem e hu)
    change ∃ d' off' b' ps' us' is' js',Progress A h₀ f Θ C [] ss ds
      (l ++ event C.W (e.val C.π) :: events C.W C.π tr) d' off' b' ps' us' is' js'
    rw [← List.singleton_append,← List.append_assoc]
    cases e with
    | rows => exact False.elim hk
    | rd o w => exact ih (h.read hb hv ha hl hk) ha' hq' hg'
    | cap ht w =>
      change ht=22∧w=32 at hk
      obtain ⟨rfl,rfl⟩:=hk
      have hw:Compile.WellShaped 32 C.W :=
        hq _ (List.mem_append_right _ (List.mem_cons_self ..))
      exact ih (h.cap hb hv ha hl hw) ha' hq' hg'
    | draw a =>
      obtain ⟨_,_,_,_,hd⟩:=h.draw hc hz ha hl
      exact ih hd ha' hq' hg'
theorem launch {q:VerifierProgram α}
    (domain:Bytes) (hd:domain.length=8)
    (hp:Pre h₀)
    (ht:rustTrace L C.init C.payloads C.indices C.last)
    (hr:tr.filterMap draw? ++ ds=ProjectedParser.answers L C.indices)
    (hl:fits (tr.filterMap span? ++ ss) off 8 (C.payloads.map fun p => 32+p.length)=true)
    (hm:domain ++ (bl C.π).drop off=C.payloads.flatten ++ C.suffix)
    (hn : ∀ a tr',tr ≠ .draw a :: tr')
    (hx:C.shape=tr.filterMap span? ++ ss)
    (hj:(tr.filterMap draw?).length=C.limit)
    (hc : ¬Bad L) (hz:Scheduled A h₀ f Θ C)
    (hb:bank f L < 1) (hv:valid L)
    (ha:p.after (events C.W C.π tr)=some q)
    (hq : ∀ e∈events C.W C.π tr,quiet e)
    (hg : ∀ e∈tr,good e) :
    ∃ d' off' b' ps' us' is' js',Progress A h₀ f Θ C [] ss ds
      (events C.W C.π tr) d' off' b' ps' us' is' js':=by
  have h:Progress A h₀ f Θ C tr ss ds [] C.init off domain
      [] C.payloads [] C.indices:=by
    refine ⟨.init _ hp,rfl,rfl,rfl,ht,hr,by rwa [hd],hm,fun h => False.elim (h rfl),
      fun _ => hn,?_,?_,?_⟩
    · simp only [hx,List.flatten_nil,List.nil_append,← hd,List.drop_length]
      exact Matches.begin _ _
    · simp [hd]
    · simp [hj]
  exact h.finish hc hz hb hv ha hq hg
end
end Lvm6.ProjectedTerminalTrace
end
