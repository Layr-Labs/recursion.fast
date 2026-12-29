import ProjectedParser
namespace Lvm6.ProjectedParser
open RecursionFast ProjectedTranscript ProjectedLedger
open Lvm.FS (Bytes dg)
open CompactB (Reader)
namespace Bound
variable {α β:Type} {n m:ℕ}
def success (L:Log) (p:Bound α n) (x:α):Prop:=p.prog.runLog L=some (some x)
theorem success_next {L:Log} {p:Bound α n} {k:α→Bound β m} {y:β}
    (h:success L (p.next k) y) : ∃ a,success L p a∧success L (k a) y:=by
  unfold success at *
  simp only [next,CompactB.OProg.runLog_bind] at h
  cases hp:p.prog.runLog L with
  | none => simp [hp] at h
  | some a =>
    cases a with
    | none => simp [hp,OProg.runLog] at h
    | some a => exact ⟨a,rfl,by simpa only [hp,Option.bind_some] using h⟩
theorem success_applyOpt {L:Log} {p:Bound α n} {k:α→Option β} {y:β}
    (h:success L (p.applyOpt k) y) : ∃ a,success L p a∧k a=some y:=by
  obtain ⟨a,ha,he⟩:=success_next (p:=p) (k:=fun a => opt (n:=0) (k a)) h
  exact ⟨a,ha,Option.some.inj he⟩
theorem success_weaken {L:Log} {p:Bound α n} {hm:n≤m} {x:α}
    (h:success L (p.weaken hm) x):success L p x:=h
theorem success_ask {L:Log} {q:ByteArray} {d:Digest}
    (h:success L (ask q) d):(q,d)∈L:=by
  simp only [success,ask,OProg.runLog] at h
  cases he:L.find? (fun e => decide (e.1=q)) with
  | none => simp [he] at h
  | some e =>
    have hq:e.1=q:=by simpa using List.find?_some he
    have hd:e.2=d:=by simpa [he] using h
    rw [← hq,← hd]
    exact List.mem_of_find?_eq_some he
theorem success_many {L:Log} {ks:List ByteArray} {ds:List Digest}
    (h:success L (askMany ks) ds):List.Forall₂ (fun k d => (k,d)∈L) ks ds:=by
  induction ks generalizing ds with
  | nil =>
    have he:([]:List Digest)=ds:=Option.some.inj (Option.some.inj h)
    exact he ▸ List.Forall₂.nil
  | cons k ks ih =>
    have h':success L ((ask k).next fun d =>
        (askMany ks).applyOpt fun xs => some (d::xs)) ds:=by
      rw [askMany] at h
      exact h
    obtain ⟨d,hd,ht⟩:=success_next h'
    obtain ⟨xs,hx,he⟩:=success_applyOpt ht
    rw [← Option.some.inj he]
    exact .cons (success_ask hd) (ih hx)
theorem reject_false {L:Log} {a:α} (h:success L (reject (n:=n)) a):False:=by
  have he:none=some a:=Option.some.inj h
  contradiction
end Bound
open Lvm6.ProjectedParser.Bound (success)
def Extends (L:Log) (d f:Digest) (n:ℕ):Prop :=
  ∀ xs:List (Fin L.length),history L d xs →
    ∃ ys:List (Fin L.length),ys.length=n∧history L f (ys ++ xs)
namespace Extends
variable {L:Log} {d e f:Digest} {m n:ℕ}
theorem start (L:Log) (d:Digest):Extends L d d 0 :=
  fun _ h => ⟨[],rfl,h⟩
theorem trans (a:Extends L d e m) (b:Extends L e f n):Extends L d f (m+n):=by
  intro xs hx
  obtain ⟨ys,hy,he⟩:=a xs hx
  obtain ⟨zs,hz,hf⟩:=b (ys++xs) he
  exact ⟨zs++ys,by rw [List.length_append,hy,hz,Nat.add_comm],by rwa [List.append_assoc]⟩
theorem step {q:ByteArray} (hq:(q,f)∈L) (hp:ProjectedTranscript.previous q=d) :
    Extends L d f 1:=by
  intro xs hx
  obtain ⟨i,hi,hentry⟩:=List.getElem_of_mem hq
  refine ⟨[⟨i,hi⟩],rfl,?_⟩
  change L[i].2=f∧history L (ProjectedTranscript.previous L[i].1) xs
  rw [hentry,hp]
  exact ⟨rfl,hx⟩
theorem chrono (h:Extends L d f n) (hb : ¬Bad L) :
    ∃! xs:List (Fin L.length),xs.length=n∧history L f xs∧xs.Pairwise (· > ·):=by
  obtain ⟨xs,hn,hx⟩:=h [] (by trivial)
  rw [List.append_nil] at hx
  exact ⟨xs,⟨hn,hx,history_before hb hx⟩,fun _ hy =>
    history_unique hb hy.2.1 hx (hy.1.trans hn.symm)⟩
end Extends
structure Valid (L:Log) (pub:Public) (d:Digest) (t:Ticket) (e:Event):Prop where
  step:e.ticket=t
  parent:e.prev=d
  small:e.nonce < 2^32
  seed:(seedKey pub.lo pub.hi (layout t).1 d e.payload,e.seed)∈L
  nonce:(coinKey e.seed e.nonce,e.draw)∈L
  gate:low64 e.draw < cutoff t
  expanded:List.Forall₂ (fun k a => (k,a)∈L) (keys t e.draw) e.extensions
theorem Valid.path {L:Log} {pub:Public} {d:Digest} {t:Ticket} {e:Event}
    (h:Valid L pub d t e):Extends L d e.draw 2 :=
  (Extends.step h.seed (previous_seed ..)).trans (Extends.step h.nonce (previous_coin ..))
theorem checkTicket_valid {L:Log} {pub:Public} {d:Digest} {t:Ticket} {e:Event}
    {p:Bytes} {v:ℕ} (hv:v < 2^32) (h:success L (checkTicket pub t p v d) e) :
    Valid L pub d t e∧e.payload=p∧e.nonce=v:=by
  obtain ⟨⟨s,a⟩,hs,hx⟩:=Bound.success_next h
  obtain ⟨seed,hs',hd⟩:=Bound.success_next hs
  obtain ⟨draw,hd',hg⟩:=Bound.success_applyOpt hd
  split at hg
  · rename_i hgate
    have he:=Prod.mk.inj (Option.some.inj hg)
    obtain ⟨rfl,rfl⟩:=he
    obtain ⟨xs,hw,he'⟩:=Bound.success_applyOpt hx
    rw [← Option.some.inj he']
    exact ⟨⟨rfl,rfl,hv,Bound.success_ask hs',Bound.success_ask hd',hgate,
      Bound.success_many (Bound.success_weaken hw)⟩,rfl,rfl⟩
  · contradiction
theorem ticket_valid {L:Log} {pub:Public} {d:Digest} {t:Ticket}
    {r r':Reader} {n:ℕ} {e:Event}
    (h:success L (parseTicket pub t n r d) (e,r')) :
    Valid L pub d t e∧e.payload=byteBlock r n∧e.payload.length=n ∧
    r'.input=r.input∧r.next+8*n < r'.next∧r'.next≤r.next+8*n+39 ∧
    r'.next≤8*r.input.size:=by
  unfold parseTicket at h
  split at h
  · exact (Bound.reject_false h).elim
  · rename_i p v last hh
    split at h
    · obtain ⟨x,hh',he⟩:=Bound.success_applyOpt h
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj he)
      obtain ⟨hp,hn,hv,hi,hj,hk,hl⟩:=ticketData_spec hh
      obtain ⟨ok,hp',_⟩:=checkTicket_valid hv hh'
      exact ⟨ok,hp'.trans hp,hp' ▸ hn,hi,hj,hk,hl⟩
    · exact (Bound.reject_false h).elim
def answers (L:Log) (is:List (Fin L.length)):=is.map fun i => L[i.val].2
theorem rust_logged {L:Log} {d f:Digest} {ps:List Bytes} {rs:List Digest}
    (h:success L (rustChain ps d) (rs,f)) :
    ∃ is:List (Fin L.length),rustTrace L d ps is f∧rs=answers L is:=by
  induction ps generalizing d rs with
  | nil =>
    have he:(([]:List Digest),d)=(rs,f):=Option.some.inj (Option.some.inj h)
    exact ⟨[],(Prod.mk.inj he).2,(Prod.mk.inj he).1.symm⟩
  | cons p ps ih =>
    rw [rustChain] at h
    obtain ⟨a,ha,ht⟩:=Bound.success_next (Bound.success_weaken h)
    obtain ⟨⟨xs,g⟩,hx,he⟩:=Bound.success_applyOpt ht
    obtain ⟨h1,h2⟩:=Prod.mk.inj (Option.some.inj he)
    change a::xs=rs at h1
    change g=f at h2
    subst rs g
    obtain ⟨is,hpath,hxs⟩:=ih hx
    obtain ⟨i,hi,he'⟩:=List.getElem_of_mem (Bound.success_ask ha)
    refine ⟨⟨i,hi⟩::is,?_,?_⟩
    · rw [rustTrace,he']
      exact ⟨rfl,hpath⟩
    · simp only [answers,List.map_cons,he',hxs]
structure SampleLog (L:Log) (d:Digest) (r:Reader) (s:Samples):Prop where
  root:s.root=dg (byteBlock r 1312)
  values:s.values=(byteBlock r 1312).drop 32
  size:s.values.length=1280
  checked:xiOK s.replies=true
  tape : ∃ is:List (Fin L.length),
    rustTrace L d (terminalPayloads s.root s.values) is s.binding∧s.replies=answers L is
theorem samples_logged {L:Log} {d:Digest} {r:Reader} {s:Samples}
    (h:success L (readSamples r d) s):SampleLog L d r s:=by
  unfold readSamples at h
  split at h
  · exact (Bound.reject_false h).elim
  · rename_i head tail hh
    have ht:=readBytes_spec hh
    obtain ⟨⟨rs,f⟩,hproof,he⟩:=Bound.success_applyOpt (Bound.success_weaken h)
    split at he
    · rename_i hc
      rw [← Option.some.inj he]
      exact ⟨congrArg dg ht.1,congrArg (List.drop 32) ht.1,by
        change (head.drop 32).length=1280
        rw [List.length_drop,ht.2.1],hc,rust_logged hproof⟩
    · contradiction
theorem SampleLog.path {L:Log} {d:Digest} {r:Reader} {s:Samples}
    (h:SampleLog L d r s):Extends L d s.binding 162:=by
  obtain ⟨is,ht,_⟩:=h.tape
  have hl (p:Bytes) (hp:p∈terminalPayloads s.root s.values) :
      32+p.length∈terminalLengths ++ continuationLengths:=by
    apply List.mem_append_left
    rw [← terminal_sizes s.root h.size]
    exact List.mem_map_of_mem hp
  intro xs hx
  exact ⟨is.reverse,by rw [List.length_reverse,rustTrace_length ht,terminal_length],
    history_append hx ht hl⟩
theorem SampleLog.chronology {L:Log} {d:Digest} {r:Reader} {s:Samples}
    (h:SampleLog L d r s) (hb : ¬Bad L) :
    ∃ is:List (Fin L.length),is.length=162∧is.Pairwise (· < ·) ∧
      rustTrace L d (terminalPayloads s.root s.values) is s.binding∧s.replies=answers L is:=by
  obtain ⟨is,ht,he⟩:=h.tape
  exact ⟨is,(terminal_chronology hb h.size ht).1,(terminal_chronology hb h.size ht).2,ht,he⟩
def Fixed (L:Log) (pub:Public) :
    Digest→List Ticket→List Event→Digest→Prop
  | d,[],[],f => d=f
  | d,t::ts,e::es,f =>
    Valid L pub d t e∧e.payload.length=payloadBytes 0 0 t∧Fixed L pub e.draw ts es f
  | _,_,_,_ => False
theorem fixed_logged {L:Log} {pub:Public} {d f:Digest} {r s:Reader}
    {ts:List Ticket} {es:List Event}
    (h:success L (parseFixed pub ts r d) (es,s,f)):Fixed L pub d ts es f:=by
  induction ts generalizing d es r with
  | nil =>
    have he:(([]:List Event),r,d)=(es,s,f):=Option.some.inj (Option.some.inj h)
    obtain ⟨rfl,_,rfl⟩:=he
    rfl
  | cons t ts ih =>
    rw [parseFixed] at h
    obtain ⟨⟨e,r'⟩,he,hrest⟩:=Bound.success_next h
    obtain ⟨⟨ys,r'',g⟩,hy,heq⟩:=Bound.success_applyOpt hrest
    simp only [Option.some.injEq,Prod.mk.injEq] at heq
    obtain ⟨rfl,rfl,rfl⟩:=heq
    have ht:=ticket_valid he
    exact ⟨ht.1,ht.2.2.1,ih hy⟩
theorem Fixed.path {L:Log} {pub:Public} {d f:Digest}
    {ts:List Ticket} {es:List Event} (h:Fixed L pub d ts es f) :
    Extends L d f (2*ts.length)∧es.map Event.ticket=ts:=by
  induction ts generalizing d es with
  | nil =>
    cases es with
    | nil =>
      change d=f at h
      subst f
      exact ⟨Extends.start L d,rfl⟩
    | cons => exact False.elim h
  | cons t ts ih =>
    cases es with
    | nil => exact False.elim h
    | cons e es =>
      obtain ⟨hp,he⟩:=ih h.2.2
      refine ⟨?_,?_⟩
      · rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
        exact h.1.path.trans hp
      · rw [List.map_cons,he,h.1.step]
structure OpenLog (L:Log) (pub:Public) (a:Stage)
    (root d:Digest) (r:Reader) (o:Opened):Prop where
  first:Valid L pub d (queryTicket a) o.challenge
  last:Valid L pub o.challenge.draw (carryTicket a) o.carry
  data:o.challenge.payload=byteBlock r (payloadBytes 0 0 (queryTicket a))
  rows : ∃ tmp n,success L (opening a o.challenge.extensions root tmp) (o.rows,n) ∧
    o.carry.payload=byteBlock tmp n∧o.carry.payload.length=n
theorem open_logged {L:Log} {pub:Public} {d root:Digest} {r:Reader}
    {a:Stage} {o:Opened} (h:success L (parseOpen pub a root d r) o) :
    OpenLog L pub a root d r o:=by
  obtain ⟨⟨challenge,tmp⟩,h1,h2⟩:=Bound.success_next h
  obtain ⟨⟨rows,n⟩,h3,h4⟩:=Bound.success_next h2
  obtain ⟨⟨carry,last⟩,h5,he⟩:=Bound.success_applyOpt h4
  rw [← Option.some.inj he]
  have ht:=ticket_valid h1
  have hu:=ticket_valid h5
  exact ⟨ht.1,hu.1,ht.2.1,tmp,n,h3,hu.2.1,hu.2.2.1⟩
theorem OpenLog.path {L:Log} {pub:Public} {d root:Digest} {r:Reader}
    {a:Stage} {o:Opened} (h:OpenLog L pub a root d r o) :
    Extends L d o.carry.draw 4:=h.first.path.trans h.last.path
structure CoreLog (L:Log) (pub:Public) (prev:Digest) (front:Bytes) (p:Parsed):Prop where
  size:front.length=780*8
  start : ∃ d,(frontKey prev front,d)∈L∧Fixed L pub d outerTickets p.outer p.switch.prev
  bind:Valid L pub p.switch.prev .binding p.switch
  middleRoot:p.switch.payload.length=32
  first : ∃ r,OpenLog L pub .outer pub.root p.switch.draw r p.first
  stage : ∃ d r,
    Fixed L pub p.first.carry.draw middleTickets p.middle d ∧
    SampleLog L d r p.samples ∧
    OpenLog L pub .middle (dg p.switch.payload) p.samples.binding r p.second
  anchor:readAnchor p.second.next p.second.carry.draw=some p.suffix
theorem core_logged {L:Log} {pub:Public} {prev:Digest} {front:Bytes} {r:Reader}
    {p:Parsed} (h:success L (parseCore pub prev front r) p):CoreLog L pub prev front p:=by
  unfold parseCore coreCost at h
  by_cases hf:front.length≠780*8
  · rw [ite_eq_left hf] at h
    exact (Bound.reject_false h).elim
  · rw [ite_eq_right hf] at h
    obtain ⟨d,h0,h1⟩:=Bound.success_next h
    obtain ⟨⟨outer,r₁,d₁⟩,houter,h2⟩:=Bound.success_next h1
    obtain ⟨⟨bind,r₂⟩,hbind,h3⟩:=Bound.success_next h2
    obtain ⟨first,hfirst,h4⟩:=Bound.success_next h3
    obtain ⟨⟨middle,r₃,d₃⟩,hmiddle,h5⟩:=Bound.success_next h4
    obtain ⟨samples,hsamples,h6⟩:=Bound.success_next h5
    obtain ⟨second,hsecond,hanchor⟩:=Bound.success_applyOpt h6
    obtain ⟨tail,hread,he⟩:=Option.map_eq_some_iff.mp hanchor
    rw [← he]
    have ht:=ticket_valid hbind
    have hd:=ht.1.parent
    change bind.prev=d₁ at hd
    subst d₁
    exact ⟨not_not.mp hf,⟨d,Bound.success_ask h0,fixed_logged houter⟩,ht.1,ht.2.2.1,
      ⟨r₂,open_logged hfirst⟩,⟨d₃,r₃,fixed_logged hmiddle,samples_logged hsamples,open_logged hsecond⟩,
      hread⟩
theorem CoreLog.tape {L:Log} {pub:Public} {prev:Digest} {front:Bytes} {p:Parsed}
    (h:CoreLog L pub prev front p) :
    Extends L prev p.second.carry.draw 215∧p.events.map Event.ticket=order ∧
    p.samples.root=dg p.second.challenge.payload∧p.samples.values=p.second.challenge.payload.drop 32:=by
  obtain ⟨d,hd,ho⟩:=h.start
  obtain ⟨r,hfirst⟩:=h.first
  obtain ⟨d',r',hm,hs,hsecond⟩:=h.stage
  have h0:=Extends.step hd (previous_front prev h.size)
  have h215:=(((((h0.trans ho.path.1).trans h.bind.path).trans hfirst.path).trans
     hm.path.1).trans hs.path).trans hsecond.path
  refine ⟨h215,?_,?_,?_⟩
  · simp only [Parsed.events,List.map_append,List.map_cons,List.map_nil,ho.path.2,hm.path.2,
      h.bind.step,hfirst.first.step,hfirst.last.step,hsecond.first.step,hsecond.last.step]
    exact wire_order
  · rw [hsecond.data]
    exact hs.root
  · rw [hsecond.data]
    exact hs.values
theorem CoreLog.unique {L:Log} {pub:Public} {prev:Digest} {front:Bytes} {p:Parsed}
    (h:CoreLog L pub prev front p) (hb : ¬Bad L) :
    ∃! xs:List (Fin L.length),xs.length=215 ∧
      history L p.second.carry.draw xs∧xs.Pairwise (· > ·):=h.tape.1.chrono hb
theorem CoreLog.binding {L:Log} {pub:Public} {prev:Digest} {front:Bytes} {p:Parsed}
    (h:CoreLog L pub prev front p) :
    p.switch.extensions.length=32∧p.first.challenge.payload.length=2*16 ∧
    p.second.challenge.payload.length=1312∧p.samples.values.length=80*16:=by
  obtain ⟨r,h1⟩:=h.first
  obtain ⟨_,_,_,hs,h2⟩:=h.stage
  refine ⟨h.bind.expanded.length_eq.symm.trans (keys_length ..),?_,?_,hs.size⟩
  · rw [h1.data,block_len]; rfl
  · rw [h2.data,block_len]; rfl
structure TailLog (L:Log) (r:Reader) (d:Digest) (ds:List Digest):Prop where
  space:r.next + 1924*8≤8*r.input.size
  lastZero:CompactB.extractBitsU64 r.input (r.next+1916*8) 32=0
  passes:tailPass ds=true
  tape : ∃ f,∃ is:List (Fin L.length),rustTrace L d (tailPayloads r) is f∧ds=answers L is
theorem tail_logged {L:Log} {r:Reader} {d:Digest} {ds:List Digest}
    (h:success L (tailChain r d) ds):TailLog L r d ds:=by
  unfold tailChain at h
  split at h
  · rename_i hg
    obtain ⟨⟨rs,f⟩,hrs,ht⟩:=Bound.success_applyOpt (Bound.success_weaken h)
    split at ht
    · rename_i hp
      rw [← Option.some.inj ht]
      exact ⟨hg.1,hg.2,hp,f,rust_logged hrs⟩
    · contradiction
  · exact (Bound.reject_false h).elim
theorem TailLog.path {L:Log} {r:Reader} {d:Digest} {ds:List Digest}
    (h:TailLog L r d ds) : ∃ f:Digest,Extends L d f 112:=by
  obtain ⟨f,is,ht,_⟩:=h.tape
  have hl (p:Bytes) (hp:p∈tailPayloads r) :
      32+p.length∈terminalLengths ++ continuationLengths:=by
    apply List.mem_append_right
    rw [← tail_lengths r]
    exact List.mem_map_of_mem hp
  refine ⟨f,?_⟩
  intro xs hx
  exact ⟨is.reverse,by rw [List.length_reverse,rustTrace_length ht,tail_count],
    history_append hx ht hl⟩
structure FinalPaths (L:Log) (ds:List Digest) (cap:Digest)
    (rows:List CompactB.Prefix):Prop where
  size:rows.length=9
  indices:rows.map CompactB.Prefix.position=terminalPos ds
  auth : ∀ p∈rows,p.current=cap∧CompactB.PrefixOk L 2 22 256 22 p
theorem tail_auth {L:Log} {r:Reader} {ds:List Digest} {cap:Digest}
    {rows:List CompactB.Prefix} (h:success L (tailOpen r ds cap) rows) :
    FinalPaths L ds cap rows:=by
  unfold tailOpen at h
  dsimp only at h
  split at h
  · obtain ⟨⟨out,last⟩,hopen,hvalid⟩:=Bound.success_applyOpt h
    split at hvalid
    · rename_i hchecks
      change some out=some rows at hvalid
      have ht:=CompactB.openCompressed_runLog_ok L 2 22 22 256 0 0 (fun _ b => b)
        (terminalPos ds) (advance r (1924*8)) out last hopen
      rw [← Option.some.inj hvalid]
      refine ⟨hchecks.1,ht.1,fun p hp => ⟨?_,ht.2 p hp⟩⟩
      exact beq_iff_eq.mp (List.all_eq_true.mp hchecks.2.1 p hp)
    · contradiction
  · exact (Bound.reject_false h).elim
structure ParsedLog (L:Log) (pub:Public) (prev:Digest)
    (packet:ByteArray) (o:Opening):Prop where
  front:readFront packet=some (logicalFront packet,⟨packet,4242*8⟩)
  core:CoreLog L pub prev (logicalFront packet) o.core
  terminal:TailLog L o.core.suffix o.core.second.carry.draw o.terminalDraws
  paths:FinalPaths L o.terminalDraws o.core.samples.root o.terminalRows
theorem parse_logged {L:Log} {pub:Public} {prev:Digest} {packet:ByteArray}
    {o:Opening} (h:(parse pub prev packet).prog.runLog L=some (some o)) :
    ParsedLog L pub prev packet o:=by
  change success L (parse pub prev packet) o at h
  unfold parse at h
  cases hf:readFront packet with
  | none =>
    rw [hf] at h
    exact (Bound.reject_false h).elim
  | some fr =>
    obtain ⟨front,r⟩:=fr
    rw [hf] at h
    unfold readFront at hf
    split at hf
    · rename_i ok
      have he:=Prod.mk.inj (Option.some.inj hf)
      obtain ⟨rfl,rfl⟩:=he
      obtain ⟨pc,hpc,htail⟩:=Bound.success_next (Bound.success_weaken h)
      obtain ⟨ds,hds,hauth⟩:=Bound.success_next htail
      obtain ⟨opened,ho,he'⟩:=Bound.success_applyOpt hauth
      rw [← Option.some.inj he']
      exact ⟨by rw [readFront,ite_eq_left ok],core_logged hpc,tail_logged hds,tail_auth ho⟩
    · contradiction
theorem parse_chain {L:Log} {pub:Public} {prev:Digest} {packet:ByteArray}
    {o:Opening} (h:(parse pub prev packet).prog.runLog L=some (some o)) (hb : ¬Bad L) :
    o.core.events.map Event.ticket=order ∧
    o.core.samples.root=dg o.core.second.challenge.payload ∧
    o.core.samples.values=o.core.second.challenge.payload.drop 32 ∧
    (∃ f,∃! xs:List (Fin L.length),xs.length=327∧history L f xs∧xs.Pairwise (· > ·)) ∧
    FinalPaths L o.terminalDraws o.core.samples.root o.terminalRows:=by
  have hlog:=parse_logged h
  obtain ⟨hp,he,hr,hv⟩:=hlog.core.tape
  obtain ⟨f,hf⟩:=hlog.terminal.path
  exact ⟨he,hr,hv,⟨f,(hp.trans hf).chrono hb⟩,hlog.paths⟩
end Lvm6.ProjectedParser
