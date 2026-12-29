import ProjectedHistory
import ProjectedTerminalDates
import ProjectedSwitchSpend
import ProjectedSwitchPayload
import ProjectedFrontSafe

-- ProjectedSwitchRetro.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
open Lvm.FS (Bytes dg Scheme)
variable {P T:Log} {q:ByteArray} {d f c:Digest} {n:ℕ}
def walk (P:Log) (f:Digest):ℕ→Digest × List Digest
  | 0 => (f,[])
  | m+1 => let r:=walk P f m
           (previous (prevKey P r.1),r.1::r.2)
private theorem trace_path {L:Log} {ps:List Bytes} {is:List (Fin L.length)}
    (h:rustTrace L d ps is f)
    (hl : ∀ p∈ps,32+p.length∈terminalLengths ++ continuationLengths) :
    Extends L d f ps.length:=by
  intro xs hx
  exact ⟨is.reverse,by rw [List.length_reverse,rustTrace_length h],history_append hx h hl⟩
theorem walk_eq {ps:List Bytes} {is:List (Fin (P ++ (q,c)::T).length)}
    (hc : ¬Bad (P ++ (q,c)::T))
    (h:rustTrace (P ++ (q,c)::T) d ps is f)
    (hl : ∀ p∈ps,32+p.length∈terminalLengths ++ continuationLengths)
    (hn:0 < n) (hx:Extends (P ++ (q,c)::T) f c n) :
    walk P f ps.length=(d,answers (P ++ (q,c)::T) is):=by
  induction ps generalizing is d with
  | nil =>
    cases is with
    | nil => exact Prod.ext (Eq.symm h) rfl
    | cons => exact False.elim h
  | cons p ps ih =>
    cases is with
    | nil => exact False.elim h
    | cons i is =>
      have ht (z:Bytes) (hz:z∈ps):=hl z (List.mem_cons_of_mem _ hz)
      have he:=earlier_entry hc (List.getElem_mem i.isLt) (by omega:0 < ps.length + n)
        ((trace_path h.2 ht).trans hx)
      have hs:select (rustKey d p) = .chain:=chain_select (by
        rw [rust_size]; exact hl p (List.mem_cons_self ..))
      have hk:prevKey P (P ++ (q,c)::T)[i.val].2=rustKey d p :=
        (prevKey_eq (clean_prefix hc) he).trans h.1
      rw [List.length_cons,walk,ih h.2 ht]
      simp only [hk,previous_rust d hs,answers,List.map_cons]
def sampled (P:Log) (endState:Digest) (p:Bytes):Samples :=
  ⟨dg p,p.drop 32,(walk P endState 162).2,endState⟩
variable {s:Samples} {rd:CompactB.Reader}
theorem recovered_samples (hc : ¬Bad (P ++ (q,c)::T))
    (h:SampleLog (P ++ (q,c)::T) d rd s)
    (hn:0 < n) (hx:Extends (P ++ (q,c)::T) s.binding c n) :
    walk P s.binding 162=(d,s.replies)∧sampled P s.binding (byteBlock rd 1312)=s:=by
  obtain ⟨is,ht,he⟩:=h.tape
  have hlen (p:Bytes) (hp:p∈terminalPayloads s.root s.values) :
      32+p.length∈terminalLengths ++ continuationLengths:=by
    apply List.mem_append_left
    rw [← terminal_sizes s.root h.size]
    exact List.mem_map_of_mem hp
  have hw:=walk_eq hc ht hlen hn hx
  rw [terminal_length,← he] at hw
  refine ⟨hw,?_⟩
  rw [sampled,← h.root,← h.values,hw]
def date (P:Log) (d root:Digest) :=
  if h : ∃ i:Fin P.length,P[i.val].1=rustKey d (pqDomain ++ root.toList)
  then h.choose.val else 0
private theorem unique_key {L:Log} (hc : ¬Bad L) {i j:ℕ} (hi:i < L.length)
    (hj:j < L.length) (he:L[i].1=L[j].1):i=j:=by
  have hn:(L.map Prod.fst).Nodup:=by by_contra h; exact hc (.inl h)
  exact (hn.getElem_inj_iff (hi:=by simpa using hi) (hj:=by simpa using hj)).mp
    (by simpa only [List.getElem_map] using he)
theorem date_eq (hc : ¬Bad (P ++ (q,c)::T))
    (h:SampleLog (P ++ (q,c)::T) d rd s)
    (hn:0 < n) (hx:Extends (P ++ (q,c)::T) s.binding c n)
    {j:ℕ} (hj:j < (P ++ (q,c)::T).length)
    (hk:(P ++ (q,c)::T)[j].1=rustKey d (pqDomain ++ s.root.toList)) :
    date P d s.root=j∧j < P.length:=by
  obtain ⟨is,ht,_⟩:=h.tape
  cases is with
  | nil => exact False.elim ht
  | cons i is =>
    let ps:=enc64 0 :: (List.replicate 159 [] ++ [s.values])
    have hl (p:Bytes) (hp:p∈ps) :
        32+p.length∈terminalLengths ++ continuationLengths:=by
      apply List.mem_append_left
      rw [← terminal_sizes s.root h.size]
      exact List.mem_map_of_mem (List.mem_cons_of_mem _ hp)
    have he:=earlier_entry hc (List.getElem_mem i.isLt) (by omega:0 < ps.length + n)
      ((trace_path ht.2 hl).trans hx)
    obtain ⟨k,hk',hk''⟩:=List.getElem_of_mem he
    have hi:P[k].1=rustKey d (pqDomain ++ s.root.toList) :=
      (congrArg Prod.fst hk'').trans ht.1
    have hw : ∃ m:Fin P.length,P[m.val].1=rustKey d (pqDomain ++ s.root.toList) :=
      ⟨⟨k,hk'⟩,hi⟩
    rw [date,dite_eq_left hw]
    have hu:hw.choose.val=j:=by
      apply unique_key hc (hw.choose.isLt.trans_le (by simp)) hj
      rw [List.getElem_append_left hw.choose.isLt]
      exact hw.choose_spec.trans hk.symm
    exact ⟨hu,hu ▸ hw.choose.isLt⟩
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchFrame.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 230000
set_option maxRecDepth 8192
open Lvm.FS (Bytes dg)
open Lvm (FE2)
open LeanVM.Protocol.Compile (Ev)
open ProjectedRun (Terms)
open ProjectedFront (Input Verified inputOf expanded)
open ProjectedCoins (scalarValue)
structure First where
  root:Digest
  Y:ProjectedPack.WireWord
  c:StackClaim6
  es:List Event
  sw:Event
  V:Partial
  replies:Bytes
namespace First
def terms (z:First):=Terms.fields z.es.tail 60 16
def init (z:First):Start :=
  let e:=z.es.getD 0 ⟨.packing,[],0,default,default,default,[]⟩
  ProjectedPack.initial z.Y (ProjectedPack.weights z.c) z.c.2
    (FE2.toE2 (ProjectedRun.read e.payload 0)) (FE2.toE2 (ProjectedRun.direct e.draw))
def two (z:First):FinalPair:=z.terms.two (s:=.outer) z.init
def weight (z:First):=flatWeight (z.terms.weightSpec (s:=.outer) z.init)
def score (z:First):=z.terms.targetSpec (s:=.outer) z.init
def points (z:First):Points :=
  ProjectedSwitch.order (ProjectedRun.decode (ProjectedRun.store (b:=32)
    (fun i => ProjectedRun.expand (z.sw.extensions.getD i.val default))))
def ys (z:First):E2 × E2 :=
  (FE2.toE2 (ProjectedRun.read z.replies 0),FE2.toE2 (ProjectedRun.read z.replies 1))
def ask (z:First) (R:Outer) (r:Middle):Bid :=
  bid (pinned (candidates r z.V) z.points z.ys) R (ProjectedPack.sites z.Y)
    (folded z.two (FE2.toE2 z.terms.x)) z.root
def vals (z:First) (v:Tape) (p:Bytes):Fin (querySet v).card→E2 :=
  fun i => ProjectedRun.firstRead z.terms ⟨0,bodyAt .outer p i.val,[],default⟩
def carry (z:First) (R:Outer) {r:Middle} (hr:Valid r)
    (v:Tape) (p:Bytes) :=
  carryMove hr z.V R z.weight z.score v (z.vals v p) z.points z.ys
def next (z:First) (R:Outer) (v:Tape) (p:Bytes) (d:Digest):Last.Start :=
  carried z.V R z.weight z.score (uniq v) (z.vals v p) z.points z.ys (scalarValue d)
end First
structure Second where
  root:Digest
  V:Partial
  init:Last.Start
  es:List Event
  s:Samples
  header:List LeanVM.Protocol.Compile.Ev
namespace Second
def terms (z:Second):=Terms.fields z.es 0 12
def two (z:Second):Last.Folds:=z.terms.two (s:=.middle) z.init
def weight (z:Second):=z.terms.weightSpec (s:=.middle) z.init
def score (z:Second):=z.terms.targetSpec (s:=.middle) z.init
def ask (z:Second) (r:Middle):Bid :=
  Last.bid z.s z.header r (sites z.V) (Last.folded z.two (FE2.toE2 z.terms.x)) z.root
def vals (z:Second) (t:Last.Tape) (p:Bytes):Fin (Last.querySet t).card→E2 :=
  fun i => ProjectedRun.lastRead z.terms ⟨0,bodyAt .middle p i.val,[],default⟩
def carry (z:Second) (r:Middle) (t:Last.Tape) (p:Bytes) :=
  Last.carryMove z.s z.header r z.weight z.score t (z.vals t p)
end Second
variable {L:Log} {vk c:Digest} {packet:ByteArray} {x:Input}
def firstLog (L:Log) (packet:ByteArray) (x:Input):First :=
  let q:=x.opening.core
  let root:=(inputOf (expanded packet) x.front.claim).root
  ⟨root,wires L root,x.front.claim.dec,q.outer,q.switch,Last.word L (dg q.switch.payload),
    q.first.challenge.payload⟩
def nextLog (R:Outer) (hv:Verified L vk c packet x) :=
  let z:=firstLog L packet x
  ProjectedRun.fromFront R x hv.opening z.Y z.V
def secondLog (R:Outer) (hv:Verified L vk c packet x) (header:List LeanVM.Protocol.Compile.Ev):Second :=
  let q:=x.opening.core
  ⟨dg q.switch.payload,(firstLog L packet x).V,nextLog R hv,q.middle,q.samples,header⟩
theorem first_read_body (f:Terms 60 16) (row:OpenRow) {b:Bytes} (e:b=row.body) :
    ProjectedRun.firstRead f ⟨0,b,[],default⟩=ProjectedRun.firstRead f row:=by
  rw [e]; rfl
theorem last_read_body (f:Terms 0 12) (row:OpenRow) {b:Bytes} (e:b=row.body) :
    ProjectedRun.lastRead f ⟨0,b,[],default⟩=ProjectedRun.lastRead f row:=by
  rw [e]; rfl
theorem payload_at {pub:Public} {prev root:Digest} {a:Stage}
    {rd:CompactB.Reader} {o:Opened} {v:ProjectedSampling.Stream a}
    (ho:OpenLog L pub a root prev rd o)
    (ha:Authenticated L a root (List.ofFn v) o.rows) (i:Fin (Query.querySet v).card) :
    bodyAt a o.carry.payload i.val=(Query.openedRows ha i).body:=by
  have he:=(payload_span ho).2 (Fin.cast (Query.rows_len ha) i)
  simpa only [Fin.val_cast,Query.openedRows] using he
theorem first_values (hv:Verified L vk c packet x) :
    (firstLog L packet x).vals (ProjectedRun.firstTape x.opening.core)
      x.opening.core.first.carry.payload =
      ProjectedRun.firstRead (Terms.outer x.opening.core) ∘
        openedRows (ProjectedRun.auth₀ hv.opening):=by
  obtain ⟨_,h⟩:=hv.opening.core.first
  funext i
  have he:=payload_at h (ProjectedRun.auth₀ hv.opening) i
  simpa only [First.vals,First.terms,firstLog,Function.comp_apply,Terms.outer,openedRows] using
    first_read_body (Terms.outer x.opening.core) (Query.openedRows (ProjectedRun.auth₀ hv.opening) i) he
theorem next_log (R:Outer) (hv:Verified L vk c packet x) :
    (firstLog L packet x).next R (ProjectedRun.firstTape x.opening.core)
      x.opening.core.first.carry.payload x.opening.core.first.carry.draw=nextLog R hv:=by
  simp only [First.next,first_values hv]
  simp only [First.weight,First.score,First.points,First.ys,
    First.terms,First.init,nextLog,ProjectedRun.fromFront,ProjectedRun.handoff,
    firstLog,ProjectedRun.initial,ProjectedRun.packReply,ProjectedRun.packDraw,ProjectedRun.firstEvent,
    Terms.outer,ProjectedRun.probePoints,ProjectedRun.probeValues,ProjectedRun.probeYs,
    ProjectedRun.probeReplies]
theorem last_values (R:Outer) (hv:Verified L vk c packet x) (h₀:List LeanVM.Protocol.Compile.Ev) :
    (secondLog R hv h₀).vals (ProjectedRun.lastTape x.opening.core)
      x.opening.core.second.carry.payload =
      Last.answers (ProjectedRun.lastRead (Terms.middle x.opening.core))
        (ProjectedRun.auth₁ hv.opening):=by
  obtain ⟨_,_,_,_,h⟩:=hv.opening.core.stage
  funext i
  have he:=payload_at h (ProjectedRun.auth₁ hv.opening) i
  simpa only [Second.vals,Second.terms,secondLog,Function.comp_apply,Terms.middle,Last.answers] using
    last_read_body (Terms.middle x.opening.core) (Query.openedRows (ProjectedRun.auth₁ hv.opening) i) he
end
end Lvm6.ProjectedSwitch
end

-- ProjectedPriorFront.lean
section
namespace Lvm6.ProjectedPending
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript ProjectedFront
open ProjectedFront.Walk KBB KBB.Four
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def priorPair (P:Log) (q:ByteArray) (last:Digest):Digest × StackClaim6 :=
  if h:Nonempty (Batch.record P q) then
    let a:=(Classical.choice h).val
    (digestAt a.1 840,Ring.batch (e2OfE (chalOf last)) a.2.2.claims)
  else (default,Ring.batch (e2OfE (chalOf last)) [])
theorem pair_eq {P:Log} {p:Proof} {s:NS} {a:Parts} {q:ByteArray}
    (hc : ¬ProjectedTranscript.Bad P) (ev:Batch.evidence P q p s a) (last:Digest) :
    priorPair P q last=(digestAt p 840,Ring.batch (e2OfE (chalOf last)) a.claims):=by
  have hn:Nonempty (Batch.record P q):=⟨⟨(p,s,a),ev⟩⟩
  rw [priorPair,dite_eq_left hn]
  obtain ⟨h₁,h₂⟩:=Batch.unique hc (Classical.choice hn).property ev
  exact Prod.ext (congrArg (fun p => digestAt p 840) h₁)
    (congrArg (Ring.batch (e2OfE (chalOf last))) h₂)
def priorFront (P:Log) (d:Digest):Digest × StackClaim6 :=
  let last:=previous (prevKey P d)
  priorPair P (prevKey P last) last
def outerRoot (P:Log) (d:Digest):=(priorFront P d).1
def claimAt (P:Log) (d:Digest):=(priorFront P d).2
variable {P L:Log} {packet:Proof} {z:Input} {vk c d:Digest}
theorem readFrontPair {p:Proof} {s:NS} {a:Parts} {u q:ByteArray}
    {last:Digest} (hc : ¬ProjectedTranscript.Bad P) (hu:(u,d)∈P) (he:previous u=last)
    (hq:(q,last)∈P) (ev:Batch.evidence P q p s a) :
    priorFront P d=(digestAt p 840,Ring.batch (e2OfE (chalOf last)) a.claims):=by
  have h₁:=(congrArg previous (prevKey_eq hc hu)).trans he
  let val:=fun a => priorPair P (prevKey P a) a
  exact (congrArg val h₁).trans ((congrArg (fun q => priorPair P q last)
    (prevKey_eq hc hq)).trans (pair_eq hc ev last))
theorem split_eq {p:Proof} {x:Checked} {a:Parts}
    (eq:priorFront P d=(digestAt p 840,Ring.batch (e2OfE (chalOf x.prev)) a.claims))
    (he:x.claim.dec=a.combined) (hb:a.batch=chalOf x.prev) :
    outerRoot P d=digestAt p 840∧claimAt P d=x.claim.dec:=by
  unfold outerRoot claimAt
  rw [eq,he,Parts.combined,hb]
  exact ⟨rfl,rfl⟩
theorem priorFront_eq (hc : ¬ProjectedTranscript.Bad P)
    (hv:Verified L vk c packet z)
    (hf:(frontKey z.front.prev (logicalFront packet),d)∈L)
    (hp:Align.Prior P L d) :
    outerRoot P d=digestAt (expanded packet) 840∧claimAt P d=z.front.claim.dec:=by
  obtain ⟨a,cap,i,rest,h⟩:=hv.front.trace
  obtain ⟨u,st,s,h₀,h₁,hw,hoff,hask,hsel,hr⟩:=h.tail
  have he:=previous_front z.front.prev (logicalFront_length packet)
  have hpre:=hp.down (Extends.step hf he)
  have hq:=hpre.atKey hask
  have hs:=hpre.down (Extends.step hask (previous_rust _ hsel))
  have ev:Batch.evidence P (batchKey (expanded packet) s) (expanded packet) s a :=
    ⟨hv.front.size,hoff,rfl,u,st,z.front.prev,L,h₀,h₁,hw,hs,hr⟩
  have eq:=readFrontPair hc (hp.atKey hf) he hq ev
  exact split_eq (p:=expanded packet) (x:=z.front) (a:=a) eq h.combined h.batchEq
theorem prior_of_cut {T:Log} {q:ByteArray} {f:Digest} {m:ℕ}
    (cut:L=P ++ (q,f)::T) (hb : ¬ProjectedTranscript.Bad L)
    (hm:0 < m) (hx:Extends L d f m):Align.Prior P L d:=by
  subst L
  intro e he n hn
  exact ProjectedShort.earlier_entry hb he (by omega) (hn.trans hx)
end
end Lvm6.ProjectedPending
end

-- ProjectedSwitchRewind.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
open Lvm.FS (Bytes dg)
open ProjectedFront (Input Verified inputOf expanded)
variable {P T L:Log} {vk c d a:Digest} {packet:ByteArray} {x:Input}
  {k:ByteArray} {n:ℕ} {v:Past P}
theorem middle_early (cut:L=P ++ (k,a)::T)
    (hc : ¬Bad L) (hv:Verified L vk c packet x)
    (hx:Extends L x.opening.core.switch.draw a n) :
    BoundRoot P (dg x.opening.core.switch.payload):=by
  subst L
  have ht:=hv.opening.core
  have hm:=(Extends.step ht.bind.nonce (previous_coin ..)).trans hx
  refine ⟨_,earlier_entry hc ht.bind.seed (by omega:0 < 1+n) hm,?_⟩
  let pub:=inputOf (expanded packet) x.front.claim
  change rootSlot (seedKey pub.lo pub.hi (label 1 0 7) x.opening.core.switch.prev
    x.opening.core.switch.payload)=dg x.opening.core.switch.payload
  simpa only [payload_digest _ ht.middleRoot] using
    middle_slot pub.lo pub.hi x.opening.core.switch.prev (dg x.opening.core.switch.payload)
theorem middle_word (cut:L=P ++ (k,a)::T)
    (hc : ¬Bad L) (hv:Verified L vk c packet x)
    (hx:Extends L x.opening.core.switch.draw a n) :
    Last.word P (dg x.opening.core.switch.payload)=Last.word L (dg x.opening.core.switch.payload):=by
  have hh:=middle_early cut hc hv hx
  subst L
  exact (Last.stable_word hc (present_of_auth hc hh (ProjectedRun.auth₁ hv.opening))).symm
theorem outer_early (cut:L=P ++ (k,a)::T)
    (hc : ¬Bad L) (hv:Verified L vk c packet x)
    (hf:(frontKey x.front.prev (logicalFront packet),d)∈L)
    (hn:0 < n) (hx:Extends L d a n) :
    BoundRoot P (inputOf (expanded packet) x.front.claim).root:=by
  obtain ⟨z,cap,i,rest,h⟩:=hv.front.trace
  have hp:=prior_of_cut cut hc hn hx
  have hd:=hp.down (Extends.step hf (previous_front _ (logicalFront_length packet)))
  exact ⟨cap,hd _ h.capMem _ h.trail,h.root⟩
theorem outer_wires (cut:L=P ++ (k,a)::T)
    (hc : ¬Bad L) (hv:Verified L vk c packet x)
    (hf:(frontKey x.front.prev (logicalFront packet),d)∈L)
    (hn:0 < n) (hx:Extends L d a n) :
    wires P (inputOf (expanded packet) x.front.claim).root =
      wires L (inputOf (expanded packet) x.front.claim).root:=by
  have hh:=outer_early cut hc hv hf hn hx
  subst L
  exact (stable_wires hc (present_of_auth hc hh (ProjectedRun.auth₀ hv.opening))).symm
def firstPast (P:Log) (v:Past P) (d:Digest) (reply:Bytes):First :=
  let e:=recoverEvent P v d .binding
  let u:=rewind P v e.prev outerTickets
  let root:=outerRoot P u.1
  ⟨root,wires P root,claimAt P u.1,u.2,e,Last.word P (dg e.payload),reply⟩
theorem firstPast_eq (cut:L=P ++ (k,a)::T)
    (hc : ¬Bad L) (ha:ProjectedSetup.agrees (earlierKeys P) L v)
    (hv:Verified L vk c packet x)
    (hn:0 < n) (hx:Extends L x.opening.core.switch.draw a n) :
    firstPast P v x.opening.core.switch.draw x.opening.core.first.challenge.payload =
      firstLog L packet x:=by
  subst L
  have ht:=hv.opening.core
  obtain ⟨j,hj,hf⟩:=ht.start
  have he:=recoverEvent_eq hc ha ht.bind (ht.middleRoot.trans_lt (by decide:32 < 2^64)) hn hx
  have hb:=ht.bind.path.trans hx
  have hr:=rewind_eq hc ha hf (by omega:0 < 2+n) hb
  have hd:=hf.path.1.trans hb
  have hh:0 < 2*outerTickets.length+(2+n):=by omega
  have hw:=outer_wires (P:=P) (T:=T) rfl hc hv hj hh hd
  have hm:=middle_word (P:=P) (T:=T) rfl hc hv hx
  obtain ⟨h₁,h₂⟩:=priorFront_eq (clean_prefix hc) hv hj
    (prior_of_cut (P:=P) (T:=T) rfl hc hh hd)
  change outerRoot P j=(inputOf (expanded packet) x.front.claim).root at h₁
  simp only [firstPast,he,hr,h₁,h₂,hw,hm,firstLog]
def middleInput (P:Log) (v:Past P) (R:Outer) (draw:Digest):Last.Start :=
  let carry:=recoverEvent P v draw .outerCarry
  let ask:=recoverEvent P v carry.prev .outerQueries
  let z:=firstPast P v ask.prev ask.payload
  z.next R (ProjectedRun.block 5 ask) carry.payload draw
theorem recovered_carry (cut:L=P ++ (k,a)::T)
    (hc : ¬Bad L) (ha:ProjectedSetup.agrees (earlierKeys P) L v)
    {pub:Public} {root prev:Digest} {s:Stage} {rd:CompactB.Reader} {o:Opened}
    (ho:OpenLog L pub s root prev rd o)
    (hn:0 < n) (hx:Extends L o.carry.draw a n) :
    recoverEvent P v o.carry.draw (carryTicket s)=o.carry ∧
    recoverEvent P v o.challenge.draw (queryTicket s)=o.challenge:=by
  subst L
  have hs:o.challenge.payload.length < 2^64:=by
    rw [ho.data,block_len]; cases s <;> decide
  exact ⟨recoverEvent_eq hc ha ho.last (payload_span ho).1 hn hx,
    recoverEvent_eq hc ha ho.first hs (by omega:0 < 2+n) (ho.last.path.trans hx)⟩
theorem middleInput_eq (R:Outer) (cut:L=P ++ (k,a)::T)
    (hc : ¬Bad L) (ha:ProjectedSetup.agrees (earlierKeys P) L v)
    (hv:Verified L vk c packet x)
    (hn:0 < n) (hx:Extends L x.opening.core.first.carry.draw a n) :
    middleInput P v R x.opening.core.first.carry.draw=nextLog R hv:=by
  obtain ⟨_,ho⟩:=hv.opening.core.first
  obtain ⟨he,hq⟩:=recovered_carry cut hc ha ho hn hx
  have hz:=firstPast_eq cut hc ha hv (by omega:0 < 4+n) (ho.path.trans hx)
  change recoverEvent P v x.opening.core.first.carry.draw .outerCarry=x.opening.core.first.carry at he
  change recoverEvent P v x.opening.core.first.challenge.draw .outerQueries=x.opening.core.first.challenge at hq
  simpa only [middleInput,he,ho.last.parent,hq,ho.first.parent,hz,ProjectedRun.firstTape] using
    next_log R hv
end
end Lvm6.ProjectedSwitch
end
