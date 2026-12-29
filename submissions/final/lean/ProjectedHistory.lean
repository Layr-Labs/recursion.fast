import ProjectedChoice
namespace Lvm6.ProjectedPending
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedParser
open Lvm.FS (Bytes)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4800
def prevKey (P:Log) (d:Digest):ByteArray :=
  if h : ∃ q,(q,d)∈P then h.choose else ByteArray.empty
theorem prevKey_eq {P:Log} {q:ByteArray} {d:Digest}
    (hc : ¬Bad P) (h:(q,d)∈P):prevKey P d=q:=by
  have hd : ∃ q,(q,d)∈P:=⟨_,h⟩
  have hn:(P.map Prod.snd).Nodup:=by by_contra H; exact hc (.inr (.inl H))
  rw [prevKey,dif_pos hd]
  exact congrArg Prod.fst (List.inj_on_of_nodup_map hn hd.choose_spec h rfl)
abbrev Ev:=ProjectedParser.Event
def frameEvent (P:Log) (v:Past P) (draw:Digest) (t:Ticket) (e:Ev):Prop :=
  e.ticket=t∧e.draw=draw∧e.payload.length < 2^64∧e.nonce < 2^32 ∧
    (coinKey e.seed e.nonce,draw)∈P ∧
    (∃ lo hi,(seedKey lo hi (layout t).1 e.prev e.payload,e.seed)∈P) ∧
    e.extensions=expandPast v t draw
def recoverEvent (P:Log) (v:Past P) (draw:Digest) (t:Ticket):Ev :=
  if h : ∃ e,frameEvent P v draw t e then h.choose else ⟨t,[],0,draw,draw,draw,[]⟩
theorem unique_event {P:Log} {v:Past P} {d:Digest} {t:Ticket}
    {e e':Ev} (hc : ¬Bad P) (h:frameEvent P v d t e) (h':frameEvent P v d t e') :
    e=e':=by
  obtain ⟨he,hd,hp,hi,hm,⟨a,b,hz⟩,hw⟩:=h
  obtain ⟨he',hd',hp',hi',hm',⟨a',b',hz'⟩,hw'⟩:=h'
  have heq:=(prevKey_eq hc hm).symm.trans (prevKey_eq hc hm')
  obtain ⟨hz₁,hi₁⟩:=coin_inj (by omega) (by omega) heq
  have hf:frame P (coinKey e.seed e.nonce) t e.prev e.payload :=
    ⟨hp,a,b,e.seed,e.nonce,hi,rfl,hz⟩
  have hf':frame P (coinKey e.seed e.nonce) t e'.prev e'.payload :=
    ⟨hp',a',b',e'.seed,e'.nonce,hi',heq,hz'⟩
  obtain ⟨_,hprev,hepl⟩:=frame_unique hc hf hf'
  cases e; cases e'
  simp only at *
  congr <;> first | assumption | solve | exact he.trans he'.symm | exact hd.trans hd'.symm | exact hw.trans hw'.symm
variable {P T:Log} {v:Past P} {q:ByteArray} {r d:Digest} {pub:Public}
  {e:Ev} {t:Ticket} {m:ℕ}
theorem recoverEvent_eq
    (hc : ¬Bad (P ++ (q,r)::T)) (ha:ProjectedSetup.agrees (earlierKeys P) (P ++ (q,r)::T) v)
    (hv:Valid (P ++ (q,r)::T) pub d t e) (hp:e.payload.length < 2^64)
    (hm:0 < m) (hx:Extends (P ++ (q,r)::T) e.draw r m) :
    recoverEvent P v e.draw t=e:=by
  have hn:=ProjectedShort.earlier_entry hc hv.nonce hm hx
  have hs:=ProjectedShort.earlier_entry hc hv.seed (by omega:0 < 1 + m)
    ((Extends.step hv.nonce (previous_coin ..)).trans hx)
  have hprev:=hv.parent
  have hf:frameEvent P v e.draw t e:=by
    refine ⟨hv.step,rfl,hp,hv.small,hn,⟨pub.lo,pub.hi,?_⟩,?_⟩
    · rwa [hprev]
    · exact (from_past hc ha hv (List.mem_map_of_mem hn)).symm
  have h : ∃ e₀,frameEvent P v e.draw t e₀:=⟨e,hf⟩
  rw [recoverEvent,dif_pos h]
  exact unique_event (clean_prefix hc) h.choose_spec hf
def rewind (P:Log) (v:Past P) (last:Digest):List Ticket→Digest × List Ev
  | [] => (last,[])
  | t::ts =>
    let u:=rewind P v last ts
    let e:=recoverEvent P v u.1 t
    (e.prev,e::u.2)
def history (P:Log) (v:Past P) (last:Digest) (ts:List Ticket) :=
  (rewind P v last ts).2
theorem rewind_eq {ts:List Ticket} {es:List Ev} {last:Digest}
    (hc : ¬Bad (P ++ (q,r)::T)) (ha:ProjectedSetup.agrees (earlierKeys P) (P ++ (q,r)::T) v)
    (hf:Fixed (P ++ (q,r)::T) pub d ts es last)
    (hm:0 < m) (hx:Extends (P ++ (q,r)::T) last r m) :
    rewind P v last ts=(d,es):=by
  induction ts generalizing d es with
  | nil =>
    cases es with
    | nil => exact Prod.ext (Eq.symm hf) rfl
    | cons => exact False.elim hf
  | cons t ts ih =>
    cases es with
    | nil => exact False.elim hf
    | cons e es =>
      obtain ⟨he,hp,ht⟩:=hf
      have hs:e.payload.length < 2^64:=by rw [hp]; cases t <;> decide
      have h:=recoverEvent_eq hc ha he hs (by omega:0 < 2*ts.length+m) (ht.path.1.trans hx)
      simp only [rewind,ih ht,h,he.parent]
end
end Lvm6.ProjectedPending
