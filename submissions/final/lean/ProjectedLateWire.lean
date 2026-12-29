import ProjectedQueryLate
namespace Lvm6.ProjectedShort
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedSampling ProjectedParser
open Lvm.FS (dg Bytes)
open Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
theorem earlier_entry {P T:Log} {q:ByteArray} {r:Digest}
    {n:ℕ} {e:Entry} (hp : ¬Bad (P ++ (q,r)::T))
    (he:e∈P ++ (q,r)::T) (hn:0 < n)
    (hx:Extends (P ++ (q,r)::T) e.2 r n):e∈P:=by
  let L:=P ++ (q,r)::T
  obtain ⟨i,hi,heq⟩:=List.getElem_of_mem he
  obtain ⟨xs,hlen,hist⟩:=hx [⟨i,hi⟩] (by simp [history,heq])
  cases xs with
  | nil => simp [← hlen] at hn
  | cons j xs =>
    have hj:j.val=P.length:=by
      have hL:P.length < L.length:=by simp [L]
      apply unique_answer hp j.isLt hL
      simp only [List.getElem_append_right (le_refl P.length),Nat.sub_self,List.getElem_cons_zero]
      exact hist.1
    have hh:=(List.pairwise_cons.mp (history_before hp hist)).1
    have ht:i < j.val:=hh ⟨i,hi⟩ (by simp)
    rw [hj] at ht
    rw [List.getElem_append_left ht] at heq
    exact heq ▸ List.getElem_mem ht
theorem payload_digest (p:Bytes) (hl:p.length=32):(dg p).toList=p:=by
  apply List.ext_getElem
  · simp [hl]
  intro i hi hj
  simp only [dg,Vector.getElem_toList,Vector.getElem_ofFn,List.getD_eq_getElem?_getD]
  simp [hj]
theorem before_middle {P T:Log} {q:ByteArray} {pub:Public} {prev:Digest}
    {front:Bytes} {p:Parsed}
    (h:CoreLog (P ++ (q,p.second.challenge.draw)::T) pub prev front p)
    (hp : ¬Bad (P ++ (q,p.second.challenge.draw)::T)) :
    BoundRoot P (dg p.switch.payload):=by
  obtain ⟨_,h₁⟩:=h.first
  obtain ⟨_,_,hs,hsamp,h₂⟩:=h.stage
  have hb:=Extends.step h.bind.nonce (previous_coin ..)
  have hx:=((((hb.trans h₁.path).trans hs.path.1).trans hsamp.path).trans h₂.first.path)
  refine ⟨_,earlier_entry hp h.bind.seed (by decide) hx,?_⟩
  change rootSlot (seedKey pub.lo pub.hi (label 1 0 7) p.switch.prev p.switch.payload)
    = dg p.switch.payload
  simpa only [payload_digest _ h.middleRoot] using middle_slot pub.lo pub.hi p.switch.prev (dg p.switch.payload)
theorem before_outer {P T:Log} {q:ByteArray} {pub:Public} {prev:Digest}
    {front:Bytes} {p:Parsed}
    (h:CoreLog (P ++ (q,p.first.challenge.draw)::T) pub prev front p)
    (hp : ¬Bad (P ++ (q,p.first.challenge.draw)::T)) {cap:Entry} {k:ℕ}
    (he:cap∈P ++ (q,p.first.challenge.draw)::T) (hc:rootSlot cap.1=pub.root)
    (hx:Extends (P ++ (q,p.first.challenge.draw)::T) cap.2 prev k) :
    BoundRoot P pub.root:=by
  obtain ⟨d,hd,ho⟩:=h.start
  obtain ⟨_,h₁⟩:=h.first
  have h₀:=Extends.step hd (previous_front prev h.size)
  have heq:=((((hx.trans h₀).trans ho.path.1).trans h.bind.path).trans h₁.first.path)
  exact ⟨cap,earlier_entry hp he (by omega) heq,hc⟩
theorem from_valid {L:Log} {pub:Public} {prev:Digest} {a:Stage} {e:Event}
    (h:Valid L pub prev (queryTicket a) e) :
    e.draw∈accepted a ∧ ∃ v:Stream a,
      e.extensions=List.ofFn v ∧ ∀ i,(address a e.draw i,v i)∈L:=by
  have hg:=h.gate
  rw [gate_eq,query_eq] at hg
  refine ⟨mem_filter.mpr ⟨mem_univ _,hg⟩,?_⟩
  have hr:(layout (queryTicket a)).2=rows a:=by cases a <;> rfl
  have he:e.extensions.length=rows a :=
    h.expanded.length_eq.symm.trans ((keys_length ..).trans hr)
  let v:Stream a:=fun i => e.extensions[i.val]'(by rw [he]; exact i.isLt)
  refine ⟨v,?_,?_⟩
  · apply List.ext_getElem
    · simp [he]
    intro i hi hj
    simp [v]
  · intro i
    have ht:=h.expanded.get (i:=i.val) (by rw [keys_length,hr]; exact i.isLt)
      (by rw [he]; exact i.isLt)
    have hc:counterBase (queryTicket a)=2^63:=by cases a <;> rfl
    rw [address_eq]
    simpa only [List.get_eq_getElem,keys,List.getElem_map,List.getElem_range,hc,v] using ht
def Includes (T U:Log):Prop :=
  ∀ e∈T,select e.1 = .leaf∨select e.1 = .node→e∈U
theorem change_suffix {P T U:Log} (hi:Includes T U) {a:Stage} {root:Digest}
    {u:Site a} (h:changed P T a root u):changed P U a root u:=by
  rcases h with h|⟨l,ha,hs,hu,e,he,hq,ht⟩
  · exact .inl h
  · exact .inr ⟨l,ha,hs,hu,e,hi _ he ((parse_iff _ _).mp hq).2.1,hq,ht⟩
theorem log_open {P T:Log} {pub:Public} {a:Stage} {prev root:Digest}
    {r:CompactB.Reader} {o:Opened}
    (h:OpenLog (P ++ T) pub a root prev r o)
    (hc : ¬Bad (P ++ T)) (hw : ¬Wide (P ++ T)) (hr:BoundRoot P root)
    (S:Finset (Site a)) (ok:OpenRow→Prop) (ho : ∀ row∈o.rows,ok row)
    (hs : ∀ u:Site a,∀ row:OpenRow,u.val=row.index→ ok row →
      ∀ d,named P a root (height a) row.index
        (leafKey a row.index row.setup row.body,d)→u∈S) :
    o.challenge.draw∈accepted a ∧ ∃ v:Stream a,
    o.challenge.extensions=List.ofFn v ∧
    (∀ i,(address a o.challenge.draw i,v i)∈P ++ T) ∧
    (∀ i,pos a v i∈S∨changed P T a root (pos a v i)):=by
  obtain ⟨hg,v,he,hm⟩:=from_valid h.first
  have ha:=h.auth
  rw [he] at ha
  exact ⟨hg,v,he,hm,sampled_support hc hw hr ha S ok ho hs⟩
theorem log_forged {P T:Log} {pub:Public} {a:Stage} {prev root:Digest}
    {r:CompactB.Reader} {o:Opened}
    (h:OpenLog (P ++ T) pub a root prev r o)
    (hc : ¬Bad (P ++ T)) (hw : ¬Wide (P ++ T)) (hr:BoundRoot P root)
    (S:Finset (Site a)) (ok:OpenRow→Prop) (ho : ∀ row∈o.rows,ok row)
    (hs : ∀ u:Site a,∀ row:OpenRow,u.val=row.index→ ok row →
      ∀ d,named P a root (height a) row.index
        (leafKey a row.index row.setup row.body,d)→u∈S)
    {n:ℕ} (z:Digest→Stream a→Plan n) (t:Fin n→Digest)
    (hi : ∀ v:Stream a,o.challenge.extensions=List.ofFn v →
      Includes T (answer (z o.challenge.draw v) t)) :
    ∃ v:Stream a,(∀ i,(address a o.challenge.draw i,v i)∈P ++ T) ∧
      ((o.challenge.draw,v),t)∈forged (P:=P) root z S:=by
  obtain ⟨hg,v,he,hm,hu⟩:=log_open h hc hw hr S ok ho hs
  refine ⟨v,hm,?_⟩
  simp only [forged,mem_filter,mem_univ,true_and]
  exact ⟨hg,fun i => (hu i).imp_right (change_suffix (hi v he))⟩
end
end Lvm6.ProjectedShort
