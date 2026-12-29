import ProjectedAncestors
namespace Lvm6.ProjectedPending
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedParser
open ProjectedSampling ProjectedCoins Finset
open Lvm.FS (Bytes win)
open Quad.Tasks.Pay
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4600
theorem label_small (t:Ticket):(layout t).1 < 2^64:=by cases t <;> decide
theorem in_order (t:Ticket):t∈order:=by cases t <;> simp [order]
theorem label_inj:Function.Injective (fun t => (layout t).1):=by
  have h:(order.map fun t => (layout t).1).Nodup:=by
    have h₁:=ticket_spec.2.1
    rw [← layout_exact,List.map_map] at h₁
    exact h₁
  exact fun t u => List.inj_on_of_nodup_map h (in_order t) (in_order u)
def frame (P:Log) (q:ByteArray) (t:Ticket) (d:Digest) (p:Bytes):Prop :=
  p.length < 2^64 ∧ ∃ lo hi z i,i < 2^32∧q=coinKey z i ∧
    (seedKey lo hi (layout t).1 d p,z)∈P
theorem frame_unique {P:Log} {q:ByteArray} {t t':Ticket} {d d':Digest}
    {p p':Bytes} (hc : ¬Bad P) (ha:frame P q t d p) (hb:frame P q t' d' p') :
    t=t'∧d=d'∧p=p':=by
  obtain ⟨hp,l,h,z,i,hi,rfl,hz⟩:=ha
  obtain ⟨hp',l',h',z',i',hi',he,hz'⟩:=hb
  have hz₁:=(coin_inj (by omega) (by omega) he).1
  have hn:(P.map Prod.snd).Nodup:=by by_contra h₁; exact hc (.inr (.inl h₁))
  obtain ⟨ht,hp₀⟩:=seed_unique (label_small t) (label_small t') hp hp'
    (congrArg Prod.fst (List.inj_on_of_nodup_map hn hz hz' hz₁))
  exact ⟨label_inj ht,hp₀⟩
abbrev Decide := ∀ P:Log,Past P→Ticket→Digest→Bytes→Move
def strategy (f:Decide):Strategy:=fun P q v =>
  if h : ∃ a:Ticket × Digest × Bytes,frame P q a.1 a.2.1 a.2.2
  then f P v h.choose.1 h.choose.2.1 h.choose.2.2 else .skip
theorem selected (f:Decide) {P:Log} {q:ByteArray} {t:Ticket}
    {d:Digest} {p:Bytes} (hc : ¬Bad P) (h:frame P q t d p) (v:Past P) :
    strategy f P q v=f P v t d p:=by
  have he : ∃ a:Ticket × Digest × Bytes,frame P q a.1 a.2.1 a.2.2:=⟨(t,d,p),h⟩
  obtain ⟨h₁,h₂,h₃⟩:=frame_unique hc he.choose_spec h
  rw [strategy,dite_eq_left he,h₁,h₂,h₃]
theorem picked {f:Decide} {P R:Log} {pub:Public} {prev:Digest} {t:Ticket} {e:ProjectedParser.Event}
    (hc : ¬Bad (P ++ (coinKey e.seed e.nonce,e.draw)::R))
    (hb:Extra.bank (post (strategy f)) (P ++ (coinKey e.seed e.nonce,e.draw)::R) < 1)
    (hv:Valid (P ++ (coinKey e.seed e.nonce,e.draw)::R) pub prev t e)
    (hp:e.payload.length < 2^64) :
    ∃ v:Past P,ProjectedSetup.agrees (earlierKeys P) (P ++ (coinKey e.seed e.nonce,e.draw)::R) v ∧
    (chosen P (coinKey e.seed e.nonce) e.draw (f P v t prev e.payload)).value
      (P ++ (coinKey e.seed e.nonce,e.draw)::R) < 1:=by
  have hseed:=ProjectedShort.earlier_entry hc hv.seed (by decide:0 < 1)
    (Extends.step hv.nonce (previous_coin ..))
  have h:frame P (coinKey e.seed e.nonce) t prev e.payload :=
    ⟨hp,pub.lo,pub.hi,e.seed,e.nonce,hv.small,rfl,hseed⟩
  obtain ⟨v,ha,he⟩:=bank_witness (q:=coinKey e.seed e.nonce) (S:=R)
    (select_nonce e.seed hv.small) hb
  rw [selected f (clean_prefix hc) h] at he
  exact ⟨v,ha,he⟩
def expandPast {P:Log} (v:Past P) (t:Ticket) (d:Digest):List Digest :=
  (keys t d).map fun k => if h:k∈prior P then v ⟨k,h⟩ else d
theorem keys_in_prior {P:Log} (t:Ticket) {d:Digest} (hd:d∈P.map Prod.snd)
    {k:ByteArray} (h:k∈keys t d):k∈prior P:=by
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h
  have hi':=List.mem_range.mp hi
  refine mem_biUnion.mpr ⟨d,List.mem_toFinset.mpr hd,?_⟩
  have ht:counterBase t=2^62∧(layout t).2≤154 ∨
      counterBase t=2^63∧(layout t).2≤5:=by cases t <;> decide
  rcases ht with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr (hi'.trans_le h₂),by rw [h₁]⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr (hi'.trans_le h₂),by rw [h₁]⟩)
theorem from_past {P L:Log} {v:Past P} {pub:Public} {d:Digest} {t:Ticket} {e:ProjectedParser.Event}
    (hc : ¬Bad L) (ha:ProjectedSetup.agrees (earlierKeys P) L v)
    (he:Valid L pub d t e) (hd:e.draw∈P.map Prod.snd) :
    expandPast v t e.draw=e.extensions:=by
  apply List.ext_getElem
  · rw [expandPast,List.length_map,he.expanded.length_eq]
  intro i hi hj
  have hk:i < (keys t e.draw).length:=by simpa only [expandPast,List.length_map] using hi
  have hp:=keys_in_prior t hd (List.getElem_mem hk)
  have hr:=he.expanded.get (i:=i) hk hj
  simp only [expandPast,List.getElem_map,dite_eq_left hp]
  exact ha _ _ (lookup_mem hc hr)
end
end Lvm6.ProjectedPending
