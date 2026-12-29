import ProjectedReplay
namespace Lvm6.ProjectedParser
open RecursionFast ProjectedLedger
open Lvm.FS (Bytes)
open CompactB (Reader)
open Lvm6.ProjectedParser.Bound (success)
def AuthPath (L:Log) (a:Stage) (root:Digest):ℕ→ℕ→Digest→Prop
  | 0,j,v => j=0∧v=root
  | d+1,j,v => ∃ l r raw:Digest,(if j%2=0 then l else r)=v ∧
    (parentKey a d (j/2) l r,raw)∈L∧AuthPath L a root d (j/2) (trim (widthAt a d) raw)
structure LeafLog (L:Log) (a:Stage) (row:OpenRow):Prop where
  setup:List.Forall₂ (fun k d => (k,d)∈L) (setupKeys a row.index) row.setup
  body : ∃ p,decodeBody a p=some row.body
  hashed : ∃ d,(leafKey a row.index row.setup row.body,d)∈L ∧
    trim (widthAt a (height a)) d=row.digest
theorem row_logged {L:Log} {a:Stage} {j:ℕ} {r s:Reader} {row:OpenRow}
    (h:success L (readRow a j r) (row,s)):row.index=j∧LeafLog L a row:=by
  simp only [readRow,wireBody_eq] at h
  split at h
  · exact (Bound.reject_false h).elim
  · rename_i p r' hr
    split at h
    · exact (Bound.reject_false h).elim
    · rename_i body hb
      obtain ⟨ds,hs,hd⟩:=Bound.success_next h
      obtain ⟨d,hq,he⟩:=Bound.success_applyOpt hd
      rw [← (Prod.mk.inj (Option.some.inj he)).1]
      exact ⟨rfl,Bound.success_many (Bound.success_weaken hs),⟨p,hb⟩,d,Bound.success_ask hq,rfl⟩
theorem rows_logged {L:Log} {a:Stage} {ps:List ℕ} {r s:Reader} {rows:List OpenRow}
    (h:success L (readRows a ps r) (rows,s)) :
    rows.map OpenRow.index=ps ∧ ∀ row∈rows,LeafLog L a row:=by
  induction ps generalizing r rows with
  | nil =>
    have he:(([]:List OpenRow),r)=(rows,s):=Option.some.inj (Option.some.inj h)
    rw [← (Prod.mk.inj he).1]; simp
  | cons j js ih =>
    rw [readRows] at h
    obtain ⟨⟨row,tail⟩,hr,ht⟩:=Bound.success_next (Bound.success_weaken h)
    obtain ⟨⟨ys,last⟩,hy,he⟩:=Bound.success_applyOpt ht
    simp only [Option.some.injEq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩:=he
    obtain ⟨hidx,hrow⟩:=row_logged hr
    obtain ⟨hids,hys⟩:=ih hy
    refine ⟨by rw [List.map_cons,hidx,hids],?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact hrow
    · exact hys _ he
theorem dedup_nodup : ∀ xs:List ℕ,xs.eraseDups.Nodup
  | [] => by simp
  | x::xs => by
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,dedup_nodup _⟩
termination_by xs => xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le ..)
theorem lookup_present {xs:List Node} {j:ℕ} {d:Digest}
    (hn:(xs.map Prod.fst).Nodup) (hm:(j,d)∈xs):xs.lookup j=some d:=by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with rfl|hm
    · exact List.lookup_cons_self
    rw [List.map_cons,List.nodup_cons] at hn
    have hne:j≠x.1:=by
      intro he
      exact hn.1 (he ▸ List.mem_map_of_mem (f:=Prod.fst) hm)
    rw [List.lookup_cons,show (j == x.1)=false by simpa using hne]
    exact ih hn.2 hm
theorem branch_keeps {xs:List Node} {width j:ℕ} {v l u:Digest} {r s:Reader}
    (hm:xs.lookup j=some v) (h:branch width (j/2) xs r=some (l,u,s)) :
    (if j%2=0 then l else u)=v:=by
  unfold branch at h
  by_cases he:j%2=0
  · have hleft:xs.lookup (2*(j/2))=some v:=by rw [show 2*(j/2)=j by omega,hm]
    rw [ite_eq_left he]
    cases hright:xs.lookup (2*(j/2)+1) with
    | some d =>
      simp [hleft,hright] at h
      exact h.1.symm
    | none =>
      simp only [hleft,hright,Option.map_eq_some_iff] at h
      obtain ⟨z,hz,heq⟩:=h
      exact (Prod.mk.inj heq).1.symm
  · have hright:xs.lookup (2*(j/2)+1)=some v:=by rw [show 2*(j/2)+1=j by omega,hm]
    rw [ite_eq_right he]
    cases hleft:xs.lookup (2*(j/2)) with
    | some d =>
      simp [hleft,hright] at h
      exact h.2.1.symm
    | none =>
      simp only [hleft,hright,Option.map_eq_some_iff] at h
      obtain ⟨z,hz,heq⟩:=h
      exact (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
theorem parents_logged {L:Log} {a:Stage} {d:ℕ} {ns out:List Node} {ps:List ℕ}
    {r s:Reader} (h:success L (readParents a d ns ps r) (out,s)) :
    out.map Prod.fst=ps ∧
    ∀ j∈ps,∃ l u raw r₀ r₁,branch (widthAt a (d+1)) j ns r₀=some (l,u,r₁) ∧
      (parentKey a d j l u,raw)∈L∧(j,trim (widthAt a d) raw)∈out:=by
  induction ps generalizing r out with
  | nil =>
    have he:(([]:List Node),r)=(out,s):=Option.some.inj (Option.some.inj h)
    rw [← (Prod.mk.inj he).1]; simp
  | cons j js ih =>
    rw [readParents] at h
    split at h
    · exact (Bound.reject_false h).elim
    · rename_i l u r' hb
      obtain ⟨d',hd,ht⟩:=Bound.success_next (Bound.success_weaken h)
      obtain ⟨⟨ys,last⟩,hy,he⟩:=Bound.success_applyOpt ht
      simp only [Option.some.injEq,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩:=he
      obtain ⟨hidx,hys⟩:=ih hy
      refine ⟨by rw [List.map_cons,hidx],?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact ⟨l,u,d',r,r',hb,Bound.success_ask hd,List.mem_cons_self ..⟩
      · obtain ⟨l₀,u₀,raw,r₀,r₁,h₀,h₁,h₂⟩:=hys i hi
        exact ⟨l₀,u₀,raw,r₀,r₁,h₀,h₁,List.mem_cons_of_mem _ h₂⟩
theorem climb_logged {L:Log} {a:Stage} {root:Digest} {ns:List Node} {d:ℕ} {r s:Reader}
    (h:success L (climb a d ns r root) s) (hn:(ns.map Prod.fst).Nodup) :
    ∀ j v,(j,v)∈ns→AuthPath L a root d j v:=by
  induction d generalizing ns r with
  | zero =>
    rw [climb] at h
    split at h
    · rename_i he
      subst ns
      intro j v hv
      exact Prod.mk.inj (List.mem_singleton.mp hv)
    · exact (Bound.reject_false h).elim
  | succ d ih =>
    rw [climb] at h
    split at h
    · obtain ⟨⟨ys,r'⟩,hp,hc⟩:=Bound.success_next (Bound.success_weaken h)
      obtain ⟨hpos,hhash⟩:=parents_logged hp
      have hn':(ys.map Prod.fst).Nodup:=by rw [hpos]; exact dedup_nodup _
      intro j v hv
      have hm:j/2∈(ns.map fun x => x.1/2).eraseDups :=
        List.mem_eraseDups.mpr (List.mem_map_of_mem (f:=fun x => x.1/2) hv)
      obtain ⟨l,u,raw,r₀,r₁,h₀,h₁,h₂⟩:=hhash (j/2) hm
      exact ⟨l,u,raw,branch_keeps (lookup_present hn hv) h₀,h₁,ih hc hn' _ _ h₂⟩
    · exact (Bound.reject_false h).elim
structure Authenticated (L:Log) (a:Stage) (root:Digest) (ds:List Digest)
    (rows:List OpenRow):Prop where
  indices:rows.map OpenRow.index=sortedUnique (positions a ds)
  paths : ∀ row∈rows,LeafLog L a row∧AuthPath L a root (height a) row.index row.digest
theorem opening_logged {L:Log} {a:Stage} {root:Digest} {ds:List Digest} {r:Reader}
    {rows:List OpenRow} {n:ℕ}
    (h:success L (opening a ds root r) (rows,n)) :
    Authenticated L a root ds rows:=by
  unfold opening authCost at h
  dsimp only at h
  split at h
  · obtain ⟨⟨ys,r'⟩,hr,ht⟩:=Bound.success_next (Bound.success_weaken h)
    obtain ⟨last,hc,he⟩:=Bound.success_applyOpt ht
    obtain ⟨hpos,hys⟩:=rows_logged hr
    have heq:ys=rows:=by
      cases hg:takeBits last (r.next+8*((last.next-r.next+7)/8)-last.next) with
      | none => simp [hg] at he
      | some slack =>
        obtain ⟨b,tmp⟩:=slack
        simp [hg] at he
        exact he.2.1
    subst rows
    have hn:((ys.map fun row => (row.index,row.digest)).map Prod.fst).Nodup:=by
      rw [List.map_map]
      change (ys.map OpenRow.index).Nodup
      rw [hpos]
      exact dedup_nodup _
    refine ⟨hpos,fun row hrow => ⟨hys row hrow,?_⟩⟩
    exact climb_logged hc hn _ _ (List.mem_map_of_mem (f:=fun row => (row.index,row.digest)) hrow)
  · exact (Bound.reject_false h).elim
theorem OpenLog.auth {L:Log} {pub:Public} {d root:Digest} {r:Reader}
    {a:Stage} {o:Opened} (h:OpenLog L pub a root d r o) :
    Authenticated L a root o.challenge.extensions o.rows:=by
  obtain ⟨_,_,ht,_⟩:=h.rows
  exact opening_logged ht
theorem Authenticated.cover {L:Log} {a:Stage} {root:Digest}
    {ds:List Digest} {rows:List OpenRow}
    (h:Authenticated L a root ds rows) {j:ℕ} (hj:j∈positions a ds) :
    ∃ row∈rows,row.index=j∧LeafLog L a row∧AuthPath L a root (height a) j row.digest:=by
  have hm:j∈rows.map OpenRow.index:=by
    rw [h.indices]
    simp [sortedUnique,hj]
  obtain ⟨row,hrow,he⟩:=List.mem_map.mp hm
  subst j
  exact ⟨row,hrow,rfl,h.paths row hrow⟩
theorem ParsedLog.authentication {L:Log} {pub:Public} {prev:Digest} {packet:ByteArray}
    {o:Opening} (h:ParsedLog L pub prev packet o) :
    Authenticated L .outer pub.root o.core.first.challenge.extensions o.core.first.rows ∧
    Authenticated L .middle (Lvm.FS.dg o.core.switch.payload)
      o.core.second.challenge.extensions o.core.second.rows:=by
  obtain ⟨_,first⟩:=h.core.first
  obtain ⟨_,_,_,_,second⟩:=h.core.stage
  exact ⟨first.auth,second.auth⟩
end Lvm6.ProjectedParser
