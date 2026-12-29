import ProjectedSwitchLogged
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedTranscript ProjectedLedger ProjectedParser
open ProjectedParser.Bound (success)
open CompactB (Reader)
open Lvm.FS (Bytes)
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
variable {L:Log} {a:Stage} {root:Digest} {r s:Reader} {d j:ℕ}
  {u v:Digest} {ns ys:List Node} {ps:List ℕ}
private theorem sibling_span (h:sibling r d=some (u,s)) :
    r.next≤s.next∧s.next≤r.next + 256:=by
  unfold sibling at h
  split at h
  · rename_i hd
    rw [← (Prod.mk.inj (Option.some.inj h)).2]
    change r.next≤r.next + d∧r.next + d≤r.next + 256
    omega
  · contradiction
private theorem branch_span (h:branch d j ns r=some (u,v,s)) :
    r.next≤s.next∧s.next≤r.next + 256:=by
  unfold branch at h
  split at h
  · rw [← (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).2]
    exact ⟨le_rfl,Nat.le_add_right ..⟩
  · obtain ⟨⟨z,t⟩,ht,he⟩:=Option.map_eq_some_iff.mp h
    rw [← (Prod.mk.inj (Prod.mk.inj he).2).2]
    exact sibling_span ht
  · obtain ⟨⟨z,t⟩,ht,he⟩:=Option.map_eq_some_iff.mp h
    rw [← (Prod.mk.inj (Prod.mk.inj he).2).2]
    exact sibling_span ht
  · contradiction
private theorem parents_span (h:success L (readParents a d ns ps r) (ys,s)) :
    r.next≤s.next∧s.next≤r.next + 256 * ps.length:=by
  induction ps generalizing r ys with
  | nil =>
    have he:(([]:List Node),r)=(ys,s):=Option.some.inj (Option.some.inj h)
    simp [(Prod.mk.inj he).2]
  | cons j js ih =>
    rw [readParents] at h
    split at h
    · exact (Bound.reject_false h).elim
    · rename_i u v r' hb
      obtain ⟨d',_,ht⟩:=Bound.success_next (Bound.success_weaken h)
      obtain ⟨⟨y,last⟩,hy,he⟩:=Bound.success_applyOpt ht
      simp only [Option.some.injEq,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩:=he
      have h₀:=branch_span hb
      have h₁:=ih hy
      rw [List.length_cons]; omega
private theorem climb_span (h:success L (climb a d ns r root) s) :
    r.next≤s.next∧s.next≤r.next + 256 * (d * a.draws):=by
  induction d generalizing r ns with
  | zero =>
    rw [climb] at h
    split at h
    · have he:r=s:=Option.some.inj (Option.some.inj h)
      simp [he]
    · exact (Bound.reject_false h).elim
  | succ d ih =>
    rw [climb] at h
    split at h
    · rename_i hp
      obtain ⟨⟨y,t⟩,hy,ht⟩:=Bound.success_next (Bound.success_weaken h)
      have h₀:=parents_span hy
      have h₁:=ih ht
      dsimp only at h₁
      rw [Nat.succ_mul d a.draws]
      omega
    · exact (Bound.reject_false h).elim
def bodyAt (a:Stage) (p:Bytes) (i:ℕ):Bytes :=
  (decodeBody a ((p.drop (i * rowBytes a)).take (rowBytes a))).getD []
private theorem block_slice {n m k:ℕ} (hm:m+k≤n) :
    ((byteBlock r n).drop m).take k=byteBlock {r with next:=r.next+8*m} k:=by
  apply List.ext_getElem
  · rw [List.length_take,List.length_drop,block_len,block_len]; omega
  intro i hi hj
  simp only [List.getElem_take,List.getElem_drop,byteBlock,List.getElem_ofFn]
  rw [Nat.mul_add,Nat.add_assoc]
private theorem row_span {row:OpenRow} (h:success L (readRow a j r) (row,s)) :
    s.input=r.input∧s.next=r.next + 8 * rowBytes a ∧
    decodeBody a (byteBlock r (rowBytes a))=some row.body:=by
  simp only [readRow,wireBody_eq] at h
  split at h
  · exact (Bound.reject_false h).elim
  · rename_i p r' hr
    split at h
    · exact (Bound.reject_false h).elim
    · rename_i body hb
      obtain ⟨ds,_,hd⟩:=Bound.success_next h
      obtain ⟨d,_,he⟩:=Bound.success_applyOpt hd
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj he)
      obtain ⟨hp,_,hi,hn,_⟩:=readBytes_spec hr
      rw [hp] at hb
      exact ⟨hi,hn,hb⟩
variable {rs:List OpenRow}
private theorem rows_span (h:success L (readRows a ps r) (rs,s)) :
    s.next=r.next + 8 * (ps.length * rowBytes a) ∧
    ∀ n,s.next≤r.next + 8*n → ∀ i:Fin rs.length,
      bodyAt a (byteBlock r n) i.val=(rs.get i).body:=by
  induction ps generalizing r rs with
  | nil =>
    have he:(([]:List OpenRow),r)=(rs,s):=Option.some.inj (Option.some.inj h)
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
    exact ⟨by simp,fun _ _ i => Fin.elim0 i⟩
  | cons j js ih =>
    rw [readRows] at h
    obtain ⟨⟨row,t⟩,hr,ht⟩:=Bound.success_next (Bound.success_weaken h)
    obtain ⟨⟨xs,last⟩,hy,he⟩:=Bound.success_applyOpt ht
    simp only [Option.some.injEq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩:=he
    obtain ⟨hi,hnext,hb⟩:=row_span hr
    obtain ⟨hn,hbody⟩:=ih hy
    dsimp only at hn hbody
    constructor
    · rw [List.length_cons,Nat.succ_mul js.length]; omega
    intro n hfit i
    have hw:rowBytes a≤n:=by omega
    refine Fin.cases ?_ (fun k => ?_) i
    · change bodyAt a (byteBlock r n) 0=row.body
      rw [bodyAt,Nat.zero_mul,block_slice (by omega),Nat.mul_zero,Nat.add_zero,hb]
      rfl
    · change bodyAt a (byteBlock r n) (k.val+1)=(xs.get k).body
      have hp:(byteBlock r n).drop (rowBytes a)=byteBlock t (n-rowBytes a):=by
        have hs:t={r with next:=r.next + 8*rowBytes a}:=by
          cases t; cases r; simp_all only
        rw [hs,← block_slice (n:=n) (by omega),List.take_of_length_le (by simp)]
      rw [← hbody (n-rowBytes a) (by omega) k,← hp,bodyAt,bodyAt,List.drop_drop,Nat.succ_mul,
        Nat.add_comm (k.val * rowBytes a)]
theorem payload_span {pub:Public} {prev:Digest} {o:Opened}
    (h:OpenLog L pub a root prev r o) :
    o.carry.payload.length < 2^64 ∧ ∀ i:Fin o.rows.length,
      bodyAt a o.carry.payload i.val=(o.rows.get i).body:=by
  obtain ⟨tmp,n,ht,hp,hl⟩:=h.rows
  unfold ProjectedParser.opening authCost at ht
  dsimp only at ht
  split at ht
  · rename_i hpos
    obtain ⟨⟨ys,r'⟩,hr,ht'⟩:=Bound.success_next (Bound.success_weaken ht)
    obtain ⟨last,hc,he⟩:=Bound.success_applyOpt ht'
    obtain ⟨hn,hbody⟩:=rows_span hr
    obtain ⟨h₀,h₁⟩:=climb_span hc
    dsimp only at h₀ h₁
    have hq:a.draws≤25:=by cases a <;> decide
    cases hg:takeBits last (tmp.next+8*((last.next-tmp.next+7)/8)-last.next) with
    | none => simp [hg] at he
    | some slack =>
      obtain ⟨b,tmp'⟩:=slack
      simp [hg] at he
      obtain ⟨hrow,hbytes⟩:=he.2
      constructor
      · rw [hl]
        have hp:=le_trans hpos hq
        cases a <;> simp only [height,Stage.draws,rowBytes] at * <;> omega
      · have hh:=hbody n (by omega)
        rw [hp]
        exact hrow ▸ hh
  · exact (Bound.reject_false ht).elim
end
end Lvm6.ProjectedSwitch
