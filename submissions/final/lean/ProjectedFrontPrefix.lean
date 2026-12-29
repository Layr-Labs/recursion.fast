import ProjectedFront
import ProjectedPackStage
import ProjectedLateWire
import ProjectedSwitchStable

-- ProjectedFrontTransfer.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V KBB KBB.Four ProjectedPack
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
noncomputable section
private theorem split_bind {α β:Type} {p:VerifierProgram α} {f:α→VerifierProgram β}
    {t u:List Val} {b:β} (h:replayP (p >>= f) t=some (b,u)) :
    ∃ a v,replayP p t=some (a,v)∧replayP (f a) v=some (b,u):=by
  change replayP (p.bind f) _=_ at h
  rw [replayP_bind] at h
  obtain ⟨⟨a,v⟩,ha,hb⟩:=Option.bind_eq_some_iff.mp h
  exact ⟨a,v,ha,hb⟩
private theorem draw_log {α:Type} (n:ℕ) (f:List E→VerifierProgram α)
    {t u:List Val} {a:α} (h:replayP (drawN n f) t=some (a,u)) :
    ∃ xs v,xs.length=n∧t=xs.map Val.c ++ v∧replayP (f xs) v=some (a,u):=by
  induction n generalizing f t with
  | zero => exact ⟨[],t,rfl,rfl,h⟩
  | succ n ih =>
    rw [drawN] at h
    cases t with
    | nil => cases h
    | cons x xs =>
      cases x with
      | c c =>
        obtain ⟨ys,v,hy,he,hv⟩:=ih (fun cs => f (c::cs)) (t:=xs) h
        exact ⟨c::ys,v,by simp [hy],by rw [he]; rfl,hv⟩
      | _ => cases h
theorem grp_log {P:E→Prop} [DecidablePred P] {n:ℕ} {t u:List Val} {z:List E2}
    (h:replayP (grp6P P n) t=some (z,u)) :
    ∃ nonce head tail,tail.length=n∧P head ∧
      t = .e nonce :: .c head :: (tail.map Val.c ++ u)∧z=(head::tail).map e2OfE:=by
  unfold grp6P at h
  obtain ⟨nonce,v,hr,hd⟩:=split_bind h
  have hv:t = .e nonce :: v:=by
    cases t with
    | nil => cases hr
    | cons x t =>
      cases x <;> cases hr
      rfl
  subst t
  unfold draws6P at hd
  cases v with
  | nil => cases hd
  | cons x xs =>
    cases x with
    | c c =>
      change replayP (if P c then drawN n (fun cs => .ret (e2OfE c :: cs.map e2OfE))
        else .fail) xs=_ at hd
      split at hd
      · rename_i hc
        obtain ⟨ys,v,hy,he,hv⟩:=draw_log _ _ hd
        rw [replayP] at hv
        cases hv
        exact ⟨nonce,c,ys,hy,hc,by rw [he],rfl⟩
      · rw [replayP_fail] at hd
        cases hd
    | _ => cases hd
private theorem read_log {t u:List Val} {y:E2} (h:replayP e2Read t=some (y,u)) :
    ∃ x,t = .e x :: u∧y=e2OfE x:=by
  cases t with
  | nil => cases h
  | cons x t =>
    cases x <;> cases h
    exact ⟨_,rfl,rfl⟩
def coords (zs:List E2):Point:=fun i => zs.getD i.val 0
theorem of_coords {zs:List E2} (h:zs.length=22):List.ofFn (coords zs)=zs:=by
  apply List.ext_getElem
  · rw [List.length_ofFn,h]
  · intro i hi hi'
    rw [List.getElem_ofFn,coords,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']; rfl
def points (ds:List E):Points :=
  (coords ((ds.map e2OfE).take 22),coords ((ds.map e2OfE).drop 22))
structure Commitment where
  bind:E
  nonce:E
  draws:List E
  y₀:E
  y₁:E
namespace Commitment
def vals (c:Commitment):List Val :=
  [.cap 23 64,.c c.bind,.e c.nonce] ++ c.draws.map Val.c ++ [.e c.y₀,.e c.y₁]
def u (c:Commitment):=points c.draws
def y (c:Commitment):E2 × E2:=(e2OfE c.y₀,e2OfE c.y₁)
def claims (c:Commitment):=(probe c.u.1 c.y.1,probe c.u.2 c.y.2)
end Commitment
theorem commit_log {t u:List Val} {cs:StackClaim6 × StackClaim6}
    (h:replayP ProgB.commitB t=some (cs,u)) :
    ∃ c:Commitment,c.draws.length=44∧t=c.vals ++ u∧cs=c.claims:=by
  unfold ProgB.commitB at h
  obtain ⟨_,a,hcap,h⟩:=split_bind h
  obtain ⟨_,b,hsep,h⟩:=split_bind h
  obtain ⟨z,v,hz,h⟩:=split_bind h
  obtain ⟨y,w,hy,h⟩:=split_bind h
  obtain ⟨y',v',hy',h⟩:=split_bind h
  obtain ⟨p,hp,ey⟩:=read_log hy
  obtain ⟨q,hq,ey'⟩:=read_log hy'
  rw [grp6_eq_P] at hz
  obtain ⟨nonce,hd,tl,h₁,_,ht,hdz⟩:=grp_log hz
  have hc:t = .cap 23 64 :: a:=by
    cases t with
    | nil => cases hcap
    | cons x t =>
      cases x with
      | cap ht w =>
        change (if 23=ht∧64=w then some ((),t) else none)=_ at hcap
        split at hcap
        · rename_i hh
          obtain ⟨rfl,rfl⟩:=hh
          cases hcap; rfl
        · cases hcap
      | _ => cases hcap
  have hb : ∃ d,a = .c d :: b:=by
    cases a with
    | nil => cases hsep
    | cons x a =>
      cases x <;> cases hsep
      exact ⟨_,rfl⟩
  obtain ⟨d,ha⟩:=hb
  have hn:(hd::tl).length=44:=by rw [List.length_cons,h₁]; rfl
  have he₁:=of_coords (zs:=((hd::tl).map e2OfE).take 22)
    (by rw [List.length_take,List.length_map,hn]; decide)
  have he₂:=of_coords (zs:=((hd::tl).map e2OfE).drop 22)
    (by rw [List.length_drop,List.length_map,hn])
  cases h
  refine ⟨⟨d,nonce,hd::tl,p,q⟩,hn,?_,?_⟩
  · simp only [hc,ha,ht,hp,hq,Commitment.vals,List.map_cons,List.cons_append,
      List.nil_append,List.append_assoc]
  · change ((fun pt => eqPt (z.take 22) pt,y),(fun pt => eqPt (z.drop 22) pt,y'))=_
    rw [hdz,ey,ey']
    simp only [Commitment.claims,probe,Commitment.u,Commitment.y,points,he₁,he₂]
theorem batch_log {t:List Val} {fin b:StackClaim6} {cs:List StackClaim6}
    (h:replayP (ProgB.ringPhaseB P17B fin cs) t=some (b,[])) :
    ∃ nonce z,t=[.e nonce,.c z]∧powOKT Params17BS.batchT z ∧
      b=ProgB.claimOfBH fin cs (e2OfE z):=by
  unfold ProgB.ringPhaseB at h
  obtain ⟨_,v,h₀,h⟩:=split_bind h
  obtain ⟨r,u,hr,h⟩:=split_bind h
  unfold VerifierProgram.require at h₀
  rw [ite_eq_left ProgB.ringOKB_ctl.1] at h₀
  cases h₀
  unfold grp6T at hr
  obtain ⟨n,z,ds,hd,hp,ht,hz⟩:=grp_log hr
  have hds:=List.length_eq_zero_iff.mp hd
  subst ds
  subst r
  cases h
  exact ⟨n,z,ht,hp,rfl⟩
structure Parts where
  y:E
  probes:Commitment
  p:Four.FrontOut
  fin:StackClaim6
  nonce:E
  batch:E
def Parts.out (a:Parts):PhaseOutput:=(a.fin,afterFrob base6.Ti a.p)
def Parts.claims (a:Parts):List StackClaim6:=six a.probes.u a.probes.y a.out
def Parts.combined (a:Parts):=Ring.batch (e2OfE a.batch) a.claims
theorem Parts.size (a:Parts):a.claims.length=6:=rfl
structure Replay (x:Hdr) (tr:List Val) (a:Parts):Prop where
  draws:a.probes.draws.length=44
  arithmetic : ∃ v w,tr = .e a.y :: (a.probes.vals ++ v) ∧
    replayP (Four.front base6.Ti x (e2OfE a.y)) v=some (a.p,w) ∧
    replayP (frobEndBFour a.p.1.1.1 (PhB.wBitOf a.p.2)) w =
      some (a.fin,[.e a.nonce,.c a.batch])
  gate:powOKT Params17BS.batchT a.batch
theorem replay_parts {x:Hdr} {tr:List Val} {b:StackClaim6}
    (h:replayP (spec x) tr=some (b,[])) :
    ∃ a:Parts,Replay x tr a∧b=a.combined:=by
  unfold spec at h
  obtain ⟨y,r,hy,h⟩:=split_bind h
  obtain ⟨cs,v,hc,h⟩:=split_bind h
  obtain ⟨o,u,ho,h⟩:=split_bind h
  obtain ⟨p,h₀,h₁⟩:=read_log hy
  obtain ⟨c,h₃,h₄,h₅⟩:=commit_log hc
  obtain ⟨n,z,ht,hz,hb⟩:=batch_log h
  unfold openingPhase at ho
  obtain ⟨fw,w,hfw,ho⟩:=split_bind ho
  obtain ⟨fin,u',hf,ho⟩:=split_bind ho
  cases ho
  subst cs
  subst y
  refine ⟨⟨p,c,fw,fin,n,z⟩,⟨h₃,⟨v,w,by rw [h₀,h₄],hfw,?_⟩,hz⟩,hb⟩
  rwa [ht] at hf
theorem CheckedLog.parts {L:Log} {vk c:Digest} {p:Proof} {x:Checked}
    (h:CheckedLog L vk c p x) :
    ∃ (st:Digest) (s:NS) (a:Parts),(∀ k,(driveN p (levsB P17B) items (initial st) k).runLog L =
      (k s).runLog L)∧s.st=x.prev∧Replay (view p) (s.acc.reverse.map (NV.val p)) a ∧
      x.claim.dec=a.combined:=by
  obtain ⟨_,st,s,_,_,_,_,_,hs,_,_,hd,hr⟩:=h.traced
  obtain ⟨a,ha,hc⟩:=replay_parts hr
  exact ⟨st,s,a,hd,hs,ha,hc⟩
open ProjectedMatrix.Puncture
open scoped Classical
theorem stage {R:Outer} {D:decoder} {a:Parts} {b:StackClaim6}
    (hr:Valid R) (hd:Function.LeftInverse D (linear R)) (hb:b=a.combined)
    (Y:WireWord) (t η:E2)
    (hu:a.probes.u∉collide (candidates R Y))
    (hz:e2OfE a.batch∉(candidates R Y).biUnion (batchBad a.claims))
    (hη:η∉(candidates R Y).biUnion (bad (weights b) b.2 t))
    (W:Group E2 16 (2^22))
    (hv:valid (code R) (sites Y) 211977 D (ProjectedPack.initial Y (weights b) b.2 t η) W) :
    let m:=unpackRows D W
    let S:=pinned (candidates R Y) a.probes.u a.probes.y
    S.card≤1∧encoded R m=W∧from47 (to47 m)=m ∧
    (∀ r,legal (fun s => restore m s r))∧m∈S∧phaseHolds a.out (stack (restore m)):=by
  subst b
  have hp:=(stage_transfer hr hd Y).2 _ hu a.probes.y
  have hm:=hp.2 base6.Ti a.p a.fin
  have hh:=hm.2 _ hz t
  exact ⟨hp.1,hh.2 _ hη W hv⟩
end
end Lvm6.ProjectedFront
end

-- ProjectedFrontHistory.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
namespace Walk
def runs (L:Log) (a:Step) (s t:NS):=success L (a.fire s) t
variable {L:Log} {p:Proof} {ls:List Lev} {s t:NS}
theorem seq {a b:Step} (h:runs L ((steps p ls).seq a b) s t) :
    ∃ m,runs L a s m∧runs L b m t :=
  Bound.success_next (p:=a.fire s) (k:=b.fire) h
theorem skip (h:runs L (steps p ls).skip s t):s=t :=
  Option.some.inj (Option.some.inj h)
theorem cons {i:Item} {is:List Item}
    (h:runs L ((steps p ls).walk ls (i::is)) s t) :
    ∃ m,runs L ((steps p ls).item ls i) s m∧runs L ((steps p ls).walk ls is) m t :=
  seq (p:=p) (ls:=ls) h
theorem append {is js:List Item}
    (h:runs L ((steps p ls).walk ls (is ++ js)) s t) :
    ∃ m,runs L ((steps p ls).walk ls is) s m∧runs L ((steps p ls).walk ls js) m t:=by
  induction is generalizing s with
  | nil => exact ⟨s,rfl,h⟩
  | cons i is ih =>
    obtain ⟨m,hi,hs⟩:=cons h
    obtain ⟨u,hu,ht⟩:=ih hs
    refine ⟨u,?_,ht⟩
    let a:=((steps p ls).item ls i).fire s
    let b:=((steps p ls).walk ls is).fire
    change success L (a.next b) u
    change a.prog.runLog L=some (some m) at hi
    simp only [success,Bound.next,CompactB.OProg.runLog_bind,hi,Option.bind_some]
    exact hu
theorem read_ok {w:ℕ} (h:runs L (read p w) s t) :
    t={s with off:=s.off+w,buf:=s.buf ++ p.extract s.off (s.off+w),acc := .rd s.off w :: s.acc,nr:=s.nr+1}:=by
  simp only [runs,read] at h
  split at h
  · exact (Bound.reject_false h).elim
  · exact (Option.some.inj (Option.some.inj h)).symm
theorem cap_ok {ht w:ℕ} (h:runs L (cap p ls ht w) s t) :
    t={s with off:=s.off+32*2^capOfL ls ht w,buf:=s.buf ++ p.extract s.off (s.off+32*2^capOfL ls ht w),caps:=s.caps ++ [(s.off,ht,w)],acc := .cap ht w :: s.acc}:=by
  simp only [runs,cap] at h
  split at h
  · exact (Bound.reject_false h).elim
  · exact (Option.some.inj (Option.some.inj h)).symm
theorem draw_ok {chk upd} (h:runs L (draw chk upd) s t) :
    ∃ i:Fin L.length,L[i.val].1=rustKey s.st (bl s.buf) ∧
      select L[i.val].1 = .chain ∧
      t={s with st:=L[i.val].2,buf:=ByteArray.empty,ps:=upd s.ps (answerBits L[i.val].2),acc := .draw L[i.val].2 :: s.acc}:=by
  simp only [runs,draw] at h
  split at h
  · rename_i hs
    obtain ⟨d,hd,he⟩:=Bound.success_applyOpt h
    split at he
    · obtain ⟨i,hi,hq⟩:=List.getElem_of_mem (Bound.success_ask hd)
      exact ⟨⟨i,hi⟩,by rw [hq]; exact request_eq ..,by rw [hq]; exact hs.2,
        by rw [hq]; exact (Option.some.inj he).symm⟩
    · contradiction
  · exact (Bound.reject_false h).elim
def keeps (a:Step):Prop :=
  ∀ {L:Log} {s t:NS},runs L a s t → ∃ xs,t.acc=xs ++ s.acc
variable (p:Proof) (ls:List Lev)
theorem keeps_seq {a b:Step} (ha:keeps a) (hb:keeps b) :
    keeps ((steps p ls).seq a b):=by
  intro L s t h
  obtain ⟨u,hr,ht⟩:=seq (a:=a) (b:=b) h
  obtain ⟨xs,hx⟩:=ha hr
  obtain ⟨ys,hy⟩:=hb ht
  exact ⟨ys++xs,by rw [hy,hx,List.append_assoc]⟩
theorem keeps_read (w:ℕ):keeps (read p w):=by
  intro L s t h
  rw [read_ok h]
  exact ⟨[_],rfl⟩
theorem keeps_draw (chk upd):keeps (draw chk upd):=by
  intro L s t h
  obtain ⟨i,_,_,ht⟩:=draw_ok h
  rw [ht]
  exact ⟨[_],rfl⟩
theorem keeps_skip:keeps (steps p ls).skip:=by
  intro L s t h
  exact ⟨[],by rw [skip h,List.nil_append]⟩
theorem keeps_rep {a:Step} (h:keeps a) (n:ℕ):keeps ((steps p ls).rep a n):=by
  induction n with
  | zero => exact keeps_skip p ls
  | succ _ ih => exact keeps_seq p ls h ih
theorem keeps_pos (ht:ℕ) (ns:List ℕ):keeps ((steps p ls).posRest ht ns):=by
  induction ns with
  | nil => exact keeps_skip p ls
  | cons _ _ ih => exact keeps_seq p ls (keeps_draw _ _) ih
theorem keeps_item (i:Item):keeps ((steps p ls).item ls i):=by
  cases i with
  | E _ | K _ => exact keeps_rep p ls (keeps_read p _) _
  | cap i =>
    intro L s t h
    have he:=cap_ok (p:=p) (ls:=ls) (ht:=(ls.getD i default).ht) (w:=(ls.getD i default).wd) h
    rw [he]
    exact ⟨[_],rfl⟩
  | G _ => exact keeps_seq p ls (keeps_read p _) (keeps_draw _ _)
  | D _ => exact keeps_rep p ls (keeps_draw _ _) _
  | B => exact keeps_draw _ _
  | pos _ _ =>
    refine keeps_seq p ls ?_ (keeps_seq p ls (keeps_read p _) (keeps_seq p ls (keeps_draw _ _) (keeps_pos p ls _ _)))
    intro L s t h
    have ht:{s with ps:=[]}=t:=Option.some.inj (Option.some.inj h)
    subst t
    exact ⟨[],rfl⟩
  | «open» _ =>
    intro L s t h
    exact (Bound.reject_false h).elim
theorem keeps_walk (is:List Item):keeps ((steps p ls).walk ls is):=by
  induction is with
  | nil => exact keeps_skip p ls
  | cons i _ ih => exact keeps_seq p ls (keeps_item p ls i) ih
theorem draws (n:ℕ) (h:runs L ((steps p ls).rep (draw tt keepPs) n) s t)
    (he:s.buf=ByteArray.empty) :
    ∃ is:List (Fin L.length),rustTrace L s.st (List.replicate n []) is t.st ∧
      t.acc=((answers L is).map NV.draw).reverse ++ s.acc ∧
      t.buf=ByteArray.empty∧t.off=s.off:=by
  induction n generalizing s with
  | zero =>
    have ht:=skip (p:=p) (ls:=ls) h
    subst t
    exact ⟨[],rfl,rfl,he,rfl⟩
  | succ n ih =>
    rw [Prims.rep] at h
    obtain ⟨u,h₀,h₁⟩:=seq h
    obtain ⟨i,hi,_,hu⟩:=draw_ok h₀
    subst u
    obtain ⟨is,hpath,ha,hb,ho⟩:=ih h₁ rfl
    refine ⟨i::is,?_,?_,hb,ho⟩
    · rw [List.replicate_succ,rustTrace]
      exact ⟨by rw [hi,he];rfl,hpath⟩
    · rw [ha]
      simp [answers]
theorem one {s t:NS} (h:runs L ((steps p ls).item ls (.E 1)) s t) :
    runs L (read p 16) s t:=by
  obtain ⟨u,hr,hs⟩:=seq (a:=read p 16) (b:=(steps p ls).skip) (p:=p) (ls:=ls) h
  rwa [← skip hs]
theorem ground {g:ℕ} {s t:NS} (h:runs L ((steps p ls).item ls (.G g)) s t) :
    ∃ i:Fin L.length,L[i.val].1=rustKey s.st (bl (s.buf ++ p.extract s.off (s.off+8))) ∧
      select L[i.val].1 = .chain∧t.st=L[i.val].2∧t.buf=ByteArray.empty ∧
      t.off=s.off+8∧t.acc=NV.draw L[i.val].2 :: NV.rd s.off 8 :: s.acc:=by
  obtain ⟨u,hr,hd⟩:=seq (p:=p) (ls:=ls) (a:=read p 8) (b:=draw (pw g) keepPs) h
  obtain ⟨i,hi,hh,ht⟩:=draw_ok hd
  rw [read_ok hr] at ht hi
  exact ⟨i,hi,hh,by rw [ht],by rw [ht],by rw [ht],by rw [ht]⟩
end Walk
open Walk
abbrev Lv:=levsB P17B
def extract (p:Proof) (off len:ℕ):Bytes:=bl (p.extract off (off+len))
theorem extract_len {p:Proof} {off len:ℕ} (h:off+len≤p.size) :
    (extract p off len).length=len:=by
  rw [extract,← size_bl,ByteArray.size_extract]; omega
theorem digest_slice {p:Proof} {off:ℕ} (h:off+32≤p.size) :
    extract p off 32=(digestAt p off).toList:=by
  have hs:dg (extract p off 32)=digestAt p off:=by
    apply Vector.ext
    intro i hi
    simp only [extract,bl_extract',dg,Lvm.digestAt,Vector.getElem_ofFn]
    rw [get!_bl,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_take,ite_eq_left hi,List.getElem?_drop]
  exact (ProjectedShort.payload_digest _ (extract_len h)).symm.trans (congrArg Vector.toList hs)
def introItems:List Item:=[.E 1,.cap 0,.B]
def probes:List Item:=[.G (P17B.lvl 0).gOod,.D 43]
def arithmetic:List Item:=[.E 2] ++ spongePartB P17B ++ P17B.subT.typed ++ P17B.subT.bus
def last:List Item:=[.G P17B.gRing]
theorem item_groups:items=(introItems ++ probes) ++ arithmetic ++ last:=by
  simp only [items,arithmetic,List.append_assoc]
  rfl
theorem arithmetic_count (p:Proof) :
    ((steps p Lv).walk Lv arithmetic).count=174:=by
  rw [count_walk]
  decide +kernel
theorem intro_log {p:Proof} {L:Log} {st:Digest} {t:NS}
    (h:runs L ((steps p Lv).walk Lv introItems) (initial st) t) (hp:p.size=6240) :
    ∃ i:Fin L.length,
      L[i.val].1=rustKey st (extract p 824 16 ++ (digestAt p 840).toList) ∧
      rootSlot L[i.val].1=digestAt p 840∧t.st=L[i.val].2 ∧
      t.off=872∧t.buf=ByteArray.empty ∧
      t.acc=[.draw L[i.val].2,.cap 23 64,.rd 824 16]:=by
  obtain ⟨a,hr,hr'⟩:=cons (is:=[.cap 0,.B]) h
  obtain ⟨b,hc,hc'⟩:=cons hr'
  obtain ⟨u,hd,he⟩:=cons hc'
  have hut:=skip (p:=p) (ls:=Lv) he
  subst u
  obtain ⟨i,hi,_,ht⟩:=draw_ok (chk:=tt) (upd:=keepPs) hd
  have hb:=cap_ok (p:=p) (ls:=Lv) (ht:=23) (w:=64) hc
  have ha:=read_ok (one p Lv hr)
  change b={a with off:=a.off+32,buf:=a.buf ++ p.extract a.off (a.off+32),caps:=a.caps ++ [(a.off,23,64)],acc := .cap 23 64 :: a.acc} at hb
  rw [hb,ha] at hi ht
  have hq:L[i.val].1=rustKey st (extract p 824 16 ++ (digestAt p 840).toList):=by
    rw [← digest_slice (p:=p) (off:=840) (by omega),hi]
    change rustKey st (bl (ByteArray.empty ++ p.extract 824 840 ++ p.extract 840 872))=_
    rw [bl_append,bl_append]
    rfl
  refine ⟨i,hq,?_,by rw [ht],by rw [ht]; rfl,by rw [ht],by rw [ht]; rfl⟩
  rw [hq,outer_slot st _ (extract_len (by omega))]
end Lvm6.ProjectedFront
end

-- ProjectedFrontDraws.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
variable {L:Log} {p:Proof} {s t:NS}
theorem probes_log
    (h:runs L ((steps p Lv).walk Lv probes) s t) (he:s.buf=ByteArray.empty)
    (ho:s.off=872) :
    ∃ (i:Fin L.length) (is:List (Fin L.length)),
      rustTrace L s.st (extract p 872 8 :: List.replicate 43 []) (i::is) t.st ∧
      select L[i.val].1 = .chain ∧
      t.acc=((answers L (i::is)).map NV.draw).reverse ++ (NV.rd 872 8 :: s.acc):=by
  obtain ⟨a,hg,hd⟩:=cons (i:=.G (P17B.lvl 0).gOod) (is:=[.D 43]) h
  obtain ⟨b,hx,hs⟩:=cons hd
  have hbt:=skip (p:=p) (ls:=Lv) hs
  subst b
  obtain ⟨i,hi,hh,has,hab,_,haa⟩:=ground p Lv hg
  obtain ⟨is,htr,hta,_,_⟩:=draws p Lv 43 hx hab
  refine ⟨i,is,⟨?_,by rwa [has] at htr⟩,hh,?_⟩
  · rw [hi,he,ho,bl_append]
    rfl
  · rw [hta,haa,ho]
    simp [answers]
theorem last_log
    (h:runs L ((steps p Lv).walk Lv last) s t) :
    ∃ i:Fin L.length,L[i.val].1=rustKey s.st (bl (s.buf ++ p.extract s.off (s.off+8))) ∧
      select L[i.val].1 = .chain∧t.st=L[i.val].2 ∧
      t.acc=NV.draw t.st :: NV.rd s.off 8 :: s.acc:=by
  obtain ⟨u,hu,he⟩:=cons (i:=.G P17B.gRing) (is:=[]) h
  have hut:=skip (p:=p) (ls:=Lv) he
  subst u
  obtain ⟨i,hi,hc,ht,_,_,ha⟩:=ground p Lv hu
  exact ⟨i,hi,hc,ht,by rw [ht,ha]⟩
theorem replay_leftover {α:Type} {prog:VerifierProgram α} {x y:List Val} {b:α}
    (h:replayP prog x=some (b,y)) : ∃ z,x=z++y:=by
  induction prog generalizing x with
  | ret _ => rw [replayP] at h; cases h; exact ⟨[],rfl⟩
  | fail | grind => cases x with
    | nil => cases h
    | cons v vs => cases v <;> cases h
  | read _ ih | sample _ ih =>
    cases x with
    | nil => cases h
    | cons v vs =>
      cases v <;> try cases h
      obtain ⟨z,hz⟩:=ih _ h
      exact ⟨_ :: z,by rw [hz]; rfl⟩
  | commit _ _ _ ih =>
    cases x with
    | nil => cases h
    | cons v vs =>
      cases v <;> try cases h
      rw [replayP] at h
      split at h
      · obtain ⟨z,hz⟩:=ih h
        exact ⟨_ :: z,by rw [hz]; rfl⟩
      · cases h
  | query _ _ _ ih =>
    cases x with
    | nil => cases h
    | cons v vs =>
      cases v <;> try cases h
      rw [replayP] at h
      split at h
      · obtain ⟨z,hz⟩:=ih _ h
        exact ⟨_ :: z,by rw [hz]; rfl⟩
      · cases h
theorem Replay.end_batch {x:Hdr} {tr:List Val} {a:Parts} (h:Replay x tr a) :
    tr.reverse.head? = some (.c a.batch):=by
  obtain ⟨v,w,h₀,h₁,h₂⟩:=h.arithmetic
  obtain ⟨r,hr⟩:=replay_leftover h₁
  obtain ⟨s,hs⟩:=replay_leftover h₂
  rw [h₀,hr,hs]
  simp only [List.reverse_cons,List.reverse_append,List.reverse_nil,List.cons_append,List.nil_append,List.head?_cons]
theorem Replay.draws_slice {x:Hdr} {tr:List Val} {a:Parts} (h:Replay x tr a) :
    (tr.drop 4).take 44=a.probes.draws.map Val.c:=by
  obtain ⟨v,w,h₀,_,_⟩:=h.arithmetic
  rw [h₀]
  change ((a.probes.draws.map Val.c ++ [Val.e a.probes.y₀,Val.e a.probes.y₁]) ++ v).take 44=_
  rw [List.append_assoc,List.take_left' (by rw [List.length_map,h.draws])]
theorem bindingDraws {cap first:Fin L.length} {is:List (Fin L.length)}
    {a:Parts} {x:Hdr} {ds:List NV}
    (h:Replay x (t.acc.reverse.map (NV.val p)) a)
    (ht:t.acc=ds ++ ((answers L (first::is)).map NV.draw).reverse ++
      [NV.rd 872 8,NV.draw L[cap.val].2,NV.cap 23 64,NV.rd 824 16])
    (hlen:is.length=43) :
    a.probes.draws=(answers L (first::is)).map chalOf:=by
  have he:=h.draws_slice
  rw [ht,List.reverse_append,List.reverse_append,List.reverse_reverse,List.map_append,
    List.map_append] at he
  change ((List.map (NV.val p) ((answers L (first::is)).map NV.draw) ++
    ds.reverse.map (NV.val p)).take 44=_) at he
  rw [List.take_left' (by simp [answers,hlen]),List.map_map] at he
  have hi:Function.Injective Val.c:=by intro u v h; exact Val.c.inj h
  apply List.map_injective_iff.mpr hi
  rw [← he,List.map_map]
  rfl
theorem bindingBatch {a:Parts} {x:Hdr} {vs:List NV}
    (h:Replay x (t.acc.reverse.map (NV.val p)) a)
    (ht:t.acc = .draw t.st :: vs) :
    a.batch=chalOf t.st:=by
  have he:=h.end_batch
  rw [← List.map_reverse,List.reverse_reverse,ht,List.map_cons,List.head?_cons] at he
  exact (Val.c.inj (Option.some.inj he)).symm
end Lvm6.ProjectedFront
end

-- ProjectedFrontTrace.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 2300000
set_option maxRecDepth 16384
open Walk
variable {L:Log} {p:Proof} {x:Checked} {vk c:Digest}
def firstItems:=(introItems ++ probes) ++ arithmetic
def batchKey (p:Proof) (s:NS) :=
  rustKey s.st (bl (s.buf ++ p.extract s.off (s.off+8)))
def values (p:Proof) (s:NS) (d:Digest) :=
  (NV.draw d :: NV.rd s.off 8 :: s.acc).reverse.map (NV.val p)
structure Trace (L:Log) (p:Proof) (x:Checked) (a:Parts) (cap:ByteArray × Digest)
    (first:Fin L.length) (rest:List (Fin L.length)):Prop where
  root:rootSlot cap.1=digestAt p 840
  capMem:cap∈L
  trail:Extends L cap.2 x.prev 219
  start:Extends L cap.2 L[first.val].2 1
  draws : ∃ d,rustTrace L cap.2 (extract p 872 8 :: List.replicate 43 []) (first::rest) d ∧
    Extends L d x.prev 175
  count:rest.length=43
  probesEq:a.probes.draws=(answers L (first::rest)).map chalOf
  batchEq:a.batch=chalOf x.prev
  batchMem : ∃ q,(q,x.prev)∈L∧select q = .chain
  arithmetic : ∃ tr,Replay (view p) tr a
  combined:x.claim.dec=a.combined
  anchors : ∃ d st,(q0Q,d)∈L∧(digestBytes d ++ header p,st)∈L ∧
    cap.1=rustKey st (extract p 824 16 ++ (digestAt p 840).toList)
  tail : ∃ d st s,
    (q0Q,d)∈L∧(digestBytes d ++ header p,st)∈L ∧
    runs L ((steps p Lv).walk Lv firstItems) (initial st) s ∧
    s.off+8=6240∧(batchKey p s,x.prev)∈L∧select (batchKey p s) = .chain ∧
    Replay (view p) (values p s x.prev) a
theorem logged {s:NS} {d st:Digest}
    (h₀:(q0Q,d)∈L) (h₁:(digestBytes d ++ header p,st)∈L)
    (hp:p.size=6240) (hendOff:s.off=6240) (hd:success L (drive p st) s) (hs:s.st=x.prev)
    (hr:replayP (spec (view p)) (s.acc.reverse.map (NV.val p))=some (x.claim.dec,[])) :
    ∃ a cap first rest,Trace L p x a cap first rest:=by
  obtain ⟨a,ha,hc⟩:=replay_parts hr
  have hw:runs L ((steps p Lv).walk Lv items) (initial st) s:=Bound.success_weaken hd
  rw [item_groups] at hw
  obtain ⟨ea,hmain,hl⟩:=Walk.append (is:=(introItems ++ probes) ++ arithmetic) (js:=last) hw
  obtain ⟨ep,hinit,harith⟩:=Walk.append (is:=introItems ++ probes) (js:=arithmetic) hmain
  obtain ⟨ec,hi,hprobes⟩:=Walk.append (is:=introItems) (js:=probes) hinit
  obtain ⟨j,hcapQ,hroot,hst,ho,hb,hiacc⟩:=intro_log hi hp
  obtain ⟨i,is,htrace,hselector,hpacc⟩:=probes_log hprobes hb ho
  obtain ⟨k,hkey,hsel,hend,hlacc⟩:=last_log hl
  obtain ⟨ds,hds⟩:=keeps_walk p Lv arithmetic harith
  have hlen:is.length=43:=by
    have hlen:=rustTrace_length htrace
    simpa using hlen
  have hcap:Extends L L[j.val].2 ep.st 44:=by
    have ht:=(sim_walk p Lv probes hprobes).1
    rw [hst,count_walk,show (probes.map (itemCost Lv)).sum=44 by decide +kernel] at ht
    exact ht
  have htail:Extends L ep.st s.st 175:=by
    have ht:=(sim_walk p Lv arithmetic harith).1
    rw [arithmetic_count] at ht
    exact ht.trans (sim_walk p Lv last hl).1
  have hdw:a.probes.draws=(answers L (i::is)).map chalOf:=by
    refine bindingDraws (cap:=j) (ds:=NV.draw s.st :: NV.rd ea.off 8 :: ds) ha ?_ hlen
    rw [hlacc,hds,hpacc,hiacc]
    simp only [List.cons_append,List.append_assoc]
  have he:a.batch=chalOf s.st:=bindingBatch ha hlacc
  rw [hst] at htrace
  rw [hs] at he htail hend
  refine ⟨a,L[j.val],i,is,hroot,List.getElem_mem j.isLt,hcap.trans htail,?_,
    ⟨ep.st,htrace,htail⟩,hlen,hdw,he,⟨L[k.val].1,?_,hsel⟩,⟨_,ha⟩,hc,⟨d,st,h₀,h₁,hcapQ⟩,?_⟩
  · apply Extends.step (q:=L[i.val].1) (List.getElem_mem i.isLt)
    have hq:=htrace.1
    rw [hq] at hselector ⊢
    exact previous_rust _ hselector
  · rw [hend]
    exact List.getElem_mem k.isLt
  · obtain ⟨u,hu,he⟩:=Walk.cons (i:=.G P17B.gRing) (is:=[]) hl
    have hut:=Walk.skip (p:=p) (ls:=Lv) he
    subst u
    obtain ⟨_,_,_,_,_,hoff,_⟩:=ground p Lv hu
    refine ⟨d,st,ea,h₀,h₁,hmain,hoff.symm.trans hendOff,?_,?_,?_⟩
    · rw [batchKey,← hkey,hend]
      exact List.getElem_mem k.isLt
    · rw [batchKey,← hkey]
      exact hsel
    · rw [values,← hs,← hlacc]
      exact ha
theorem CheckedLog.trace {p:Proof} (h:CheckedLog L vk c p x) :
    ∃ a cap first rest,Trace L p x a cap first rest:=by
  obtain ⟨_,_,_,h₀,h₁,hend,_,_,hs,_,hd,_,hr⟩:=h.traced
  exact logged h₀ h₁ h.size hend hd hs hr
end Lvm6.ProjectedFront
end

-- ProjectedFrontPrefix.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
open ProjectedShort ProjectedSwitch
variable {L:Log} {p:Proof} {x:Checked} {a:Parts} {cap:Entry}
  {first:Fin L.length} {rest:List (Fin L.length)}
theorem Trace.bound (h:Trace L p x a cap first rest) (hb : ¬ ProjectedTranscript.Bad L) :
    BoundRoot (L.take first.val) (digestAt p 840):=by
  have hd:=List.take_append_drop first.val L
  rw [List.drop_eq_getElem_cons first.isLt] at hd
  have he:=h.capMem
  have hx:=h.start
  have hi : ∀ (P T:Log) (q:ByteArray) (r:Digest),¬ ProjectedTranscript.Bad (P ++ (q,r)::T) →
      cap∈P ++ (q,r)::T→Extends (P ++ (q,r)::T) cap.2 r 1→cap∈P :=
    fun _ _ _ _ hp hm ht => earlier_entry hp hm (by decide) ht
  refine ⟨cap,?_,h.root⟩
  refine hi _ (L.drop (first.val+1)) L[first.val].1 L[first.val].2 ?_ ?_ ?_
  · rwa [Prod.mk.eta,hd]
  · rwa [Prod.mk.eta,hd]
  · rwa [Prod.mk.eta,hd]
theorem Trace.before_outer {pub:Public} {front:Bytes} {core:Parsed} {P T:Log}
    {q:ByteArray} (h:Trace L p x a cap first rest)
    (he:L=P ++ (q,core.first.challenge.draw)::T) (hb : ¬ ProjectedTranscript.Bad L)
    (hc:CoreLog L pub x.prev front core) (hr:pub.root=digestAt p 840) :
    BoundRoot P pub.root:=by
  have hm:=h.capMem
  have hx:=h.trail
  rw [he] at hb hm hx hc
  exact ProjectedShort.before_outer hc hb hm (h.root.trans hr.symm) hx
theorem Trace.wire_eq {packet:Proof} {z:Input} {vk c:Digest}
    (h:Trace L (expanded packet) z.front a cap first rest)
    (hv:Verified L vk c packet z) (hb : ¬ ProjectedTranscript.Bad L) :
    wires L (digestAt (expanded packet) 840) =
      wires (L.take first.val) (digestAt (expanded packet) 840):=by
  have hr:=h.bound hb
  obtain ⟨_,ho⟩:=hv.opening.core.first
  obtain ⟨_,v,he,_⟩:=from_valid ho.first
  have ha:=hv.opening.authentication.1
  rw [he] at ha
  have hb' : ¬ProjectedTranscript.Bad (L.take first.val ++ L.drop first.val):=by
    rwa [List.take_append_drop]
  have hp:=present_of_auth (a:=.outer) (v:=v) (rs:=z.opening.core.first.rows)
    hb' hr (by rw [List.take_append_drop];exact ha)
  have hs:=stable_wires hb' hp
  rwa [List.take_append_drop] at hs
theorem Verified.outerPrefix {packet:Proof} {z:Input} {vk c:Digest}
    (hv:Verified L vk c packet z) (hb : ¬ ProjectedTranscript.Bad L) :
    ∃ a cap first rest,Trace L (expanded packet) z.front a cap first rest ∧
      BoundRoot (L.take first.val) (digestAt (expanded packet) 840) ∧
      wires L (digestAt (expanded packet) 840) =
        wires (L.take first.val) (digestAt (expanded packet) 840):=by
  obtain ⟨a,cap,first,rest,h⟩:=hv.front.trace
  exact ⟨a,cap,first,rest,h,h.bound hb,h.wire_eq hv hb⟩
end Lvm6.ProjectedFront
end
