import ProjectedFrontProbe
import ProjectedOrigin

-- ProjectedFrontSelected.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast ProjectedTranscript ProjectedSampling ProjectedParser
open Quad Quad.Pending Quad.Tasks Quad.Tasks.Pay Quad.Tasks.Pay.Challenge Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
attribute [local irreducible] Fintype.card Finset.univ
open Lvm6.V
open Lvm (digestAt digestBytes)
open ProjectedOrigin (Anchor)
namespace Probe
def primary:Gate:=fun P q => ProjectedOrigin.gate P q 3
def cost:=bank primary
theorem primary_fixed (P:Log) (q:ByteArray) (hl:P.length < logCap) :
    ProjectedSetup.FixedStep cost P q (if ProjectedOrigin.gate P q 3 then price else 0):=by
  intro t ht hf hr
  refine (fixed primary P q hl t ht hf hr).trans ?_
  apply mul_le_mul_left
  apply add_le_add_right
  rw [rate]
  split
  · rename_i he
    rw [ite_eq_left (show ProjectedOrigin.gate P q 3 from he.1)]
  · exact zero_le
theorem empty_cost (t:ProjectedSetup.Both):cost t []=0:=rfl
theorem before {L:Log} {i:Fin L.length} {e:ByteArray × Digest} {k:ℕ}
    (hb : ¬ Bad L) (he:e∈L) (hk:0 < k) (hx:Extends L e.2 L[i.val].2 k) :
    e∈L.take i.val:=by
  have hd:=List.take_append_drop i.val L
  rw [List.drop_eq_getElem_cons i.isLt] at hd
  refine ProjectedShort.earlier_entry (q:=L[i.val].1) (r:=L[i.val].2)
    (T:=L.drop (i.val+1)) ?_ ?_ hk ?_
  · rwa [Prod.mk.eta,hd]
  · rwa [Prod.mk.eta,hd]
  · rwa [Prod.mk.eta,hd]
variable {L:Log} {p:Proof} {x:Checked} {a:Parts} {cap:ByteArray × Digest}
  {first:Fin L.length} {rest:List (Fin L.length)}
theorem selected (h:Trace L p x a cap first rest) (hs:p.size=6240) (hb : ¬Bad L) :
    let P:=L.take first.val
    let q:=L[first.val].1
    admits primary P q∧root P q=digestAt p 840:=by
  intro P q
  obtain ⟨d,st,h0,h1,h2⟩:=h.anchors
  obtain ⟨_,hd,_⟩:=h.draws
  have hkey:q=rustKey cap.2 (extract p 872 8):=hd.1
  have h8:(extract p 872 8).length=8:=extract_len (by omega)
  have hq:select q = .chain:=by rw [hkey];exact rust_roles _ (.inr (.inl h8))
  have he:previous q=cap.2:=by rw [hkey] at hq ⊢;exact previous_rust _ hq
  have h16:(extract p 824 16).length=16:=extract_len (by omega)
  have hcap:select cap.1 = .chain:=by
    rw [h2]; exact rust_roles _ (.inr (.inr (.inr (.inr (by simp [h16])))))
  have ec:previous cap.1=st:=by rw [h2] at hcap ⊢;exact previous_rust _ hcap
  have hh:=header_predecessor d p hs
  have hher:select (digestBytes d ++ header p) = .chain:=by
    rw [request_eq]
    have hl:(Lvm.Replay.bl (header p)).length=824:=by
      rw [← Lvm.Replay.size_bl,header,ByteArray.size_extract,hs];decide
    apply select_chain <;> rw [rust_size,hl] <;> decide
  have ht:Extends L st L[first.val].2 2 :=
    (Extends.step (q:=cap.1) (f:=cap.2) h.capMem ec).trans h.start
  have hm₂:cap∈P:=before hb h.capMem (by decide) h.start
  have hm₁:(digestBytes d ++ header p,st)∈P:=before hb h1 (by decide) ht
  have hm₀:(q0Q,d)∈P:=before hb h0 (k:=3) (by decide)
    ((Extends.step h1 hh).trans ht)
  have hp : ¬Bad P:=clean_prefix (tail:=L.drop first.val) (by
    dsimp only [P]; rwa [List.take_append_drop])
  refine ⟨⟨⟨hq,?_⟩,hq,by rw [hkey,rust_size,h8]⟩,(root_eq hp hm₂ he).trans h.root⟩
  have hbase:Anchor P .front 1 d := .start hm₀
  have hhead:Anchor P .front 2 st := .next (by rw [hh];exact hbase) hm₁ hher
  rw [he]
  exact .next (q:=cap.1) (by rw [ec];exact hhead) hm₂ hcap
theorem safety {t:ProjectedSetup.Both} (h:Trace L p x a cap first rest)
    (hs:p.size=6240) (hb : ¬Bad L) (hc:cost t L < 1) {v:ProbeTape}
    (hv:List.ofFn v=answers L (first::rest)) :
    v∉probeBad (wordListAt (code t) (L.take first.val) (digestAt p 840)):=by
  obtain ⟨ha,hr⟩:=selected h hs hb
  obtain ⟨_,hd,_⟩:=h.draws
  rw [List.ofFn_succ,answers,List.map_cons] at hv
  have he:v 0=L[first.val].2:=(List.cons.inj hv).1
  have hf:Chain.follow L 43 (v 0) (Fin.tail v):=by
    rw [he]
    exact Serial.follow hb hd.2 (List.cons.inj hv).2
  let P:=L.take first.val
  let T:=L.drop (first.val+1)
  let q:=L[first.val].1
  have hd:P ++ (q,v 0)::T=L:=by
    rw [he,show (q,L[first.val].2)=L[first.val] from rfl]
    unfold T P
    rw [← List.drop_eq_getElem_cons first.isLt,List.take_append_drop]
  apply Serial.detected (P:=P) (q:=q) (T:=T) (n:=43) (by rwa [hd]) (by rwa [hd])
  have hx:Extra.bank (issue primary t) (P ++ (q,v 0)::T) < 1:=by rw [hd];exact hc
  have hw:=Extra.protected_bet (P:=P) (S:=T) hx
  rw [issue,ite_eq_left ha,hr] at hw
  exact hw
end Probe
end
end Lvm6.ProjectedFront
end

-- ProjectedFrontAlign.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
namespace Align
variable {P L L':Log} {p p':Proof} {s s' t t':NS}
def Prior (P L:Log) (d:Digest):Prop :=
  ∀ e∈L,∀ n,Extends L e.2 d n→e∈P
theorem Prior.down {d f:Digest} {k:ℕ} (h:Prior P L f)
    (he:Extends L d f k):Prior P L d :=
  fun _ hm _ hx => h _ hm _ (hx.trans he)
theorem Prior.atKey {q:ByteArray} {d:Digest} (h:Prior P L d) (he:(q,d)∈L) :
    (q,d)∈P:=h _ he 0 (.start L d)
theorem Prior.before {q:ByteArray} {d f:Digest} {T:Log}
    (hL:L=P ++ (q,f)::T) (hb : ¬ProjectedTranscript.Bad L)
    (he:previous q=d):Prior P L d:=by
  subst L
  intro e hm n hx
  have ht:=Extends.step (q:=q) (f:=f) (L:=P ++ (q,f)::T) (by simp) he
  exact ProjectedShort.earlier_entry hb hm (by omega) (hx.trans ht)
def bytes (p:Proof) (s:NS):=bl s.buf ++ (bl p).drop s.off
structure Sync (P L L':Log) (p p':Proof) (s s':NS):Prop where
  left:Prior P L s.st
  right:Prior P L' s'.st
  parent:s.st=s'.st
  offset:s.off=s'.off
  tail:bytes p s=bytes p' s'
def same (P:Log) (a:Proof→Step):Prop :=
  ∀ {L L':Log} {p p':Proof} {s s' t t':NS},
    ¬ProjectedTranscript.Bad P→ runs L (a p) s t→ runs L' (a p') s' t' →
      Sync P L L' p p' t t' →
      Sync P L L' p p' s s'∧(s.acc=s'.acc→t.acc=t'.acc)
theorem seq {a b:Proof→Step} (ha:same P a) (hb:same P b) :
    same P (fun p => (steps p Lv).seq (a p) (b p)):=by
  intro L L' p p' s s' t t' hc hs hs' ht
  obtain ⟨v,hv,hv'⟩:=Walk.seq hs
  obtain ⟨w,hw,hw'⟩:=Walk.seq hs'
  obtain ⟨hvw,htw⟩:=hb hc hv' hw' ht
  obtain ⟨he,hae⟩:=ha hc hv hw hvw
  exact ⟨he,fun h => htw (hae h)⟩
theorem skip:same P (fun p => (steps p Lv).skip):=by
  intro L L' p p' s s' t t' _ hs hs' ht
  rw [Walk.skip hs] at *
  rw [Walk.skip hs'] at *
  exact ⟨ht,id⟩
theorem bytes_read (p:Proof) (s:NS) (w:ℕ) :
    bl (s.buf ++ p.extract s.off (s.off+w)) ++ (bl p).drop (s.off+w)=bytes p s:=by
  rw [bl_append,bl_extract',List.append_assoc,← List.drop_drop,List.take_append_drop]
  rfl
theorem rd (w:ℕ):same P (fun p => read p w):=by
  intro L L' p p' s s' t t' _ hs hs' ht
  have ha:=read_ok hs
  have hb:=read_ok hs'
  subst t t'
  have he:s.off=s'.off:=Nat.add_right_cancel ht.offset
  refine ⟨⟨ht.left,ht.right,ht.parent,he,?_⟩,?_⟩
  · rw [← bytes_read p s w,← bytes_read p' s' w]
    exact ht.tail
  · intro hh
    dsimp only
    rw [he,hh]
theorem capSame (ht w:ℕ):same P (fun p => cap p Lv ht w):=by
  intro L L' p p' s s' t t' _ hs hs' ht'
  have ha:=cap_ok hs
  have hb:=cap_ok hs'
  subst t t'
  have he:s.off=s'.off:=Nat.add_right_cancel ht'.offset
  refine ⟨⟨ht'.left,ht'.right,ht'.parent,he,?_⟩,?_⟩
  · rw [← bytes_read p s (32*2^capOfL Lv ht w),← bytes_read p' s' (32*2^capOfL Lv ht w)]
    exact ht'.tail
  · intro hh
    dsimp only
    rw [hh]
theorem rust_unique {d f:Digest} {x y:Bytes}
    (h:rustKey d x=rustKey f y):d=f∧x=y:=by
  have hh:=congrArg (fun q => win q 0) h
  simp only [rust_parent] at hh
  subst f
  have he:=congrArg Lvm.FS.qb h
  simp only [rustKey,qb_toQ,List.append_cancel_left_eq] at he
  exact ⟨rfl,he⟩
theorem drawSeen {chk upd} (h:runs L (draw chk upd) s t) :
    (rustKey s.st (bl s.buf),t.st)∈L ∧
    Extends L s.st t.st 1∧t.buf=ByteArray.empty∧t.off=s.off ∧
    t.acc=NV.draw t.st :: s.acc∧select (rustKey s.st (bl s.buf)) = .chain:=by
  obtain ⟨i,hi,hc,ht⟩:=draw_ok h
  have hm:(rustKey s.st (bl s.buf),L[i.val].2)∈L:=by
    rw [← hi]
    exact List.getElem_mem i.isLt
  rw [hi] at hc
  subst t
  exact ⟨hm,Extends.step hm (previous_rust _ hc),rfl,rfl,rfl,hc⟩
theorem drawSame (chk upd):same P (fun _ => draw chk upd):=by
  intro L L' p p' s s' t t' hh hs hs' ht
  obtain ⟨hi,hx,hub,huo,hua,_⟩:=drawSeen hs
  obtain ⟨hj,hy,hvb,hvo,hva,_⟩:=drawSeen hs'
  have hi':=ht.left.atKey hi
  have hj':=ht.right.atKey hj
  rw [ht.parent] at hi'
  obtain ⟨hd,hb⟩:=rust_unique (ProjectedOrigin.same hh hi' hj')
  have he:=ht.offset
  rw [huo,hvo] at he
  refine ⟨⟨ht.left.down hx,ht.right.down hy,hd,he,?_⟩,?_⟩
  · have ht':=ht.tail
    rw [bytes,bytes,hub,hvb,huo,hvo] at ht'
    rw [bytes,bytes,hb,List.append_cancel_left ht']
  · intro h
    rw [hua,hva,ht.parent,h]
theorem rep {a:Proof→Step} (ha:same P a) (n:ℕ) :
    same P (fun p => (steps p Lv).rep (a p) n):=by
  induction n with
  | zero => exact skip
  | succ _ ih => exact seq ha ih
theorem pos (ht:ℕ) (ns:List ℕ) :
    same P (fun p => (steps p Lv).posRest ht ns):=by
  induction ns with
  | nil => exact skip
  | cons _ _ ih => exact seq (drawSame _ _) ih
theorem item (i:Item):same P (fun p => (steps p Lv).item Lv i):=by
  cases i with
  | E _ | K _ => exact rep (rd _) _
  | cap _ => exact capSame _ _
  | G _ => exact seq (rd _) (drawSame _ _)
  | D _ => exact rep (drawSame _ _) _
  | B => exact drawSame _ _
  | pos _ _ =>
    refine seq (a:=fun p => (steps p Lv).reset) ?_
      (seq (rd _) (seq (drawSame _ _) (pos _ _)))
    intro L L' p p' s s' t t' _ hs hs' ht
    have he:{s with ps:=[]}=t:=Option.some.inj (Option.some.inj hs)
    have he':{s' with ps:=[]}=t':=Option.some.inj (Option.some.inj hs')
    subst t t'
    exact ⟨⟨ht.left,ht.right,ht.parent,ht.offset,ht.tail⟩,id⟩
  | «open» _ =>
    intro L L' p p' s s' t t' _ hs
    exact (Bound.reject_false hs).elim
theorem walk (is:List Item):same P (fun p => (steps p Lv).walk Lv is):=by
  induction is with
  | nil => exact skip
  | cons i _ ih => exact seq (item i) ih
end Align
end Lvm6.ProjectedFront
end
