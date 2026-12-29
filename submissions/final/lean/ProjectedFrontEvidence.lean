import ProjectedFrontSafe

-- ProjectedFrontScript.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
open KBB.Four
open ProjectedTerminalWire (event)
open ProjectedOrigin (Anchor)
open scoped Classical NNReal ENNReal
noncomputable section
namespace Arith
inductive Token where
  | rd (xs:Bytes)
  | draw (d:Digest)
abbrev Form:=List (Option ℕ)
def Token.shape:Token→Option ℕ
  | .rd b => some b.length
  | .draw _ => none
def Token.val:Token→Val
  | .rd b => .e (eOfBytes b)
  | .draw a => .c (chalOf a)
def Token.ev:Token→Ev
  | .rd b => .read (eOfBytes b)
  | .draw d => .sample (chalOf d)
theorem Token.event_val (W:ProjectedTerminalWire.CommittedWord) (x:Token) :
    event W x.val=x.ev:=by cases x <;> rfl
inductive Script (L:Log) (init:Digest) (buf:Bytes) :
    List Token→Digest→Bytes→Prop where
  | start:Script L init buf [] init buf
  | rd {xs d bs} (b:Bytes) (h:Script L init buf xs d bs) :
      Script L init buf (xs ++ [.rd b]) d (bs ++ b)
  | draw {xs d bs a} (h:Script L init buf xs d bs)
      (hq:select (rustKey d bs) = .chain) (ha:(rustKey d bs,a)∈L) :
      Script L init buf (xs ++ [.draw a]) a []
variable {L:Log} {d f g:Digest} {r s t:Bytes} {xs ys:List Token}
theorem Script.append (h:Script L d r xs f s) (h':Script L f s ys g t) :
    Script L d r (xs ++ ys) g t:=by
  induction h' with
  | start => rwa [List.append_nil]
  | rd b _ ih => rw [←List.append_assoc];exact ih.rd b
  | draw _ hq ha ih => rw [←List.append_assoc];exact ih.draw hq ha
theorem Script.split_last (h:Script L d r (xs ++ [Token.rd s]) f t) :
    ∃ b,t=b ++ s∧Script L d r xs f b:=by
  generalize he:xs ++ [Token.rd s]=ys at h
  cases h with
  | start => simp at he
  | rd u hu =>
    obtain ⟨rfl,h⟩:=List.append_inj he (by simpa using congrArg List.length he)
    cases h
    exact ⟨_,rfl,hu⟩
  | draw =>
    have h:=(List.append_inj he (by simpa using congrArg List.length he)).2
    cases h
theorem Script.split_draw (h:Script L d r (xs ++ [Token.draw f]) g t) :
    g=f∧t=[] ∧ ∃ a b,Script L d r xs a b∧select (rustKey a b) = .chain ∧
      (rustKey a b,f)∈L:=by
  generalize he:xs ++ [Token.draw f]=ys at h
  cases h with
  | start => simp at he
  | rd =>
    have h:=(List.append_inj he (by simpa using congrArg List.length he)).2
    cases h
  | draw hu hq ha =>
    obtain ⟨rfl,h⟩:=List.append_inj he (by simpa using congrArg List.length he)
    cases h
    exact ⟨rfl,rfl,_,_,hu,hq,ha⟩
def logs (p:Proof) (a:Step) (w:Form):Prop :=
  ∀ {L:Log} {u v:NS},runs L a u v →
    ∃ xs,Script L u.st (bl u.buf) xs v.st (bl v.buf)∧xs.map Token.shape=w ∧
      v.acc.reverse.map (NV.val p)=u.acc.reverse.map (NV.val p) ++ xs.map Token.val
variable {p:Proof} {a a':Step} {w w':Form}
theorem logs.read (p:Proof) (n:ℕ):logs p (read p n) [some n]:=by
  intro L u v h
  have hc:(extract p u.off n).length=n:=by
    by_cases hz:n=0
    · rw [extract,bl_extract',hz,List.take_zero];rfl
    apply extract_len
    have:=read_ok h
    simp only [runs,ProjectedFront.read] at h
    split at h
    · exact (Bound.reject_false h).elim
    · rename_i hn
      omega
  rw [read_ok h]
  refine ⟨[.rd (extract p u.off n)],?_,?_,?_⟩
  · simp only [bl_append]
    exact Script.rd _ .start
  · simp only [List.map_cons,Token.shape,hc,List.map_nil]
  · simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      Token.val,extract,bl_extract',NV.val]
theorem logs.draw (p:Proof) (chk upd):logs p (draw chk upd) [none]:=by
  intro L u v h
  obtain ⟨i,hq,hs,he⟩:=draw_ok h
  rw [he]
  have hm:L[i.val]∈L:=List.getElem_mem i.isLt
  have hk:(rustKey u.st (bl u.buf),L[i.val].2)∈L:=by rw [←hq];exact hm
  refine ⟨[.draw L[i.val].2],.draw .start (hq ▸ hs) hk,rfl,?_⟩
  simp only [List.reverse_cons,List.map_append];rfl
theorem logs.skip (p:Proof):logs p (steps p Lv).skip []:=by
  intro L u v h
  rw [Walk.skip h]
  exact ⟨[],.start,rfl,by simp⟩
theorem logs.seq (h:logs p a w) (h':logs p a' w') :
    logs p ((steps p Lv).seq a a') (w ++ w'):=by
  intro L u v hv
  obtain ⟨m,hu,hm⟩:=Walk.seq hv
  obtain ⟨xs,hx,hw,hv⟩:=h hu
  obtain ⟨ys,hy,hw',hv'⟩:=h' hm
  exact ⟨xs++ys,hx.append hy,by rw [List.map_append,hw,hw'],
    by rw [hv',hv,List.map_append,List.append_assoc]⟩
def supported:Item→Bool
  | .E _ | .K _ | .D _ | .G _ | .B => true
  | _ => false
theorem form_rep {w₀:Option ℕ} (h:logs p a [w₀]) (n:ℕ) :
    logs p ((steps p Lv).rep a n) (List.replicate n w₀):=by
  induction n with
  | zero => exact logs.skip p
  | succ _ ih =>
    rw [List.replicate_succ]
    exact logs.seq h ih
def form:Item→Form
  | .E n => List.replicate n (some 16)
  | .K n => List.replicate n (some 8)
  | .G _ => [some 8,none]
  | .D n => List.replicate n none
  | .B => [none]
  | _ => []
theorem form_item (i:Item) (h:supported i=true) :
    logs p ((steps p Lv).item Lv i) (form i):=by
  cases i with
  | E n | K n => exact form_rep (logs.read p _) n
  | D n => exact form_rep (logs.draw p _ _) n
  | G _ => exact logs.seq (logs.read p 8) (logs.draw p _ _)
  | B => exact logs.draw p _ _
  | _ => cases h
theorem form_walk (is:List Item) (h:is.all supported) :
    logs p ((steps p Lv).walk Lv is) (is.flatMap form):=by
  induction is with
  | nil => exact logs.skip p
  | cons i is ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    exact logs.seq (form_item i h.1) (ih h.2)
def template:=(probes ++ arithmetic).flatMap form
theorem as_script (p:Proof) :
    logs p ((steps p Lv).walk Lv (probes ++ arithmetic)) template :=
  form_walk _ (by decide +kernel)
end Arith
end
end Lvm6.ProjectedFront
end

-- ProjectedFrontScriptAlign.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
open KBB.Four
open ProjectedTerminalWire (event)
open ProjectedOrigin (Anchor)
open scoped Classical NNReal ENNReal
noncomputable section
namespace Arith
variable {L P:Log} {d d' f f':Digest} {r s s':Bytes} {xs ys:List Token}
theorem Script.prior (h:Script L d r xs f s) (hf:Align.Prior P L f) :
    Align.Prior P L d∧Script P d r xs f s:=by
  induction h with
  | start => exact ⟨hf,.start⟩
  | rd b _ ih => exact ⟨(ih hf).1,.rd b (ih hf).2⟩
  | draw _ hq ha ih =>
    obtain ⟨h₁,h₂⟩:=ih (hf.down (Extends.step ha (previous_rust _ hq)))
    exact ⟨h₁,.draw h₂ hq (hf.atKey ha)⟩
theorem Script.anchor (h:Script P d r xs f s) {n:ℕ} (hd:Anchor P .front n d) :
    Anchor P .front (n + (xs.map Token.shape).count none) f:=by
  induction h with
  | start => exact hd
  | rd b _ ih => simpa [Token.shape] using ih
  | draw _ hq ha ih =>
    have hx:=Anchor.next (q:=_) (by rw [previous_rust _ hq];exact ih) ha hq
    simpa [Token.shape,Nat.add_assoc] using hx
theorem Script.unique (hc : ¬ProjectedTranscript.Bad P)
    (h:Script P d r xs f s) (h':Script P d' r ys f' s')
    (hk:rustKey f s=rustKey f' s') (hw:xs.map Token.shape=ys.map Token.shape) :
    d=d'∧xs=ys:=by
  induction h generalizing d' f' ys s' with
  | start =>
    cases h' with
    | start => exact ⟨(Align.rust_unique hk).1,rfl⟩
    | rd | draw => simp at hw
  | rd b h ih =>
    obtain ⟨he,he'⟩:=Align.rust_unique hk
    cases h' with
    | start => simp at hw
    | draw =>
      simp only [List.map_append,List.map_cons,List.map_nil,Token.shape] at hw
      have hfalse:=(List.append_inj hw (by simpa using congrArg List.length hw)).2
      cases hfalse
    | @rd ys a buf b' hy =>
      simp only [List.map_append,List.map_cons,List.map_nil,Token.shape] at hw
      obtain ⟨hx,hb⟩:=List.append_inj hw (by simpa only [List.length_append,List.length_cons,
        List.length_nil,Nat.add_right_cancel_iff] using congrArg List.length hw)
      have hlen:b.length=b'.length:=Option.some.inj (List.cons.inj hb).1
      obtain ⟨hb₀,hb₁⟩:=List.append_inj he' (by
        have:=congrArg List.length he'
        simp only [List.length_append,hlen] at this
        omega)
      obtain ⟨rfl,rfl⟩:=ih hy (by rw [he,hb₀]) hx
      rw [hb₁]
      exact ⟨rfl,rfl⟩
  | draw h hq ha ih =>
    have he:=(Align.rust_unique hk).1
    cases h' with
    | start => simp at hw
    | rd =>
      simp only [List.map_append,List.map_cons,List.map_nil,Token.shape] at hw
      have hfalse:=(List.append_inj hw (by simpa using congrArg List.length hw)).2
      cases hfalse
    | draw hy _ ha' =>
      cases he
      rw [List.map_append,List.map_append] at hw
      obtain ⟨rfl,rfl⟩:=ih hy (ProjectedOrigin.same hc ha ha') (List.append_cancel_right hw)
      exact ⟨rfl,rfl⟩
theorem before_eq {x y u v:Form} (h:x ++ none :: u=y ++ none :: v)
    (hc:x.count none=y.count none):x=y:=by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y =>
      have he:=(List.cons.inj h).1
      subst b
      simp at hc
  | cons a x ih =>
    cases y with
    | nil =>
      have he:=(List.cons.inj h).1
      subst a
      simp at hc
    | cons b y =>
      obtain ⟨rfl,hx⟩:=List.cons.inj h
      rw [List.count_cons,List.count_cons] at hc
      exact congrArg (a :: ·) (ih hx (Nat.add_right_cancel hc))
theorem template_count:template.count none=218:=by decide +kernel
end Arith
end
end Lvm6.ProjectedFront
end

-- ProjectedFrontEvidence.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
open KBB.Four
open ProjectedTerminalWire (event)
open ProjectedOrigin (Anchor)
open scoped Classical NNReal ENNReal
noncomputable section
namespace Arith
structure Frame where
  x:Hdr
  y:E
  root:Digest
  b:Commitment
def initials (b:Commitment) :=
  [.e b.nonce] ++ b.draws.map Val.c ++ [.e b.y₀,.e b.y₁]
def Frame.bound (c:Frame) (P:Log) (d:Digest):Prop :=
  c.b.bind=chalOf d∧c.b.draws.length=44 ∧
    ∃ h st hdr b,Anchor P .front 3 d ∧
      (rustKey h hdr,st)∈P∧(rustKey st (b ++ c.root.toList),d)∈P ∧
      b.length=16∧c.x=hdrView P17B hdr∧c.y=eOfBytes b
def Frame.prologue (c:Frame) (z:List Token):Prop :=
  z.map Token.val=initials c.b∧(z.map Token.shape).count none=44
structure Info where
  front:Frame
  events:List Ev
def evidence (P:Log) (q:ByteArray) (i:Info):Prop :=
  select q = .chain ∧ ∃ startDigest d b z xs tail,
    i.front.bound P startDigest∧i.front.prologue z ∧
    Script P startDigest [] (z ++ xs) d b∧q=rustKey d b ∧
    (z ++ xs).map Token.shape ++ none :: tail=template∧xs.map Token.ev=i.events
variable {P:Log} {q:ByteArray} {i i':Info} {d:Digest}
  {c c':Frame} {z z':List Token}
theorem Frame.bound.anchor (h:c.bound P d):Anchor P .front 3 d:=by
  obtain ⟨_,_,_,_,_,_,ha,_⟩:=h
  exact ha
theorem Frame.bound.root (h:c.bound P d):ProjectedShort.BoundRoot P c.root:=by
  obtain ⟨_,_,_,st,_,_,_,_,ha,hs,_⟩:=h
  exact ⟨_,ha,outer_slot st _ hs⟩
theorem Frame.bound.unique (h:c.bound P d) (h':c'.bound P d)
    (hc : ¬ProjectedTranscript.Bad P)
    (he:initials c.b=initials c'.b):c=c':=by
  obtain ⟨bh,h₀,_,st,_,_,_,hs,hq,hb,hx,hy⟩:=h
  obtain ⟨bh',h₀',_,st',_,_,_,hs',hq',hb',hx',hy'⟩:=h'
  have hkey:=ProjectedOrigin.same hc hq hq'
  have hr:=(outer_slot st c.root hb).symm.trans
    ((congrArg rootSlot hkey).trans (outer_slot st' c'.root hb'))
  obtain ⟨rfl,hbbytes⟩:=Align.rust_unique hkey
  rw [hr] at hbbytes
  have ht:=List.append_cancel_right hbbytes
  have hh:=(Align.rust_unique (ProjectedOrigin.same hc hs hs')).2
  rw [hh] at hx
  rw [ht] at hy
  simp only [initials,List.cons_append,List.cons.injEq,Val.e.injEq] at he
  obtain ⟨hd,hv⟩:=List.append_inj he.2 (by simp [h₀,h₀'])
  have heq:c.b.draws=c'.b.draws:=List.map_injective_iff.mpr (show Function.Injective Val.c from fun _ _ h => Val.c.inj h) hd
  simp only [List.cons.injEq,Val.e.injEq,and_true] at hv
  have hce:c.b=c'.b:=(show ∀ b w:Commitment,
    b.bind=w.bind→b.nonce=w.nonce→b.draws=w.draws→b.y₀=w.y₀→b.y₁=w.y₁→b=w
      from by intro b w;cases b;cases w;simp;tauto)
    _ _ (bh.trans bh'.symm) he.1 heq hv.1 hv.2
  exact (show ∀ u v:Frame,u.x=v.x→u.y=v.y→u.root=v.root→u.b=v.b→u=v
    from by intro u v;cases u;cases v;simp;tauto)
    _ _ (hx.trans hx'.symm) (hy.trans hy'.symm) hr hce
def group (P:Log) (q:ByteArray):Prop :=
  ∃ n,47≤n∧n≤220∧ProjectedOrigin.gate P q n
theorem gate {P:Log} {z xs:List Token} {startDigest d:Digest} {b:Bytes}
    (ha:Anchor P .front 3 startDigest) (hs:Script P startDigest [] (z++xs) d b)
    (hq:select (rustKey d b) = .chain) :
    ProjectedOrigin.gate P (rustKey d b) (3+((z++xs).map Token.shape).count none) :=
  ⟨hq,by rw [previous_rust _ hq];exact hs.anchor ha⟩
theorem evidence.group (h:evidence P q i):group P q:=by
  obtain ⟨hq,_,_,_,z,xs,tail,hb,hz,hs,rfl,ht,_⟩:=h
  have hm:=congrArg (List.count none) ht
  rw [List.count_append,template_count,List.count_cons_self,List.map_append,
    List.count_append,hz.2] at hm
  refine ⟨_,?_,?_,gate hb.anchor hs hq⟩ <;>
    rw [List.map_append,List.count_append,hz.2] <;> omega
theorem unique (hc : ¬ProjectedTranscript.Bad P) (h:evidence P q i)
    (h':evidence P q i'):i=i':=by
  obtain ⟨hq,startDigest,d,b,z,xs,tail,hb,hz,hs,rfl,ht,he⟩:=h
  obtain ⟨hq',startDigest',d',b',z',xs',tail',hb',hz',hs',heq,ht',he'⟩:=h'
  rw [heq] at hq'
  have hq₁:=gate hb.anchor hs hq
  rw [heq] at hq₁
  have hcount:=ProjectedOrigin.gate_unique hc hq₁ (gate hb'.anchor hs' hq')
  have hw:=before_eq (ht.trans ht'.symm) (Nat.add_left_cancel hcount)
  obtain ⟨rfl,heall⟩:=hs.unique hc hs' heq hw
  have hlen:z.length=z'.length:=by
    have h₁:=congrArg List.length hz.1
    have h₂:=congrArg List.length hz'.1
    simp only [initials,List.length_map,List.length_append,hb.2.1,hb'.2.1] at h₁ h₂
    exact h₁.trans h₂.symm
  obtain ⟨rfl,rfl⟩:=List.append_inj heall hlen
  have hc':=hb.unique hb' hc (hz.1.symm.trans hz'.1)
  exact (show ∀ u v:Info,u.front=v.front→u.events=v.events→u=v
    from by intro u v;cases u;cases v;simp;tauto)
    _ _ hc' (he.symm.trans he')
end Arith
end
end Lvm6.ProjectedFront
end
