import ProjectedFrontBank
import ProjectedFrontGuarded

-- ProjectedFrontDoom.lean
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
variable {α:Type} {prog:VerifierProgram α}
  {Pre:List Ev→Prop} {Post:α→List Ev→Prop}
  (A:Spec prog Pre Post εI 0 0)
  {l:List Ev} {k:E→VerifierProgram α}
  {L:Log} {d:Digest} {buf:Bytes}
def Pending (L:Log) (d:Digest) (bs:Bytes) (l:List Ev) (u:VerifierProgram α):Prop :=
  (A.D [] l∧amount A l≤price)∨(bs=[]∧(stake A u l d).value L < 1)
theorem initially (h:Pre []) (L:Log) (d:Digest) (bs:Bytes) :
    Pending A L d bs [] prog:=by
  refine .inl ⟨A.start_D _ h,?_⟩
  have he:A.V [] []=0:=le_antisymm (A.start_V _ h) zero_le
  rw [amount,he,ENNReal.toNNReal_zero]
  exact zero_le
theorem no_loss (h:amount A l < 1) : ¬1≤A.V [] l:=by
  intro hu
  have hf:=le_antisymm (A.le_one [] l) hu
  rw [amount,hf,ENNReal.toNNReal_one] at h
  exact lt_irrefl _ h
theorem arithmetic_price:εI.toNNReal=price:=by
  rw [εI,price,ENNReal.toNNReal_mul,ENNReal.toNNReal_pow,ENNReal.toNNReal_inv]
  norm_num
  rw [← NNReal.coe_inj]
  push_cast
  norm_num
theorem doom_read (hr:prog.Reach [] l) (ha:prog.after l=some (.read k))
    (h:Pending A L d buf l (.read k)) (x:E) (bs:Bytes) :
    Pending A L d bs (l ++ [.read x]) (k x):=by
  have hd:A.D [] l:=by
    rcases h with ⟨hd,_⟩ | ⟨_,hs⟩
    · exact hd
    · rw [stake] at hs
      by_contra hn
      exact no_loss A hs (A.moveEnd hr ha trivial hn)
  have hd':=A.read x hr ha hd
  have h₁:=A.bound (hr.read x ha) (by simp)
    (by simp [EndsMove]) hd'
  simp only [grindBits,List.getLast?_append,List.getLast?_singleton,Option.some_or,pow_zero,
    one_mul] at h₁
  refine .inl ⟨hd',?_⟩
  rw [←arithmetic_price]
  exact ENNReal.toNNReal_mono (by unfold εI;finiteness) h₁
theorem doom_end {a:α} (hr:prog.Reach [] l) (ha:prog.after l=some (.ret a))
    (h:Pending A L d buf l (.ret a)):Post a l:=by
  have hd:A.D [] l:=by
    rcases h with ⟨hd,_⟩ | ⟨_,hs⟩
    · exact hd
    · rw [stake] at hs
      by_contra hn
      exact no_loss A hs (A.retEnd hr ha hn)
  exact A.post hr ha hd
theorem at_read {u:VerifierProgram α} {x:E}
    (h:prog.after (l ++ [.read x])=some u) :
    ∃ k,prog.after l=some (.read k)∧u=k x:=by
  rw [VerifierProgram.after_append] at h
  cases he:prog.after l with
  | none => simp [he] at h
  | some v =>
    rw [he,Option.bind_some] at h
    cases v <;> simp [VerifierProgram.after] at h
    exact ⟨_,rfl,h.symm⟩
theorem at_sample {u:VerifierProgram α} {x:E}
    (h:prog.after (l ++ [.sample x])=some u) :
    ∃ k,prog.after l=some (.sample k)∧u=k x:=by
  rw [VerifierProgram.after_append] at h
  cases he:prog.after l with
  | none => simp [he] at h
  | some v =>
    rw [he,Option.bind_some] at h
    cases v <;> simp [VerifierProgram.after] at h
    exact ⟨_,rfl,h.symm⟩
theorem reached {u:VerifierProgram α} {xs:List Token}
    (h:prog.after (xs.map Token.ev)=some u):prog.Reach [] (xs.map Token.ev):=by
  apply ProjectedTerminalSpec.quiet_reach_simple [] _ h
  intro e he
  obtain ⟨x,_,rfl⟩:=List.mem_map.mp he
  cases x <;> trivial
end Arith
end
end Lvm6.ProjectedFront
end

-- ProjectedFrontScoped.lean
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
open Quad Quad.Pending Quad.Tasks Quad.Tasks.Pay Quad.Tasks.Pay.Challenge
open Finset
attribute [local irreducible] Fintype.card Finset.univ
namespace Arith
open ProjectedSetup (Both)
open ProjectedOrigin (ProjectedGate)
open ProjectedSwitch (wires)
open ProjectedShort (BoundRoot)
variable {P L:Log} {q:ByteArray} {hdr:ByteArray} {init d:Digest}
  {bs:Bytes} {xs:List Token} {t:Both}
theorem Script.path (h:Script P init [] xs d bs) :
    Extends P init d ((xs.map Token.shape).count none):=by
  induction h with
  | start => exact Extends.start _ _
  | rd b _ ih => simpa [Token.shape] using ih
  | draw _ hq ha ih =>
    simpa [Token.shape] using ih.trans (Extends.step ha (previous_rust _ hq))
theorem origin.gate (ho:origin L hdr init) (hv:Cert.isBH (bl hdr)=true)
    (hprior:Align.Prior P L init) {n:ℕ} (hx:Extends P init (previous q) n)
    (hg:ProjectedOrigin.gate P q (3+n)):ProjectedGate P q:=by
  obtain ⟨h,st,key,hh,hk,hp⟩:=ho
  have hstep:=Extends.step hk hp
  refine ⟨_,hg,by omega,h,st,hdr,hv,(hprior.down hstep).atKey hh,?_⟩
  rw [show 3+n-2=1+n by omega]
  exact (Extends.step (hprior.atKey hk) hp).trans hx
theorem Script.version (h:Script L init [] xs d bs) (ho:origin L hdr init)
    (hv:Cert.isBH (bl hdr)=true) (ha:Anchor L .front 3 init)
    (hprior:Align.Prior P L d) (hq:select q=.chain) (he:previous q=d) :
    ProjectedGate P q:=by
  obtain ⟨hp,h'⟩:=h.prior hprior
  apply ho.gate hv hp (by rw [he];exact h'.path:Extends P init (previous q) ((xs.map Token.shape).count none))
  exact ⟨hq,by rw [he];exact h'.anchor (anchor_prior ha hp)⟩
theorem checked_version {vk c:Digest} {p:Proof} {x:Checked} (h:CheckedLog L vk c p x) :
    Cert.isBH (bl (header p))=true:=by
  have hv:=h.headerOk
  simp only [hdrOkWithM,Bool.and_eq_true] at hv
  have he:=List.all_eq_true.mp hv.1.1.1.1.1 7 (by decide)
  rw [get!_bl] at he
  exact he
theorem arithmetic_protected (u:Test t P q) {T:Log}
    (hc : ¬ProjectedTranscript.Bad L) (ht:guarded t L < 1)
    (he:L=P++(q,d)::T) (hg:ProjectedGate P q) :
    (stake (contract t P u.info.front u.valid) (u.next (chalOf d))
      (u.info.events ++ [.sample (chalOf d)]) d).value L < 1:=by
  have hb : ¬ProjectedTranscript.Bad P:=clean_prefix (tail:=(q,d)::T) (by rwa [←he])
  have hb' : ¬ProjectedTranscript.Bad (P ++ [(q,d)]) :=
    clean_prefix (tail:=T) (by rw [he] at hc;simpa using hc)
  obtain ⟨n,hlo,hhi,hgate⟩:=u.cert.group
  have h₀ : ¬ProjectedOrigin.gate P q 3 :=
    fun h => by have:=ProjectedOrigin.gate_unique hb hgate h;omega
  have h₁ : ¬ProjectedOrigin.gate P q 221 :=
    fun h => by have:=ProjectedOrigin.gate_unique hb hgate h;omega
  rw [guarded,he] at ht
  have hu:=Extra.protected_bet (P:=P) (S:=T) ht
  have hn:Nonempty (Test t P q):=⟨u⟩
  rw [active,ite_eq_left hg,ite_eq_right h₀,ite_eq_right h₁,issue,dite_eq_left hn,
    Test.unique hb (Classical.choice hn) u,Test.opening,launch,ite_eq_right hb',←he] at hu
  exact hu
variable {a:Parts} {cap:ByteArray × Digest}
  {first:Fin L.length} {rest:List (Fin L.length)}
  {packet:Proof} {z:Input} {vk c:Digest}
theorem batch_protected (h:Trace L (expanded packet) z.front a cap first rest)
    (hv:Verified L vk c packet z) (hb : ¬ProjectedTranscript.Bad L)
    (ht:guarded t L < 1) :
    z.front.prev∉badBatch a.claims
      (wordListAt (Probe.code t) (L.take first.val) (digestAt (expanded packet) 840)):=by
  obtain ⟨di,st,s,h₀,h₁,hw,hoff,hask,hsel,hr⟩:=h.tail
  let k:=batchKey (expanded packet) s
  obtain ⟨B,T,he⟩:=List.mem_iff_append.mp hask
  have hc : ¬ProjectedTranscript.Bad B:=clean_prefix
    (tail:=(k,z.front.prev)::T) (by rwa [←he])
  have hs:Align.Prior B L s.st:=Align.Prior.before he hb (previous_rust _ hsel)
  have ev:Batch.evidence B k (expanded packet) s a :=
    ⟨hv.front.size,hoff,rfl,di,st,z.front.prev,L,h₀,h₁,hw,hs,hr⟩
  have hg:ProjectedGate B k:=by
    obtain ⟨_,_,_,_,_,hc,_,hpath,_,_,ho,q,hq,hsel',he'⟩:=scripted h hv.front.size
    have hkeys:=ProjectedOrigin.same hb hask hq
    rw [←hkeys] at he'
    exact hpath.version ho (checked_version hv.front) hc.anchor
      (Align.Prior.before he hb he') hsel he'
  have hgate:=Batch.gate ev hsel
  have hn : ¬ProjectedOrigin.gate B k 3:=fun h => by
    have:=ProjectedOrigin.gate_unique hc hgate h
    exact (by decide:(221:ℕ)≠3) this
  intro hh
  rw [guarded,he] at ht
  have hu:=Extra.protected_bet (P:=B) (S:=T) ht
  rw [active,ite_eq_left hg,ite_eq_right hn,ite_eq_left hgate] at hu
  change Batch.flag t B k z.front.prev < 1 at hu
  rw [Batch.flag,Batch.failure_eq t hc ev,wordListAt,h.wires_before hv hb he,
    ite_eq_left ⟨hgate,hh⟩] at hu
  exact lt_irrefl _ hu
end Arith
end
end Lvm6.ProjectedFront
end

-- ProjectedFrontGuardProbe.lean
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
open Quad Quad.Pending Quad.Tasks Quad.Tasks.Pay Quad.Tasks.Pay.Challenge
open Finset
attribute [local irreducible] Fintype.card Finset.univ
namespace Arith
open ProjectedSetup (Both)
open ProjectedOrigin (ProjectedGate)
open ProjectedSwitch (wires)
open ProjectedShort (BoundRoot)
open ProjectedPack (Message)
variable {L:Log} {t:Both} {a:Parts} {cap:ByteArray × Digest}
  {first:Fin L.length} {rest:List (Fin L.length)}
  {packet:Proof} {z:Input} {vk c:Digest}
theorem probe_protected (h:Trace L (expanded packet) z.front a cap first rest)
    (hv:Verified L vk c packet z) (hb : ¬ProjectedTranscript.Bad L)
    (ht:guarded t L < 1) {v:ProbeTape}
    (htv:List.ofFn v=answers L (first::rest)) :
    v∉probeBad (wordListAt (Probe.code t) (L.take first.val) (digestAt (expanded packet) 840)):=by
  obtain ⟨ha,hr⟩:=Probe.selected h hv.front.size hb
  obtain ⟨_,hd,_⟩:=h.draws
  rw [List.ofFn_succ,answers,List.map_cons] at htv
  have he:v 0=L[first.val].2:=(List.cons.inj htv).1
  have hf:Chain.follow L 43 (v 0) (Fin.tail v):=by
    rw [he]
    exact Serial.follow hb hd.2 (List.cons.inj htv).2
  let P:=L.take first.val
  let T:=L.drop (first.val+1)
  let q:=L[first.val].1
  have hkey:q=rustKey cap.2 (extract (expanded packet) 872 8):=hd.1
  have hfull:P ++ (q,v 0)::T=L:=by
    rw [he,show (q,L[first.val].2)=L[first.val] from rfl]
    unfold T P
    rw [← List.drop_eq_getElem_cons first.isLt,List.take_append_drop]
  have hg:ProjectedGate P q:=by
    obtain ⟨d,st,_,h₁,h₂⟩:=h.anchors
    have hq:select q=.chain:=ha.2.1
    have hp:previous q=cap.2:=by rw [hkey] at hq ⊢;exact previous_rust _ hq
    have hs:=hv.front.size
    have h16:(extract (expanded packet) 824 16).length=16:=extract_len (by omega)
    have hcap:previous cap.1=st:=by
      rw [h₂]
      exact previous_rust _ (rust_roles _ (.inr (.inr (.inr (.inr (by simp [h16]))))))
    have ho:origin L (header (expanded packet)) cap.2 :=
      ⟨d,st,cap.1,h₁,h.capMem,hcap⟩
    exact ho.gate (checked_version hv.front) (Align.Prior.before hfull.symm hb hp)
      (by rw [hp];exact Extends.start _ _:Extends P cap.2 (previous q) 0) ha.1
  have hg':ProjectedOrigin.gate P q 3:=ha.1
  apply Serial.detected (P:=P) (q:=q) (T:=T) (n:=43) (by rwa [hfull]) (by rwa [hfull])
  rw [guarded,← hfull] at ht
  have hw:=Extra.protected_bet (P:=P) (S:=T) ht
  rw [active,ite_eq_left hg,ite_eq_left hg',Probe.issue,ite_eq_left ha,hr] at hw
  exact hw
def coherent (L:Log) (c:Frame):Prop :=
  ∀ P T:Log,L=P++T→BoundRoot P c.root→wires L c.root=wires P c.root
theorem coherent_of_checked (hv:Verified L vk c packet z) (hb : ¬ProjectedTranscript.Bad L)
    (a:Parts):coherent L (frameOf (expanded packet) a):=by
  intro P T he hr
  obtain ⟨_,ho⟩:=hv.opening.core.first
  obtain ⟨_,v,he',_⟩:=ProjectedShort.from_valid ho.first
  have ha:=hv.opening.authentication.1
  rw [he',he] at ha
  rw [he] at hb ⊢
  exact ProjectedSwitch.stable_wires hb
    (ProjectedSwitch.present_of_auth (a:=.outer) (v:=v) (rs:=z.opening.core.first.rows) hb hr ha)
end Arith
end
end Lvm6.ProjectedFront
end

-- ProjectedFrontPhase.lean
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
open ProjectedSetup (Both)
variable {P L:Log} {c:Frame} {d startDigest a:Digest} {buf:Bytes}
  {z xs:List Token} {k:E→VerifierProgram PhaseOutput} {tail:Form}
  {hdr:ByteArray} {t:Both} {hf:flagB=true}
theorem sample_step (hb : ¬ProjectedTranscript.Bad L) (ht:guarded t L < 1)
    (hc:coherent L c) (h:c.bound L startDigest) (ho:origin L hdr startDigest)
    (hv:Cert.isBH (bl hdr)=true) (hz:c.prologue z)
    (hs:Script L startDigest [] (z++xs) d buf)
    (hw:(z++xs).map Token.shape ++ none :: tail=template)
    (hq:select (rustKey d buf) = .chain) (hm:(rustKey d buf,a)∈L)
    (ha:(phase c.x c.y).after (xs.map Token.ev)=some (.sample k))
    (hp:Pending (contract t L c hf) L d buf (xs.map Token.ev) (.sample k)) :
    Pending (contract t L c hf) L a [] (xs.map Token.ev ++ [.sample (chalOf a)]) (k (chalOf a)):=by
  refine .inr ⟨rfl,?_⟩
  rcases hp with ⟨_,hc₀⟩ | ⟨rfl,hprev⟩
  · obtain ⟨P,T,he⟩:=List.mem_iff_append.mp hm
    have hp:=Align.Prior.before he hb (previous_rust _ hq)
    have hgate:=hs.version ho hv h.anchor hp hq (previous_rust _ hq)
    obtain ⟨hi,hsp⟩:=hs.prior hp
    have hh:=h.prior hi
    have hm':candidate t P c=candidate t L c:=by
      rw [candidate,candidate,wordListAt,wordListAt,hc P _ he hh.root]
    let i:Info:=⟨c,xs.map Token.ev⟩
    have hcert:evidence P (rustKey d buf) i :=
      ⟨hq,startDigest,d,buf,z,xs,tail,hh,hz,hsp,rfl,hw,rfl⟩
    have hcheap:amount (contract t P c hf) (xs.map Token.ev)≤price:=by
      rw [contract,hm'];exact hc₀
    let u:Test t P (rustKey d buf):=⟨i,hcert,hf,k,reached ha,ha,hcheap⟩
    have hu:=arithmetic_protected u hb ht he hgate
    change (stake (contract t P c hf) (k (chalOf a))
      (xs.map Token.ev ++ [.sample (chalOf a)]) a).value L < 1 at hu
    rw [contract,hm'] at hu
    exact hu
  · exact advance _ hb (by rw [Serial.key_eq]; exact hm) hprev
theorem pending {u:VerifierProgram PhaseOutput}
    (hb : ¬ProjectedTranscript.Bad L) (ht:guarded t L < 1)
    (hc:coherent L c) (h:c.bound L startDigest) (ho:origin L hdr startDigest)
    (hv:Cert.isBH (bl hdr)=true) (hz:c.prologue z)
    (hn : ¬eligible c.x c.y (candidate t L c))
    (hs:Script L startDigest [] (z++xs) d buf)
    (hw:(z++xs).map Token.shape ++ tail=template)
    (ha:(phase c.x c.y).after (xs.map Token.ev)=some u) :
    Pending (contract t L c hf) L d buf (xs.map Token.ev) u:=by
  induction xs using List.reverseRec generalizing d buf tail u with
  | nil =>
    rw [List.map_nil,VerifierProgram.after] at ha
    have hu:=Option.some.inj ha
    subst u
    exact initially _ hn _ _ _
  | append_singleton xs tok ih =>
    rw [←List.append_assoc] at hs
    rw [←List.append_assoc,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append] at hw
    rw [List.map_append,List.map_cons,List.map_nil] at ha ⊢
    cases tok with
    | rd bs =>
      obtain ⟨r,he,hr⟩:=hs.split_last
      obtain ⟨k,hk,rfl⟩:=at_read (x:=eOfBytes bs) ha
      exact doom_read _ (reached hk) hk (ih hr hw hk) _ _
    | draw a =>
      obtain ⟨rfl,rfl,b,bb,hr,hq,hm⟩:=hs.split_draw
      obtain ⟨k,hk,rfl⟩:=at_sample (x:=chalOf d) ha
      exact sample_step hb ht hc h ho hv hz hr hw hq hm hk (ih hr hw hk)
theorem transfer {out:PhaseOutput} (hb : ¬ProjectedTranscript.Bad L)
    (ht:guarded t L < 1) (hc:coherent L c) (hf:flagB=true)
    (hv:Cert.isBH (bl hdr)=true) (hh:body c L out hdr d)
    (hy:phaseHolds out (stackOf (candidate t L c))) :
    eligible c.x c.y (candidate t L c):=by
  by_contra hn
  obtain ⟨_,_,_,_,_,h,hz,hs,hw,ha,ho,_⟩:=hh
  have hp:=pending (hf:=hf) (tail:=[]) hb ht hc h ho hv hz hn hs
    (by rwa [List.append_nil]) ha
  exact doom_end _ (reached ha) ha hp hy
end Arith
end
end Lvm6.ProjectedFront
end

-- ProjectedFrontRecovery.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
open ProjectedPack ProjectedSwitch ProjectedMatrix.Puncture
open ProjectedSetup (Both good)
open scoped Classical NNReal
noncomputable section
variable {L:Log} {a:Parts} {cap:ByteArray × Digest}
  {first:Fin L.length} {rest:List (Fin L.length)}
  {packet:Proof} {z:Input} {vk c:Digest} {t:Both}
theorem Trace.guarded_recovery (h:Trace L (expanded packet) z.front a cap first rest)
    (hv:Verified L vk c packet z) (hb : ¬ProjectedTranscript.Bad L)
    (hg:good t) (ht:Arith.guarded t L < 1)
    {D:decoder} (hd:Function.LeftInverse D (linear (Probe.code t))) (u η:E2) :
    let root:=digestAt (expanded packet) 840
    let Y:=wires L root
    let S:=wordListAt (Probe.code t) (L.take first.val) root
    let b:=z.front.claim.dec
    η∉S.biUnion (bad (weights b) b.2 u) →
    ∀ W:Group E2 16 (2^22),
      valid (code (Probe.code t)) (sites Y) 211977 D
        (ProjectedPack.initial Y (weights b) b.2 u η) W →
      ∃ m:ProjectedPack.Message,m=unpackRows D W∧encoded (Probe.code t) m=W ∧
        (∀ r,legal (fun s => restore m s r))∧eligible (view (expanded packet)) a.y m:=by
  intro root Y S b hη W hw
  obtain ⟨v,htv,_⟩:=h.tape
  obtain ⟨hm,hw',hl,hphase⟩:=h.recover hv hb (Probe.valid hg) hd htv u η
    (Arith.probe_protected h hv hb ht htv) (Arith.batch_protected h hv hb ht) hη W hw
  have he:Arith.candidate t L (Arith.frameOf (expanded packet) a)=chosen S a.probes:=by
    unfold Arith.candidate S wordListAt
    rw [Arith.frameOf]
    dsimp only
    rw [h.wire_eq hv hb]
  refine ⟨chosen S a.probes,hm,hw',hl,?_⟩
  have hy:=Arith.transfer hb ht (Arith.coherent_of_checked hv hb a) hv.front.flag
    (Arith.checked_version hv.front) (Arith.scripted h hv.front.size) (by rw [he];exact hphase)
  rw [he] at hy
  exact hy
end
end Lvm6.ProjectedFront
end
