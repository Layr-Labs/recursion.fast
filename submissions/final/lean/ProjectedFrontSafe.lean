import ProjectedFrontAlign

-- ProjectedFrontAnchor.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
open Walk
open ProjectedOrigin (Anchor)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
namespace Align
variable {P L:Log} {p:Proof} {s t:NS}
def push (P:Log) (a:Step) :=
  ∀ {L:Log} {s t:NS},runs L a s t→Prior P L t.st →
    Prior P L s.st ∧ ∀ n,Anchor P .front n s.st→Anchor P .front (n+a.count) t.st
theorem push_seq {a b:Step} (ha:push P a) (hb:push P b) :
    push P ((steps p Lv).seq a b):=by
  intro L s t h ht
  obtain ⟨u,h₁,h₂⟩:=Walk.seq h
  obtain ⟨hm,hb'⟩:=hb h₂ ht
  obtain ⟨hs,ha'⟩:=ha h₁ hm
  refine ⟨hs,fun n hn => ?_⟩
  change Anchor P .front (n + (a.count + b.count)) t.st
  rw [← Nat.add_assoc]
  exact hb' _ (ha' _ hn)
theorem push_draw (chk upd):push P (draw chk upd):=by
  intro L s t h ht
  obtain ⟨hk,hx,_,_,_,hc⟩:=drawSeen h
  refine ⟨ht.down hx,fun n hn => ?_⟩
  exact Anchor.next (by rw [previous_rust _ hc];exact hn) (ht.atKey hk) hc
theorem push_skip:push P (steps p Lv).skip:=by
  intro L s t h ht
  rw [Walk.skip h]
  exact ⟨ht,fun _ h => h⟩
theorem push_rd (w:ℕ):push P (read p w):=by
  intro L s t h ht
  rw [read_ok h] at ht ⊢
  exact ⟨ht,fun _ h => h⟩
theorem push_rep {a:Step} (h:push P a) (n:ℕ):push P ((steps p Lv).rep a n):=by
  induction n with
  | zero => exact push_skip
  | succ _ ih => exact push_seq h ih
theorem push_pos (ht:ℕ) (ns:List ℕ):push P ((steps p Lv).posRest ht ns):=by
  induction ns with
  | nil => exact push_skip
  | cons _ _ ih => exact push_seq (push_draw _ _) ih
theorem push_item (i:Item):push P ((steps p Lv).item Lv i):=by
  cases i with
  | E _ | K _ => exact push_rep (push_rd _) _
  | cap i =>
    intro L s t h ht
    have he:=cap_ok (p:=p) (ls:=Lv) (ht:=(Lv.getD i default).ht) (w:=(Lv.getD i default).wd) h
    subst t
    exact ⟨ht,fun _ h => h⟩
  | G _ => exact push_seq (push_rd _) (push_draw _ _)
  | D _ => exact push_rep (push_draw _ _) _
  | B => exact push_draw _ _
  | pos _ _ =>
    refine push_seq (a:=(steps p Lv).reset) ?_
      (push_seq (push_rd _) (push_seq (push_draw _ _) (push_pos _ _)))
    intro L s t h ht
    have he:{s with ps:=[]}=t:=Option.some.inj (Option.some.inj h)
    subst t
    exact ⟨ht,fun _ h => h⟩
  | «open» _ =>
    intro L s t h
    exact (Bound.reject_false h).elim
theorem push_walk (is:List Item):push P ((steps p Lv).walk Lv is):=by
  induction is with
  | nil => exact push_skip
  | cons i _ ih => exact push_seq (push_item i) ih
theorem count_before (p:Proof):((steps p Lv).walk Lv firstItems).count=219:=by
  rw [count_walk]
  decide +kernel
theorem initial_anchor {d st:Digest} (h₀:(q0Q,d)∈L) (h₁:(digestBytes d ++ header p,st)∈L)
    (hp:p.size=6240) (h:Prior P L st) :
    Anchor P .front 2 st∧(digestBytes d ++ header p,st)∈P:=by
  have he:=header_predecessor d p hp
  have hd:=(h.down (Extends.step h₁ he)).atKey h₀
  refine ⟨.next (by rw [he]; exact .start hd) (h.atKey h₁) ?_,h.atKey h₁⟩
  rw [request_eq]
  have hl:(bl (header p)).length=824:=by
    rw [← size_bl,header,ByteArray.size_extract,hp];decide
  apply select_chain <;> rw [rust_size,hl] <;> decide
end Align
end Lvm6.ProjectedFront
end

-- ProjectedFrontBatchData.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
open Align
open ProjectedTerminalWire (event)
open scoped Classical
noncomputable section
namespace Batch
variable {P L L':Log} {q:ByteArray} {p p':Proof} {s s':NS} {a a':Parts}
theorem bundle_eq {W:ProjectedTerminalWire.CommittedWord}
    (ha:a.probes.draws.length=44) (ha':a'.probes.draws.length=44)
    (he:(Val.e a.y :: a.probes.vals).map (event W) =
      (Val.e a'.y :: a'.probes.vals).map (event W)) :
    a.y=a'.y∧a.probes=a'.probes:=by
  have hmap:Function.Injective (fun z:E => Ev.sample z):=by
    intro u v h;exact Ev.sample.inj h
  simp only [Commitment.vals,List.cons_append,List.nil_append,List.map_append,
    List.map_cons,List.map_nil,event,List.cons.injEq,Ev.read.injEq,Ev.sample.injEq,
    List.map_map,true_and] at he
  obtain ⟨hy,hb,hn,hrest⟩:=he
  obtain ⟨hd,he⟩:=List.append_inj hrest (by simp only [List.length_map,ha,ha'])
  have hd':a.probes.draws=a'.probes.draws:=List.map_injective_iff.mpr hmap hd
  simp only [List.cons.injEq,Ev.read.injEq,and_true] at he
  obtain ⟨hy0,hy1⟩:=he
  refine ⟨hy,?_⟩
  exact (show ∀ b c:Commitment,b.bind=c.bind→b.nonce=c.nonce→b.draws=c.draws →
      b.y₀=c.y₀→b.y₁=c.y₁→b=c from by
    intro b c
    cases b; cases c; simp; tauto)
    _ _ hb hn hd' hy0 hy1
theorem replay_unique {d d':Digest} (hc:s.acc=s'.acc)
    (h:Replay (view p) (values p s d) a)
    (h':Replay (view p) (values p s' d') a') :
    a.claims=a'.claims:=by
  obtain ⟨es,_,he,_,hw⟩:=h.after
  obtain ⟨es',_,he',_,hw'⟩:=h'.after
  let W:ProjectedTerminalWire.CommittedWord:=fun _ => []
  let left:=fun (a:Parts) (es:List Ev) => (Val.e a.y :: a.probes.vals).map (event W) ++ es
  have hl (s:NS) (d:Digest) (b:Parts) (l:List Ev)
      (hh:(values p s d).map (event W)=left b l ++ [.read b.nonce,.sample b.batch]) :
      (s.acc.reverse.map (NV.val p)).map (event W)=left b l:=by
    simp only [values,List.reverse_cons,List.map_append,List.append_assoc,
      List.singleton_append] at hh
    apply List.append_inj_left hh
    have hn:=congrArg List.length hh
    simpa only [List.length_append,List.length_map,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] using hn
  have h₁:=hl s d a es (hw W)
  have h₂:=hl s' d' a' es' (hw' W)
  rw [hc] at h₁
  have h₃:=h₁.symm.trans h₂
  unfold left at h₃
  obtain ⟨hw,hes⟩:=List.append_inj h₃ (by
    simp only [List.length_map,List.length_cons,Commitment.vals,List.length_append,
      h.draws,h'.draws,List.length_nil])
  obtain ⟨hy,hs⟩:=bundle_eq h.draws h'.draws hw
  rw [hy,hes,he'] at he
  have h₄:=(VerifierProgram.ret.inj (Option.some.inj he)).symm
  rw [Parts.claims,Parts.claims,hs,h₄]
def evidence (P:Log) (q:ByteArray) (p:Proof) (s:NS) (a:Parts):Prop :=
  p.size=6240∧s.off+8=6240∧batchKey p s=q ∧
    ∃ d st f L,(q0Q,d)∈L∧(digestBytes d ++ header p,st)∈L ∧
      runs L ((steps p Lv).walk Lv firstItems) (initial st) s ∧
      Prior P L s.st∧Replay (view p) (values p s f) a
theorem bytes_end (hs:s.off+8=6240) (hp:p.size=6240) :
    bytes p s=bl (s.buf ++ p.extract s.off (s.off+8)):=by
  rw [bytes,bl_append,bl_extract',List.take_of_length_le]
  rw [List.length_drop,← size_bl,hp];omega
theorem complete (p:Proof) :
    bl (header p) ++ bytes p (initial default)=bl p:=by
  change bl (p.extract 0 (0+824)) ++ ([] ++ (bl p).drop 824)=bl p
  rw [bl_extract',List.drop_zero,List.nil_append,List.take_append_drop]
theorem unique (hc : ¬ ProjectedTranscript.Bad P)
    (h:evidence P q p s a) (h':evidence P q p' s' a') :
    p=p'∧a.claims=a'.claims:=by
  obtain ⟨hp,hs,hq,d,st,f,L,h₀,h₁,hw,hx,hr⟩:=h
  obtain ⟨hp',hs',hq',d',st',f',L',h₀',h₁',hw',hx',hr'⟩:=h'
  obtain ⟨hd,hb⟩:=rust_unique (hq.trans hq'.symm)
  have ho:s.off=s'.off:=by omega
  have ht:Sync P L L' p p' s s' :=
    ⟨hx,hx',hd,ho,by rw [bytes_end hs hp,bytes_end hs' hp',hb]⟩
  obtain ⟨hi,ha⟩:=Align.walk firstItems hc hw hw' ht
  have hh:=(initial_anchor h₀ h₁ hp hi.left).2
  have hh':=(initial_anchor h₀' h₁' hp' hi.right).2
  have ht':st=st':=hi.parent
  rw [ht'] at hh
  have hheader:=ProjectedOrigin.same hc hh hh'
  rw [request_eq,request_eq] at hheader
  have hb':=(rust_unique hheader).2
  have hpp:p=p':=by
    apply ba_ext
    rw [← complete p,← complete p',hb']
    exact congrArg _ hi.tail
  subst p'
  exact ⟨rfl,replay_unique (ha rfl) hr hr'⟩
end Batch
end
end Lvm6.ProjectedFront
end

-- ProjectedFrontBatch.lean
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
open Lvm (digestAt)
open ProjectedSetup (Both good)
namespace Batch
variable {P:Log} {q:ByteArray} {p:Proof} {s:NS} {a:Parts}
def record (P:Log) (q:ByteArray) :=
  {z:Proof × NS × Parts // evidence P q z.1 z.2.1 z.2.2}
def failures (t:Both) (P:Log) (q:ByteArray):Finset Digest :=
  if h:Nonempty (record P q) then
    let z:=(Classical.choice h).val
    badBatch z.2.2.claims (wordListAt (Probe.code t) P (digestAt z.1 840))
  else ∅
theorem failure_eq (t:Both) (hc : ¬Bad P) (h:evidence P q p s a) :
    failures t P q=badBatch a.claims (wordListAt (Probe.code t) P (digestAt p 840)):=by
  have hh:Nonempty (record P q):=⟨⟨(p,s,a),h⟩⟩
  rw [failures,dite_eq_left hh]
  obtain ⟨hp,ha⟩:=unique hc (Classical.choice hh).property h
  dsimp only
  rw [hp,ha]
theorem bound {t:Both} (ht:good t) (P:Log) (q:ByteArray) :
    mass (failures t P q)≤allowance:=by
  unfold failures
  split
  · rename_i h
    have hr:=priced (Probe.valid ht) P (digestAt (Classical.choice h).val.1 840)
      _ (Classical.choice h).val.2.2.size
    exact le_self_add.trans hr.2
  · simp [mass]
def charge (P:Log) (q:ByteArray):ℝ≥0 :=
  if ProjectedOrigin.gate P q 221 then allowance else 0
def flag (t:Both) (P:Log) (q:ByteArray) (d:Digest):ℝ≥0 :=
  if ProjectedOrigin.gate P q 221∧d∈failures t P q then 1 else 0
def issue (t:Both):Extra.Issue:=fun P q d =>
  ⟨fun _ => flag t P q d,fun _ _ _ => le_of_eq (const_sum _)⟩
def cost (t:Both) (L:Log):=Extra.bank (issue t) L
theorem empty (t:Both):cost t []=0:=rfl
theorem fixed (P:Log) (q:ByteArray) (hl:P.length < logCap) :
    ProjectedSetup.FixedStep cost P q (charge P q):=by
  intro t ht _ _
  by_cases hs:select q = .setup
  · have hn : ¬ ProjectedOrigin.gate P q 221:=fun h => by
      have hh:=h.1
      rw [hs] at hh; contradiction
    have hz (d:Digest):cost t (P ++ [(q,d)])=cost t P:=by
      rw [cost,Extra.bank,Extra.pool_append,cost,Extra.bank]
      have hh (L:Log) :
          Extra.total (P ++ [(q,d)]) (Extra.pool (issue t) L) =
          Extra.total P (Extra.pool (issue t) L):=by
        induction L using List.reverseRec with
        | nil => rfl
        | append_singleton _ e ih =>
          obtain ⟨a,b⟩:=e
          rw [Extra.pool_append]
          exact congrArg (flag t _ a b + ·) ih
      change flag t P q d + Extra.total (P ++ [(q,d)]) (Extra.pool (issue t) P)=Extra.total P (Extra.pool (issue t) P)
      rw [hh,flag,ite_eq_right (fun h => hn h.1),zero_add]
    simp only [hz,const_sum,charge,ite_eq_right hn,add_zero,le_refl]
  · simp only [fun d => ProjectedSetup.other t q d hs]
    apply Extra.bank_average _ _ _ hl
    by_cases hg:ProjectedOrigin.gate P q 221
    · simp only [issue,flag,hg,true_and,charge,ite_true]
      rw [sum_boole,filter_mem_eq_inter,univ_inter]
      have h:=bound ht.codes P q
      rw [mass,fintype_card_digest,div_le_iff₀ (by positivity)] at h
      rw [Nat.cast_pow,Nat.cast_ofNat] at h
      exact h
    · simp [issue,flag,hg,charge]
theorem gate {q:ByteArray} (h:evidence P q p s a)
    (hq:select q = .chain):ProjectedOrigin.gate P q 221:=by
  obtain ⟨hp,_,rfl,d,st,f,L,h₀,h₁,hw,hx,_⟩:=h
  have ha:=Align.push_walk firstItems hw hx
  have hn:=ha.2 2 (Align.initial_anchor h₀ h₁ hp ha.1).1
  rw [Align.count_before] at hn
  exact ⟨hq,by rw [batchKey,previous_rust _ hq];exact hn⟩
theorem safe {t:Both} {L T:Log} {d:Digest} (hc : ¬Bad P)
    (he:L=P++(q,d)::T) (hq:select q = .chain) (h:evidence P q p s a)
    (ht:cost t L < 1) :
    d∉badBatch a.claims (wordListAt (Probe.code t) P (digestAt p 840)):=by
  intro hh
  rw [cost,he] at ht
  have hp:=Extra.protected_bet (P:=P) (S:=T) ht
  change flag t P q d < 1 at hp
  rw [flag,failure_eq t hc h,ite_eq_left ⟨gate h hq,hh⟩] at hp
  exact lt_irrefl _ hp
end Batch
end
end Lvm6.ProjectedFront
end

-- ProjectedFrontSafe.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
open ProjectedPack ProjectedSwitch ProjectedShort ProjectedMatrix.Puncture
open ProjectedSetup (Both good)
open ProjectedSampling
open scoped NNReal Classical
noncomputable section
variable {L:Log} {x:Checked} {a:Parts} {cap:Entry}
  {first:Fin L.length} {rest:List (Fin L.length)}
  {packet:Proof} {z:Input} {vk c:Digest} {t:Both}
theorem Trace.wires_before {P T:Log} {q:ByteArray}
    (h:Trace L (expanded packet) z.front a cap first rest)
    (hv:Verified L vk c packet z) (hb : ¬ProjectedTranscript.Bad L)
    (he:L=P ++ (q,z.front.prev)::T) :
    wires P (digestAt (expanded packet) 840) =
      wires (L.take first.val) (digestAt (expanded packet) 840):=by
  have hm:=h.capMem
  have hx:=h.trail
  have hh:=hb
  rw [he] at hh hm hx
  have hr:BoundRoot P (digestAt (expanded packet) 840) :=
    ⟨cap,earlier_entry hh hm (by decide) hx,h.root⟩
  obtain ⟨_,ho⟩:=hv.opening.core.first
  obtain ⟨_,v,he',_⟩:=from_valid ho.first
  have ha:=hv.opening.authentication.1
  rw [he',he] at ha
  have hp:=present_of_auth (a:=.outer) (v:=v) (rs:=z.opening.core.first.rows) hh hr ha
  have hs:=stable_wires hh hp
  rw [←he] at hs
  exact hs.symm.trans (h.wire_eq hv hb)
theorem Trace.batch_safe (h:Trace L (expanded packet) z.front a cap first rest)
    (hv:Verified L vk c packet z) (hb : ¬ProjectedTranscript.Bad L)
    (ht:Batch.cost t L < 1) :
    z.front.prev∉badBatch a.claims
      (wordListAt (Probe.code t) (L.take first.val) (digestAt (expanded packet) 840)):=by
  obtain ⟨d,st,s,h₀,h₁,hw,hoff,hask,hsel,hr⟩:=h.tail
  obtain ⟨P,T,he⟩:=List.mem_iff_append.mp hask
  have hc : ¬ProjectedTranscript.Bad P:=clean_prefix
    (tail:=(batchKey (expanded packet) s,z.front.prev)::T) (by rwa [←he])
  have hs:Align.Prior P L s.st:=Align.Prior.before he hb (previous_rust _ hsel)
  have ev:Batch.evidence P (batchKey (expanded packet) s) (expanded packet) s a :=
    ⟨hv.front.size,hoff,rfl,d,st,z.front.prev,L,h₀,h₁,hw,hs,hr⟩
  have heq:=Batch.safe hc he hsel ev ht
  rw [wordListAt,h.wires_before hv hb he] at heq
  exact heq
theorem Trace.recovered (h:Trace L (expanded packet) z.front a cap first rest)
    (hv:Verified L vk c packet z) (hb : ¬ProjectedTranscript.Bad L)
    (hg:good t) (hp:Probe.cost t L < 1) (ht:Batch.cost t L < 1)
    {D:decoder} (hd:Function.LeftInverse D (linear (Probe.code t))) (u η:E2) :
    let root:=digestAt (expanded packet) 840
    let Y:=wires L root
    let S:=wordListAt (Probe.code t) (L.take first.val) root
    let b:=z.front.claim.dec
    η∉S.biUnion (bad (weights b) b.2 u) →
    ∀ W:Group E2 16 (2^22),
      valid (code (Probe.code t)) (sites Y) 211977 D
        (ProjectedPack.initial Y (weights b) b.2 u η) W →
      let m:=chosen S a.probes
      m=unpackRows D W∧encoded (Probe.code t) m=W ∧
      (∀ r,legal (fun s => restore m s r))∧KBB.Four.phaseHolds a.out (stackOf m):=by
  obtain ⟨v,htv,_⟩:=h.tape
  exact h.recover hv hb (Probe.valid hg) hd htv u η
    (Probe.safety h hv.front.size hb hp htv) (h.batch_safe hv hb ht)
end
end Lvm6.ProjectedFront
end
