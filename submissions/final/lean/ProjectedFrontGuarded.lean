import ProjectedFrontEvidence
import ProjectedFrontBank
import ProjectedLegacyGate

-- ProjectedFrontSplice.lean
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
variable {L P:Log} {p:Proof} {d:Digest} {c:Frame} {n:ℕ}
theorem anchor_prior (h:Anchor L .front n d) (hp:Align.Prior P L d) :
    Anchor P .front n d:=by
  generalize he:ProjectedOrigin.Origin.front=o at h
  induction h with
  | start h => exact .start (hp.atKey h)
  | nonce => contradiction
  | next _ hm hq ih =>
    cases he
    exact .next (ih (hp.down (Extends.step hm rfl)) rfl) (hp.atKey hm) hq
theorem Frame.bound.prior (h:c.bound L d) (hp:Align.Prior P L d) :
    c.bound P d:=by
  obtain ⟨hb,hl,h,st,hdr,b,ha,hh,hm,hb',hx,hy⟩:=h
  have hq:select (rustKey st (b ++ c.root.toList)) = .chain :=
    rust_roles _ (.inr (.inr (.inr (.inr (by simp [hb'])))))
  exact ⟨hb,hl,h,st,hdr,b,anchor_prior ha hp,
    (hp.down (Extends.step hm (previous_rust _ hq))).atKey hh,hp.atKey hm,hb',hx,hy⟩
def frameOf (p:Proof) (a:Parts):Frame :=
  ⟨view p,a.y,digestAt p 840,a.probes⟩
def origin (L:Log) (hdr:ByteArray) (d:Digest) :=
  ∃ h st q,(digestBytes h ++ hdr,st)∈L∧(q,d)∈L∧previous q=st
def body (c:Frame) (L:Log) (out:PhaseOutput) (hdr:ByteArray) (prev:Digest) :=
  ∃ init d b z xs,c.bound L init∧c.prologue z ∧
    Script L init [] (z ++ xs) d b∧(z ++ xs).map Token.shape=template ∧
    (phase c.x c.y).after (xs.map Token.ev)=some (.ret out)∧origin L hdr init ∧
    ∃ q,(q,prev)∈L∧select q = .chain∧previous q=d
theorem read_count (xs:List Token) :
    (xs.map Token.shape).count none=(xs.map Token.val).countP
      (fun v => match v with | .c _ => true | _ => false):=by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [Token.shape,Token.val,ih]
theorem split_body {ys:List Token} {b:Commitment} {nonce draw:E} {es:List Ev}
    {v:List Val} (hc:b.draws.length=44) (h:ys.map Token.val ++ [.e nonce,.c draw] =
      initials b ++ v)
    (he:ys.map Token.ev=(initials b).map (event (fun _ => [])) ++ es) :
    ∃ z xs,ys=z ++ xs∧z.map Token.val=initials b ∧
      (z.map Token.shape).count none=44∧xs.map Token.ev=es:=by
  have hi:=h
  have hn:(initials b).length=47:=by
    simp [initials,hc]
  have hlen:(ys.map Token.val).length≥47:=by
    have hr:=congrArg List.length he
    rw [List.length_map,List.length_append,List.length_map,hn] at hr
    rw [List.length_map];omega
  have hz:=congrArg (List.take 47) hi
  rw [List.take_append_of_le_length hlen,List.take_left' hn,← List.map_take] at hz
  have hs:=congrArg (List.drop 47) he
  rw [List.drop_left' (by rw [List.length_map,hn]),← List.map_drop] at hs
  refine ⟨ys.take 47,ys.drop 47,(List.take_append_drop _ _).symm,hz,?_,hs⟩
  rw [read_count,hz]
  simp [initials,List.countP_map]
  change b.draws.countP (fun _ => true)=44
  simp [hc]
theorem replay_tokens {ys:List Token} {x:Hdr} {a:Parts}
    {y nonce draw:E} {init:Digest} {tr:List Val}
    (hr:Replay x tr a) (he:tr = .e y :: .cap 23 64 :: .c (chalOf init) ::
      (ys.map Token.val ++ [.e nonce,.c draw])) :
    a.y=y∧a.probes.bind=chalOf init ∧
    ∃ z xs,ys=z++xs∧z.map Token.val=initials a.probes ∧
      (z.map Token.shape).count none=44 ∧
      (phase x a.y).after (xs.map Token.ev)=some (.ret a.out):=by
  obtain ⟨v,_,hv,_⟩:=hr.arithmetic
  rw [he] at hv
  change _ = .e a.y :: .cap 23 64 :: .c a.probes.bind :: (initials a.probes ++ v) at hv
  simp only [List.cons.injEq,Val.e.injEq,Val.c.injEq,true_and] at hv
  obtain ⟨hy,hi,hv⟩:=hv
  obtain ⟨es,_,ha,_,hw⟩:=hr.after
  let W:ProjectedTerminalWire.CommittedWord:=fun _ => []
  have hw':=hw W
  rw [he] at hw'
  change _=(.e a.y :: .cap 23 64 :: .c a.probes.bind :: initials a.probes).map
    (event W) ++ es ++ [.read a.nonce,.sample a.batch] at hw'
  rw [hy,hi] at hw'
  have hev:(event W ∘ Token.val)=Token.ev:=funext (Token.event_val W)
  simp only [List.map_cons,List.map_append,List.map_map,hev,List.cons_append,
    List.cons.injEq,true_and] at hw'
  obtain ⟨z,xs,hz,hz',hc,hx⟩:=split_body hr.draws hv
    (List.append_inj_left hw' (by simpa only [List.length_append,List.length_map,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] using congrArg List.length hw'))
  exact ⟨hy.symm,hi.symm,z,xs,hz,hz',hc,by rw [hx];exact ha⟩
theorem scripted {a:Parts} {cap:ByteArray × Digest} {first:Fin L.length}
    {rest:List (Fin L.length)} {x:Checked}
    (h:Trace L p x a cap first rest) (hp:p.size=6240) :
    body (frameOf p a) L a.out (header p) x.prev:=by
  obtain ⟨d,st,s,h₀,h₁,hw,_,hprev,hsel,hr⟩:=h.tail
  rw [firstItems,List.append_assoc] at hw
  obtain ⟨u,hpre,hbody⟩:=Walk.append (is:=introItems) (js:=probes++arithmetic) hw
  obtain ⟨i,hkey,_,hst,_,hbuf,hacc⟩:=intro_log hpre hp
  obtain ⟨ys,hpath,hform,hvals⟩:=as_script p hbody
  rw [hbuf,hst] at hpath
  rw [hacc] at hvals
  let scalar:=extract p 824 16
  let nonce:=eOfBytes (extract p s.off 8)
  have hv:values p s x.prev = .e (eOfBytes scalar) :: .cap 23 64 ::
      .c (chalOf L[i.val].2) :: (ys.map Token.val ++ [.e nonce,.c (chalOf x.prev)]):=by
    simp only [values,List.reverse_cons,List.map_append,hvals,
      List.reverse_nil,List.map_nil,List.nil_append,List.cons_append,List.append_assoc,
      List.map_cons,NV.val,scalar,nonce,extract,bl_extract']
  obtain ⟨hy,hbi,z,xs,rfl,hz,hc,ha⟩:=replay_tokens hr hv
  refine ⟨_,_,_,z,xs,?_,⟨hz,hc⟩,hpath,hform,ha,?_,_,hprev,hsel,previous_rust _ hsel⟩
  all_goals
    have hstart:=Align.initial_anchor h₀ h₁ hp (P:=L) (by intro e hm _ _;exact hm)
    have hmem:(rustKey st (scalar ++ (digestAt p 840).toList),L[i.val].2)∈L:=by
      rw [← hkey]
      exact List.getElem_mem i.isLt
    have hlen:scalar.length=16:=extract_len (by omega)
    have hs:select (rustKey st (scalar ++ (digestAt p 840).toList)) = .chain :=
      rust_roles _ (.inr (.inr (.inr (.inr (by simp [hlen])))))
    rw [request_eq] at h₁
  · refine ⟨hbi,hr.draws,d,st,bl (header p),scalar,?_,h₁,hmem,hlen,rfl,hy⟩
    exact .next (by rw [previous_rust _ hs];exact hstart.1) hmem hs
  · exact ⟨d,st,_,hstart.2,hmem,previous_rust _ hs⟩
end Arith
end
end Lvm6.ProjectedFront
end

-- ProjectedFrontGuarded.lean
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
open ProjectedSetup (Both good)
open ProjectedOrigin (ProjectedGate)
open ProjectedSampling (mass)
def active (t:Both):Extra.Issue:=fun P q d =>
  if ProjectedGate P q then
    if ProjectedOrigin.gate P q 3 then Probe.issue Probe.primary t P q d
    else if ProjectedOrigin.gate P q 221 then Batch.issue t P q d
    else issue t P q d
  else Extra.Bet.none
def guarded (t:Both) (L:Log):=Extra.bank (active t) L
theorem guarded_empty (t:Both):guarded t []=0:=rfl
def available (P:Log) (q:ByteArray):ℝ≥0 :=
  if ProjectedGate P q then allowance else 0
theorem active_price {t:Both} (ht:good t) (P:Log) (q:ByteArray) :
    ∑ d,(active t P q d).value (P ++ [(q,d)])≤available P q * Q:=by
  by_cases hg:ProjectedGate P q
  · simp only [active,available,ite_eq_left hg]
    by_cases hp:ProjectedOrigin.gate P q 3
    · simp only [ite_eq_left hp]
      by_cases ha:Probe.admits Probe.primary P q
      · simp only [Probe.issue,ite_eq_left ha]
        apply (Serial.average _ P q).trans
        apply mul_le_mul_left
        exact le_self_add.trans (priced (Probe.valid ht) P (Probe.root P q)
          (List.replicate 6 default) (by simp)).1
      · simp [Probe.issue,ha,Extra.Bet.none]
    · simp only [ite_eq_right hp]
      by_cases hb:ProjectedOrigin.gate P q 221
      · simp only [ite_eq_left hb]
        simp only [Batch.issue,Batch.flag,hb,true_and]
        rw [sum_boole,filter_mem_eq_inter,univ_inter]
        have h:=Batch.bound ht P q
        rw [mass,fintype_card_digest,div_le_iff₀ (by positivity),Nat.cast_pow,Nat.cast_ofNat] at h
        exact h
      · simp only [ite_eq_right hb]
        by_cases hh:Nonempty (Test t P q)
        · let a:=Classical.choice hh
          simp only [issue,dite_eq_left hh]
          refine (launch_average (contract t P a.info.front a.valid) a.ready a.draw P q).trans ?_
          apply mul_le_mul_left
          exact a.cheap.trans (by rw [price,allowance,←NNReal.coe_le_coe];push_cast;norm_num)
        · simp [issue,hh,Extra.Bet.none]
  · simp [active,hg,available,Extra.Bet.none]
theorem active_setup (t:Both) (P:Log) (q:ByteArray) (d:Digest)
    (L:Log) (k:ByteArray) (r:Digest) (hk:select k = .setup) :
    (active t P q d).value (L ++ [(k,r)])=(active t P q d).value L:=by
  unfold active
  split
  · split
    · exact Probe.issue_setup _ _ _ _ _ _ _ _ hk
    · split
      · rfl
      · exact ignores _ _ _ _ _ _ _ hk
  · rfl
theorem guarded_total (t:Both) (P L:Log) (k:ByteArray) (r:Digest)
    (hk:select k = .setup) :
    Extra.total (L ++ [(k,r)]) (Extra.pool (active t) P) =
      Extra.total L (Extra.pool (active t) P):=by
  induction P using List.reverseRec with
  | nil => rfl
  | append_singleton P e ih =>
    obtain ⟨q,d⟩:=e
    rw [Extra.pool_append]
    simp only [Extra.total,List.map_cons,List.sum_cons,active_setup t P q d L k r hk]
    exact congrArg (_ + ·) ih
theorem guarded_fixed (P:Log) (q:ByteArray) (hl:P.length < logCap)
    (_hb : ¬ProjectedTranscript.Bad P) :
    ProjectedSetup.FixedStep guarded P q
      (if ProjectedGate P q then 1856/(2048*2^128) else 0):=by
  intro t ht _ _
  by_cases hs:select q = .setup
  · have hn : ¬ProjectedGate P q:=by
      intro h
      have hh:=h.chain
      rw [hs] at hh;contradiction
    have he (d:Digest):guarded t (P ++ [(q,d)])=guarded t P:=by
      rw [guarded,Extra.bank,Extra.pool_append]
      change (active t P q d).value (P ++ [(q,d)]) +
        Extra.total (P ++ [(q,d)]) (Extra.pool (active t) P)=_
      rw [guarded_total _ _ _ _ _ hs]
      simp [active,hn,Extra.Bet.none,guarded,Extra.bank]
    simp only [he,const_sum,ite_eq_right hn,add_zero,le_refl]
  · simp only [fun a => ProjectedSetup.other t q a hs]
    exact Extra.bank_average _ _ _ hl (active_price ht.codes P q)
end Arith
end
end Lvm6.ProjectedFront
end
