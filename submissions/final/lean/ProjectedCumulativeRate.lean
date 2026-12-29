import ProjectedLegacyDrift
import ProjectedLegacyGate
import BipartiteBridge
import ProjectedFrontAlign
import ProjectedTerminalMeter
import ProjectedFrontGuarded

-- ProjectedLegacyMeter.lean
section
namespace Lvm6.ProjectedLegacy
open RecursionFast Lvm.FS Lvm.Bip ProjectedTranscript
open Multiproof.TruncatedMerkle (satisfying mem_satisfying projCount projCount_eq)
open Quad.Pending Quad.Tasks.Pay
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
attribute [local irreducible] Finset.univ
def labelCost (L:Log):ℝ≥0:=if BadP17 L then 1 else 0
def labelFee (q:ByteArray):ℝ≥0:=if select q = .p17 then 384/(2048*2^128) else 0
theorem label_empty:labelCost []=0:=by simp [labelCost,not_badP17_nil]
theorem label_clean {L:Log} (h:labelCost L < 1) : ¬BadP17 L:=by
  intro he
  rw [labelCost,ite_eq_left he] at h
  exact h.false
theorem label_step {L:Log} {q:ByteArray} (hl:L.length < logCap)
    (h : ¬BadP17 L):Drift labelCost L q (labelFee q):=by
  rw [Drift,labelCost,ite_eq_right h,zero_add]
  unfold labelCost
  rw [Finset.sum_boole]
  have hs:(Finset.univ.filter fun d:Digest => BadP17 (L ++ [(q,d)])).card ≤
      if select q = .p17 then projCount else 0:=by
    simp only [← (class_auth q).1]
    refine le_trans ?_ (card_badP17_snoc h hl)
    exact Finset.card_le_card fun d hd => by rw [mem_satisfying]; exact (Finset.mem_filter.mp hd).2
  apply (Nat.cast_le.mpr hs).trans
  rw [labelFee,projCount_eq]
  split
  · rw [← NNReal.coe_le_coe,Q]; norm_num
  · simp
end
end Lvm6.ProjectedLegacy
end

-- ProjectedLegacySchedule.lean
section
namespace Lvm6.ProjectedLegacy
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.X Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.BipBridge ProjectedTranscript ProjectedOrigin ProjectedParser
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 32768
abbrev spec (hg:V.staticOk6 V.base6=true) (vk:Digest) :=
  schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk
variable (hg:V.staticOk6 V.base6=true) (vk:Digest)
theorem caps:(spec hg vk).CapsOK offsF :=
  capsOK_ofOps offsF (fun _ => id) 8 (fun _ => opsOf P17.levs (sched6 P17))
    (fun _ => V.widths (sched6 P17)) (fun _ => false)
    (fun x => prog6_sched _ (V.phasesFollow6 V.base6 hg) vk x)
    (fun _ _ => rfl) (fun _ => fmt_P17L)
theorem budget (shape:SProg):(Cert.K0 hg shape vk).ε + (Cert.K0 hg shape vk).εB ≤
    1600 / (2048 * 2^128):=by
  rw [Cert.K0_ε_eq,Cert.K0_εB_eq,← NNReal.coe_le_coe]
  push_cast [εI6]
  norm_num
def aligned (n:ℕ):=decide (n%8=0∧qTagLen n=3)
private theorem append_widths (n w : ℕ) (ws : List ℕ) :
    (List.replicate n [w]).flatten ++ ws =
      Nat.rec (motive := fun _ => List ℕ) ws (fun _ tail => w :: tail) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.singleton_append,List.cons_append,ih]
private theorem widths_fold (s : List V.Item) : V.widths s =
    List.rec (motive := fun _ => List ℕ) [] (fun i _ tail =>
      match i with
      | .E n => Nat.rec (motive := fun _ => List ℕ) tail (fun _ xs => 16 :: xs) n
      | .K n => Nat.rec (motive := fun _ => List ℕ) tail (fun _ xs => 8 :: xs) n
      | .G _ | .pos _ _ => 8 :: tail
      | _ => tail) s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    cases i <;> simp only [V.widths,V.widthsI,ih,append_widths] <;> rfl
private theorem aligned_fold (cO : ℕ → ℕ → ℕ) (ws : List ℕ) (b : ℕ) (os : List Op) :
    (segLensOp cO ws b os).all aligned =
      List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => true)
        (fun op _ next ws b => match op with
          | .rd => List.casesOn (motive := fun _ => Bool) ws
              (next [] (Nat.add b 8)) (fun w rest => next rest (Nat.add b w))
          | .smp => aligned (Nat.add 32 b) && next ws 0
          | .cap ht w => next ws (Nat.add b (Nat.mul 32 (Nat.pow 2 (cO ht w))))
          | .opn _ => next ws b) os ws b := by
  induction os generalizing ws b with
  | nil => rfl
  | cons op os ih =>
    cases op <;> simp only [segLensOp,List.all_cons,ih] <;> first | rfl | cases ws <;> rfl
theorem aligned_P17 :
    (segLensOp (V.capOfL P17.levs) (V.widths (sched6 P17)) 0
      (opsOf P17.levs (sched6 P17))).all aligned=true:=by
  rw [opsOf_P17,sched6_P17_eq,widths_fold,aligned_fold]
  decide +kernel
theorem node_segments (S:Scheme) (modeX:S.Stmt→BipMode)
    (hInit : ∀ x,ValidStmt S x → ∃ os ws,
      Follows (S.P x) os ∧
      (∀ k,(S.atS x).rw k=ws.getD k 8) ∧
      (segLensOp (S.atS x).capOf ws 0 os).all aligned=true)
    {L:Log} {j:ℕ} {I:S.NI} (hN:IsNodeP17 S modeX L j I) :
    ∃ os ws,
      Follows I.st.p os ∧
      (∀ k,(S.atS I.x).rw (nReads I.st.h + k)=ws.getD k 8) ∧
      (segLensOp (S.atS I.x).capOf ws 0 os).all aligned=true:=by
  induction hN with
  | seed x hv _ _ _ _ _ =>
    obtain ⟨os,ws,hF,hrw,hall⟩:=hInit x hv
    exact ⟨os,ws,hF,fun k => by rw [show (S.seedNI x).st.h=[] from rfl,Lvm.FS.nReads_nil,Nat.zero_add]; exact hrw k,hall⟩
  | @child i j I qi ai a msg k hs hb caps hI hij hi hq hcap hst ih =>
    obtain ⟨os₁,ws₁,hF₁,hrw₁,hall₁⟩:=ih
    obtain ⟨os₂,ws₂,buf₂,hF₂,hrw₂,-,hseg⟩ :=
      steps_follow_seg (S.atS I.x) (wordOfP17 S L) hst os₁ ws₁ 0 hF₁ hrw₁
    obtain ⟨h1,h2⟩:=hF₂
    cases os₂ with
    | nil => simp at h1
    | cons o os₃ =>
      have ho:o = .smp:=by simpa using h1
      subst ho
      rw [← hseg] at hall₁
      simp only [segLensOp,List.all_cons,Bool.and_eq_true] at hall₁
      refine ⟨os₃,ws₂,h2 (S.chal a),?_,hall₁.2⟩
      intro m
      show (S.atS I.x).rw (nReads (hs ++ [.sample (S.chal a)]) + m)=ws₂.getD m 8
      rw [Lvm.FS.nReads_sample]; exact hrw₂ m
theorem shape_segment (P:Log) (i:ℕ) (I:(spec hg vk).NI) (msg:Bytes)
    (k:E→VerifierProgram Bool) (hs hb:List Ev) (cs:List CapI)
    (h:IsNodeP17 (spec hg vk) mode3 P i I)
    (hst:((spec hg vk).atS I.x).Steps (wordOfP17 (spec hg vk) P) (I.st,msg)
        (⟨.sample k,hs,hb,cs⟩,[])) :
    aligned (32+msg.length)=true:=by
  obtain ⟨os₁,ws₁,hF₁,hrw₁,hall₁⟩:=node_segments (spec hg vk) mode3
    (fun x _ => ⟨opsOf P17.levs (sched6 P17),V.widths (sched6 P17),
      prog6_sched _ (V.phasesFollow6 V.base6 hg) vk x,fun _ => rfl,aligned_P17⟩) h
  obtain ⟨os₂,ws₂,buf₂,hF₂,-,hlen,hseg⟩ :=
    steps_follow_seg _ _ hst os₁ ws₁ 0 hF₁ hrw₁
  simp only [List.length_nil,Nat.add_zero,Nat.zero_add] at hlen
  obtain ⟨h1,-⟩:=hF₂
  cases os₂ with
  | nil => simp at h1
  | cons o os₃ =>
    have ho:o = .smp:=by simpa using h1
    subst ho
    rw [← hseg] at hall₁
    simp only [segLensOp,List.all_cons,Bool.and_eq_true] at hall₁
    rw [← hlen]; exact hall₁.1
theorem classify {P:Log} {q:ByteArray} (h:Legacy (spec hg vk) mode3 P q) :
    select q = .chain:=by
  have hs:aligned q.size=true∧32≤q.size∧q.size≤queryCap:=by
    rcases h with ⟨x,⟨π,body,he⟩,_,_,_,_,rfl,_⟩ | ⟨i,I,msg,k,hs,hb,cs,hi,⟨_,_,_,rfl⟩,hn,hh⟩
    · have hx:List.length x=824:=hdr6_length he
      rw [Scheme.seedQ_size]
      change aligned (32 + List.length x)=true∧32≤32 + List.length x ∧
        32+List.length x≤queryCap
      rw [hx]; decide
    · rw [size_toQ,List.length_append]
      simp only [Vector.length_toList]
      exact ⟨shape_segment hg vk P i I msg k hs hb cs hi hh,by omega,hn⟩
  obtain ⟨hx,hn,hcap⟩:=hs
  rw [aligned,decide_eq_true_eq] at hx
  apply select_chain hx.1 hn hcap
  intro hp
  have hbad:=(class_auth q).1.mpr (select_p17 hp)
  exact (by decide:(0:Fin 4)≠3) (hbad.symm.trans hx.2)
end
end Lvm6.ProjectedLegacy
end

-- ProjectedLegacyOrigin.lean
section
namespace Lvm6.ProjectedLegacy
open RecursionFast Lvm Lvm.T Lvm.Bip Lvm6.BipBridge
open ProjectedTranscript ProjectedOrigin ProjectedParser
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
variable {P:Log} {q:ByteArray}
theorem prior_unique {k k':ByteArray} {d d' f:Digest} {n:ℕ}
    (hc : ¬Bad P) (hm:(k,d)∈P) (hm':(k',d')∈P)
    (hx:Extends P d f n) (hx':Extends P d' f n):k=k':=by
  obtain ⟨i,hi,he⟩:=List.getElem_of_mem hm
  obtain ⟨j,hj,he'⟩:=List.getElem_of_mem hm'
  obtain ⟨u,hn,hu⟩:=hx [⟨i,hi⟩] (by simp [history,he])
  obtain ⟨v,hn',hv⟩:=hx' [⟨j,hj⟩] (by simp [history,he'])
  have hh:=history_unique hc hu hv (by simp [hn,hn'])
  have heq:i=j:=by
    have:=congrArg List.reverse hh
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.cons.injEq,Fin.mk.injEq] at this
    exact this.1
  subst j
  exact congrArg Prod.fst (he.symm.trans he')
def Old (P:Log) (d:Digest) :=
  ∃ n,Anchor P .front (n+2) d ∧ ∃ (x:List UInt8) (h st:Digest),
    Cert.isBH x=false∧(rustKey h x,st)∈P∧Extends P st d n
variable {hg:V.staticOk6 V.base6=true} {vk:Digest}
theorem node_old {i:ℕ} {I:(spec hg vk).NI} {d:Digest}
    (hn:IsNodeP17 (spec hg vk) mode3 P i I) (he:P[i]? = some (q,d)):Old P d:=by
  induction hn generalizing q d with
  | @seed r j a₀ st x hv hm _ hinit hseed hcap =>
    have hq:select (rustKey a₀ x) = .chain :=
      classify hg vk (.inl ⟨x,hv,hm,r,a₀,hinit,rfl,hcap⟩)
    have ha:Anchor P .front 1 (previous (rustKey a₀ x)):=by
      rw [previous_rust _ hq]
      exact .start (List.mem_of_getElem? hinit)
    have hb:Cert.isBH x=false:=by
      by_contra! h
      simp [mode3,h] at hm
    have hmem:(rustKey a₀ x,st)∈P:=List.mem_of_getElem? hseed
    have hd:st=d:=(Prod.mk.inj (Option.some.inj (hseed.symm.trans he))).2
    subst d
    exact ⟨0,.next ha hmem hq,x,a₀,st,hb,hmem,Extends.start _ _⟩
  | @child i j I qi ai a msg k hs hb caps hprev _ hi hq hcap ht ih =>
    obtain ⟨n,ha,x,h,st,hb',hh,hx⟩:=ih hi
    have hsel:select (rustKey ai msg) = .chain :=
      classify hg vk (.inr ⟨i,I,msg,k,hs,hb,caps,hprev,⟨qi,ai,hi,rfl⟩,hcap,ht⟩)
    have hmem:(rustKey ai msg,a)∈P:=List.mem_of_getElem? hq
    have hd:a=d:=(Prod.mk.inj (Option.some.inj (hq.symm.trans he))).2
    subst d
    have hp:=previous_rust _ hsel
    exact ⟨n+1,.next (by rwa [hp]) hmem hsel,x,h,st,hb',hh,hx.trans (.step hmem hp)⟩
theorem origin (h:Legacy (spec hg vk) mode3 P q) :
    gate P q 1∨(select q = .chain∧Old P (previous q)):=by
  have ht:=classify hg vk h
  rcases h with ⟨x,_,_,_,a,hq,rfl,_⟩ | ⟨i,I,msg,k,hs,hb,cs,hi,⟨qi,ai,hh,rfl⟩,_⟩
  · refine Or.inl ⟨ht,?_⟩
    change Anchor P .front 1 (previous (rustKey a ((spec hg vk).enc x)))
    rw [previous_rust _ ht]
    exact .start (List.mem_of_getElem? hq)
  · refine Or.inr ⟨ht,?_⟩
    change Old P (previous (rustKey ai msg))
    rw [previous_rust _ ht]
    exact node_old hi hh
theorem anchored (h:Legacy (spec hg vk) mode3 P q) :
    ∃ n,gate P q n:=by
  rcases origin h with ha | ⟨hq,n,ha,_⟩
  · exact ⟨1,ha⟩
  · exact ⟨n+2,hq,ha⟩
theorem disjoint_front (hc : ¬Bad P) (h:Legacy (spec hg vk) mode3 P q) :
    ¬ProjectedGate P q:=by
  rintro ⟨m,hm,hle,h',st',hdr,hv',he',hx'⟩
  rcases origin h with ha | ⟨hq,n,ha,x,a,st,hv,he,hx⟩
  · have:=gate_unique hc ha hm
    omega
  · have hn:m=n+2:=gate_unique hc hm ⟨hq,ha⟩
    rw [hn,Nat.add_sub_cancel] at hx'
    have ht:=prior_unique hc he he' hx hx'
    rw [ProjectedFront.request_eq] at ht
    exact Bool.false_ne_true (hv.symm.trans ((congrArg Cert.isBH
        (ProjectedFront.Align.rust_unique ht).2).trans hv'))
end
end Lvm6.ProjectedLegacy
end

-- ProjectedCumulativeRate.lean
section
namespace Lvm6.ProjectedCumulative
open RecursionFast Lvm.Bip Lvm6.BipBridge ProjectedTranscript ProjectedOrigin
open Quad.Tasks.Pay ProjectedContract ProjectedLegacy ProjectedRetro
open ProjectedShort (guardFee)
open Lvm6.Params17BS (εIB)
open ProjectedTerminalBank (allowed)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {P:Log} {q:ByteArray}
variable (hg:V.staticOk6 V.base6=true) (vk:Digest)
def oldRate (P:Log) (q:ByteArray):ℝ≥0 :=
  labelFee q + (if Legacy (spec hg vk) mode3 P q then 1600/(2048*2^128) else 0)
def newRate (P:Log) (q:ByteArray):ℝ≥0 :=
  (if ProjectedGate P q then 1856/(2048*2^128) else 0) +
    if allowed P q then εIB else 0
theorem no_chain (h:select q ≠ .chain) :
    oldRate hg vk P q + newRate P q=labelFee q:=by
  have hx : ¬ Legacy (spec hg vk) mode3 P q:=fun hx => h (classify hg vk hx)
  have hy : ¬ ProjectedGate P q:=fun hy => h hy.chain
  have hz : ¬ allowed P q:=fun hz => h hz.chain
  simp [oldRate,newRate,hx,hy,hz]
theorem chain_cap (hb : ¬Bad P) (hc:select q = .chain) :
    oldRate hg vk P q + newRate P q≤2023/(2048*2^128):=by
  have h0:labelFee q=0:=by simp [labelFee,hc]
  rw [oldRate,newRate,h0,zero_add]
  by_cases ht:allowed P q
  · have hx : ¬ Legacy (spec hg vk) mode3 P q:=by
      intro h
      obtain ⟨n,hn⟩:=anchored h
      exact ht.noFront hb n hn
    have hy : ¬ ProjectedGate P q:=by
      rintro ⟨n,hn,_⟩
      exact ht.noFront hb n hn
    rw [ite_eq_right hx,ite_eq_right hy,ite_eq_left ht,zero_add,zero_add,← NNReal.coe_le_coe]
    push_cast [εIB]
    norm_num [Params17BS.εIBU]
  rw [ite_eq_right ht,add_zero]
  by_cases hx:Legacy (spec hg vk) mode3 P q
  · rw [ite_eq_left hx,ite_eq_right (disjoint_front hb hx),add_zero,← NNReal.coe_le_coe]
    norm_num
  rw [ite_eq_right hx,zero_add]
  split
  · rw [← NNReal.coe_le_coe]; norm_num
  · exact zero_le
theorem price_terminal (ht:select q = .terminal) :
    oldRate hg vk P q + newRate P q≤1 / (2048*2^128):=by
  rw [no_chain hg vk (by simp [ht])]
  simp [labelFee,ht]
theorem price_other (hb : ¬Bad P) (_ht:select q ≠ .terminal) :
    oldRate hg vk P q + newRate P q + (guardFee q + nonceRate q) ≤
      2047 / (2048 * 2^128):=by
  by_cases hc:select q = .chain
  · apply (add_le_add_left (chain_cap hg vk hb hc) _).trans
    rw [ProjectedShort.guardFee_other (by simp [hc]),fee_rust hc,
      nonceRate,ite_eq_right (by simp [hc]),← NNReal.coe_le_coe]
    norm_num
  rw [no_chain hg vk hc]
  by_cases hp:select q = .p17
  · rw [labelFee,ite_eq_left hp,nonceRate,ite_eq_right (by simp [hp]),add_zero]
    apply (add_le_add_right (ProjectedShort.guard_max q) _).trans
    rw [← NNReal.coe_le_coe]
    norm_num
  rw [labelFee,ite_eq_right hp,zero_add]
  exact (base_price q).trans (by rw [← NNReal.coe_le_coe]; norm_num)
theorem price_split :
    (if ProjectedGate P q then (1856:ℝ≥0)/(2048*2^128) else 0) +
      ProjectedTerminalMeter.price P q=newRate P q + Δ q + β q:=by
  rw [ProjectedTerminalMeter.price,newRate]
  by_cases h:allowed P q
  · have hn:=other_meta (q:=q) (by simp [h.chain])
    simp [h,Δ,β,hn]
  · simp [h,add_assoc]
end
end Lvm6.ProjectedCumulative
end
