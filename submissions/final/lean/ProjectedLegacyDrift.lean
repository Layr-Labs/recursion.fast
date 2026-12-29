import ProjectedRetroBank
import ProjectedContract

-- ProjectedRetroBudget.lean
section
namespace Lvm6.ProjectedRetro
open RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip Lvm6.Params17BS
open Lvm6.Whir (mchgEps1 mchgEps2)
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
attribute [local irreducible] Finset.univ
open Quad.Pending Quad.Tasks.Pay
open ProjectedShort ProjectedContract ProjectedTranscript
theorem terminal_class {q:ByteArray} {m} (h:mchgMeta q=some m) :
    select q = .terminal:=(class_auth q).2.mp (mchgMeta_qTag h)
theorem other_meta {q:ByteArray} (ht:select q ≠ .terminal) :
    mchgMeta q=none:=by
  by_contra hn
  obtain ⟨_,hm⟩:=Option.ne_none_iff_exists'.mp hn
  exact ht (terminal_class hm)
theorem other_cost {q:ByteArray} (ht:select q ≠ .terminal) :
    (topFee q + retroFee q) + (β q + Δ q)=0:=by
  simp [β,Δ,retroFee,topFee,isTopMchg,other_meta ht]
theorem no_trunc_guard {q:ByteArray} (ht:select q = .terminal) :
    guardFee q≤280/(2048*2^128):=by
  rw [guardFee_other (by simp [ht])]
  have hf:fee q≤32:=by unfold fee; split_ifs <;> decide
  have h:(fee q:ℝ≥0)≤32:=by exact_mod_cast hf
  exact div_le_div_of_nonneg_right
    ((add_le_add_right (mul_le_mul_of_nonneg_left h zero_le) _).trans (by norm_num)) zero_le
theorem trunc_guard {q:ByteArray} (ht:select q = .terminal) (hn : ¬ IsRootQ q) :
    guardFee q=(fullBadCount:ℝ≥0) / 2 ^ 256:=by
  have hx:qTag q=1:=(class_auth q).2.mpr ht
  have h64:q.size≠64:=by
    intro he
    rw [qTag,he] at hx
    contradiction
  have hp : ¬ projRoot q:=by
    intro he
    rw [suffixed_class (by rw [he.1])] at hx
    contradiction
  rw [guardFee_other (by simp [ht]),fee,ite_eq_right (not_or.mpr ⟨h64,hn⟩),ite_eq_right hp]
  rw [show (fullBadCount:ℝ≥0)=((3 * 2 ^ 120:ℕ):ℝ≥0) from rfl,← NNReal.coe_inj]
  norm_num
theorem terminal_cost {q:ByteArray} (ht:select q = .terminal) :
    (topFee q + retroFee q) + (β q + Δ q) + (guardFee q + nonceRate q) ≤
      2046 / (2048 * 2^128):=by
  rw [nonceRate,ite_eq_right (by simp [ht]),add_zero]
  by_cases hquiet:mchgMeta q=none∨isTopMchg q=true
  · have hz:retroFee q=0∧β q=0∧Δ q=0:=by
      cases hm:mchgMeta q with
      | none => simp [retroFee,β,Δ,hm]
      | some x =>
        obtain ⟨isInt,tree,d,j,bw⟩:=x
        have ht':=hquiet.resolve_left (by simp [hm])
        have hb:248≤bw:=by simpa [isTopMchg,hm] using ht'
        simp [retroFee,β,Δ,hm,not_lt.mpr hb]
    rw [hz.1,hz.2.1,hz.2.2,add_zero,add_zero,add_zero]
    apply (add_le_add (show topFee q≤1024/(2048*2^128) by
      rw [topFee]; split <;> simp) (no_trunc_guard ht)).trans
    rw [← NNReal.coe_le_coe]
    norm_num
  obtain ⟨hm',hnt⟩:=not_or.mp hquiet
  obtain ⟨⟨isInt,tree,d,j,bw⟩,hm⟩:=Option.ne_none_iff_exists'.mp hm'
  obtain ⟨htr,hdT,-,hbw,-⟩:=mchgMeta_bounds hm
  have hb:bw < 248:=by unfold isTopMchg at hnt; rw [hm] at hnt; simpa using hnt
  have hd:1≤d:=by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; rw [hbw] at hb; simp [mchgBits] at hb
    · exact h0
  subst hbw
  have hdH:d≤whirH tree:=(whirH_eq_mchgTreeHt tree htr).symm ▸ hdT
  have hr:=(mchgNodeRow_unpack htr hd hdH hb (row_ok htr hd hdH)).2.2
  rw [topFee,ite_eq_right hnt,zero_add,trunc_guard ht (not_isRootQ_of_meta hm hd)]
  simp only [retroFee,β,Δ,hm,if_pos (And.intro hd hb),rise,Nat.cast_add,nodeBank]
  refine le_trans ?_ (hr.trans ?_)
  · exact le_of_eq (by ac_rfl)
  · rw [← NNReal.coe_le_coe]
    norm_num
end
end Lvm6.ProjectedRetro
end

-- ProjectedRetroPrice.lean
section
/- Only terminal node requests can use the adaptive bank and open-term
   drift. All other requests retain the full residual primary budget. -/
namespace Lvm6.ProjectedRetro
open RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip Lvm6.Params17BS
open Lvm6.Whir (mchgEps1 mchgEps2)
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
attribute [local irreducible] Finset.univ
open Quad.Pending Quad.Tasks.Pay
open ProjectedShort ProjectedContract ProjectedTranscript
open ProjectedSetup
theorem combine {q:ByteArray} {u v:ℝ≥0}
    (ht:select q = .terminal→u + v≤1 / (2048*2^128))
    (ho:select q ≠ .terminal →
      u + v + (guardFee q + nonceRate q)≤2047 / (2048*2^128)) :
    (topFee q + retroFee q + (β q + Δ q + u)) + v + (guardFee q + nonceRate q)
      ≤ 2047 / (2048*2^128):=by
  by_cases he:select q = .terminal
  · refine le_trans ?_ ((add_le_add (terminal_cost he) (ht he)).trans ?_)
    · exact le_of_eq (by ac_rfl)
    · rw [← NNReal.coe_le_coe]
      norm_num
  · rw [← add_assoc (topFee q + retroFee q),other_cost he,zero_add]
    exact ho he
def withMeter (plain:StdCost):StdCost:=fun L => meter L + plain L
theorem withMeter_empty {plain:StdCost} (h:plain []=0) :
    withMeter plain []=0:=by simp [withMeter,h,meter_empty]
theorem residual {plain:StdCost} {dependent:ProjectedContract.Cost} {L:Log} {q:ByteArray}
    (hl:L.length < logCap) (h:withMeter plain L < 1) (hs:ProjectedShort.live L)
    {u v:ℝ≥0}
    (hp:Drift plain L q (β q + Δ q + u))
    (hd:FixedStep dependent L q v)
    (ht:select q = .terminal→u + v≤1 / (2048*2^128))
    (ho:select q ≠ .terminal →
      u + v + (guardFee q + nonceRate q)≤2047 / (2048*2^128)) :
    ∃ u' v':ℝ≥0,Drift (withMeter plain) L q u'∧FixedStep dependent L q v' ∧
      u' + v' + (guardFee q + nonceRate q)≤2047 / (2048*2^128) :=
  ⟨_,_,(meter_step hl (lt_of_le_of_lt le_self_add h) hs).add hp,hd,combine ht ho⟩
end
end Lvm6.ProjectedRetro
end

-- ProjectedRetroFixed.lean
section
namespace Lvm6.ProjectedRetro
open RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip Lvm6.Params17BS
open Lvm6.Whir (mchgEps1 mchgEps2)
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
attribute [local irreducible] Finset.univ
open Quad.Pending Quad.Tasks.Pay
open ProjectedShort ProjectedContract ProjectedTranscript
open ProjectedSetup
theorem residualFixed {plain:StdCost} {dependent:ProjectedContract.Cost} {L:Log}
    {q:ByteArray} (hl:L.length < logCap) (h:withMeter plain L < 1)
    (hs:ProjectedShort.live L) {u v:ℝ≥0}
    (hp:Drift plain L q u)
    (hd:FixedStep dependent L q (v + Δ q + β q))
    (ht:select q = .terminal→u + v≤1 / (2048*2^128))
    (ho:select q ≠ .terminal →
      u + v + (guardFee q + nonceRate q)≤2047 / (2048*2^128)) :
    ∃ u' v':ℝ≥0,Drift (withMeter plain) L q u'∧FixedStep dependent L q v' ∧
      u' + v' + (guardFee q + nonceRate q)≤2047 / (2048*2^128):=by
  refine ⟨_,_,(meter_step hl (lt_of_le_of_lt le_self_add h) hs).add hp,hd,?_⟩
  exact le_trans (le_of_eq (by ac_rfl)) (combine ht ho)
end
end Lvm6.ProjectedRetro
end

-- ProjectedLegacyKey.lean
section
namespace ProjectedTranscript
open RecursionFast Lvm.FS Lvm.Bip
def Legacy (S:Scheme) (modeX:S.Stmt→BipMode) (P:Log) (q:ByteArray):Prop :=
  (∃ x,SeedQP17 S modeX P q x) ∨
    ∃ i I msg k hs hb caps,ChildQP17 S modeX P q i I msg k hs hb caps
end ProjectedTranscript
end

-- ProjectedLegacyDrift.lean
section
namespace ProjectedTranscript
open RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Quad.Pending Quad.Tasks.Pay
open Lvm6 (offsF)
open Lvm6
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
attribute [local irreducible] Finset.univ
variable {S:Scheme} {R:Digest→Wit→Prop}
variable (modeX:S.Stmt→BipMode) (K:KCert S R)
def ordinary (L:Log):ℝ≥0 :=
  if ¬ Bad L ∧ ¬ BadP17 L then sumTP17 modeX K L else 0
theorem ordinary_empty:ordinary modeX K []=0:=by
  simp [ordinary,sumTP17]
theorem ordinary_eq {L:Log} (hp:ProjectedShort.live L) (hp17 : ¬ BadP17 L) :
    ordinary modeX K L=sumTP17 modeX K L :=
  ite_eq_left ⟨(hp L (List.prefix_refl L)).1,hp17⟩
theorem legacy_drift (hc:S.CapsOK offsF) (hk:K.ε + K.εB≤1600 / (2048*2^128))
    {L:Log} {q:ByteArray} (hp:ProjectedShort.live L) (hp17 : ¬ BadP17 L)
    (hf:q∉L.map Prod.fst) :
    Drift (ordinary modeX K) L q (if Legacy S modeX L q then 1600 / (2048*2^128) else 0):=by
  have hfbL:=clean_full (hp L (List.prefix_refl L)).1
  set D := ∑ j∈Finset.range L.length,tdropP17 modeX K L q j
  have hD:D≤sumTP17 modeX K L:=Finset.sum_le_sum fun j _ => tdropP17_le modeX K L q j
  let X:=sumTP17 modeX K L - D
  have hXD:X + D=sumTP17 modeX K L:=tsub_add_cancel_of_le hD
  let ε:ℝ≥0:=if Legacy S modeX L q then 1600 / (2048*2^128) else 0
  suffices hs : ∃ f:Digest→ℝ≥0,
      (∀ a,¬ FullBad (L ++ [(q,a)]) → ¬ BadP17 (L ++ [(q,a)]) → ¬ CapHit offsF (L ++ [(q,a)]) →
       termP17 modeX K (L ++ [(q,a)]) L.length≤f a) ∧
      ∑ a,f a≤2^256 * (D + ε) by
    obtain ⟨f,hf₁,hf₂⟩:=hs
    unfold Drift
    rw [ordinary_eq modeX K hp hp17,← hXD]
    calc
      _ ≤ ∑ a:Digest,(X + f a):=by
        refine Finset.sum_le_sum fun a _ => ?_
        unfold ordinary
        split
        · rename_i ha
          obtain ⟨hb,hc',_⟩:=clean_inherited ha.1
          have h1:=sumTP17_good modeX K hc hb ha.2 hc' hf
          rw [← hXD,add_right_comm] at h1
          rw [add_right_cancel h1]
          exact add_le_add_right (hf₁ a hb ha.2 hc') _
        · exact zero_le
      _=2^256 * X + ∑ a,f a:=by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,fintype_card_digest,nsmul_eq_mul]
        rw [Nat.cast_pow,Nat.cast_ofNat]
      _≤2^256 * X + 2^256 * (D + ε):=by gcongr
      _=(X + D + ε) * Q:=by rw [← mul_add,← add_assoc,mul_comm]
  by_cases h:Legacy S modeX L q
  · have hε:K.ε + K.εB≤ε:=by simpa only [ε,ite_eq_left h] using hk
    rcases h with ⟨x,hx⟩|⟨i,I,msg,k,hs,hb,caps,hC⟩
    · refine ⟨fun _ => gterm K (S.seedNI x),fun a ha hp' hc' => ?_,?_⟩
      · have hN:=(isNodeP17_new S modeX hc ha hp' hc' (S.seedNI x)).mpr
          (.inl ⟨x,hx,rfl⟩)
        rw [termP17_of_node modeX K ha hN]
        exact contrib_le_gterm K _ _ _
      · simp only [Finset.sum_const,Finset.card_univ,fintype_card_digest,nsmul_eq_mul,
          Nat.cast_pow,Nat.cast_ofNat]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (group_le K (x:=x) VerifierProgram.Reachable.nil trivial (after_nil _)).trans
          (hε.trans (le_add_of_nonneg_left zero_le))
    · refine ⟨fun a => gterm K (S.childNI I.x k hs hb caps a),fun a ha hp' hc' => ?_,?_⟩
      · have hN:=(isNodeP17_new S modeX hc ha hp' hc' _).mpr
          (.inr ⟨i,I,msg,k,hs,hb,caps,hC,rfl⟩)
        rw [termP17_of_node modeX K ha hN]
        exact contrib_le_gterm K _ _ _
      · rw [sum_child]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        obtain ⟨hI,⟨qi,ai,hi,hqeq⟩,_,hst⟩:=hC
        by_cases hm:msg=[]
        · subst hm
          obtain ⟨ho,hhb,-⟩:=((S.atS _).steps_nil_iff _ _ _).mp hst
          simp only at ho hhb
          subst hhb
          have hg:gterm K I≤D:=by
            have hiL:i < L.length:=(List.getElem?_eq_some_iff.mp hi).1
            have hq':toQ (qi,ai).2.toList=q:=by rw [hqeq]; simp
            have hcont:S.Cont I:=⟨k,hs,ho⟩
            have ht:tdropP17 modeX K L q i=gterm K I:=by
              unfold tdropP17
              rw [ite_eq_left ⟨I,hI,hcont,(qi,ai),hi,hq'⟩,termP17_of_node modeX K hfbL hI]
              unfold contrib
              rw [ite_eq_right]
              rintro ⟨-,e,he,hm⟩
              rw [hi,Option.some.injEq] at he
              subst he
              exact hf (hq' ▸ hm)
            rw [← ht]
            exact Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_range.mpr hiL)
          rw [← escR_opens' _ ho,← escR_opens' _ ho]
          exact hg.trans le_self_add
        · obtain ⟨-,hbd⟩:=(S.atS _).steps_inv (wellShaped_wordOfP17 S L) (nodeP17_inv hI) _ hst
          obtain ⟨pb,h1,h2,h3,h4⟩:=hbd (by
            simp only [List.length_nil]
            exact List.length_pos_of_ne_nil hm)
          simp only at h1 h2 h3 h4
          rw [← escR_opens' _ h4,← escR_opens' _ h4]
          exact (group_le K h1 h3 h2).trans (hε.trans (le_add_of_nonneg_left zero_le))
  · refine ⟨fun _ => 0,fun a ha hp' hc' => ?_,by simp⟩
    rw [termP17_of_not_node]
    rintro ⟨I,hI⟩
    rcases (isNodeP17_new S modeX hc ha hp' hc' I).mp hI with
      ⟨x,hx,-⟩|⟨i,I₀,msg,k,hs,hb,caps,hC,-⟩
    · exact h (.inl ⟨x,hx⟩)
    · exact h (.inr ⟨i,I₀,msg,k,hs,hb,caps,hC⟩)
end
end ProjectedTranscript
end
