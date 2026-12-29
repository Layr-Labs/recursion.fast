import ProjectedGuard
import ProjectedRetro

-- ProjectedRetroMeter.lean
section
namespace Lvm6.ProjectedRetro
open RecursionFast Lvm.FS Lvm.Bip Lvm6.Params17BS
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open ProjectedShort ProjectedTranscript Quad.Pending Quad.Tasks.Pay
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
def topFee (q:ByteArray):ℝ≥0 :=
  if isTopMchg q then 1024/(2048*2^128) else 0
def retroFee (q:ByteArray):ℝ≥0 :=
  match mchgMeta q with
  | some (_,tree,d,_,bw) =>
    if 1≤d∧bw < 248 then ((mchgRMaxMC tree d * mchgLMax tree d:ℕ):ℝ≥0) / 2^bw else 0
  | none => 0
def meter (L:Log):ℝ≥0 :=
  if BadOff L then 0 else if BadTop L∨Retro L then 1 else PTop (mTop L)
theorem meter_empty:meter []=0:=by simp [meter,not_badTop_nil,not_retro_nil]
theorem meter_clean {L:Log} (ho : ¬BadOff L) (h:meter L < 1) : ¬BadTop L ∧ ¬Retro L:=by
  rw [meter,ite_eq_right ho] at h
  exact not_or.mp (fun hx => by rw [ite_eq_left hx] at h; exact h.false)
theorem meter_bound {L:Log} (ho : ¬BadOff L) (h:meter L < 1) :
    meter L=PTop (mTop L):=by
  rw [meter,ite_eq_right ho,ite_eq_right (not_or.mpr (meter_clean ho h))]
theorem retro_budget {L:Log} {q:ByteArray} (hfb : ¬FullBad L) (ht : ¬BadTop L)
    (hoff : ¬BadOff L) (hr : ¬Retro L) (hl:L.length < logCap) :
    ((satisfying fun d:Digest => Retro (L ++ [(q,d)])).card:ℝ≥0)≤retroFee q * Q:=by
  have h:=card_retro_snoc (q:=q) hfb ht hoff hr hl
  unfold retroFee
  cases hm:mchgMeta q with
  | none => rw [hm] at h; simp [Nat.eq_zero_of_le_zero h]
  | some x =>
    obtain ⟨isInt,tree,d,j,bw⟩:=x
    rw [hm] at h
    dsimp only at h ⊢
    split_ifs at h ⊢
    · obtain ⟨hi,hd,_,he,_⟩:=mchgMeta_bounds hm
      have hw:bw≤256:=he ▸ (mchgBits_range hi hd).2
      rw [Nat.mul_comm (mchgLMax tree d)] at h
      apply (Nat.cast_le (α:=ℝ≥0)).mpr h |>.trans_eq
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Q,div_mul_eq_mul_div,
        eq_div_iff (by positivity),mul_assoc,←pow_add,Nat.sub_add_cancel hw]
    · simp [Nat.eq_zero_of_le_zero h]
theorem top_count {L:Log} {q:ByteArray} (ht : ¬BadTop L) :
    (satisfying fun d:Digest => BadTop (L ++ [(q,d)])).card ≤
       if isTopMchg q then mTop L * 2^8 else 0:=by
  apply (card_badTop_snoc ht).trans
  unfold isTopMchg
  cases hm:mchgMeta q with
  | none => simp
  | some x =>
    obtain ⟨isInt,tree,d,j,bw⟩:=x
    by_cases he:bw=248
    · subst bw; simp; split <;> simp
    · simp [he]
theorem top_budget {L:Log} (q:ByteArray) (ht : ¬BadTop L) (hl:L.length < logCap) :
    ((satisfying fun d:Digest => BadTop (L ++ [(q,d)])).card:ℝ≥0) +
      (∑ d:Digest,PTop (mTop (L ++ [(q,d)])))≤(PTop (mTop L) + topFee q) * Q:=by
  apply (add_le_add_left (Nat.cast_le (α:=ℝ≥0) |>.mpr (top_count ht)) _).trans
  simp only [mTop_snoc,const_sum,topFee]
  split
  · rw [← NNReal.coe_le_coe,Q]
    push_cast
    have he:=PTop_step_real ((mTop_le_length L).trans_lt hl)
    rw [show (256:ℝ)=2^8 by norm_num,mul_comm (PTop _:ℝ),he,add_mul,
      mul_comm _ ((PTop _:ℝ≥0):ℝ)]
    apply add_le_add_right
    norm_num [logCap]
  · simp
theorem meter_step {L:Log} {q:ByteArray} (hl:L.length < logCap) (hm:meter L < 1)
    (hs:ProjectedShort.live L):Drift meter L q (topFee q + retroFee q):=by
  by_cases ho:BadOff L
  · simp [Drift,meter,ho,fun d:Digest => badOff_mono (suffix:=[(q,d)]) ho]
  obtain ⟨ht,hr⟩:=meter_clean ho hm
  have hb:=clean_full (hs _ (List.prefix_refl _)).1
  let S:=satisfying fun d:Digest => Retro (L ++ [(q,d)])
  let T:=satisfying fun d:Digest => BadTop (L ++ [(q,d)])
  have h (d:Digest):meter (L ++ [(q,d)]) ≤
      ((if d∈T then 1 else 0) + PTop (mTop (L ++ [(q,d)]))) +
      (if d∈S then 1 else 0):=by
    simp only [meter,T,S,mem_satisfying]
    by_cases ht':BadTop (L ++ [(q,d)])
    · simp only [ht',true_or,ite_true]
      split <;> first | exact zero_le | exact le_self_add.trans le_self_add
    · by_cases hr':Retro (L ++ [(q,d)])
      · simp only [ht',hr',or_true,ite_false,ite_true]
        split <;> first | exact zero_le | exact le_add_self
      · simp only [ht',hr',or_false,ite_false,zero_add,add_zero]
        split <;> first | exact zero_le | exact le_rfl
  rw [Drift,meter_bound ho hm]
  apply (Finset.sum_le_sum (fun d _ => h d)).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_boole,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_boole,Finset.filter_mem_eq_inter,
    Finset.univ_inter,← add_assoc,add_mul]
  exact add_le_add (top_budget q ht hl) (retro_budget hb ht ho hr hl)
end
end Lvm6.ProjectedRetro
end

-- ProjectedRetroRatio.lean
section
namespace Lvm6.ProjectedRetro
open RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip Lvm6.Params17BS
open Lvm6.Whir (mchgM)
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
attribute [local irreducible] Finset.univ
def ratio (S:Scheme) (L L':Log) (caps:List CapI) (cuts:List ℕ):ℝ≥0 :=
  (mchgM (rootAmb S L' caps cuts) / mchgM (rootAmb S L caps cuts)).toNNReal
theorem ratio_eq_one {S:Scheme} {L L':Log} {caps:List CapI} {cuts:List ℕ}
    (h:rootAmb S L' caps cuts=rootAmb S L caps cuts) :
    ratio S L L' caps cuts=1:=by
  rw [ratio,h,ENNReal.div_self (zero_lt_one.trans_le (Lvm6.Whir.one_le_mchgM _)).ne'
    (Lvm6.Whir.mchgM_ne_top _),ENNReal.toNNReal_one]
variable {S:Scheme} {caps:List CapI} {cuts:List ℕ}
def rise (tree d:ℕ):ℝ≥0 :=
  (((whirA tree - 1 + mchgSpan tree d:ℕ):ℝ≥0) / (whirA tree - 1:ℕ)) ^ whirW tree *
    (((2 ^ whirH tree + mchgYMax tree:ℕ):ℝ≥0) / (2 ^ whirH tree:ℕ)) ^ whirW tree
theorem ratio_max
    {L:Log} {q:ByteArray} {a:Digest} {isInt:Bool} {tree d₀ j₀:ℕ}
    (hm:mchgMeta q=some (isInt,tree,d₀,j₀,mchgBits tree d₀)) (hd₀:1≤d₀) (htr:tree < 3)
    (hfb : ¬ FullBad (L ++ [(q,a)])) (h28 : ¬ BadTop (L ++ [(q,a)]))
    (hoff : ¬ BadOff (L ++ [(q,a)])) (hl:L.length < logCap)
    (hc:CapsMchgOK S L caps cuts) (hc':CapsMchgOK S (L ++ [(q,a)]) caps cuts) :
    ratio S L (L ++ [(q,a)]) caps cuts≤rise tree d₀:=by
  classical
  have ha:0 < whirA tree - 1:=by interval_cases tree <;> decide
  have haR:((whirA tree - 1:ℕ):ℝ≥0)≠0:=by exact_mod_cast ha.ne'
  have hnR:((2 ^ whirH tree:ℕ):ℝ≥0)≠0:=by exact_mod_cast (pow_pos (by norm_num:0 < 2) _).ne'
  set Ca:ℝ≥0:=(((whirA tree - 1 + mchgSpan tree d₀:ℕ):ℝ≥0) / (whirA tree - 1:ℕ)) ^ whirW tree with hCa
  set Cn:ℝ≥0:=(((2 ^ whirH tree + mchgYMax tree:ℕ):ℝ≥0) / (2 ^ whirH tree:ℕ)) ^ whirW tree with hCn
  · obtain ⟨h1,hrest⟩:=rootAmb_snoc_pos_le S (a:=a) hc hm hd₀
    have hspan:2 ^ (mchgTreeHt tree - d₀)=mchgSpan tree d₀:=by
      unfold mchgSpan; rw [whirH_eq_mchgTreeHt tree htr]
    rw [hspan] at h1
    have hy':(rootAmb S (L ++ [(q,a)]) caps cuts tree).2≤mchgYMax tree :=
      (rootAmb_le_hitLeaves S hfb hc' tree).2.trans
        (mchgHitLeaves_le_yMax htr (by simp only [List.length_append,List.length_singleton]; omega) hoff h28)
    have eCa:(((Lvm6.Whir.treeA tree - 1 + mchgSpan tree d₀:ℕ):ENNReal) / (Lvm6.Whir.treeA tree - 1:ℕ)) ^
        Lvm6.Whir.treeW tree=(Ca:ENNReal):=by
      rw [hCa,ENNReal.coe_pow,ENNReal.coe_div haR,ENNReal.coe_natCast,ENNReal.coe_natCast]; rfl
    have eCn:Lvm6.Whir.mchgP2 tree (mchgYMax tree)=(Cn:ENNReal):=by
      unfold Lvm6.Whir.mchgP2
      rw [hCn,ENNReal.coe_pow,ENNReal.coe_div hnR,ENNReal.coe_natCast,ENNReal.coe_natCast]; rfl
    have hW:Lvm6.Whir.mchgW1 tree (rootAmb S (L ++ [(q,a)]) caps cuts tree).1 ≤
        Lvm6.Whir.mchgW1 tree (rootAmb S L caps cuts tree).1 * (Ca:ENNReal) :=
      (Lvm6.Whir.mchgW1_mono tree h1).trans ((Lvm6.Whir.mchgW1_add_le htr _ _).trans_eq (by rw [eCa]))
    have hP:Lvm6.Whir.mchgP2 tree (rootAmb S (L ++ [(q,a)]) caps cuts tree).2 ≤
        (Cn:ENNReal) * Lvm6.Whir.mchgP2 tree (rootAmb S L caps cuts tree).2 :=
      (Lvm6.Whir.mchgP2_mono tree hy').trans (eCn.le.trans
        (le_mul_of_one_le_right (by simp) (Lvm6.Whir.one_le_mchgP2 _ _)))
    have hRest : ∏ k∈(Finset.range 3).erase tree,(Lvm6.Whir.mchgW1 k (rootAmb S (L ++ [(q,a)]) caps cuts k).1 *
        Lvm6.Whir.mchgP2 k (rootAmb S (L ++ [(q,a)]) caps cuts k).2) =
        ∏ k∈(Finset.range 3).erase tree,(Lvm6.Whir.mchgW1 k (rootAmb S L caps cuts k).1 *
        Lvm6.Whir.mchgP2 k (rootAmb S L caps cuts k).2) :=
      Finset.prod_congr rfl fun k hk => by rw [hrest k (Finset.ne_of_mem_erase hk)]
    have hM:mchgM (rootAmb S (L ++ [(q,a)]) caps cuts) ≤
        ((Ca * Cn:ℝ≥0):ENNReal) * mchgM (rootAmb S L caps cuts):=by
      rw [Lvm6.Whir.mchgM_split htr,Lvm6.Whir.mchgM_split htr (rootAmb S L caps cuts),hRest,ENNReal.coe_mul]
      calc _≤(Lvm6.Whir.mchgW1 tree (rootAmb S L caps cuts tree).1 * (Ca:ENNReal)) *
            ((Cn:ENNReal) * Lvm6.Whir.mchgP2 tree (rootAmb S L caps cuts tree).2) *
            ∏ k∈(Finset.range 3).erase tree,(Lvm6.Whir.mchgW1 k (rootAmb S L caps cuts k).1 *
              Lvm6.Whir.mchgP2 k (rootAmb S L caps cuts k).2):=by gcongr
        _=_:=by ring
    have hdiv:mchgM (rootAmb S (L ++ [(q,a)]) caps cuts) / mchgM (rootAmb S L caps cuts) ≤
        ((Ca * Cn:ℝ≥0):ENNReal):=ENNReal.div_le_of_le_mul hM
    exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hdiv).trans_eq (ENNReal.toNNReal_coe _)
theorem ratio_count
    {L:Log} {q:ByteArray} {isInt:Bool} {tree d₀ j₀:ℕ}
    (hm:mchgMeta q=some (isInt,tree,d₀,j₀,mchgBits tree d₀)) (hd₀:1≤d₀) (htr:tree < 3)
    (hfb : ¬ FullBad L) (h28 : ¬ BadTop L) (hoff : ¬ BadOff L)
    (hl:L.length < logCap) (hc:CapsMchgOK S L caps cuts) :
    (satisfying fun a:Digest => ratio S L (L ++ [(q,a)]) caps cuts≠1).card ≤
      mchgRMaxMC tree d₀ * 2 ^ (256 - mchgBits tree d₀):=by
  have hnr:=not_isRootQ_of_meta hm hd₀
  have hmb:=mchgMeta_bounds hm
  have hd2:d₀≤mchgTreeHt tree:=hmb.2.1
  have hb24:192≤mchgBits tree d₀:=(mchgBits_range htr hd2).1
  · obtain ⟨T,hT⟩ : ∃ T:Finset Digest,T=match caps[tree]?.bind (fun ci => ci.cap[0]?) with
      | some root => reachDigestsAt L tree root d₀ j₀
      | none => ∅ := ⟨_,rfl⟩
    have hsub:(satisfying fun a:Digest => ratio S L (L ++ [(q,a)]) caps cuts≠1) ⊆
        satisfying fun a:Digest => trimMchg (mchgBits tree d₀) a∈T:=by
      intro a ha
      rw [mem_satisfying] at ha ⊢
      by_contra hTa
      apply ha
      apply ratio_eq_one
      funext i
      refine rootAmb_snoc_eq_at S hc i fun ci root hci hroot => ⟨fun hR => absurd hR hnr,?_⟩
      rintro ⟨isInt',d,j',hd1,hm',hmem⟩
      rw [hm] at hm'
      simp only [Option.some.injEq,Prod.mk.injEq] at hm'
      obtain ⟨-,rfl,rfl,rfl,-⟩:=hm'
      apply hTa
      rw [hT]
      simp only [hci,Option.bind_some,hroot]
      exact hmem
    have hTc:T.card≤mchgRMaxMC tree d₀:=by
      rw [hT]
      cases hr:caps[tree]?.bind (fun ci => ci.cap[0]?) with
      | none => simp
      | some root =>
        exact (card_reachDigestsAt_le_hits hfb htr hd₀ hd2 root).trans
          (one_add_hits_le_rMaxMC hl.le hoff h28 htr hd2)
    calc _≤(satisfying fun a:Digest => trimMchg (mchgBits tree d₀) a∈T).card:=Finset.card_le_card hsub
      _≤T.card * 2 ^ (256 - mchgBits tree d₀) :=
          Multiproof.TruncatedMerkle.card_filter_mem_le (trimMchg (mchgBits tree d₀)) T _ (card_trimMchg_fiber hb24)
      _≤_:=Nat.mul_le_mul_right _ hTc
end
end Lvm6.ProjectedRetro
end
