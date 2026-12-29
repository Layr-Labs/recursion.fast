import ProjectedRetroRise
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
def nodeBank (tree d:ℕ):ℝ≥0 :=
  let w:=whirW tree
  let a:=((whirA tree - 1:ℕ):ℝ≥0)
  let n:=((2 ^ whirH tree:ℕ):ℝ≥0)
  let s:=((mchgSpan tree d:ℕ):ℝ≥0)
  let b:=(2:ℝ≥0) ^ mchgBits tree d
  let β₁:=(((a + s) / a) ^ w - 1) * ((logCap:ℝ≥0) * logCap / 4) / b
  let β₂:=(((n + s) / n) ^ w - 1) * ((logCap:ℝ≥0) * logCap / 4) / b
  (mchgEps1 tree).toNNReal * β₁ + (mchgEps2 tree).toNNReal * β₂
def β (q:ByteArray):ℝ≥0 :=
  match mchgMeta q with
  | some (_,tree,d,_,bw) =>
    if 1≤d∧bw < 248 then nodeBank tree d else 0
  | none => 0
theorem row_ok {tree d:ℕ} (htr:tree < 3) (hd1:1≤d) (hdH:d≤whirH tree) :
    mchgNodeRowOK tree d=true:=by
  have h:=mchgOKMC_ok
  unfold mchgOKMC at h
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  have h':=(h.2 tree htr).2 (d - 1) (by omega)
  rwa [Nat.sub_add_cancel hd1] at h'
theorem bank_trunc {L:Log} {q:ByteArray} (hl:L.length < logCap)
    {isInt:Bool} {tree d j₀:ℕ}
    (hm:mchgMeta q=some (isInt,tree,d,j₀,mchgBits tree d))
    (hd1:1≤d) (hbw31:mchgBits tree d < 248) :
    ∑ a:Digest,bankMchg (L ++ [(q,a)])≤(bankMchg L + nodeBank tree d) * Q:=by
    have hcardD:Fintype.card Digest=2 ^ 256:=fintype_card_digest
    have hMpos:(0:ℕ) < 2 ^ 256:=by positivity
    obtain ⟨htr,hdT,-,-,-⟩:=mchgMeta_bounds hm
    have hdH:d≤whirH tree:=(whirH_eq_mchgTreeHt tree htr).symm ▸ hdT
    have hb24:192≤mchgBits tree d:=(mchgBits_range htr hdT).1
    have hrow:=row_ok htr hd1 hdH
    obtain ⟨hβ1,hβ2,hrowI⟩:=mchgNodeRow_unpack htr hd1 hdH hbw31 hrow
    have ha0:0 < whirA tree - 1:=by interval_cases tree <;> decide
    have hb32:mchgBits tree d≤256:=(mchgBits_range htr hdT).2
    have hhit_eq : ∀ a d',isMchgHitAt L tree d' q a→d'=d:=by
      rintro a d' ⟨_,_,h,_⟩; rw [hm] at h; simp only [Option.some.injEq,Prod.mk.injEq] at h
      exact h.2.2.1.symm
    have hoth : ∀ a i,i≠tree→mchgHitLeaves i (L ++ [(q,a)])=mchgHitLeaves i L:=fun a i hi =>
      mchgHitLeaves_snoc_of_not_hit i L q a fun d' ⟨_,_,h,_⟩ => by
        rw [hm] at h; simp only [Option.some.injEq,Prod.mk.injEq] at h; exact hi h.2.1.symm
    have hnohit : ∀ a,¬ isMchgHitAt L tree d q a →
        mchgHitLeaves tree (L ++ [(q,a)])=mchgHitLeaves tree L:=fun a ha =>
      mchgHitLeaves_snoc_of_not_hit tree L q a fun d' h' => by
        obtain rfl:=hhit_eq a d' h'; exact ha h'
    have hyeshit : ∀ a,isMchgHitAt L tree d q a →
        mchgHitLeaves tree (L ++ [(q,a)])=mchgHitLeaves tree L + mchgSpan tree d:=fun a ha =>
      mchgHitLeaves_snoc_hit htr hd1 hdT ha
    have hlen : ∀ a,logCap - (L ++ [(q,a)]).length=logCap - L.length - 1:=fun a => by
      simp only [List.length_append,List.length_singleton]; omega
    obtain ⟨Rst,hRstdef⟩ : ∃ Rst:ℝ≥0,Rst = ∑ i∈(Finset.range 3).erase tree,
        (mchgEps1 i * (Lvm6.Whir.mchgW1 i (ambOfLog L i).1 - 1) + mchgEps2 i * (Lvm6.Whir.mchgP2 i (ambOfLog L i).2 - 1)).toNNReal :=
      ⟨_,rfl⟩
    have hRst : ∀ a,∑ i∈(Finset.range 3).erase tree,
        (mchgEps1 i * (Lvm6.Whir.mchgW1 i (ambOfLog (L ++ [(q,a)]) i).1 - 1) + mchgEps2 i * (Lvm6.Whir.mchgP2 i (ambOfLog (L ++ [(q,a)]) i).2 - 1)).toNNReal =
          Rst:=fun a => by
      rw [hRstdef]; refine Finset.sum_congr rfl fun i hi => ?_
      simp only [ambOfLog,hoth a i (Finset.ne_of_mem_erase hi)]
    have hbankL:bankMchg L=((logCap - L.length:ℕ):ℝ≥0) *
        ((mchgEps1 tree).toNNReal * ((Lvm6.Whir.mchgW1 tree (mchgHitLeaves tree L)).toNNReal - 1) +
          (mchgEps2 tree).toNNReal * ((Lvm6.Whir.mchgP2 tree (mchgHitLeaves tree L)).toNNReal - 1) + Rst):=by
      unfold bankMchg; rw [mchgX_toNNReal_split htr,hRstdef]; rfl
    have hbank' : ∀ a,bankMchg (L ++ [(q,a)]) =
        (mchgEps1 tree).toNNReal * ((logCap - L.length - 1:ℕ):ℝ≥0) *
            ((Lvm6.Whir.mchgW1 tree (mchgHitLeaves tree (L ++ [(q,a)]))).toNNReal - 1) +
          (mchgEps2 tree).toNNReal * ((logCap - L.length - 1:ℕ):ℝ≥0) *
            ((Lvm6.Whir.mchgP2 tree (mchgHitLeaves tree (L ++ [(q,a)]))).toNNReal - 1) +
          ((logCap - L.length - 1:ℕ):ℝ≥0) * Rst:=fun a => by
      unfold bankMchg; rw [mchgX_toNNReal_split htr,hRst a,hlen a]; simp only [ambOfLog]; ring
    have hcM:L.length * 2 ^ (256 - mchgBits tree d)≤2 ^ 256:=by
      have hlc:L.length≤2 ^ 120:=hl.le
      calc L.length * 2 ^ (256 - mchgBits tree d)≤2 ^ 120 * 2 ^ 64 :=
            Nat.mul_le_mul hlc (Nat.pow_le_pow_right (by norm_num) (by omega))
        _≤2 ^ 256:=by norm_num
    have hchit:(Finset.univ.filter fun a:Digest => isMchgHitAt L tree d q a).card ≤
        L.length * 2 ^ (256 - mchgBits tree d) :=
      (Finset.card_le_card fun a ha => by
        rw [mem_satisfying]; exact (Finset.mem_filter.mp ha).2).trans (card_isMchgHitAt_le hd1 hb24 q)
    have hF1:1≤((((whirA tree - 1:ℕ):ℝ≥0) + ((mchgSpan tree d:ℕ):ℝ≥0)) /
        ((whirA tree - 1:ℕ):ℝ≥0)) ^ whirW tree :=
      one_le_pow₀ ((one_le_div (by exact_mod_cast ha0)).mpr le_self_add)
    have hF2:1≤((((2 ^ whirH tree:ℕ):ℝ≥0) + ((mchgSpan tree d:ℕ):ℝ≥0)) /
        ((2 ^ whirH tree:ℕ):ℝ≥0)) ^ whirW tree :=
      one_le_pow₀ ((one_le_div (by positivity)).mpr le_self_add)
    have hsB1:=Lvm.Bank.bank_step_sum_le hcardD hMpos (ε:=(mchgEps1 tree).toNNReal)
      (W:=(Lvm6.Whir.mchgW1 tree (mchgHitLeaves tree L)).toNNReal)
      (φ:=((((whirA tree - 1:ℕ):ℝ≥0) + ((mchgSpan tree d:ℕ):ℝ≥0)) /
        ((whirA tree - 1:ℕ):ℝ≥0)) ^ whirW tree - 1) hl
      (by
        have h:=ENNReal.toNNReal_mono (Lvm6.Whir.mchgW1_ne_top htr (mchgHitLeaves tree L))
          (Lvm6.Whir.one_le_mchgW1 htr _)
        rw [ENNReal.toNNReal_one] at h; exact h)
      (fun a => (mchgEps1 tree).toNNReal * ((logCap - L.length - 1:ℕ):ℝ≥0) *
        ((Lvm6.Whir.mchgW1 tree (mchgHitLeaves tree (L ++ [(q,a)]))).toNNReal - 1))
      (fun a => isMchgHitAt L tree d q a) _ hchit hcM
      (fun a ha => by simp only [hnohit a ha]; exact le_rfl)
      (fun a ha => by
        simp only [hyeshit a ha]
        refine mul_le_mul_of_nonneg_left (tsub_le_tsub_right ?_ 1) (by positivity)
        rw [add_tsub_cancel_of_le hF1]
        have h:=ENNReal.toNNReal_mono (ENNReal.mul_ne_top (Lvm6.Whir.mchgW1_ne_top htr _)
          (ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
            (Lvm6.Whir.treeA_cast_ne_zero htr)))) (Lvm6.Whir.mchgW1_add_le htr (mchgHitLeaves tree L) (mchgSpan tree d))
        simp only [ENNReal.toNNReal_mul,ENNReal.toNNReal_pow,ENNReal.toNNReal_div,
          ENNReal.toNNReal_natCast] at h
        rw [Nat.cast_add] at h
        exact h)
      (beta_rate_le hl hb32 _) hβ1
    have hsB2:=Lvm.Bank.bank_step_sum_le hcardD hMpos (ε:=(mchgEps2 tree).toNNReal)
      (W:=(Lvm6.Whir.mchgP2 tree (mchgHitLeaves tree L)).toNNReal)
      (φ:=((((2 ^ whirH tree:ℕ):ℝ≥0) + ((mchgSpan tree d:ℕ):ℝ≥0)) /
        ((2 ^ whirH tree:ℕ):ℝ≥0)) ^ whirW tree - 1) hl
      (by
        have h:=ENNReal.toNNReal_mono (Lvm6.Whir.mchgP2_ne_top tree (mchgHitLeaves tree L))
          (Lvm6.Whir.one_le_mchgP2 tree _)
        rw [ENNReal.toNNReal_one] at h; exact h)
      (fun a => (mchgEps2 tree).toNNReal * ((logCap - L.length - 1:ℕ):ℝ≥0) *
        ((Lvm6.Whir.mchgP2 tree (mchgHitLeaves tree (L ++ [(q,a)]))).toNNReal - 1))
      (fun a => isMchgHitAt L tree d q a) _ hchit hcM
      (fun a ha => by simp only [hnohit a ha]; exact le_rfl)
      (fun a ha => by
        simp only [hyeshit a ha]
        refine mul_le_mul_of_nonneg_left (tsub_le_tsub_right ?_ 1) (by positivity)
        rw [add_tsub_cancel_of_le hF2]
        have h:=ENNReal.toNNReal_mono (ENNReal.mul_ne_top (Lvm6.Whir.mchgP2_ne_top tree _)
          (ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
            (Lvm6.Whir.pow_treeH_cast_ne_zero tree))))
          (Lvm6.Whir.mchgP2_add_le tree (mchgHitLeaves tree L) (mchgSpan tree d))
        simp only [ENNReal.toNNReal_mul,ENNReal.toNNReal_pow,ENNReal.toNNReal_div,
          ENNReal.toNNReal_natCast] at h
        rw [Nat.cast_add] at h
        exact h)
      (beta_rate_le hl hb32 _) hβ2
    have hBeq : ∑ a:Digest,bankMchg (L ++ [(q,a)]) =
        ∑ a:Digest,(mchgEps1 tree).toNNReal * ((logCap - L.length - 1:ℕ):ℝ≥0) *
            ((Lvm6.Whir.mchgW1 tree (mchgHitLeaves tree (L ++ [(q,a)]))).toNNReal - 1) +
          ∑ a:Digest,(mchgEps2 tree).toNNReal * ((logCap - L.length - 1:ℕ):ℝ≥0) *
            ((Lvm6.Whir.mchgP2 tree (mchgHitLeaves tree (L ++ [(q,a)]))).toNNReal - 1) +
          ((2 ^ 256:ℕ):ℝ≥0) * (((logCap - L.length - 1:ℕ):ℝ≥0) * Rst):=by
      simp only [hbank']
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hcardD,
        nsmul_eq_mul]
    rw [hBeq,hbankL]
    have hrem:(((logCap - L.length - 1:ℕ):ℝ≥0) * Rst) ≤
        (((logCap - L.length:ℕ):ℝ≥0) * Rst):=by exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) zero_le
    apply (add_le_add (add_le_add hsB1 hsB2) (mul_le_mul_of_nonneg_left hrem zero_le)).trans_eq
    rw [show Q=((2 ^ 256:ℕ):ℝ≥0) by rw [Q,Nat.cast_pow,Nat.cast_ofNat]]
    unfold nodeBank
    dsimp only
    ring
theorem bank_step {L:Log} {q:ByteArray} (hl:L.length < logCap) :
    ∑ d:Digest,(if BadTop (L++[(q,d)])∨BadOff (L++[(q,d)]) then 0 else bankMchg (L++[(q,d)]))
    ≤ (bankMchg L + β q) * Q:=by
  by_cases hquiet:mchgMeta q=none∨isTopMchg q=true
  · rw [← const_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with he
    · exact zero_le
    have nh : ∀ i d,1≤d → ¬isMchgHitAt L i d q a :=
      hquiet.elim noHit_of_meta_none (fun ht => noHit_of_top ht (not_or.mp he).1)
    rw [bankMchg_snoc_eq nh,bankMchg,← bank_split hl]
    exact le_self_add.trans le_self_add
  obtain ⟨hm',ht⟩:=not_or.mp hquiet
  obtain ⟨⟨isInt,tree,d,j,bw⟩,hm⟩:=Option.ne_none_iff_exists'.mp hm'
  obtain ⟨htr,hdT,-,hbw,-⟩:=mchgMeta_bounds hm
  have hb:bw < 248:=by unfold isTopMchg at ht; rw [hm] at ht; simpa using ht
  have hd:1≤d:=by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; rw [hbw] at hb; simp [mchgBits] at hb
    · exact h0
  subst hbw
  rw [β,hm]
  dsimp only
  rw [if_pos ⟨hd,hb⟩]
  refine le_trans ?_ (bank_trunc hl hm hd hb)
  exact Finset.sum_le_sum fun _ _ => by split <;> simp
end
end Lvm6.ProjectedRetro
