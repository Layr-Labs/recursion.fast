import ProjectedRetroRatio
namespace Lvm6.ProjectedRetro
open RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip Lvm6.Params17BS
open Lvm6.Whir (mchgM)
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
attribute [local irreducible] Finset.univ
open Quad.Pending Quad.Tasks.Pay
def Δ (q:ByteArray):ℝ≥0 :=
  match mchgMeta q with
  | some (_,tree,d,_,bw) =>
    if 1≤d∧bw < 248 then
      (mchgRMaxMC tree d:ℝ≥0) / 2 ^ bw * (rise tree d - 1)
    else 0
  | none => 0
theorem termRise {S:Scheme} {caps:List CapI} {cuts:List ℕ} {L:Log}
    {q:ByteArray} (hl:L.length < logCap) (V:Digest→ℝ≥0) (v:ℝ≥0)
    (hgood : ¬FullBad L ∧ ¬BadTop L ∧ ¬BadOff L) (hc:CapsMchgOK S L caps cuts)
    (hv : ∀ a,V a≤v * ratio S L (L++[(q,a)]) caps cuts)
    (hz : ∀ a,V a≠0 → ¬FullBad (L++[(q,a)]) ∧ ¬BadTop (L++[(q,a)]) ∧
      ¬BadOff (L++[(q,a)])∧CapsMchgOK S (L++[(q,a)]) caps cuts)
    (hn : ∀ a,V a≠0→IsRootQ q → ∀ (i:ℕ) (ci:CapI) (root:Digest),
      caps[i]? = some ci→ci.cap[0]? = some root→a≠root) :
    ∑ a,V a≤v * Q + v * Δ q * Q:=by
  by_cases hquiet:mchgMeta q=none∨isTopMchg q=true
  · apply le_add_right
    rw [← const_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases he:V a=0
    · rw [he]; exact zero_le
    have nh : ∀ i d,1≤d → ¬isMchgHitAt L i d q a :=
      hquiet.elim noHit_of_meta_none (fun ht => noHit_of_top ht (hz a he).2.1)
    have hr:ratio S L (L++[(q,a)]) caps cuts=1:=by
      refine ratio_eq_one (rootAmb_snoc_of_not_targeted S hc (hn a he) ?_)
      intro i ci root _ _ hT
      obtain ⟨d,hd1,hhit⟩:=isMchgHitAt_of_targetedAt hT
      exact nh i d hd1 hhit
    simpa only [hr,mul_one] using hv a
  obtain ⟨hm',ht⟩:=not_or.mp hquiet
  obtain ⟨⟨isInt,tree,d,j,bw⟩,hm⟩:=Option.ne_none_iff_exists'.mp hm'
  obtain ⟨htr,hdT,-,hbw,-⟩:=mchgMeta_bounds hm
  have hb:bw < 248:=by unfold isTopMchg at ht; rw [hm] at ht; simpa using ht
  have hd:1≤d:=by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; rw [hbw] at hb; simp [mchgBits] at hb
    · exact h0
  subst hbw
  have hrise:1≤rise tree d:=by
    have ha:0 < whirA tree - 1:=by interval_cases tree <;> decide
    apply one_le_mul
    · apply one_le_pow₀
      rw [Nat.cast_add]
      exact (one_le_div (by exact_mod_cast ha)).mpr le_self_add
    · apply one_le_pow₀
      rw [Nat.cast_add]
      exact (one_le_div (by positivity)).mpr le_self_add
  have H:=Lvm.Bank.open_rise_sum_le fintype_card_digest (by positivity)
    ({()}:Finset Unit) (fun _ => v) (fun a _ => V a) _ hrise
    (fun _ a => ratio S L (L++[(q,a)]) caps cuts≠1)
    (mchgRMaxMC tree d * 2 ^ (256 - mchgBits tree d))
    (fun _ _ => (Finset.card_le_card fun a ha => by
      rw [mem_satisfying]; exact (Finset.mem_filter.mp ha).2).trans
      (ratio_count hm hd htr hgood.1 hgood.2.1 hgood.2.2 hl hc))
    (fun a _ _ h => by simpa only [not_not.mp h,mul_one] using hv a)
    (fun a _ _ _ => by
      by_cases he:V a=0
      · rw [he]; exact zero_le
      obtain ⟨hf,ht',ho,hc'⟩:=hz a he
      rw [mul_comm]
      exact (hv a).trans (mul_le_mul_of_nonneg_left (ratio_max hm hd htr hf ht' ho hl hc hc') zero_le))
  simp only [Finset.sum_singleton] at H
  rw [kappa_trunc_eq (show mchgBits tree d≤256 by omega)] at H
  apply H.trans_eq
  rw [Δ,hm]
  dsimp only
  rw [if_pos ⟨hd,hb⟩,Q,Nat.cast_pow,Nat.cast_ofNat]
  ring
end
end Lvm6.ProjectedRetro
