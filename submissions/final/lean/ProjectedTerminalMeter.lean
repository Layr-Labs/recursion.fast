import ProjectedTerminalBank
import ProjectedRetroBank
namespace Lvm6.ProjectedTerminalMeter
open RecursionFast Lvm.Bip ProjectedTranscript ProjectedOrigin
open Lvm.FS (Scheme FullBad not_fullBad_of_append)
open Lvm6.Whir Lvm6.Params17BS Lvm6.ProjectedTerminalSnap
open ProjectedTerminalReceipt ProjectedTerminalIssue ProjectedPending ProjectedLedger
open ProjectedTerminalBank Quad.Pending Quad.Tasks.Pay Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
attribute [local irreducible] Finset.univ
variable {S:Scheme} {L:Log} {q:ByteArray}
def reserve (L:Log):=if BadTop L∨BadOff L then (0:ℝ≥0) else bankMchg L
def price (L:Log) (q:ByteArray):ℝ≥0 :=
  if allowed L q then εIB else ProjectedRetro.Δ q + ProjectedRetro.β q
def cost (f:Plan S) (L:Log):=bank f L + reserve L
theorem zero (f:Plan S):cost f []=0:=by
  simp [cost,bank,ProjectedTerminalBank.total,pool,ProjectedTerminalBank.history,reserve,bankMchg_ctl.1]
theorem stopped (f:Plan S) (h:BadTop L∨BadOff L):cost f L=0:=by
  have hn : ¬valid L:=fun h' => h.elim h'.2.1 h'.2.2
  have hu (c:Cell S):c.value L=0:=by
    cases c with
    | mk P r d =>
      cases r <;> simp [Cell.value,Receipt.cost,hn]
  have hx (cs:List (Cell S)):ProjectedTerminalBank.total L cs=0:=by
    induction cs with
    | nil => rfl
    | cons c cs ih => exact (congrArg₂ (· + ·) (hu c) ih).trans (zero_add _)
  rw [cost,bank,hx,reserve,ite_eq_left h,zero_add]
theorem stopped_append (h:BadTop L∨BadOff L) (d:Digest) :
    BadTop (L ++ [(q,d)])∨BadOff (L ++ [(q,d)]) :=
  h.imp (fun ht => Classical.byContradiction (fun h' => not_badTop_of_append h' ht)) badOff_mono
theorem reserve_le (L:Log):reserve L≤bankMchg L:=by
  unfold reserve
  split <;> simp
theorem reserve_ordinary (hn:L.length < logCap) (h : ¬(BadTop L∨BadOff L))
    (hm:mchgMeta q=none) (d:Digest) :
    reserve (L ++ [(q,d)]) + (mchgX (ambOfLog L)).toNNReal≤reserve L:=by
  apply (add_le_add_left (reserve_le _) _).trans_eq
  rw [bankMchg_snoc_eq (noHit_of_meta_none hm),bank_split hn,reserve,ite_eq_right h]
  rfl
theorem live_step (f:Plan S) (hs:LastLayout S) (hb : ¬Bad L) (hf:q∉L.map Prod.fst)
    (hn:L.length < logCap) (hv:cost f L < 1) (h : ¬(BadTop L∨BadOff L)) :
    Drift (cost f) L q (price L q):=by
  have hz:=drift f hs hb hf hn (lt_of_le_of_lt le_self_add hv)
  unfold Drift at hz
  simp only [Drift,cost,sum_add_distrib]
  by_cases hg:allowed L q
  · have hm:=no_meta (q:=q) (by simp [hg.chain])
    have hd:=sum_le_sum (s:=univ) (fun d _ => reserve_ordinary hn h hm d)
    rw [sum_add_distrib,const_sum,const_sum] at hd
    rw [newFee,ite_eq_left hg,ProjectedRetro.Δ,hm,add_zero] at hz
    rw [price,ite_eq_left hg]
    apply le_of_add_le_add_right (a:=(mchgX (ambOfLog L)).toNNReal * Q)
    rw [add_assoc]
    apply (add_le_add hz hd).trans_eq
    simp only [add_mul]
    ac_rfl
  · have hr:=ProjectedRetro.bank_step (q:=q) hn
    rw [newFee,ite_eq_right hg,zero_add] at hz
    rw [price,ite_eq_right hg,show reserve L=bankMchg L from ite_eq_right h]
    apply (add_le_add hz hr).trans_eq
    simp only [add_mul]
    ac_rfl
theorem fixed (f:ProjectedSetup.Both→Plan S) (hs:LastLayout S)
    (hb : ¬Bad L) (hf:q∉L.map Prod.fst) (hn:L.length < logCap) :
    ProjectedSetup.FixedStep (fun t => cost (f t)) L q (price L q):=by
  intro t _ hv _
  by_cases h:BadTop L∨BadOff L
  · simp only [fun d => stopped (f t) (stopped_append (q:=q) h d),Finset.sum_const_zero]
    exact zero_le
  by_cases hq:select q = .setup
  · have hm:=no_meta (q:=q) (by simp [hq])
    have he (d:Digest):cost (f t) (L ++ [(q,d)])≤cost (f t) L :=
      add_le_add (inert (f t) hs hq d) (le_trans le_self_add (reserve_ordinary hn h hm d))
    apply (sum_le_sum (fun d _ => he _)).trans
    rw [const_sum]
    exact mul_le_mul_of_nonneg_right le_self_add zero_le
  · simp only [fun a => ProjectedSetup.other t q a hq]
    exact live_step (f t) hs hb hf hn hv h
end
end Lvm6.ProjectedTerminalMeter
