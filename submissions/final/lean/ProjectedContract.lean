import ProjectedChoice
import ProjectedGuard
import ProjectedSetupSecurity
namespace Lvm6.ProjectedContract
open RecursionFast Lvm.T ProjectedTranscript ProjectedPending ProjectedSetup
open Quad.Tasks.Pay
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
abbrev StdCost:=Log→ℝ≥0
abbrev Cost:=Both→StdCost
abbrev Decisions:=Both→Decide
def nonceRate (q:ByteArray):ℝ≥0 :=
  if select q = .coin .nonce then limit else 0
def payments (f:Decisions):Cost :=
  fun t => Extra.bank (post (strategy (f t)))
def base (f:Decisions) (L:Log) :=
  ProjectedShort.guard L + state (payments f) L
theorem zero (f:Decisions):base f []=0:=by
  rw [base,ProjectedShort.guard_empty,state_zero,zero_add]
theorem base_step (f:Decisions) {L:Log} {q:ByteArray} (hl:L.length < logCap)
    (h:base f L < 1) (hq:q∉L.map Prod.fst) :
    Drift (base f) L q
      (ProjectedShort.guardFee q + (nonceRate q + tagCharge + if L=[] then setupCharge else 0)) :=
  (ProjectedShort.guard_step hl (lt_of_le_of_lt le_self_add h) hq).add
    (state_step (payments f) (fun _ _ => ProjectedPending.empty _) hq
      (fixed (fun t => strategy (f t)) L q hl))
theorem base_live {f:Decisions} {L:Log} (h:base f L < 1) :
    ProjectedShort.live L ∧ ∃ t,Ready t L∧payments f t L < 1 :=
  ⟨ProjectedShort.guard_clean (lt_of_le_of_lt le_self_add h),
    state_sound (payments f) (fun _ _ => ProjectedPending.empty _) (lt_of_le_of_lt le_add_self h)⟩
theorem base_price (q:ByteArray) :
    ProjectedShort.guardFee q + nonceRate q≤1881 / (2048 * 2^128):=by
  unfold nonceRate
  split
  · rename_i hn
    rw [ProjectedShort.guardFee_nonce hn,limit,Quad.Pending.allowance,← NNReal.coe_le_coe]
    push_cast
    norm_num
  · rw [add_zero]
    exact (ProjectedShort.guard_max q).trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
theorem budget {x:ℝ≥0} (h:x≤2047 / (2048 * 2^128))
    (L:Log):x + (tagCharge + if L=[] then setupCharge else 0)≤errorCap:=by
  have he:(if L=[] then setupCharge else 0)≤setupCharge:=by split <;> simp
  refine (add_le_add h (add_le_add_right he _)).trans ?_
  rw [tagCharge,setupCharge,errorCap,← NNReal.coe_le_coe]
  push_cast
  norm_num
theorem projected_fresh (f:Decisions) {L:Log} {q:ByteArray} (hl:L.length < logCap)
    (h:base f L < 1) (hq:q∉L.map Prod.fst) :
    Drift (base f) L q errorCap:=by
  refine (base_step f hl h hq).trans (mul_le_mul_left (add_le_add_right ?_ _) _)
  have he:=(base_price q).trans
    (by rw [← NNReal.coe_le_coe]; push_cast; norm_num :
      (1881:ℝ≥0) / (2048 * 2^128)≤2047 / (2048 * 2^128))
  simpa only [add_assoc] using budget he L
structure Remaining (f:Decisions) where
  plain:StdCost
  dependent:Cost
  init:plain []=0
  initFixed : ∀ t,good t→dependent t []=0
  price : ∀ L q,L.length < logCap→plain L < 1→ProjectedShort.live L →
    q∉L.map Prod.fst → ∃ u v:ℝ≥0,Drift plain L q u∧FixedStep dependent L q v ∧
    u + v + (ProjectedShort.guardFee q + nonceRate q)≤2047 / (2048 * 2^128)
namespace Remaining
variable {f:Decisions} (a:Remaining f)
def fixedCost:Cost:=fun t L => a.dependent t L + payments f t L
def allCost (L:Log):=(a.plain L + ProjectedShort.guard L) + state a.fixedCost L
theorem fixed_zero (t:Both) (h:good t):a.fixedCost t []=0:=by
  rw [fixedCost,a.initFixed t h,zero_add]
  exact ProjectedPending.empty _
theorem all_zero:a.allCost []=0:=by
  rw [allCost,a.init,ProjectedShort.guard_empty,state_zero,zero_add,zero_add]
theorem fixed_add {L:Log} {q:ByteArray} {v:ℝ≥0} (hl:L.length < logCap)
    (h:FixedStep a.dependent L q v):FixedStep a.fixedCost L q (v + nonceRate q):=by
  intro t ht h₁ h₂
  have ha:=h t ht (lt_of_le_of_lt le_self_add h₁) h₂
  have hb:=fixed (fun t => strategy (f t)) L q hl t ht (lt_of_le_of_lt le_add_self h₁) h₂
  simp only [fixedCost,Finset.sum_add_distrib]
  refine (add_le_add ha hb).trans_eq ?_
  rw [← add_mul,add_add_add_comm]
  rfl
theorem step {L:Log} {q:ByteArray} (hl:L.length < logCap) (h:a.allCost L < 1)
    (hq:q∉L.map Prod.fst):Drift a.allCost L q errorCap:=by
  have hg:a.plain L + ProjectedShort.guard L < 1:=lt_of_le_of_lt le_self_add h
  have hm:ProjectedShort.guard L < 1:=lt_of_le_of_lt le_add_self hg
  obtain ⟨u,v,hu,hv,h₁⟩:=a.price L q hl (lt_of_le_of_lt le_self_add hg)
    (ProjectedShort.guard_clean hm) hq
  have hf:=(hu.add (ProjectedShort.guard_step hl hm hq)).add
    (state_step a.fixedCost a.fixed_zero hq (a.fixed_add hl hv))
  refine hf.trans (mul_le_mul_left (add_le_add_right ?_ _) _)
  rw [add_add_add_comm u v] at h₁
  simpa only [add_assoc] using budget h₁ L
def covered (L:Log):Prop :=
  a.plain L < 1∧ProjectedShort.live L ∧
  ∃ t,Ready t L∧a.dependent t L < 1∧payments f t L < 1
theorem coverage {L:Log} (h:a.allCost L < 1):a.covered L:=by
  have hg:a.plain L + ProjectedShort.guard L < 1:=lt_of_le_of_lt le_self_add h
  obtain ⟨t,ht,hs⟩:=state_sound a.fixedCost a.fixed_zero (lt_of_le_of_lt le_add_self h)
  exact ⟨lt_of_le_of_lt le_self_add hg,ProjectedShort.guard_clean (lt_of_le_of_lt le_add_self hg),
    t,ht,lt_of_le_of_lt le_self_add hs,lt_of_le_of_lt le_add_self hs⟩
def recovery (c:Quad.Core) (vk:Digest):Prop :=
  ∀ L x π,L.length≤logCap→a.covered L→isS π=true →
    (c.verify vk x π).runLog L=some true →
    ∃ w,c.extract x π L=some w∧Rel ((Quad.candidate c).acc vk) x w
def compact {c:Quad.Core} {vk:Digest} (h:a.recovery c vk):Quad.CompactBound c vk where
  μ:=a.allCost
  empty:=a.all_zero
  fresh _ _ hl hm hq:=a.step hl hm hq
  recover _ _ _ hl hm:=h _ _ _ hl (a.coverage hm)
end Remaining
theorem certificate (c:Quad.Core) (f:Digest→Decisions)
    (a : ∀ vk,Remaining (f vk)) (support : ∀ vk,(a vk).recovery c vk)
    (compute:Computes c.machine (Quad.extract c) extractorBudget)
    (size:c.machine.body.size≤progCap):CertificateR Quad.target (Quad.candidate c) :=
  Quad.certificateOf c (fun vk => (a vk).compact (support vk)) compute size
end
end Lvm6.ProjectedContract
