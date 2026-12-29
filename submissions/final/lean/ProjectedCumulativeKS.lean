import ProjectedCumulativeRate
import ProjectedDispatch

-- ProjectedCumulative.lean
section
namespace Lvm6.ProjectedCumulative
open RecursionFast Lvm.Bip Lvm6.BipBridge ProjectedTranscript
open Quad.Tasks.Pay ProjectedContract ProjectedLegacy ProjectedRetro
open ProjectedShort (guardFee)
open ProjectedSetup
open ProjectedTerminalSnap (LastLayout)
open ProjectedWorker (shape)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
variable (hg:V.staticOk6 V.base6=true) (vk:Digest)
variable {S:Lvm.FS.Scheme} (hs:LastLayout S)
variable (g:Both→ProjectedTerminalBank.Plan S) (f:Decisions)
abbrev p17:Lvm.FS.KCert (spec hg vk) (Rel (Lvm.T.accV (Cert.VScU3 shape) vk)) :=
  Cert.K0 hg shape vk
abbrev p17Mode:(spec hg vk).Stmt→BipMode:=mode3
def legacy (L:Log):=labelCost L + ordinary (p17Mode hg vk) (p17 hg vk) L
def active (t:Both) (L:Log) :=
  ProjectedFront.Arith.guarded t L + ProjectedTerminalMeter.cost (g t) L
theorem legacy_step {L:Log} {q:ByteArray}
    (hl:L.length < logCap) (hp:ProjectedShort.live L) (h:legacy hg vk L < 1)
    (hf:q∉L.map Prod.fst):Drift (legacy hg vk) L q (oldRate hg vk L q):=by
  have hold:=label_clean (L:=L) (lt_of_le_of_lt le_self_add h)
  exact (label_step hl hold).add
    (legacy_drift (S:=spec hg vk) (p17Mode hg vk) (p17 hg vk) (caps hg vk) (ProjectedLegacy.budget hg vk shape)
       hp hold hf)
include hs in
theorem active_step {L:Log} {q:ByteArray}
    (hl:L.length < logCap) (hb : ¬Bad L) (hf:q∉L.map Prod.fst) :
    FixedStep (active g) L q (newRate L q + Δ q + β q):=by
  rw [← price_split]
  intro t ht h hr
  have hx:=ProjectedFront.Arith.guarded_fixed L q hl hb t ht
    (lt_of_le_of_lt le_self_add h) hr
  have hy:=ProjectedTerminalMeter.fixed g hs hb hf hl t ht
    (lt_of_le_of_lt le_add_self h) hr
  simp only [active,Finset.sum_add_distrib]
  exact (add_le_add hx hy).trans_eq (by rw [← add_mul,add_add_add_comm])
def remaining (hg:V.staticOk6 V.base6=true) (vk:Digest)
    {S:Lvm.FS.Scheme} (hs:LastLayout S)
    (g:Both→ProjectedTerminalBank.Plan S) (f:Decisions):Remaining f where
  plain:=withMeter (legacy hg vk)
  dependent:=active g
  init:=withMeter_empty (by rw [legacy,label_empty,zero_add]; exact ordinary_empty (p17Mode hg vk) (p17 hg vk))
  initFixed t _:=by rw [active,ProjectedFront.Arith.guarded_empty,ProjectedTerminalMeter.zero,add_zero]
  price L q hl h hp hf:=by
    have hb:=(hp L (List.prefix_refl L)).1
    exact residualFixed hl h hp
      (legacy_step hg vk hl hp (lt_of_le_of_lt le_add_self h) hf)
      (active_step hs g hl hb hf)
      (price_terminal hg vk) (price_other hg vk hb)
structure Coverage (L:Log) (t:Both):Prop where
  live:ProjectedShort.live L
  ok : ¬Bad L
  p17Clear : ¬BadP17 L
  ord:ordinary (p17Mode hg vk) (p17 hg vk) L < 1
  top : ¬BadTop L
  retro : ¬Retro L
  ready:Ready t L
  front:ProjectedFront.Arith.guarded t L < 1
  suffix:ProjectedTerminalMeter.cost (g t) L < 1
  nonce:payments f t L < 1
theorem coverage {L:Log} (hoff : ¬BadOff L)
    (h:(remaining hg vk hs g f).covered L) : ∃ t,Coverage hg vk g f L t:=by
  obtain ⟨h₀,hp,t,hr,ha,hb⟩:=h
  change ProjectedRetro.meter L + legacy hg vk L < 1 at h₀
  have hm:=meter_clean hoff (lt_of_le_of_lt le_self_add h₀)
  have hx:labelCost L + ordinary (p17Mode hg vk) (p17 hg vk) L < 1 :=
    lt_of_le_of_lt le_add_self h₀
  change ProjectedFront.Arith.guarded t L + ProjectedTerminalMeter.cost (g t) L < 1 at ha
  exact ⟨t,hp,(hp L (List.prefix_refl L)).1,label_clean (lt_of_le_of_lt le_self_add hx),
    lt_of_le_of_lt le_add_self hx,hm.1,hm.2,hr,lt_of_le_of_lt le_self_add ha,
    lt_of_le_of_lt le_add_self ha,hb⟩
end
end Lvm6.ProjectedCumulative
end

-- ProjectedCumulativeKS.lean
section
namespace Lvm6.ProjectedCumulative
open RecursionFast Lvm.FS Lvm.Bip Lvm.T ProjectedWorker
open Quad.Tasks.Pay ProjectedContract ProjectedSetup
open ProjectedTerminalSnap (LastLayout)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
theorem off_bound {α:Type} (G:OProg α) (n:ℕ)
    (hG : ∀ H,(G.queries H).length≤n) (_hn:n≤logCap) :
    prob (fun _ L => BadOff L) G []≤(n:ℝ≥0) * (2:ℝ≥0)⁻¹ ^ 140:=by
  by_cases hn0:n=0
  · subst hn0
    cases G with
    | ret x => simp [prob,ind,not_badOff_nil]
    | query q c =>
      exfalso; obtain ⟨H,hH⟩:=exists_consistent []
      exact Nat.not_succ_le_zero _ (hG H)
  · have h1:(1:ℝ≥0)≤(n:ℝ≥0):=by exact_mod_cast (show 1≤n by omega)
    have hP:=prob_badPow_le G
    have hL0:=prob_badLoad0_le G
    have hL1:=prob_badLoad1_le G
    have hHK:=prob_badHitK_le G
    rw [mchgTruncDepths_length] at hHK
    have hu1:prob (fun _ L => BadOff L) G [] ≤
        prob (fun _ L => BadPow L) G [] +
        (prob (fun _ L => BadLoad0 L) G [] +
          (prob (fun _ L => BadLoad1 L) G [] + prob (fun _ L => BadHitK L) G [])):=by
      refine (prob_or_le _ _ G []).trans (add_le_add le_rfl ?_)
      refine (prob_or_le _ _ G []).trans (add_le_add le_rfl ?_)
      exact prob_or_le _ _ G []
    refine hu1.trans ?_
    refine (add_le_add hP (add_le_add hL0 (add_le_add hL1 hHK))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 bot_le)
    rw [one_mul,← NNReal.coe_le_coe]; push_cast; norm_num
def mainCap:ℝ≥0:=4095 * (2:ℝ≥0)⁻¹ ^ 140
theorem main_budget {x:ℝ≥0} (h:x≤2047 / (2048 * 2^128))
    (L:Log):x + (tagCharge + if L=[] then setupCharge else 0)≤mainCap:=by
  have he:(if L=[] then setupCharge else 0)≤setupCharge:=by split <;> simp
  refine (add_le_add h (add_le_add_right he _)).trans ?_
  rw [tagCharge,setupCharge,mainCap,← NNReal.coe_le_coe]
  push_cast
  norm_num
theorem main_step {f:Decisions} (a:Remaining f) {L:Log} {q:ByteArray}
    (hl:L.length < logCap) (h:a.allCost L < 1)
    (hq:q∉L.map Prod.fst):Drift a.allCost L q mainCap:=by
  have hg:a.plain L + ProjectedShort.guard L < 1:=lt_of_le_of_lt le_self_add h
  have hm:ProjectedShort.guard L < 1:=lt_of_le_of_lt le_add_self hg
  obtain ⟨u,v,hu,hv,h₁⟩:=a.price L q hl (lt_of_le_of_lt le_self_add hg)
    (ProjectedShort.guard_clean hm) hq
  have hf:=(hu.add (ProjectedShort.guard_step hl hm hq)).add
    (state_step a.fixedCost a.fixed_zero hq (a.fixed_add hl hv))
  refine hf.trans (mul_le_mul_left (add_le_add_right ?_ _) _)
  rw [add_add_add_comm u v] at h₁
  simpa only [add_assoc] using main_budget h₁ L
theorem ledger_ks {f:Decisions} (a:Remaining f) {R:Digest→Wit→Prop}
    {V':Digest→Proof→OProg Bool} {E':Digest→Proof→Log→Option Wit} {qV:ℕ}
    (hqV : ∀ H c π,((V' c π).queries H).length≤qV)
    (hfinal : ∀ L c π,L.length≤logCap → ¬ BadOff L→a.covered L →
      (V' c π).runLog L=some true → ∃ w,E' c π L=some w∧R c w) :
    KS R V' E' ((2:ℝ≥0)⁻¹ ^ 128) qV:=by
  refine ⟨hqV,fun A Q hA hQ => ?_⟩
  set G:OProg (Digest × Proof):=A.bind fun x => (V' x.1 x.2).bind fun _ => .ret x
  set n:=Q + qV
  have hG : ∀ H,(G.queries H).length≤n:=fun H => by
    rw [OProg.queries_bind,OProg.queries_bind,List.length_append,List.length_append]
    have hret:((OProg.ret (A.run H):OProg (Digest × Proof)).queries H).length=0:=rfl
    simp only [OProg.queries,List.length_nil,add_zero]
    exact Nat.add_le_add (hA H) (hqV H _ _)
  let Win:(Digest × Proof)→Log→Prop:=fun x L =>
    (V' x.1 x.2).runLog L=some true ∧ ¬ ∃ w,E' x.1 x.2 L=some w∧R x.1 w
  have hsplit:prob Win G []≤prob (fun _ L => BadOff L) G [] +
      prob (fun x L => ¬ BadOff L∧Win x L) G []:=by
    refine (prob_mono (fun x L hw => ?_) G []).trans (prob_or_le _ _ G [])
    by_cases ho:BadOff L
    · exact Or.inl ho
    · exact Or.inr ⟨ho,hw⟩
  have h1:prob (fun _ L => BadOff L) G []≤(n:ℝ≥0) * (2:ℝ≥0)⁻¹ ^ 140 :=
    off_bound G n hG hQ
  let kDummy:KState R (fun _ _ => .ret false) (fun _ _ _ => none) (mainCap) :=
    { μ:=a.allCost
      empty:=a.all_zero
      step:=fun L q hl hμ hq => main_step a hl hμ hq
      final:=fun _ _ _ _ _ h => by simp [OProg.runLog] at h }
  have h2:prob (fun x L => ¬ BadOff L∧Win x L) G []≤(n:ℝ≥0) * mainCap :=
    PaperTheorem.prob_le_of_pot kDummy (fun x L => ¬ BadOff L∧Win x L)
      (fun x L ⟨hno,hacc,hext⟩ hlen => not_lt.mp fun hlt => hext (hfinal L x.1 x.2 hlen hno (a.coverage hlt) hacc))
      G n hG hQ
  calc prob Win G []
      ≤ (n:ℝ≥0) * (2:ℝ≥0)⁻¹ ^ 140 + (n:ℝ≥0) * mainCap:=hsplit.trans (add_le_add h1 h2)
    _=((Q:ℝ≥0) + (qV:ℝ≥0)) * (2:ℝ≥0)⁻¹ ^ 128:=by
      have he:(2:ℝ≥0)⁻¹ ^ 140 + mainCap=(2:ℝ≥0)⁻¹ ^ 128:=by
        rw [mainCap,← NNReal.coe_inj]; push_cast; norm_num
      rw [← mul_add,he]; simp [n]
open Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
theorem secure (hg:V.staticOk6 V.base6=true) (vk:Digest)
    {S:Lvm.FS.Scheme} (hs:LastLayout S)
    (g:Both→ProjectedTerminalBank.Plan S) (f:Decisions) (d:XIR)
    (hfinal : ∀ L x π,L.length≤logCap → ¬ BadOff L → ∀ t,Coverage hg vk g f L t →
      ((assembled d).V vk x π).runLog L=some true →
      ∃ w,(assembled d).E x π L=some w∧Rel ((assembled d).acc vk) x w) :
    KS (Rel ((assembled d).acc vk)) ((assembled d).V vk) (assembled d).E
      ((2:ℝ≥0)⁻¹ ^ 128) qVlvm:=by
  apply ledger_ks (remaining hg vk hs g f)
  · rw [assembled_verifier]
    exact fun H => verifier_queries H vk
  · intro L x π hl ho ha
    obtain ⟨t,ht⟩:=coverage hg vk hs g f ho ha
    exact hfinal L x π hl ho t ht
end
end Lvm6.ProjectedCumulative
end
