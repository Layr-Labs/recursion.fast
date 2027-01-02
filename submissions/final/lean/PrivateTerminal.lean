import PrivateRoot
import PrivatePlans
import PrivateDispatch
import UnifiedSimulation
import PrivatePath
import ColumnLayers
section
namespace Packed674.Columns14.Tagged
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Layer Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.Subfield32.Fast PackedTable Table Cascade
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
def trial_terminal : XIR :=
  trial_indexed (trial_ingest (Input.stagedSetup (bitPrepare (.seq setLimits SharedChain.stage)))) Install.finish
theorem trial_resources : TerminalOk trial_terminal ∧ sizeIR trial_terminal ≤ 793000 := by
  have bounds := Install.finish_static
  let pre := bitPrepare (.seq setLimits SharedChain.stage)
  have st (i : Fin 3) : SafeStage (pre i) ∧ hasOut (pre i) = false := by
    obtain ⟨a,b,_⟩ := setLimits_static 0
    obtain ⟨c,d,_⟩ := SharedChain.stage_static
    obtain ⟨e,f,_⟩ := bitInputs_static i 0
    unfold pre bitPrepare
    split
    · exact ⟨(a.seq c).seq e,by simp [hasOut,b,d,f]⟩
    · exact ⟨e,f⟩
  have setup (i : Fin 3) : SafeStage (Input.stagedSetup pre i) ∧
      hasOut (Input.stagedSetup pre i) = false :=
    ⟨(st i).1.seq (Input.rebuild_static i 0).1,by
      simp only [Input.stagedSetup,hasOut,(st i).2,(Input.rebuild_static i 0).2.1,Bool.or_self]⟩
  have n : sizeIR (Input.stagedSetup pre 0) + sizeIR (Input.stagedSetup pre 1) +
      sizeIR (Input.stagedSetup pre 2) ≤ 300000 := by
    have := (setLimits_static 0).2.2.1
    have := SharedChain.stage_static.2.2.1
    have := (bitInputs_static 0 0).2.2.1
    have := (bitInputs_static 1 0).2.2.1
    have := (bitInputs_static 2 0).2.2.1
    have := (Input.rebuild_static 0 0).2.2.1
    have := (Input.rebuild_static 1 0).2.2.1
    have top : sizeIR (Input.rebuild 2) ≤ 16730 := (Input.build_static 2 0).2.2.2.1
    simp only [Input.stagedSetup,pre,bitPrepare,show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide,↓reduceIte,sizeIR]
    omega
  have m := (bounds 0).2.2.1
  refine (trial_probe_resources (Input.stagedSetup pre) Install.finish (fun i => (setup i).1)
    (fun i => (setup i).2) (bounds 0).1 (fun t => (bounds t).2.1) (by omega) ?_)
  intro t
  have := (bitInputs_static 0 t).2.2.2
  have := (bitInputs_static 1 t).2.2.2
  have := (bitInputs_static 2 t).2.2.2
  have := (Input.rebuild_static 0 t).2.2.2
  have := (Input.rebuild_static 1 t).2.2.2
  have := (Input.rebuild_static 2 t).2.2.2
  have := (bounds t).2.2.2
  have := (setLimits_static t).2.2.2
  have := SharedChain.stage_static.2.2.2 t
  simp only [Input.stagedSetup,pre,bitPrepare,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide,↓reduceIte,Lvm.X.cost]
  omega
theorem trial_computes (outside : Digest → Proof → Log → Option Wit) :
    Computes (Unified.Machine.machine trial_terminal) (Unified.Machine.E trial_terminal outside) XB.fuel6B :=
  Unified.Machine.computes trial_terminal trial_resources.1 outside
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem private_size : sizeIR trial_terminal = 466350 := by decide +kernel
theorem private_program_size : (Unified.Machine.machine trial_terminal).body.size ≤ progCap :=
  Unified.Machine.program_size trial_terminal (by rw [private_size]; decide)
theorem private_program_words :
    (Unified.Machine.machine trial_terminal).body.size = 1027085 := by
  rw [Unified.Machine.program_words, private_size]
end Packed674.Columns14.Tagged
end
section
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.CombinedCert Lvm.Nb
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced Lvm6.Balanced.Table Finset JointBinding JointLedger
open Machine (Future Chain merkle_plan unchained_skip clean withDomain load_budget)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit risk14 Plans.value bindingCost
open FiatShamir in
theorem combine {f : Log → ℝ≥0} (law : MaskLaw f) (sep : TerminalSeparate f) :
    MaskLaw (combined f) where
  empty := by rw [combined,law.empty,jointPotential_empty,zero_add]
  step := by
    intro L q hl hf small fresh
    have left : f L < 1 := lt_of_le_of_lt le_self_add small
    have right : jointPotential L < 1 := lt_of_le_of_lt le_add_self small
    have eq (M : Log) : clean (combined f) M = clean f M + clean jointPotential M := by
      unfold clean combined; split <;> simp
    simp_rw [eq]
    rw [Finset.sum_add_distrib,combined]
    by_cases quiet : Quiet L q
    · refine (add_le_add (law.step L q hl hf left fresh) (no_charge hf fresh quiet)).trans ?_
      rw [← add_mul,add_right_comm]
    · have old := (exclusive hf q).resolve_right quiet
      have step := jointPotential_step L q hl (not_fullBad4_of_not_fullBad hf) right fresh
      have price : ∑ a : Digest, clean jointPotential (L ++ [(q,a)]) ≤
          (jointPotential L + maskRate L) * 2^256 := by
        refine le_trans (Finset.sum_le_sum fun a _ => ?_) (step.trans
          (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mask_min L)) zero_le))
        unfold clean; split
        · exact zero_le
        · exact le_rfl
      rw [ite_eq_left old,add_assoc,add_mul]
      exact add_le_add (sep L q hl hf left fresh quiet) price
variable (e : Events) {L : Log} {q : ByteArray}
theorem unchained_plans (ne : L ≠ []) (h : ¬ Chain L q) (long : 32 ≤ q.size) :
    ∑ d : Digest, Plans.value (plans e) (L ++ [(q,d)]) = Plans.value (plans e) L * 2^256 := by
  have hk : q ∉ keys := fun hk => by have := key_length hk; omega
  have step (u : Assignment keys) : ∑ d : Digest, Plans.funds (plans e) u (L ++ [(q,d)]) =
      Plans.funds (plans e) u L * 2^256 := by
    unfold Plans.funds
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    exact merkle_plan _ (unchained_skip (issue e u i) h) ne
  unfold Plans.value
  simp only [complete_other L _ _ hk]
  rw [← sum_div,sum_comm]
  simp only [step,← sum_mul,mul_div_right_comm]
theorem terminal_separate (e : Events) {retro : Log → Prop} (hr : RetroLaw retro) :
    FiatShamir.TerminalSeparate (potential (Plans.value (plans e)) (bindingCost retro)) := by
    intro L q hl hb hs hf active
    have ne : L ≠ [] := by rintro rfl; exact active (FiatShamir.quiet_first q)
    have long : 32 ≤ q.size := le_of_not_gt (fun h => active (FiatShamir.quiet_short L q h))
    have noChain : ¬ Chain L q := fun h => active (FiatShamir.quiet_terminal hb h)
    have none : classify q = none := by
      by_contra h
      exact active (FiatShamir.quiet_odd L q (merkle_size h).odd)
    have hc : bindingCost retro L < 1 := lt_of_le_of_lt le_add_self hs
    have mean : ∑ d : Digest, risk14 (L ++ [(q,d)]) = risk14 L * 2^256 := by
      rw [← step L q hf,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
    have flat : ∑ _ : Digest, (3 / 2^528 : ℝ≥0) = (3 / 2^528 : ℝ≥0) * 2^256 := by
      rw [sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    apply le_trans (b := ∑ d : Digest, (Plans.value (plans e) (L ++ [(q,d)]) +
      risk14 (L ++ [(q,d)]) + 3 / 2^528 + bindingCost retro (L ++ [(q,d)])))
    · apply sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [potential,withDomain]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,mean,flat]
    rw [unchained_plans e ne noChain long]
    have cost := binding_step hr hl hb hc hf
    rw [jointUnits_none L none,Nat.cast_zero,zero_mul,add_zero] at cost
    rw [potential,withDomain,ite_eq_right ne,ite_eq_right ne,add_mul,add_mul,add_mul]
    exact add_le_add le_rfl cost
def price (e : Events) := potential (Plans.value (plans e)) (bindingCost privateRetro)
theorem unifiedLaw : MaskLaw (FiatShamir.combined (price e)) :=
  combine (priced e) (terminal_separate e privateRetro_law)
def Good (u : Assignment keys) := projected [] u ∉ excluded
def lossOf (bad : Finset (Assignment keys)) : ℝ≥0 :=
  (bad.card : ℝ≥0) / Fintype.card (Assignment keys)
theorem loss_sum (bad : Finset (Assignment keys)) :
    lossOf bad = (∑ u : Assignment keys, if u ∈ bad then (1:ℝ≥0) else 0) /
      Fintype.card (Assignment keys) := by
  rw [lossOf,← sum_filter]
  simp
theorem plans_outside (p : Plans) (L : Log) (bad : Finset (Assignment keys))
    (h : Plans.value p L + risk14 L + lossOf bad < 1) :
    ∃ u : Assignment keys, u ∉ bad ∧ (∀ i, (Future.book (p (Table.complete L u) i) L).failed = false) ∧
      Good (Table.complete L u) := by
  rw [loss_sum] at h
  unfold Plans.value risk14 at h
  by_contra fail
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib,div_lt_iff₀ pos,one_mul] at h
  apply (not_le_of_gt h)
  have e : (∑ _ : Assignment keys, (1:ℝ≥0)) = Fintype.card (Assignment keys) := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
  refine e.ge.trans (sum_le_sum ?_)
  intro u _
  by_cases mem : u ∈ bad
  · rw [ite_eq_left mem]
    exact le_add_self
  rw [ite_eq_right mem,add_zero]
  split
  · exact le_add_self
  next hu =>
    rw [add_zero]
    apply le_of_not_gt
    intro hf
    apply fail
    exact ⟨u,mem,Plans.funds_live p _ _ hf,hu⟩
theorem choose {e : Events} {L : Log} (ne : L ≠ [])
    (budget : potential (Plans.value (plans e)) (bindingCost privateRetro) L < 1)
    (bad : Finset (Assignment keys)) (loss : lossOf bad ≤ 3 / 2^528) :
    bindingCost privateRetro L < 1 ∧
    ∃ u : Assignment keys, u ∉ bad ∧
      (∀ i, (Future.book (plans e (Table.complete L u) i) L).failed = false) ∧
      Good (Table.complete L u) := by
  rw [potential,withDomain,ite_eq_right ne,ite_eq_right ne] at budget
  refine ⟨lt_of_le_of_lt le_add_self budget,plans_outside _ _ _ ?_⟩
  exact lt_of_le_of_lt (add_le_add le_rfl loss) (lt_of_le_of_lt le_self_add budget)
theorem queries (vk : Digest) (H : ByteArray → Digest) (c : Digest) (π : Proof) :
    ((Internal.verify vk c π).queries H).length ≤ qVlvm := by
  exact Internal.verify_queries vk c π H
def extractor (outside : Digest → Proof → Log → Option Wit) :=
  Unified.Machine.E Tagged.trial_terminal outside
theorem secure (vk : Digest) (R : Digest → Wit → Prop)
    (outside : Digest → Proof → Log → Option Wit)
    (recover : ∀ L c π, L.length ≤ logCap → ¬ (BadOff L ∨ JointLate.Bad L) →
      ¬ FullBad L → price e L < 1 → FiatShamir.jointPotential L < 1 →
      μI_inner4 L < 1 → (Internal.verify vk c π).runLog L = some true →
      ∃ w, extractor outside c π L = some w ∧ R c w) :
    KS R (Internal.verify vk) (extractor outside) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  refine variable_ks (load_budget small) (unifiedLaw e) (queries vk) ?_
  intro L c π hl ho hs ok
  obtain ⟨clean,both,inner⟩ := Machine.joint_small hs
  unfold FiatShamir.combined at both
  exact recover L c π hl ho clean (lt_of_le_of_lt le_self_add both)
    (lt_of_le_of_lt le_add_self both) inner ok
end
end Packed674.Columns14.JointDomain
end
section
namespace Lvm6.Balanced.TrialRows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Adaptive.DensePruning Finset Rows
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
theorem selected {l : Fin 3} (x : Packed674.Columns14.JointDomain.Position l → Word) (ok : Packed674.Columns14.JointDomain.Position l → Bool)
    (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {test : XIR} (safe : SafeProbe test) (good : ProbeOk x ok I s.M test)
    (hr : ¬ Repeats 16 x) (A : Finset (Packed674.Columns14.JointDomain.Position l)) (loss : Nat)
    (miss : (A \ ((List.finRange _).filter ok).toFinset).card ≤ loss)
    (enough : quota l + 15 + loss ≤ A.card) :
    let t := semXIR I (collect l test) s
    Inv t.M ∧ Outside s.M t.M ∧ rd t.M countAddr = toWord (quota l) ∧
    ∃ (pos : Fin (quota l) → Packed674.Columns14.JointDomain.Position l) (dom : Fin (quota l) ↪ K),
      ∀ j, ok (pos j) = true ∧ rd t.M (positions+j.val) = toWord (pos j).val ∧
        rd t.M (coords+j.val) = x (pos j) ∧ dom j = rdK t.M (coords+j.val) := by
  let xs := List.finRange (Packed674.Columns14.JointPrice.points l)
  let ys := Select.pick x ok xs (quota l)
  obtain ⟨hv,ho,hs'⟩ := collect_run x ok I s hs hz safe good
  obtain ⟨hd,hq,ha⟩ := Select.pick_spec x ok xs (quota l)
    (Select.enough_visible x ok xs (quota l) loss hr A miss enough)
  have len : ys.length = quota l := hq
  let ix := fun j : Fin (quota l) => (⟨j.val,by rw [len]; exact j.isLt⟩ : Fin ys.length)
  let pos := fun j => ys.get (ix j)
  let dom : Fin (quota l) ↪ K := {
    toFun := fun j => wK (x (pos j))
    inj' := by
      intro i j e
      have eq := (Select.points x ys hd).injective (a₁ := ix i) (a₂ := ix j) (wK_inj.mp e)
      exact Fin.ext (congrArg (@Fin.val ys.length) eq) }
  refine ⟨hv,ho,hs'.1.trans (congrArg toWord hq),pos,dom,?_⟩
  intro j
  obtain ⟨hx,hp⟩ := hs'.2 j.val (ix j).isLt
  refine ⟨(ha _ (List.get_mem ys (ix j))).2,hp,hx,?_⟩
  exact congrArg wK hx.symm
end
end Lvm6.Balanced.TrialRows
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L} {root : Digest}
theorem trial_select_batch (k : Fin 3) (r : Reader c π L) (root : Digest)
    (s : St) (hs : X.Inv s.M) (stage : Staged k r root s.M)
    (x : Packed674.Columns14.JointDomain.Position k → Word) (ok : Packed674.Columns14.JointDomain.Position k → Bool) (data : Packed674.Columns14.JointDomain.Position k → ByteArray)
    (test : XIR) (safe : TrialRows.SafeProbe test) (good : TrialRows.ProbeOk x ok (crTape c π L) s.M test)
    (hr : ¬ Repeats 16 x) (A : Finset (Packed674.Columns14.JointDomain.Position k)) (loss : Nat)
    (miss : (A \ ((List.finRange _).filter ok).toFinset).card ≤ loss)
    (enough : Rows.quota k + 15 + loss ≤ A.card)
    (opened : ∀ i, ok i = true →
      (tree k).trial_Reads r root i.val (data i)) :
    let t := semXIR (crTape c π L) (.seq (TrialRows.collect k test) (restore k)) s
    X.Inv t.M ∧ Retains s.M t.M ∧ ∃ (pos : Fin (Rows.quota k) → Packed674.Columns14.JointDomain.Position k) (dom : Fin (Rows.quota k) ↪ K),
      (∀ j, ok (pos j) = true ∧ dom j = rdK t.M (Rows.coords + j.val) ∧ dom j = wK (x (pos j))) ∧
      (tree k).trial_BatchInput k r root (fun j => (pos j).val) (fun j => data (pos j)) t.M := by
  let I := crTape c π L
  let u := semXIR I (TrialRows.collect k test) s
  let v := semXIR I (restore k) u
  obtain ⟨hu,out,_,pos,dom,hp⟩ := TrialRows.selected x ok I s hs stage.mem safe good hr A loss miss enough
  obtain ⟨hv,sep,dig,fr⟩ := restore_sem k I u hu
  obtain ⟨lo,_,_,hb⟩ := header_bounds k
  have he (j : Nat) : rd u.M (headerAddr k+j) = rd s.M (headerAddr k+j) :=
    out.2.2 _ (hb.trans (Nat.le_add_right ..)) (.inr (lo.trans (Nat.le_add_right ..)))
  rw [semXIR_seq]
  refine ⟨hv,?_,pos,dom,?_,?_⟩
  · exact fun z hz => (fr z hz.1).trans (out.2.2 z hz.1 hz.2.1)
  · intro j
    obtain ⟨ho,_,hx,hd⟩ := hp j
    have hc : regs ≤ Rows.coords + j.val := le_trans (by decide : regs ≤ Rows.coords) (Nat.le_add_right ..)
    exact ⟨ho,hd.trans (congrArg wK (fr _ hc).symm),hd.trans (congrArg wK hx)⟩
  · constructor
    · exact stage.mem.trans_eq (Eq.trans (size_sem ..) out.1).symm
    · exact (fr _ r.hs).trans ((out.2.2 _ r.hs (.inl (by rw [stage.slot]; decide))).trans stage.ptr)
    · rw [stage.slot]; decide
    · exact stage.base.ge
    · intro a ha
      have hh := r.hb.trans (Nat.le_add_right r.base a)
      have hi : Rows.positions + 65554 ≤ r.base := by rw [stage.base]; decide
      exact (fr _ hh).trans ((out.2.2 _ hh (.inr (hi.trans (Nat.le_add_right ..)))).trans (stage.index a ha))
    · exact sep.trans ((he 0).trans stage.sep)
    · refine dig.trans (Eq.trans ?_ stage.rootWords)
      simp only [storedRoot,he]
    · intro j
      exact (fr _ (le_trans (by decide : regs ≤ Rows.positions) (Nat.le_add_right ..))).trans (hp j).2.1
    · exact fun j => opened _ (hp j).1
def trial_readable (k : Fin 3) (r : Reader c π L) (root : Digest) (j : Packed674.Columns14.JointDomain.Position k) :=
  ((tree k).trial_prefixRow (L.take r.cutoff) root j.val).isSome = true
def trial_rawRow (k : Fin 3) (r : Reader c π L) (root : Digest) (j : Packed674.Columns14.JointDomain.Position k) : ByteArray :=
  ((tree k).trial_prefixRow (L.take r.cutoff) root j.val).getD .empty
def trial_present (k : Fin 3) (r : Reader c π L) (root : Digest) (M : Mem) (j : Packed674.Columns14.JointDomain.Position k) :=
  (JointScan.point M k.val j.val).isSome && decide (trial_readable k r root j)
theorem trial_raw_reads (j : Packed674.Columns14.JointDomain.Position k) (h : trial_readable k r root j) :
    (tree k).trial_Reads r root j.val (trial_rawRow k r root j) := by
  have range : j.val < Columns14.Trial.sites (tree k) := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
  rcases trial_path_split (tree k) r j.val range root with ⟨dead,_⟩|⟨row,hit,op⟩
  · simp [trial_readable,dead] at h
  · simpa only [trial_rawRow,hit,Option.getD_some] using op
theorem trial_coverage {M : Mem} {x : Packed674.Columns14.JointDomain.Position k → Word} (st : Staged k r root M)
    (point : ∀ j : Packed674.Columns14.JointDomain.Position k, ∀ z, JointScan.point M k.val j.val = some z → z = (x j).toNat) :
    trial_Coverage k r root M (trial_present k r root M) x (trial_rawRow k r root) := by
  constructor
  · exact st
  · intro j h
    obtain ⟨somePoint,read⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp somePoint
    exact ⟨hz.trans (congrArg some (point j z hz)),trial_raw_reads j (of_decide_eq_true read)⟩
  · intro j h
    by_cases hp : (JointScan.point M k.val j.val).isSome
    · right
      have range : j.val < Columns14.Trial.sites (tree k) := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
      rcases trial_path_split (tree k) r j.val range root with ⟨_,fail⟩|⟨row,hit,op⟩
      · intro s hs out hj
        have stage := st.outside out
        let I := crTape c π L
        have prime := prime_sem I s hs stage j.val hj
        obtain ⟨ready,digest,_⟩ := trial_prepared (tree k) r root j.val _ prime range
        rw [trial_locate,semXIR_seq,trial_route_sem _ _ _ _ prime.inv j.val range prime.position,← stage.base,
          ← stage.slot,← trial_leaf_depth _ _ range]
        exact fail _ ready digest
      · simp [trial_present,hp,trial_readable,hit] at h
    · exact .inl (Option.not_isSome_iff_eq_none.mp hp)
def trial_sites (k : Fin 3) (pre : Log) (root : Digest) (x : Packed674.Columns14.JointDomain.Position k → Word)
    (cs : Array (FE2 × FE2)) (P : E2[X]) : Finset (Packed674.Columns14.JointDomain.Position k) :=
  univ.filter fun j => ∃ row, (tree k).trial_prefixRow pre root j.val = some row ∧
    RowFold.result (x j) cs row = P.eval (embed (x j))
variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L}
  {root : Digest} {x : Packed674.Columns14.JointDomain.Position k → Word} {cs : Array (FE2 × FE2)} {P : E2[X]}
theorem trial_sites_hit {j : Packed674.Columns14.JointDomain.Position k}
    (mem : j ∈ trial_sites k (L.take r.cutoff) root x cs P) :
    trial_readable k r root j ∧ RowFold.result (x j) cs (trial_rawRow k r root j) = P.eval (embed (x j)) := by
  obtain ⟨row,hit,eq⟩ := (mem_filter.mp mem).2
  simp [trial_readable,trial_rawRow,hit,eq]
theorem trial_sites_hidden (M : Mem) :
    let S := trial_sites k (L.take r.cutoff) root x cs P
    S \ S.filter (fun j => trial_present k r root M j = true) =
      S.filter (fun j => JointScan.point M k.val j.val = none) := by
  dsimp only
  ext j
  by_cases m : j ∈ trial_sites k (L.take r.cutoff) root x cs P
  · simp [trial_present,m,(trial_sites_hit (r := r) m).1]
  · simp [m]
def trial_Points (k : Fin 3) (L : Log) (M : Mem) :=
  ∀ j : Packed674.Columns14.JointDomain.Position k, JointScan.point M k.val j.val = ((tree k).point j.val).runLog L
def trial_decodeLayer (k : Fin 3) := XIR.seq (trial_load trial_probe restore k) (Decoder.columns k)
end
end Packed674.Machine
section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Machine Machine.Cascade
open Recovery (extension values)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false
structure TrialMatches (k : Fin 3) (L pre : Log) (root : Digest)
    (cs : Array (FE2 × FE2)) (P : E2[X]) (T : Tup E2 4) (x : Packed674.Columns14.JointDomain.Position k → Word) : Prop where
  degree : DegLE (Recovery.degree k) T
  points : ∀ j : Packed674.Columns14.JointDomain.Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat
  distinct : ¬ Repeats 16 x
  enough : Rows.quota k + 15 + Future.slack (tree k) ≤ (trial_sites k pre root x cs P).card
  hidden : ((trial_sites k pre root x cs P).filter fun j =>
    ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k)
  errors : ∀ (pos : Fin (Rows.quota k) → Packed674.Columns14.JointDomain.Position k) (dom : Fin (Rows.quota k) ↪ K),
    (∀ i, pos i ∈ trial_sites k pre root x cs P) → (∀ i, dom i = wK (x (pos i))) →
    (univ \ agree (extension dom) (lanesPoly T)
      (values fun i => ((tree k).trial_prefixRow pre root (pos i).val).getD .empty)).card ≤ 4
variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L}
  {root : Digest} {cs : Array (FE2 × FE2)} {P : E2[X]} {T : Tup E2 4} {x : Packed674.Columns14.JointDomain.Position k → Word}
theorem TrialMatches.decode (h : TrialMatches k L (L.take r.cutoff) root cs P T x)
    (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M) (pts : trial_Points k L s.M)
    (tb : Tables k cs P s.M) :
    let t := semXIR (crTape c π L) (trial_decodeLayer k) s
    X.Inv t.M ∧ Retains s.M t.M ∧ DecodedAt k T t.M := by
  let S := trial_sites k (L.take r.cutoff) root x cs P
  let ok := trial_accepts (trial_present k r root s.M) x (trial_rawRow k r root) cs P
  have cov := trial_coverage (x := x) st fun j z eq => h.points j z ((pts j).symm.trans eq)
  have miss : (S \ ((List.finRange _).filter ok).toFinset).card ≤ Future.slack (tree k) := by
    refine le_trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) ?_))
      (show (S \ S.filter (fun j => trial_present k r root s.M j = true)).card ≤ _ from ?_)
    · intro j hj
      obtain ⟨mem,vis⟩ := mem_filter.mp hj
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _,
        Bool.and_eq_true_iff.mpr ⟨vis,decide_eq_true (trial_sites_hit (r := r) mem).2⟩⟩)
    · unfold S
      rw [trial_sites_hidden]
      have eq : ∀ j : Packed674.Columns14.JointDomain.Position k, JointScan.point s.M k.val j.val = ((tree k).point j.val).runLog L := pts
      simp_rw [eq]
      exact h.hidden
  have reads : ∀ i, ok i = true → (tree k).trial_Reads r root i.val (trial_rawRow k r root i) :=
    fun i hi => (cov.hit i (Bool.and_eq_true_iff.mp hi).1).2
  let I := crTape c π L
  let v := semXIR I (.seq (TrialRows.collect k (trial_probe k)) (Machine.restore k)) s
  obtain ⟨hv,f,pos,dom,hp,input⟩ := trial_select_batch k r root s hs st x ok (trial_rawRow k r root)
    _ (trial_probe_static k 0).1 (trial_probe_ok cov tb) h.distinct S _ miss h.enough reads
  have selected (i) : pos i ∈ S := by
    have facts := Bool.and_eq_true_iff.mp (hp i).1
    have read := of_decide_eq_true (Bool.and_eq_true_iff.mp facts.1).2
    unfold trial_readable at read
    obtain ⟨row,hr⟩ := Option.isSome_iff_exists.mp read
    have eq := of_decide_eq_true facts.2
    rw [trial_rawRow,hr,Option.getD_some] at eq
    exact mem_filter.mpr ⟨mem_univ _,row,hr,eq⟩
  have err := h.errors pos dom selected (fun i => (hp i).2.2)
  obtain ⟨hi,g,hvals⟩ := trial_batch_decode input v hv rfl dom (fun j => (hp j).2.1)
    (lanesPoly T) (fun b => h.degree (PackedTable.laneIndex.symm b)) err
  simp only [v,I,semXIR_seq,st.base,st.slot] at hi g hvals
  simp only [trial_decodeLayer,trial_load,semXIR_seq]
  exact ⟨hi,fun z hz => (g z hz).trans (f z hz),hvals⟩
end
end Packed674.Columns14.Input
end
end
