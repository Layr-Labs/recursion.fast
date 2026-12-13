import Lvm6VBCommit
import Subfield32Spec
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir


open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
  Lvm.E2V Finset
open scoped ENNReal

/-! ## The seam with shape B's claim 0 -/

/-- **The candidates at shape B** (claim 0 at shape B's offsets). -/
def candsDBc (h : List Ev) : Set Stack := {q | q ∈ Lvm6.Subfield32.Deployed.ballDB h ∧ (claim0B h).Holds 23 q}

/-- **The pin at shape B.** -/
def pinnedDBc (h : List Ev) : Prop := HasOodB h ∧ (Lvm6.Subfield32.Deployed.candsDBc h).Subsingleton

theorem candsDBc_append {h : List Ev} (hp : HasOodB h) (l : List Ev) : Lvm6.Subfield32.Deployed.candsDBc (h ++ l) = Lvm6.Subfield32.Deployed.candsDBc h := by
  unfold Lvm6.Subfield32.Deployed.candsDBc
  rw [Lvm6.Subfield32.Deployed.ballDB_append hp.1, claim0B_append hp]

/-- **The candidate seam at shape B** (`Lvm6.Subfield32.Deployed.IDB` with `claim0B`/`HasOodB`). -/
noncomputable def IDBc : OpeningIface where
  cands := Lvm6.Subfield32.Deployed.candsDBc
  pinned := Lvm6.Subfield32.Deployed.pinnedDBc
  pinned_append h l hp := ⟨hp.1.append l, by rw [Lvm6.Subfield32.Deployed.candsDBc_append hp.1]; exact hp.2⟩
  pinned_sub _ hp := hp.2
  ball := Lvm6.Subfield32.Deployed.ballDB
  L₀ := 445
  ball_card h _ := Lvm6.Subfield32.Deployed.ballDB_card h
  ball_append h l hp := Lvm6.Subfield32.Deployed.ballDB_append hp.1.1 l
  cands_append h l hp := Lvm6.Subfield32.Deployed.candsDBc_append hp.1 l
  cands_sub _ _ hq := hq.1

/-! ## The pin's collision count -/

/-- The shape-B level-0 ball of a list of commitments. -/
noncomputable def ballCB (cs : List (ℕ × ℕ × Word)) : Set Stack :=
  Lvm6.Subfield32.Deployed.decDB '' ↑(tupleList (Lvm6.Subfield32.Deployed.domE 23 (by norm_num)) (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 cs) (1056873 - 6) (2 ^ 17 - 1 + 6))

theorem ballDB_ballCB (h : List Ev) : Lvm6.Subfield32.Deployed.ballDB h = Lvm6.Subfield32.Deployed.ballCB (commits h) := Lvm6.Subfield32.Deployed.ballDB_eq h

/-- A weight's value on a stack (the left side of `Holds 23`). -/
noncomputable def evalSB (w : List E2 → E2) (q : Stack) : E2 :=
  ∑ x : Fin (2 ^ 23), w (boolPt 23 x) * algebraMap K E2 (q x)

/-- No two distinct ball members have the same value under `w`. -/
def GoodWB (w : List E2 → E2) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∀ q ∈ Lvm6.Subfield32.Deployed.ballCB cs, ∀ q' ∈ Lvm6.Subfield32.Deployed.ballCB cs, q ≠ q' → Lvm6.Subfield32.Deployed.evalSB w q ≠ Lvm6.Subfield32.Deployed.evalSB w q'

/-- A stack's cube table on 23 bits. -/
noncomputable def tabQB (q : Stack) : (Fin 23 → Bool) → E2 := fun b ↦ algebraMap K E2 (q (bitsToNat b))

theorem boolPt_bitsB (b : Fin 23 → Bool) :
    boolPt 23 (bitsToNat b) = List.ofFn fun i : Fin 23 ↦ if b i then (1 : E2) else 0 := by
  rw [Lvm6.Subfield32.Deployed.boolPt_eq]
  exact List.ofFn_inj.mpr (funext fun i ↦ by rw [testBit_bitsToNat])

theorem evalSB_eq_mle (u : Fin 23 → E2) (q : Stack) :
    Lvm6.Subfield32.Deployed.evalSB (fun pt ↦ eqPt (List.ofFn u) pt) q = Lvm6.Subfield32.Deployed.mleEval u (Lvm6.Subfield32.Deployed.tabQB q) := by
  unfold Lvm6.Subfield32.Deployed.evalSB
  rw [← (bitsEquiv 23).sum_comp]
  simp only [Lvm6.Subfield32.Deployed.mleEval, Lvm6.Subfield32.Deployed.mlePoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [bitsEquiv_val, Lvm6.Subfield32.Deployed.boolPt_bitsB, eqPt_ofFn, mul_comm]
  unfold Lvm6.Subfield32.Deployed.tabQB
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  by_cases hb : b i
  · simp only [hb, ↓reduceIte, mul_one, CharTwo.add_self_eq_zero, mul_zero, add_zero,
      MvPolynomial.eval_X]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one,
      map_sub, MvPolynomial.eval_X, map_one]
    rw [CharTwo.sub_eq_add]

theorem decDB_periodic (U : Tup E2 (0 + 6)) (x : ℕ) :
    Lvm6.Subfield32.Deployed.decDB U x = Lvm6.Subfield32.Deployed.decDB U (bitsToNat fun i : Fin 23 ↦ x.testBit i) := by
  have e1 : (fun i : Fin (0 + 6) ↦ (bitsToNat fun i : Fin 23 ↦ x.testBit i).testBit (17 + i)) =
      fun i : Fin (0 + 6) ↦ x.testBit (17 + i) := funext fun i ↦
    testBit_bitsToNat (fun i : Fin 23 ↦ x.testBit i) (Fin.natAdd 17 i)
  have e2 : (fun i : Fin 17 ↦ (bitsToNat fun i : Fin 23 ↦ x.testBit i).testBit i) =
      fun i : Fin 17 ↦ x.testBit i := funext fun i ↦
    testBit_bitsToNat (fun i : Fin 23 ↦ x.testBit i) (Fin.castAdd 6 i)
  show _ = (Lvm6.Subfield32.Deployed.lowMsgF 17 (U fun i ↦ (bitsToNat fun i : Fin 23 ↦ x.testBit i).testBit (17 + i))
    fun i ↦ (bitsToNat fun i : Fin 23 ↦ x.testBit i).testBit i).re
  rw [e1, e2]
  rfl

theorem tabQB_ne {cs : List (ℕ × ℕ × Word)} {q q' : Stack} (hq : q ∈ Lvm6.Subfield32.Deployed.ballCB cs) (hq' : q' ∈ Lvm6.Subfield32.Deployed.ballCB cs)
    (hne : q ≠ q') : Lvm6.Subfield32.Deployed.tabQB q ≠ Lvm6.Subfield32.Deployed.tabQB q' := by
  obtain ⟨U, -, rfl⟩ := hq
  obtain ⟨U', -, rfl⟩ := hq'
  intro ht
  apply hne
  funext x
  rw [Lvm6.Subfield32.Deployed.decDB_periodic U x, Lvm6.Subfield32.Deployed.decDB_periodic U' x]
  exact (algebraMap K E2).injective (congrFun ht _)

theorem ballCB_finite (cs : List (ℕ × ℕ × Word)) : (Lvm6.Subfield32.Deployed.ballCB cs).Finite :=
  Set.Finite.image _ (Finset.finite_toSet _)

theorem ballCB_card (cs : List (ℕ × ℕ × Word)) : (Lvm6.Subfield32.Deployed.ballCB_finite cs).toFinset.card ≤ 445 := by
  rw [← Set.ncard_eq_toFinset_card _ (Lvm6.Subfield32.Deployed.ballCB_finite cs)]
  unfold Lvm6.Subfield32.Deployed.ballCB
  refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

open Classical in
/-- **The pin's bad points at shape B**: at most `C(445, 2)·23·|E2|^22`. -/
theorem card_collide_leB (cs : List (ℕ × ℕ × Word)) :
    (univ.filter fun u : Fin 23 → E2 ↦ ¬ Lvm6.Subfield32.Deployed.GoodWB (fun pt ↦ eqPt (List.ofFn u) pt) cs).card ≤
      Nat.choose 445 2 * 23 * Fintype.card E2 ^ 22 := by
  set B := (Lvm6.Subfield32.Deployed.ballCB_finite cs).toFinset
  let bad : Finset Stack → Finset (Fin 23 → E2) := fun s ↦
    univ.filter fun u ↦ ∃ q ∈ s, ∃ q' ∈ s, q ≠ q' ∧ Lvm6.Subfield32.Deployed.mleEval u (Lvm6.Subfield32.Deployed.tabQB q) = Lvm6.Subfield32.Deployed.mleEval u (Lvm6.Subfield32.Deployed.tabQB q')
  have hsub : (univ.filter fun u : Fin 23 → E2 ↦ ¬ Lvm6.Subfield32.Deployed.GoodWB (fun pt ↦ eqPt (List.ofFn u) pt) cs) ⊆
      (B.powersetCard 2).biUnion bad := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Lvm6.Subfield32.Deployed.GoodWB, not_forall, not_not,
      exists_prop] at hu
    obtain ⟨q, hq, q', hq', hne, he⟩ := hu
    refine Finset.mem_biUnion.mpr ⟨{q, q'}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (Lvm6.Subfield32.Deployed.ballCB_finite cs).mem_toFinset.mpr hq
      · rw [Finset.mem_singleton.mp hr]; exact (Lvm6.Subfield32.Deployed.ballCB_finite cs).mem_toFinset.mpr hq'
    · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨q, by simp, q', by simp, hne, ?_⟩
      rwa [Lvm6.Subfield32.Deployed.evalSB_eq_mle, Lvm6.Subfield32.Deployed.evalSB_eq_mle] at he
  have hbad : ∀ s ∈ B.powersetCard 2, (bad s).card ≤ 23 * Fintype.card E2 ^ 22 := by
    intro s hs
    obtain ⟨hsB, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨q, q', hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hq := (Lvm6.Subfield32.Deployed.ballCB_finite cs).mem_toFinset.mp (hsB (Finset.mem_insert_self q {q'}))
    have hq' := (Lvm6.Subfield32.Deployed.ballCB_finite cs).mem_toFinset.mp
      (hsB (Finset.mem_insert_of_mem (Finset.mem_singleton_self q')))
    refine le_trans (Finset.card_le_card fun u hu ↦ ?_) (Lvm6.Subfield32.Deployed.card_mle_eq_le (Lvm6.Subfield32.Deployed.tabQB_ne hq hq' hne))
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨a, ha, b, hb, hab, he⟩ := hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact he
    · exact he.symm
    · exact absurd rfl hab
  calc _ ≤ ((B.powersetCard 2).biUnion bad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ B.powersetCard 2, (bad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ B.powersetCard 2, 23 * Fintype.card E2 ^ 22 := Finset.sum_le_sum hbad
    _ = B.card.choose 2 * (23 * Fintype.card E2 ^ 22) := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ Nat.choose 445 2 * (23 * Fintype.card E2 ^ 22) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (Lvm6.Subfield32.Deployed.ballCB_card cs))
    _ = _ := by ring

/-- The OOD group's escape at shape B. -/
noncomputable def eOodB : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ 22 * ((Nat.choose 445 2 * 23 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)

theorem eOodB_le : Lvm6.Subfield32.Deployed.eOodB ≤ 7 * (2 : ℝ≥0∞)⁻¹ ^ 131 := by
  unfold Lvm6.Subfield32.Deployed.eOodB
  rw [card_E2]
  exact Lvm6.Subfield32.Deployed.adm_le (by decide +kernel)

open Classical in
theorem grpE_good_leB (cs : List (ℕ × ℕ × Word)) :
    grpE E2 22 22 (fun u ↦ ¬ (cs.length = 1 ∧ Lvm6.Subfield32.Deployed.GoodWB (fun pt ↦ eqPt (List.ofFn u) pt) cs)) ≤
      Lvm6.Subfield32.Deployed.eOodB ∨ cs.length ≠ 1 := by
  by_cases hl : cs.length = 1
  · left
    unfold grpE Lvm6.Subfield32.Deployed.eOodB
    have hq : Fintype.card E2 ≠ 0 := Fintype.card_ne_zero
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 22 * (((Nat.choose 445 2 * 23 : ℕ) : ℝ≥0∞) *
            (Fintype.card E2 : ℝ≥0∞) ^ 22) / (Fintype.card E2 : ℝ≥0∞) ^ (22 + 1) := by
          gcongr
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (t := univ.filter fun u ↦
            ¬ Lvm6.Subfield32.Deployed.GoodWB (fun pt ↦ eqPt (List.ofFn u) pt) cs) fun u hu ↦ ?_)) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact fun h ↦ hu ⟨hl, h⟩
          · exact_mod_cast Lvm6.Subfield32.Deployed.card_collide_leB cs
      _ = _ := by rw [← mul_assoc, ennr_div_pow _ hq]
  · exact Or.inr hl

noncomputable def cGrp0B : Spec (grp6 22 22) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ ((commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.GoodWB (fun pt ↦ eqPt (List.ofFn (gv (k := 23) z)) pt)
      (commits h)) ∧ z.length = 23) Lvm6.εI 0 0 :=
  ((chalE2.grpSpec 22 22 (by show 22 ≤ 64; norm_num) (fun cs ↦ cs.length = 1)
      (fun u cs ↦ cs.length = 1 ∧ Lvm6.Subfield32.Deployed.GoodWB (fun pt ↦ eqPt (List.ofFn u) pt) cs) Lvm6.Subfield32.Deployed.eOodB
      (Lvm6.Subfield32.Deployed.eOodB_le.trans_lt εI_lt_one)
      (fun cs hl ↦ (Lvm6.Subfield32.Deployed.grpE_good_leB cs).resolve_right fun h ↦ h hl)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) Lvm6.Subfield32.Deployed.eOodB_le le_rfl le_rfl).traceAnd (fun z _ ↦ z.length = 23)
    (fun _ _ _ _ _ ha ↦ by
      obtain ⟨x, c, cs, -, hl, rfl⟩ := grp6_run ha
      simp [hl])

noncomputable def cGrpB : Spec (grp6 22 22) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.GoodWB (fun pt ↦ eqPt z pt) (commits h)) Lvm6.εI 0 0 :=
  Lvm6.Subfield32.Deployed.cGrp0B.mono (fun _ h ↦ h) (fun z h hp ↦ by
      obtain ⟨⟨hl, hg⟩, hz⟩ := hp
      rw [ofFn_gv hz] at hg
      exact ⟨hl, hg⟩) le_rfl le_rfl le_rfl

noncomputable def cReadB (z : List E2) : Spec e2Read
    (fun h ↦ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.GoodWB (fun pt ↦ eqPt z pt) (commits h))
    (fun _ h ↦ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.GoodWB (fun pt ↦ eqPt z pt) (commits h)) Lvm6.εI 0 0 :=
  readFSpec chalE2 (εmax := Lvm6.εI)
    (Inv := fun cs ↦ cs.length = 1 ∧ Lvm6.Subfield32.Deployed.GoodWB (fun pt ↦ eqPt z pt) cs) (by positivity)

/-- The commitment after a commit-free prefix. -/
noncomputable def cCommitB (ht wd : ℕ) :
    Spec (VerifierProgram.readCommitment ht wd) (fun h ↦ commits h = [])
      (fun _ h ↦ (commits h).length = 1) Lvm6.εI 0 0 :=
  Spec.commitP (Pre := fun h ↦ commits h = []) (Post := fun _ h ↦ (commits h).length = 1) ht wd
    (fun h₀ W hP _ ↦ by rw [commits_app, hP]; rfl) (by positivity)

/-- The core's postcondition: one commitment, and claim 0's weight separates the ball. -/
def CorePostB (c₀ : StackClaim6) (h : List Ev) : Prop :=
  (commits h).length = 1 ∧ ∃ z : List E2, ∃ y : E2, c₀ = (fun pt ↦ eqPt z pt, y) ∧
    Lvm6.Subfield32.Deployed.GoodWB (fun pt ↦ eqPt z pt) (commits h)

theorem commitB_eq : ProgB.commitB = (VerifierProgram.readCommitment 23 64 >>= fun _ ↦ e2Sep >>= fun _ ↦
    grp6 22 22 >>= fun z ↦ e2Read >>= fun y ↦ (pure (fun pt ↦ eqPt z pt, y) : VerifierProgram StackClaim6)) := rfl

noncomputable def commitCoreB :
    Spec ProgB.commitB (fun h ↦ commits h = []) Lvm6.Subfield32.Deployed.CorePostB Lvm6.εI 0 0 := by
  rw [Lvm6.Subfield32.Deployed.commitB_eq]
  exact (Lvm6.Subfield32.Deployed.cCommitB 23 64).bind' fun _ ↦ cSep.bind' fun _ ↦ Lvm6.Subfield32.Deployed.cGrpB.bind' fun z ↦ (Lvm6.Subfield32.Deployed.cReadB z).bind' fun y ↦
    (Spec.ret (Post := Lvm6.Subfield32.Deployed.CorePostB) (fun pt ↦ eqPt z pt, y)).mono
      (fun _ hp ↦ ⟨hp.1, z, y, rfl, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem commitB_run {l : List Ev} {c₀ : StackClaim6} (h : ProgB.commitB.after l = some (.ret c₀)) :
    ∃ (W : Word) (b x c : E) (cs : List E) (y : E),
      l = [Ev.commit 23 64 W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y]) ∧ cs.length = 22 ∧
      c₀ = (fun pt ↦ eqPt (e2OfE c :: cs.map e2OfE) pt, e2OfE y) := by
  rw [Lvm6.Subfield32.Deployed.commitB_eq] at h
  obtain ⟨_, l₁, r₁, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨W, rfl⟩ := readCommitment_run h1
  obtain ⟨_, l₂, r₂, rfl, h2, hB⟩ := after_bind_ret hA
  obtain ⟨b, rfl⟩ := e2Sep_run h2
  obtain ⟨z, l₃, r₃, rfl, h3, hC⟩ := after_bind_ret hB
  obtain ⟨x, c, cs, rfl, hlen, rfl⟩ := grp6_run h3
  obtain ⟨y, l₄, r₄, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨y', rfl, rfl⟩ := e2Read_run h4
  obtain ⟨rfl, hc⟩ := after_ret_eq hD
  refine ⟨W, b, x, c, cs, y', by simp, hlen, ?_⟩
  exact (by simpa using hc.symm :
    ((fun pt ↦ eqPt (e2OfE c :: cs.map e2OfE) pt, e2OfE y') : StackClaim6) = c₀).symm

theorem claim0B_run {p : List Ev} (hp : commits p = []) {ht wd : ℕ} (W : Word) (b x c y : E) (cs : List E)
    (hcs : cs.length = 22) :
    claim0B (p ++ ([Ev.commit ht wd W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y]))) =
      (fun pt ↦ eqPt (e2OfE c :: cs.map e2OfE) pt, e2OfE y) ∧
    HasOodB (p ++ ([Ev.commit ht wd W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y]))) := by
  have hf : firstCommit (p ++ ([Ev.commit ht wd W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y]))) = p.length := by
    rw [firstCommit_pre _ hp]; rfl
  refine ⟨?_, ⟨by simp [commits_app, hp, commits], by rw [hf]; simp [hcs]⟩⟩
  unfold claim0B oodZB oodYB
  rw [hf, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have hz : ((([Ev.commit ht wd W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y])).drop 3).take 23).map evVal = e2OfE c :: cs.map e2OfE := by
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.nil_append]
    rw [List.take_succ_cons, List.take_append_of_le_length (by simp [hcs]),
      List.take_of_length_le (by simp [hcs])]
    simp [evVal, Function.comp_def]
  have hy : (([Ev.commit ht wd W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y]))[26]?.map evVal).getD 0 = e2OfE y := by
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hcs])]
    simp [hcs, evVal]
  rw [hz, hy]

/-- **T3a at shape B**: after a commit-free prefix, `commitB` pins, commits once and ties claim 0. -/
noncomputable def commitSpecB :
    Spec ProgB.commitB (fun h ↦ commits h = [])
      (fun c₀ h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.IDBc.Tied 23 c₀ h) Lvm6.εI 0 0 :=
  (Lvm6.Subfield32.Deployed.commitCoreB.traceAnd (fun c₀ h ↦ c₀ = claim0B h ∧ HasOodB h)
    (fun h₀ l c₀ hp _ ha ↦ by
      obtain ⟨W, b, x, c, cs, y, rfl, hcs, rfl⟩ := Lvm6.Subfield32.Deployed.commitB_run ha
      obtain ⟨h1, h2⟩ := Lvm6.Subfield32.Deployed.claim0B_run hp W b x c y cs hcs
      exact ⟨h1.symm, h2⟩)).mono (fun _ h ↦ h)
    (fun c₀ h hp ↦ by
      obtain ⟨⟨hl, z, y, hc0, hg⟩, hcl, hood⟩ := hp
      have h1 : (claim0B h).1 = fun pt ↦ eqPt z pt := by rw [← hcl, hc0]
      refine ⟨⟨hood, fun q hq q' hq' ↦ ?_⟩, hl, fun q hqb ↦ ?_⟩
      · by_contra hne
        have hb := Lvm6.Subfield32.Deployed.ballDB_ballCB h
        have e1 : Lvm6.Subfield32.Deployed.evalSB (claim0B h).1 q = (claim0B h).2 := hq.2
        have e2 : Lvm6.Subfield32.Deployed.evalSB (claim0B h).1 q' = (claim0B h).2 := hq'.2
        rw [h1] at e1 e2
        exact hg q (hb ▸ hq.1) q' (hb ▸ hq'.1) hne (e1.trans e2.symm)
      · rw [hcl]
        exact ⟨fun hh ↦ ⟨hqb, hh⟩, fun hh ↦ hh.2⟩) le_rfl le_rfl le_rfl

/-- Claim 0 of `commitB` is multiaffine on 23 variables (any `eqPt` weight with a 23-point). -/
theorem commitB_ma : RetAll (fun c : StackClaim6 ↦ c.Multiaffine 23) ProgB.commitB := by
  rw [Lvm6.Subfield32.Deployed.commitB_eq]
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y ↦ ?_) _)
  exact eqClaim_multiaffine 23 z y


end Lvm6.Subfield32.Deployed
