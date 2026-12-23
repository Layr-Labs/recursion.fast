import LvmCompileCert
import LvmSpecRulesBasic

section ScopeLvmPotential
-- WP-5 (FS). New for lvm (BLUEPRINT §7.3): the potential of the compiled verifier and its `step`
-- law. The shape (`1` on a bad log, else a sum over the forest's frontier) follows FR's `muG`
-- (`FRSoundnessDefs`); the per-node charge is leanVM's `esc` of the node's open group.


/-!
# The potential

For a knowledge certificate `K` and a node `I` (its group started at `I.st.hb`), the **group
term** is the escape probability of the open group from the node, for doom (charged when the group
started in doom) and for luck (charged when it started not lucky):

`gterm I = [D hb]·esc_D(h, p) + [¬B hb]·esc_{¬B}(h, p)`.

A node **leaves the frontier** when it continues its group (`Cont`: openings reach a challenge)
and its continuation, the query of its own answer, has been asked: its charge has passed to the
child. **`μ L = 1`** on a bad log, else **`S L = Σ_j term L j`**, the charge of each node.

**`mu_step`** (the `step` law at `ε + εB + badCount/2^256`): a fresh query is
* the continuation of a frontier node: its charge `g` moves to the child, whose average over the
  answer is `g` (a martingale: `esc` at a challenge is the average, `chal_sum`);
* a seed or a child with a message: a new group starts at a boundary, average at most `ε + εB`
  (`Cert.group`, `B_group`);
* anything else: no change;
and at most `badCount` answers make the log bad (charge `1`).
-/

namespace Lvm.FS

open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast
open scoped NNReal

namespace Scheme

variable {S : Scheme} {R : Digest → Wit → Prop}

open Classical in
/-- **The group term of a node.** -/
noncomputable def gterm (K : KCert S R) (I : S.NI) : ℝ≥0 :=
  (if (K.cert I.x).D I.st.hb then escR (K.cert I.x).D I.st.h I.st.p else 0) +
  (if ¬ K.B I.x I.st.hb then escR (fun h => ¬ K.B I.x h) I.st.h I.st.p else 0)

open Classical in
/-- The charge of node `j` with state `I` in the log `L`: `0` once its continuation is asked. -/
noncomputable def contrib (K : KCert S R) (L : Log) (j : ℕ) (I : S.NI) : ℝ≥0 :=
  if S.Cont I ∧ ∃ e, L[j]? = some e ∧ toQ e.2.toList ∈ L.map Prod.fst then 0 else gterm K I

open Classical in
/-- The charge of entry `j`: its node's, `0` if it is no node. -/
noncomputable def term (K : KCert S R) (L : Log) (j : ℕ) : ℝ≥0 :=
  if h : ∃ I, S.IsNode L j I then contrib K L j h.choose else 0

/-- The sum of the charges. -/
noncomputable def sumT (K : KCert S R) (L : Log) : ℝ≥0 :=
  ∑ j ∈ Finset.range L.length, term K L j

open Classical in
/-- **The potential.** -/
noncomputable def μ (K : KCert S R) (L : Log) : ℝ≥0 := if Bad L then 1 else sumT K L

/-- The error of the compiled verifier's knowledge state. -/
noncomputable def εFS (K : KCert S R) : ℝ≥0 := K.ε + K.εB + (badCount : ℝ≥0) / 2 ^ 256

/-! ## Programs after histories -/

theorem after_append {α : Type} (p : VerifierProgram α) (h l : List Ev) :
    p.after (h ++ l) = (p.after h).bind fun p' => p'.after l := by
  induction h generalizing p with
  | nil => simp [VerifierProgram.after]
  | cons e h ih =>
    cases p <;> cases e <;> simp only [List.cons_append, VerifierProgram.after, ih,
      Option.bind_none] <;> split_ifs <;> simp

theorem after_nil {α : Type} (p : VerifierProgram α) : p.after [] = some p := by
  cases p <;> rfl

theorem after_snoc {P p : VerifierProgram Bool} {h : List Ev} (hp : P.after h = some p) (e : Ev) :
    P.after (h ++ [e]) = p.after [e] := by
  rw [after_append, hp, Option.bind_some]

theorem boundary_snoc_read (h : List Ev) (x : E) : Boundary (h ++ [Ev.read x]) := by
  cases h with
  | nil => simp [Boundary]
  | cons a t =>
    unfold Boundary
    simp only [List.cons_append]
    rw [← List.cons_append, List.getLast?_concat]
    trivial

theorem boundary_snoc_commit (h : List Ev) (ht w : ℕ) (word : Word) :
    Boundary (h ++ [Ev.commit ht w word]) := by
  cases h with
  | nil => simp [Boundary]
  | cons a t =>
    unfold Boundary
    simp only [List.cons_append]
    rw [← List.cons_append, List.getLast?_concat]
    trivial

/-- The program state of an interactive state is reachable. -/
def Inv (P : VerifierProgram Bool) (s : PS) : Prop := P.Reachable s.h ∧ P.after s.h = some s.p

/-- The group of an interactive state started at a reachable boundary and reached it by openings. -/
def BdryOK (P : VerifierProgram Bool) (s : PS) : Prop :=
  ∃ pb, P.Reachable s.hb ∧ P.after s.hb = some pb ∧ Boundary s.hb ∧ Opens (pb, s.hb) (s.p, s.h)

theorem steps_inv {P : VerifierProgram Bool} {W : CapI → Word}
    (hW : ∀ ci, WellShaped ci.wd (W ci)) {s : PS} {m : Bytes} (hs : Inv P s) :
    ∀ y : PS × Bytes, S.Steps W (s, m) y → Inv P y.1 ∧ (y.2.length < m.length → BdryOK P y.1) := by
  intro y hy
  induction hy with
  | refl => exact ⟨hs, fun h => absurd h (lt_irrefl _)⟩
  | tail hxy hst ih =>
    obtain ⟨⟨hr, ha⟩, hbd⟩ := ih
    cases hst with
    | read hl =>
      rename_i k h hb caps msg
      have ha' := after_snoc ha (Ev.read (S.decE (msg.take (S.rw (nReads h)))))
      simp only [VerifierProgram.after] at ha'
      refine ⟨⟨VerifierProgram.Reachable.read _ hr ha, ha'⟩, fun _ => ⟨_, VerifierProgram.Reachable.read _ hr ha, ha',
        boundary_snoc_read _ _, Relation.ReflTransGen.refl⟩⟩
    | @commit ht w k h hb caps msg hl _ =>
      have hws : WellShaped w (W (S.capI ht w msg)) := hW _
      have ha' := after_snoc ha (Ev.commit ht w (W (S.capI ht w msg)))
      simp only [VerifierProgram.after] at ha'
      refine ⟨⟨VerifierProgram.Reachable.commit _ hr ha hws, ha'⟩, fun _ => ⟨_, VerifierProgram.Reachable.commit _ hr ha hws, ha',
        boundary_snoc_commit _ _ _ _, Relation.ReflTransGen.refl⟩⟩
    | «open» hr' =>
      rename_i i ps k h hb caps msg rows
      have ha' := after_snoc ha (Ev.query rows)
      simp only [VerifierProgram.after] at ha'
      refine ⟨⟨VerifierProgram.Reachable.query hr ha hr', ha'⟩, fun hlt => ?_⟩
      obtain ⟨pb, h1, h2, h3, h4⟩ := hbd hlt
      exact ⟨pb, h1, h2, h3, h4.tail (OpenStep.mk hr')⟩

/-- **A node's state is reachable.** -/
theorem node_inv {L : Log} {j : ℕ} {I : S.NI} (h : S.IsNode L j I) : Inv (S.P I.x) I.st := by
  induction h with
  | seed x hr h0 hq hcap => exact ⟨VerifierProgram.Reachable.nil, after_nil _⟩
  | child hI hij hi hq hcap hs ih =>
    rename_i i j I qi ai a msg k hs' hb caps
    obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (S.wellShaped_wordOf L) ih _ hs
    have ha' := after_snoc ha (Ev.sample (S.chal a))
    simp only [VerifierProgram.after] at ha'
    exact ⟨VerifierProgram.Reachable.sample _ hr ha, ha'⟩

/-! ## Group bounds -/

theorem escD_le (K : KCert S R) {x : S.Stmt} {hb : List Ev} {pb : VerifierProgram Bool}
    (hr : (S.P x).Reachable hb) (hbd : Boundary hb) (ha : (S.P x).after hb = some pb)
    (hg : (∃ k, pb = .sample k) ∨ (∃ i ps k, pb = .query i ps k)) (hD : (K.cert x).D hb) :
    escR (K.cert x).D hb pb ≤ K.ε := by
  have h1 := (K.cert x).group hr hbd ha hg hD
  rw [← coe_escR] at h1
  exact ENNReal.coe_le_coe.mp (h1.trans (K.cert_ε x hb hr hbd hD))

theorem escB_le (K : KCert S R) {x : S.Stmt} {hb : List Ev} {pb : VerifierProgram Bool}
    (hr : (S.P x).Reachable hb) (hbd : Boundary hb) (ha : (S.P x).after hb = some pb)
    (hg : (∃ k, pb = .sample k) ∨ (∃ i ps k, pb = .query i ps k)) (hB : ¬ K.B x hb) :
    escR (fun h => ¬ K.B x h) hb pb ≤ K.εB := by
  have h1 := K.B_group hr hbd ha hg hB
  rw [← coe_escR] at h1
  exact ENNReal.coe_le_coe.mp h1

/-- An escape probability at a point where the group has ended inside the predicate is `0`. -/
theorem escR_end_zero {G : List Ev → Prop} {h : List Ev} {p : VerifierProgram Bool}
    (hg : ¬ ((∃ k, p = .sample k) ∨ (∃ i ps k, p = .query i ps k))) (hG : G h) : escR G h p = 0 := by
  classical
  cases p with
  | sample k => exact absurd (Or.inl ⟨k, rfl⟩) hg
  | query i ps k => exact absurd (Or.inr ⟨i, ps, k, rfl⟩) hg
  | ret b => cases b <;> simp [escR, hG]
  | fail => simp [escR]
  | read k => simp [escR, hG]
  | grind b k => simp [escR, hG]
  | commit ht w k => simp [escR, hG]

open Classical in
/-- **A group started at a reachable boundary** charges at most `ε + εB`. -/
theorem group_le (K : KCert S R) {x : S.Stmt} {hb : List Ev} {pb : VerifierProgram Bool}
    (hr : (S.P x).Reachable hb) (hbd : Boundary hb) (ha : (S.P x).after hb = some pb) :
    (if (K.cert x).D hb then escR (K.cert x).D hb pb else 0) +
      (if ¬ K.B x hb then escR (fun h => ¬ K.B x h) hb pb else 0) ≤ K.ε + K.εB := by
  by_cases hD : (K.cert x).D hb <;> by_cases hB : K.B x hb <;>
    simp only [hD, hB, ite_true, ite_false, not_true_eq_false, not_false_eq_true, zero_add, add_zero]
  all_goals by_cases hg : (∃ k, pb = .sample k) ∨ (∃ i ps k, pb = .query i ps k)
  · exact (escD_le K hr hbd ha hg hD).trans le_self_add
  · rw [escR_end_zero hg hD]; exact zero_le
  · exact add_le_add (escD_le K hr hbd ha hg hD) (escB_le K hr hbd ha hg hB)
  · rw [escR_end_zero hg hD, escR_end_zero (G := fun h => ¬ K.B x h) hg hB, zero_add]
    exact zero_le
  · exact zero_le
  · exact zero_le
  · exact (escB_le K hr hbd ha hg hB).trans le_add_self
  · rw [escR_end_zero (G := fun h => ¬ K.B x h) hg hB]; exact zero_le

theorem card_E_nnreal : (Fintype.card E : ℝ≥0) = 2 ^ 192 := by
  rw [BF64.card_ext3]; norm_num

open Classical in
/-- **The martingale**: a child's group term, summed over the answer, is the group's escape
at the challenge. -/
theorem sum_child (K : KCert S R) (x : S.Stmt) (k : E → VerifierProgram Bool) (hs hb : List Ev)
    (caps : List CapI) :
    ∑ a : Digest, gterm K (S.childNI x k hs hb caps a) =
      2 ^ 256 * ((if (K.cert x).D hb then escR (K.cert x).D hs (.sample k) else 0) +
        (if ¬ K.B x hb then escR (fun h => ¬ K.B x h) hs (.sample k) else 0)) := by
  set F : E → ℝ≥0 := fun c =>
    (if (K.cert x).D hb then escR (K.cert x).D (hs ++ [Ev.sample c]) (k c) else 0) +
      (if ¬ K.B x hb then escR (fun h => ¬ K.B x h) (hs ++ [Ev.sample c]) (k c) else 0) with hF
  have h1 : ∑ a : Digest, gterm K (S.childNI x k hs hb caps a) = ∑ a : Digest, F (S.chal a) :=
    Finset.sum_congr rfl fun a _ => rfl
  rw [h1, S.chal_sum F, escR_sample, escR_sample, card_E_nnreal]
  have h256 : (2 : ℝ≥0) ^ 256 = 2 ^ 64 * 2 ^ 192 := by norm_num
  have hinv : (2 : ℝ≥0) ^ 192 * ((2 : ℝ≥0) ^ 192)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [hF, h256]
  by_cases hD : (K.cert x).D hb <;> by_cases hB : K.B x hb <;>
    simp only [hD, hB, ite_true, ite_false, not_true_eq_false, not_false_eq_true, add_zero,
      zero_add, Finset.sum_const_zero, mul_zero, Finset.sum_add_distrib, mul_add] <;>
    simp only [mul_assoc] <;> simp only [← mul_assoc ((2 : ℝ≥0) ^ 192), hinv, one_mul]

/-! ## Terms -/

theorem contrib_le_gterm (K : KCert S R) (L : Log) (j : ℕ) (I : S.NI) :
    contrib K L j I ≤ gterm K I := by
  unfold contrib; split_ifs <;> simp

theorem term_of_node (K : KCert S R) {L : Log} {j : ℕ} {I : S.NI} (hb : ¬ Bad L)
    (h : S.IsNode L j I) : term K L j = contrib K L j I := by
  unfold term
  rw [dite_eq_left ⟨I, h⟩, S.isNode_unique hb (Exists.choose_spec ⟨I, h⟩) h]

theorem term_of_not_node (K : KCert S R) {L : Log} {j : ℕ} (h : ¬ ∃ I, S.IsNode L j I) :
    term K L j = 0 := by
  unfold term; rw [dite_eq_right h]

open Classical in
/-- The charge an old entry gives up when the fresh query `q` is its continuation. -/
noncomputable def tdrop (K : KCert S R) (L : Log) (q : ByteArray) (j : ℕ) : ℝ≥0 :=
  if ∃ I, S.IsNode L j I ∧ S.Cont I ∧ ∃ e, L[j]? = some e ∧ toQ e.2.toList = q then term K L j
  else 0

theorem tdrop_le (K : KCert S R) (L : Log) (q : ByteArray) (j : ℕ) : tdrop K L q j ≤ term K L j := by
  unfold tdrop; split_ifs <;> simp

/-- **An old entry's charge** after a fresh good answer, plus what it gave up, is its old charge. -/
theorem term_old (K : KCert S R) {L : Log} {q : ByteArray} {a : Digest}
    (hb : ¬ Bad (L ++ [(q, a)])) (hq : q ∉ L.map Prod.fst) {j : ℕ} (hj : j < L.length) :
    term K (L ++ [(q, a)]) j + tdrop K L q j = term K L j := by
  classical
  have hbL := not_bad_of_append hb
  by_cases hn : ∃ I, S.IsNode L j I
  · obtain ⟨I, hI⟩ := hn
    have hI' := (S.isNode_append hb hj I).mpr hI
    obtain ⟨e, he⟩ : ∃ e, L[j]? = some e := ⟨L[j], List.getElem?_eq_getElem hj⟩
    have hget : (L ++ [(q, a)])[j]? = some e := by rw [List.getElem?_append_left hj]; exact he
    have hmem : toQ e.2.toList ∈ (L ++ [(q, a)]).map Prod.fst ↔
        toQ e.2.toList ∈ L.map Prod.fst ∨ toQ e.2.toList = q := by simp
    rw [term_of_node K hb hI', term_of_node K hbL hI]
    unfold tdrop contrib
    simp only [hget, he, Option.some.injEq, exists_eq_left', hmem]
    by_cases hc : S.Cont I
    · by_cases heq : toQ e.2.toList = q
      · have hnm : toQ e.2.toList ∉ L.map Prod.fst := heq ▸ hq
        have hex : ∃ I', S.IsNode L j I' ∧ S.Cont I' ∧ toQ e.2.toList = q := ⟨I, hI, hc, heq⟩
        rw [ite_eq_left hex, term_of_node K hbL hI]
        unfold contrib
        simp only [he, Option.some.injEq, exists_eq_left']
        simp [hc, heq]
      · have hex : ¬ ∃ I', S.IsNode L j I' ∧ S.Cont I' ∧ toQ e.2.toList = q :=
          fun ⟨_, _, _, h⟩ => heq h
        rw [ite_eq_right hex]
        simp [hc, heq]
    · have hex : ¬ ∃ I', S.IsNode L j I' ∧ S.Cont I' ∧ toQ e.2.toList = q := by
        rintro ⟨I', hI'', hc', -⟩
        rw [S.isNode_unique hbL hI'' hI] at hc'
        exact hc hc'
      rw [ite_eq_right hex]
      simp [hc]
  · have hn' : ¬ ∃ I, S.IsNode (L ++ [(q, a)]) j I := fun ⟨I, hI⟩ =>
      hn ⟨I, (S.isNode_append hb hj I).mp hI⟩
    rw [term_of_not_node K hn', term_of_not_node K hn]
    unfold tdrop
    rw [ite_eq_right (fun ⟨I, hI, _⟩ => hn ⟨I, hI⟩)]
    simp

/-! ## The laws -/

theorem mu_empty (K : KCert S R) : μ K [] = 0 := by
  unfold μ; rw [ite_eq_right not_bad_nil]; simp [sumT]

theorem mu_lt_one {K : KCert S R} {L : Log} (h : μ K L < 1) : ¬ Bad L ∧ sumT K L < 1 := by
  unfold μ at h
  by_cases hb : Bad L
  · rw [ite_eq_left hb] at h; exact absurd h (lt_irrefl _)
  · rw [ite_eq_right hb] at h; exact ⟨hb, h⟩

/-- The sum over a log with one more good entry. -/
theorem sumT_good (K : KCert S R) {L : Log} {q : ByteArray} {a : Digest}
    (hb : ¬ Bad (L ++ [(q, a)])) (hq : q ∉ L.map Prod.fst) :
    sumT K (L ++ [(q, a)]) + ∑ j ∈ Finset.range L.length, tdrop K L q j =
      sumT K L + term K (L ++ [(q, a)]) L.length := by
  unfold sumT
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j hj => term_old K hb hq (Finset.mem_range.mp hj)

/-- **The `step` law.** -/
theorem mu_step (K : KCert S R) (L : Log) (q : ByteArray) (hl : L.length < logCap)
    (hμ : μ K L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, μ K (L ++ [(q, a)]) ≤ (μ K L + εFS K) * 2 ^ 256 := by
  classical
  obtain ⟨hbL, -⟩ := mu_lt_one hμ
  have hμL : μ K L = sumT K L := by unfold μ; rw [ite_eq_right hbL]
  rw [hμL]
  set D := ∑ j ∈ Finset.range L.length, tdrop K L q j with hDdef
  have hD : D ≤ sumT K L := Finset.sum_le_sum fun j _ => tdrop_le K L q j
  set X := sumT K L - D with hX
  have hXD : X + D = sumT K L := tsub_add_cancel_of_le hD
  have hgood : ∀ a, ¬ Bad (L ++ [(q, a)]) →
      sumT K (L ++ [(q, a)]) = X + term K (L ++ [(q, a)]) L.length := by
    intro a ha
    have h1 := sumT_good K ha hq
    rw [← hXD, add_right_comm] at h1
    exact add_right_cancel h1
  -- the bound from any upper bound `newF` of the new entry's charge
  suffices hsuff : ∀ newF : Digest → ℝ≥0,
      (∀ a, ¬ Bad (L ++ [(q, a)]) → term K (L ++ [(q, a)]) L.length ≤ newF a) →
      ∑ a, newF a ≤ 2 ^ 256 * (D + K.ε + K.εB) →
      ∑ a : Digest, μ K (L ++ [(q, a)]) ≤ (sumT K L + εFS K) * 2 ^ 256 by
    -- the cases of the fresh query
    by_cases hseed : ∃ x, S.SeedQ L q x
    · obtain ⟨x, hx⟩ := hseed
      refine hsuff (fun _ => gterm K (S.seedNI x)) (fun a ha => ?_) ?_
      · have hN := (S.isNode_new ha (S.seedNI x)).mpr (Or.inl ⟨x, hx, rfl⟩)
        rw [term_of_node K ha hN]; exact contrib_le_gterm K _ _ _
      · rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans ?_ (le_add_of_nonneg_left zero_le |>.trans_eq (add_assoc _ _ _).symm)
        exact group_le K (x := x) VerifierProgram.Reachable.nil trivial (after_nil _)
    · by_cases hchild : ∃ i I₀ msg k hs hb' caps, S.ChildQ L q i I₀ msg k hs hb' caps
      · obtain ⟨i, I₀, msg, k, hs, hb', caps, hC⟩ := hchild
        refine hsuff (fun a => gterm K (S.childNI I₀.x k hs hb' caps a)) (fun a ha => ?_) ?_
        · have hN := (S.isNode_new ha _).mpr
            (Or.inr ⟨i, I₀, msg, k, hs, hb', caps, hC, rfl⟩)
          rw [term_of_node K ha hN]; exact contrib_le_gterm K _ _ _
        · rw [sum_child]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          obtain ⟨hI, ⟨qi, ai, hi, hqeq⟩, hcap, hst⟩ := hC
          by_cases hm : msg = []
          · subst hm
            obtain ⟨ho, hhb, -⟩ := ((S.atS _).steps_nil_iff _ _ _).mp hst
            simp only at ho hhb
            subst hhb
            have hg : gterm K I₀ ≤ D := by
              have hiL : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
              have hq' : toQ (qi, ai).2.toList = q := by rw [hqeq]; simp
              have hcont : S.Cont I₀ := ⟨k, hs, ho⟩
              have ht : tdrop K L q i = gterm K I₀ := by
                unfold tdrop
                rw [ite_eq_left ⟨I₀, hI, hcont, (qi, ai), hi, hq'⟩, term_of_node K hbL hI]
                unfold contrib
                rw [ite_eq_right]
                rintro ⟨-, e, he, hm⟩
                rw [hi, Option.some.injEq] at he
                subst he
                exact hq (hq' ▸ hm)
              rw [← ht]
              exact Finset.single_le_sum (fun j _ => zero_le)
                (Finset.mem_range.mpr hiL)
            refine le_trans ?_ (le_add_of_nonneg_right zero_le)
            refine le_trans ?_ (le_add_of_nonneg_right zero_le)
            refine le_trans (le_of_eq ?_) hg
            unfold gterm
            rw [← escR_opens' _ ho, ← escR_opens' _ ho]
          · obtain ⟨-, hbd⟩ := (S.atS _).steps_inv (S.wellShaped_wordOf L) (node_inv hI) _ hst
            obtain ⟨pb, h1, h2, h3, h4⟩ := hbd (by
              simp only [List.length_nil]; exact List.length_pos_of_ne_nil hm)
            simp only at h1 h2 h3 h4
            rw [← escR_opens' _ h4, ← escR_opens' _ h4]
            refine (group_le K h1 h3 h2).trans ?_
            rw [add_assoc]; exact le_add_of_nonneg_left zero_le
      · refine hsuff (fun _ => 0) (fun a ha => ?_) (by simp)
        have hn : ¬ ∃ I, S.IsNode (L ++ [(q, a)]) L.length I := by
          rintro ⟨I, hI⟩
          rcases (S.isNode_new ha I).mp hI with ⟨x, hx, -⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, -⟩
          · exact hseed ⟨x, hx⟩
          · exact hchild ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
        rw [term_of_not_node K hn]
  intro newF h1 h2
  have hbad := bad_step_frac hbL hq hl
  have hpt : ∀ a, μ K (L ++ [(q, a)]) ≤
      (if Bad (L ++ [(q, a)]) then 1 else 0) + (X + newF a) := by
    intro a
    unfold μ
    split_ifs with ha
    · exact le_add_of_le_of_nonneg le_rfl (zero_le)
    · rw [zero_add, hgood a ha]; exact add_le_add le_rfl (h1 a ha)
  calc ∑ a : Digest, μ K (L ++ [(q, a)])
      ≤ ∑ a : Digest, ((if Bad (L ++ [(q, a)]) then 1 else 0) + (X + newF a)) :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = ((Finset.univ.filter fun a : Digest => Bad (L ++ [(q, a)])).card : ℝ≥0) +
          (2 ^ 256 * X + ∑ a, newF a) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, fintype_card_digest, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (badCount : ℝ≥0) + (2 ^ 256 * X + 2 ^ 256 * (D + K.ε + K.εB)) := by
        exact add_le_add (by exact_mod_cast hbad) (add_le_add le_rfl h2)
    _ = (sumT K L + εFS K) * 2 ^ 256 := by
        rw [← hXD]
        unfold εFS
        have h256 : (2 : ℝ≥0) ^ 256 ≠ 0 := by positivity
        field_simp
        ring

end Scheme

end Lvm.FS

end ScopeLvmPotential

section ScopeLvmCompileFinal
-- WP-5 (FS). New for lvm (BLUEPRINT §7.3): the `final` law of the compiled verifier's knowledge
-- state.


/-!
# The final law

On a log with potential below `1`, an accepting replay of the compiled verifier is an accepting
reachable history of `P x` whose Fiat–Shamir queries are nodes of the forest (each one the child
of the previous, the first the seed). Every node charges less than `1`, so:

* a group that started in doom ended in doom (the node where it ends charges `[¬D]`), and moves
  keep doom: doom at a boundary would reach the accepting end, which `Cert.final` refutes;
* a group that started not lucky ended not lucky, and moves keep that: the end is not lucky;
* groups with no challenge (openings right after a move) are covered by `ε, εB < 1`.

So `KCert.extract` applies to the replay's history, which is what `Ex` returns.

* **`trun_accept`**: the invariant of the replay, by induction on the program.
* **`final_law`**: `KState.final` for `μ` and `Ex K.ext`.
-/

namespace Lvm.FS

open LeanVM.Parameters RecursionFast
open LeanVM.Protocol.Compile hiding Proof  -- INT-1: WP-2's DSL also has a `Proof`; here it is `RecursionFast.Proof`
open scoped NNReal

namespace Scheme

variable {S : Scheme} {R : Digest → Wit → Prop}

/-! ## Facts about histories and steps -/

theorem commits_append (h l : List Ev) : commits (h ++ l) = commits h ++ commits l := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]

theorem not_boundary_snoc_sample (h : List Ev) (c : E) : ¬ Boundary (h ++ [Ev.sample c]) := by
  cases h with
  | nil => simp [Boundary]
  | cons a t =>
    unfold Boundary
    simp only [List.cons_append]
    rw [← List.cons_append, List.getLast?_concat]
    exact id

theorem not_boundary_snoc_query (h : List Ev) (rows : List (List K)) :
    ¬ Boundary (h ++ [Ev.query rows]) := by
  cases h with
  | nil => simp [Boundary]
  | cons a t =>
    unfold Boundary
    simp only [List.cons_append]
    rw [← List.cons_append, List.getLast?_concat]
    exact id

/-- Openings from a point that is no opening stay there. -/
theorem opens_of_not_query {p : VerifierProgram Bool} {h : List Ev}
    {y : VerifierProgram Bool × List Ev} (ho : Opens (p, h) y)
    (hp : ¬ ∃ i ps k, p = .query i ps k) : y = (p, h) := by
  rcases ho.cases_head with h1 | ⟨z, hz, -⟩
  · exact h1.symm
  · cases hz with
    | mk hr => exact absurd ⟨_, _, _, rfl⟩ hp

/-- Openings are deterministic. -/
theorem openStep_det {x y z : VerifierProgram Bool × List Ev} (h₁ : OpenStep x y)
    (h₂ : OpenStep x z) : y = z := by
  cases h₁ with
  | mk hr => cases h₂ with
    | mk hr' => rw [hr] at hr'; cases hr'; rfl

/-- A point reached by openings that is neither an opening nor a challenge is not a group
continuation. -/
theorem not_cont_of_opens {I : S.NI} {p : VerifierProgram Bool} {h : List Ev}
    (ho : Opens (I.st.p, I.st.h) (p, h)) (hq : ¬ ∃ i ps k, p = .query i ps k)
    (hs : ¬ ∃ k, p = .sample k) : ¬ S.Cont I := by
  rintro ⟨k, hs', ho'⟩
  have hru : Relator.RightUnique OpenStep := fun _ _ _ a b => openStep_det a b
  rcases Relation.ReflTransGen.total_of_right_unique hru ho ho' with h1 | h1
  · have := opens_of_not_query h1 hq
    simp only [Prod.mk.injEq] at this
    exact hs ⟨k, this.1.symm⟩
  · have := opens_of_not_query h1 (by rintro ⟨_, _, _, h⟩; cases h)
    simp only [Prod.mk.injEq] at this
    exact hs ⟨k, this.1⟩

/-- Reading appended bytes. -/
theorem steps_append_msg {W : CapI → Word} {x y : PS × Bytes} (h : S.Steps W x y) (m₂ : Bytes) :
    S.Steps W (x.1, x.2 ++ m₂) (y.1, y.2 ++ m₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxy hst ih =>
    refine ih.tail ?_
    cases hst with
    | read hl =>
      rename_i k h hb caps msg
      have h1 : (msg ++ m₂).take (S.rw (nReads h)) = msg.take (S.rw (nReads h)) := List.take_append_of_le_length hl
      have h2 : (msg ++ m₂).drop (S.rw (nReads h)) = msg.drop (S.rw (nReads h)) ++ m₂ :=
        List.drop_append_of_le_length hl
      have := Step.read (S := S) (W := W) (k := k) (h := h) (hb := hb) (caps := caps)
        (msg := msg ++ m₂) (by simp; (clear * - hl; omega))
      rw [h1, h2] at this
      exact this
    | commit hl hcapOk =>
      rename_i ht w k h hb caps msg
      have h1 : S.capI ht w (msg ++ m₂) = S.capI ht w msg := by
        unfold capI; rw [List.take_append_of_le_length hl]
      have h2 : (msg ++ m₂).drop (S.capBytes ht w) = msg.drop (S.capBytes ht w) ++ m₂ :=
        List.drop_append_of_le_length hl
      have := Step.commit (S := S) (W := W) (ht := ht) (w := w) (k := k) (h := h) (hb := hb)
        (caps := caps) (msg := msg ++ m₂) (by simp; (clear * - hl; omega)) hcapOk
      rw [h1, h2] at this
      exact this
    | «open» hr => exact Step.open hr

/-- The points where a group ends and no opening or challenge follows. -/
def IsEnd (p : VerifierProgram Bool) : Prop :=
  (∃ k, p = .read k) ∨ (∃ ht w k, p = .commit ht w k) ∨ p = .ret true

theorem isEnd_not_query {p : VerifierProgram Bool} (h : IsEnd p) : ¬ ∃ i ps k, p = .query i ps k := by
  rintro ⟨i, ps, k, rfl⟩
  rcases h with ⟨_, h⟩ | ⟨_, _, _, h⟩ | h <;> cases h

theorem isEnd_not_sample {p : VerifierProgram Bool} (h : IsEnd p) : ¬ ∃ k, p = .sample k := by
  rintro ⟨k, rfl⟩
  rcases h with ⟨_, h⟩ | ⟨_, _, _, h⟩ | h <;> cases h

open Classical in
theorem escR_isEnd (G : List Ev → Prop) (h : List Ev) {p : VerifierProgram Bool} (hp : IsEnd p) :
    escR G h p = if G h then 0 else 1 := by
  rcases hp with ⟨k, rfl⟩ | ⟨ht, w, k, rfl⟩ | rfl <;> simp [escR]

open Classical in
/-- **A group ends where it started**: on a log of total charge below `1`, at a point `s` read
from a node with no challenge left before a move or the verdict, doom at the group's start gives
doom at `s`, and no luck at the start gives no luck at `s`. -/
theorem group_end (K : KCert S R) {L : Log} (hb : ¬ Bad L) (hS : sumT K L < 1) {j : ℕ}
    {I : S.NI} (hN : S.IsNode L j I) {s : PS} {buf : Bytes}
    (hst : (S.atS I.x).Steps (S.wordOf L) (I.st, buf) (s, [])) (hp : IsEnd s.p) :
    ((K.cert I.x).D s.hb → (K.cert I.x).D s.h) ∧ (¬ K.B I.x s.hb → ¬ K.B I.x s.h) := by
  by_cases hm : buf = []
  · subst hm
    obtain ⟨ho, hhb, -⟩ := ((S.atS _).steps_nil_iff _ _ _).mp hst
    have hnc := S.not_cont_of_opens ho (isEnd_not_query hp) (isEnd_not_sample hp)
    have hj : j < L.length := by
      obtain ⟨e, he, -⟩ := S.isNode_size hN
      exact (List.getElem?_eq_some_iff.mp he).1
    have hlt : contrib K L j I < 1 := by
      rw [← term_of_node K hb hN]
      refine lt_of_le_of_lt ?_ hS
      exact Finset.single_le_sum (f := term K L) (fun _ _ => zero_le) (Finset.mem_range.mpr hj)
    unfold contrib at hlt
    rw [ite_eq_right (fun h => hnc h.1)] at hlt
    unfold gterm at hlt
    rw [escR_opens' _ ho, escR_opens' _ ho, escR_isEnd _ _ hp, escR_isEnd _ _ hp, ← hhb] at hlt
    constructor
    · intro hD
      by_contra hD'
      rw [ite_eq_left hD, ite_eq_right hD'] at hlt
      exact absurd (le_add_of_le_of_nonneg le_rfl zero_le) (not_le.mpr hlt)
    · intro hB hB'
      rw [ite_eq_left hB, ite_eq_right (show ¬ ¬ K.B I.x s.h from fun h => h hB')] at hlt
      exact absurd (le_add_of_nonneg_left zero_le) (not_le.mpr hlt)
  · obtain ⟨-, hbd⟩ := (S.atS _).steps_inv (S.wellShaped_wordOf L) (node_inv hN) _ hst
    obtain ⟨pb, h1, h2, h3, h4⟩ := hbd (by simp only [List.length_nil]; exact List.length_pos_of_ne_nil hm)
    by_cases hg : (∃ k, pb = .sample k) ∨ (∃ i ps k, pb = .query i ps k)
    · constructor
      · intro hD
        by_contra hD'
        have := escD_le K h1 h3 h2 hg hD
        rw [escR_opens' _ h4, escR_isEnd _ _ hp, ite_eq_right hD'] at this
        exact absurd K.ε_lt_one (not_lt.mpr this)
      · intro hB hB'
        have := escB_le K h1 h3 h2 hg hB
        rw [escR_opens' _ h4, escR_isEnd _ _ hp, ite_eq_right (show ¬ ¬ K.B I.x s.h from fun h => h hB')] at this
        exact absurd K.εB_lt_one (not_lt.mpr this)
    · have hq : ¬ ∃ i ps k, pb = .query i ps k := fun h => hg (Or.inr h)
      have := opens_of_not_query h4 hq
      simp only [Prod.mk.injEq] at this
      rw [← this.2]
      exact ⟨id, id⟩

/-! ## The replay's invariant -/

/-- The verifier's commitments are the history's, with the log's words. -/
def Align (L : Log) (caps : List CapI) (h : List Ev) : Prop :=
  commits h = caps.map fun ci => (ci.ht, ci.wd, S.wordOf L ci)

open Classical in
/-- **The replay's invariant**, by induction on the program. -/
theorem trun_accept (K : KCert S R) (hCap : S.CapCommitOK) {L : Log} (hb : ¬ Bad L) (hS : sumT K L < 1) (x : S.Stmt) :
    ∀ (p : VerifierProgram Bool) (st : Digest) (buf : Bytes) (caps : List CapI) (body : Bytes)
      (h hbc : List Ev) (j : ℕ) (I : S.NI) (hf : List Ev),
      S.IsNode L j I → I.x = x → (∃ e, L[j]? = some e ∧ e.2 = st) →
      (S.atS x).Steps (S.wordOf L) (I.st, buf) (⟨p, h, hbc, caps⟩, []) →
      (∀ h', h' <+: h → Boundary h' → (K.cert x).D h' → (K.cert x).D hbc) →
      ¬ K.B x hbc → (∀ h', h' <+: h → Boundary h' → ¬ K.B x h') → S.Align L caps h →
      (S.atS x).trun L p st buf caps body h = some (true, hf) →
      (S.P x).Reachable hf ∧ (S.P x).after hf = some (.ret true) ∧ ¬ K.B x hf ∧
        (∀ h', h' <+: hf → Boundary h' → ¬ K.B x h') ∧
        ∀ h', h' <+: hf → Boundary h' → ¬ (K.cert x).D h' := by
  intro p
  induction p with
  | ret b =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hrun
    simp only [trun, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨hb1, rfl⟩ := hrun
    have hbt : b = true := by cases b <;> simp_all
    subst hbt
    subst hx
    obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (S.wellShaped_wordOf L) (node_inv hN) _ hsteps
    obtain ⟨hgD, hgB⟩ := S.group_end K hb hS hN hsteps (Or.inr (Or.inr rfl))
    have hfin : ¬ (K.cert I.x).D h := (K.cert I.x).final hr ha
    exact ⟨hr, ha, hgB hB, hB', fun h' hp' hbd' hD' => hfin (hgD (hD h' hp' hbd' hD'))⟩
  | fail =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hrun
    simp [trun] at hrun
  | grind bits k _ =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hrun
    simp [trun] at hrun
  | read k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hrun
    simp only [trun, atS_capBytes, atS_capI, atS_wordOf, atS_openAll, atS_chal, atS_decE] at hrun
    by_cases hl : body.length < ((S.atS x).rw (nReads h))
    · rw [ite_eq_left hl] at hrun; simp at hrun
    · rw [ite_eq_right hl] at hrun
      subst hx
      obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (S.wellShaped_wordOf L) (node_inv hN) _ hsteps
      obtain ⟨hgD, hgB⟩ := S.group_end K hb hS hN hsteps (Or.inl ⟨k, rfl⟩)
      set y := S.decE (body.take ((S.atS I.x).rw (nReads h))) with hy
      have h24 : (body.take ((S.atS I.x).rw (nReads h))).length = (S.atS I.x).rw (nReads h) := by simp; (clear * - S h body hl; omega)
      have hBn : ¬ K.B I.x (h ++ [Ev.read y]) := K.B_read y hr ha (hgB hB)
      refine ih y st (buf ++ body.take ((S.atS I.x).rw (nReads h))) caps (body.drop ((S.atS I.x).rw (nReads h))) (h ++ [Ev.read y])
        (h ++ [Ev.read y]) j I hf hN rfl hst ?_ ?_ hBn ?_ ?_ hrun
      · have h1 := (S.atS _).steps_append_msg hsteps (body.take ((S.atS I.x).rw (nReads h)))
        simp only [List.nil_append] at h1
        refine h1.tail ?_
        have := Step.read (S := S.atS I.x) (W := S.wordOf L) (k := k) (h := h) (hb := hbc) (caps := caps)
          (msg := body.take ((S.atS I.x).rw (nReads h))) (by (clear * - S h body h24; omega))
        rwa [List.take_take, min_self, List.drop_eq_nil_of_le (by rw [h24])] at this
      · intro h' hp' hbd' hD'
        rcases List.prefix_concat_iff.mp hp' with rfl | hp''
        · exact hD'
        · exact (K.cert I.x).read y hr ha (hgD (hD h' hp'' hbd' hD'))
      · intro h' hp' hbd'
        rcases List.prefix_concat_iff.mp hp' with rfl | hp''
        · exact hBn
        · exact hB' h' hp'' hbd'
      · unfold Align at hal ⊢
        rw [commits_append, hal]; simp [commits]
  | sample k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hrun
    simp only [trun, atS_capBytes, atS_capI, atS_wordOf, atS_openAll, atS_chal, atS_decE] at hrun
    by_cases hcap : 32 + buf.length ≤ queryCap
    · rw [ite_eq_left hcap] at hrun
      cases hf' : L.find? (fun e => decide (e.1 = toQ (st.toList ++ buf))) with
      | none => rw [hf'] at hrun; simp at hrun
      | some e =>
        rw [hf', Option.bind_some] at hrun
        obtain ⟨hpe, j', hj', hLj', -⟩ := List.find?_eq_some_iff_getElem.mp hf'
        have he1 : e.1 = toQ (st.toList ++ buf) := by simpa using hpe
        have hgj' : L[j']? = some (toQ (st.toList ++ buf), e.2) := by
          rw [List.getElem?_eq_some_iff]; exact ⟨hj', by rw [hLj', ← he1]⟩
        obtain ⟨e₀, he₀, hst₀⟩ := hst
        have hjj : j < j' := by
          by_contra hle
          refine not_inWins_of_not_bad hb (i := j') (j := j) (by (clear * - hle; omega)) hgj' he₀ ?_
          refine ⟨by rw [size_toQ, List.length_append, Vector.length_toList]; exact hcap, 0, mem_refOffsets_zero _,
            by rw [size_toQ, List.length_append, Vector.length_toList]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - buf; omega)), ?_⟩
          unfold win
          rw [qb_toQ, List.drop_zero, dg_toList_append]
          exact hst₀
        have hN' : S.IsNode L j' (S.childNI I.x k h hbc caps e.2) :=
          IsNode.child hN hjj (by rw [he₀]) (by rw [hgj', ← hst₀]) hcap (by rw [hx]; exact hsteps)
        refine ih (S.chal e.2) e.2 [] caps body (h ++ [Ev.sample (S.chal e.2)]) hbc j'
          (S.childNI I.x k h hbc caps e.2) hf hN' hx ⟨_, hgj', rfl⟩ Relation.ReflTransGen.refl
          ?_ hB ?_ ?_ hrun
        · intro h' hp' hbd' hD'
          rcases List.prefix_concat_iff.mp hp' with rfl | hp''
          · exact absurd hbd' (not_boundary_snoc_sample _ _)
          · exact hD h' hp'' hbd' hD'
        · intro h' hp' hbd'
          rcases List.prefix_concat_iff.mp hp' with rfl | hp''
          · exact absurd hbd' (not_boundary_snoc_sample _ _)
          · exact hB' h' hp'' hbd'
        · unfold Align at hal ⊢
          rw [commits_append, hal]; simp [commits]
    · rw [ite_eq_right hcap] at hrun; simp at hrun
  | commit ht w k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hrun
    simp only [trun, atS_capBytes, atS_capI, atS_wordOf, atS_openAll, atS_chal, atS_decE] at hrun
    by_cases hl : body.length < S.capBytes ht w
    · simp only [hl, ↓reduceIte] at hrun; simp at hrun
    · simp only [hl, ↓reduceIte] at hrun
      subst hx
      obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (S.wellShaped_wordOf L) (node_inv hN) _ hsteps
      obtain ⟨hgD, hgB⟩ := S.group_end K hb hS hN hsteps (Or.inr (Or.inl ⟨ht, w, k, rfl⟩))
      set ci := S.capI ht w body with hci
      have hcb : (body.take (S.capBytes ht w)).length = S.capBytes ht w := by simp; (clear * - hl; omega)
      have hci' : S.capI ht w (body.take (S.capBytes ht w)) = ci := by
        rw [hci]; unfold capI; rw [List.take_take, min_self]
      have hws : WellShaped w (S.wordOf L ci) := S.wellShaped_wordOf L ci
      have hBn : ¬ K.B I.x (h ++ [Ev.commit ht w (S.wordOf L ci)]) := K.B_commit _ hr ha hws (hgB hB)
      refine ih st (buf ++ body.take (S.capBytes ht w)) (caps ++ [ci]) (body.drop (S.capBytes ht w))
        (h ++ [Ev.commit ht w (S.wordOf L ci)]) (h ++ [Ev.commit ht w (S.wordOf L ci)]) j I hf hN rfl
        hst ?_ ?_ hBn ?_ ?_ hrun
      · have h1 := (S.atS _).steps_append_msg hsteps (body.take (S.capBytes ht w))
        simp only [List.nil_append] at h1
        refine h1.tail ?_
        have := Step.commit (S := S.atS I.x) (W := S.wordOf L) (ht := ht) (w := w) (k := k) (h := h)
          (hb := hbc) (caps := caps) (msg := body.take (S.capBytes ht w))
          (by simp only [atS_capBytes]; (clear * - hcb; omega)) (hCap I.x h ht w k hr ha)
        simp only [atS_capBytes, atS_capI] at this
        rwa [hci', List.drop_eq_nil_of_le (by (clear * - hcb; omega))] at this
      · intro h' hp' hbd' hD'
        rcases List.prefix_concat_iff.mp hp' with rfl | hp''
        · exact hD'
        · exact (K.cert I.x).commit _ hr ha hws (hgD (hD h' hp'' hbd' hD'))
      · intro h' hp' hbd'
        rcases List.prefix_concat_iff.mp hp' with rfl | hp''
        · exact hBn
        · exact hB' h' hp'' hbd'
      · unfold Align at hal ⊢
        rw [commits_append, hal]; simp [commits, hci, capI]
  | query i ps k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hrun
    simp only [trun, atS_capBytes, atS_capI, atS_wordOf, atS_openAll, atS_chal, atS_decE] at hrun
    cases hci : caps[i]? with
    | none => rw [hci] at hrun; simp at hrun
    | some ci =>
      rw [hci] at hrun
      simp only at hrun
      cases ho : (S.openAll ci ps body).runLog L with
      | none => rw [ho] at hrun; simp at hrun
      | some r =>
        rw [ho, Option.bind_some] at hrun
        rcases r with _ | ⟨rows, rest⟩
        · simp at hrun
        · simp only at hrun
          have hrows := S.openAll_rows (nodup_snd_of_not_bad hb) (nodup_logical_of_not_bad hb) ci ps body rest rows ho
          have hans : answer h i ps = some rows := by
            unfold answer
            rw [hal, List.getElem?_map, hci, Option.map_some, Option.map_some, hrows]
          refine ih rows st buf caps rest (h ++ [Ev.query rows]) hbc j I hf hN hx hst ?_ ?_ hB ?_ ?_
            hrun
          · exact hsteps.tail (Step.open hans)
          · intro h' hp' hbd' hD'
            rcases List.prefix_concat_iff.mp hp' with rfl | hp''
            · exact absurd hbd' (not_boundary_snoc_query _ _)
            · exact hD h' hp'' hbd' hD'
          · intro h' hp' hbd'
            rcases List.prefix_concat_iff.mp hp' with rfl | hp''
            · exact absurd hbd' (not_boundary_snoc_query _ _)
            · exact hB' h' hp'' hbd'
          · unfold Align at hal ⊢
            rw [commits_append, hal]; simp [commits]

/-- **The final law.** -/
theorem final_law (K : KCert S R) (hCap : S.CapCommitOK) (L : Log) (c : Digest) (π : Proof) (hμ : μ K L < 1)
    (hacc : (S.V c π).runLog L = some true) : ∃ w, S.Ex K.ext c π L = some w ∧ R c w := by
  obtain ⟨hb, hS⟩ := mu_lt_one hμ
  rw [runLog_V] at hacc
  unfold Ex
  rcases hhdr : S.hdr π with _ | ⟨x, body⟩
  · rw [hhdr] at hacc; simp at hacc
  · rw [hhdr] at hacc
    simp only at hacc ⊢
    by_cases hpre : S.preOk c x
    · rw [ite_eq_left hpre] at hacc ⊢
      have hok : S.ok c x = true := by unfold preOk at hpre; simp at hpre; exact hpre.1
      have hcap : 32 + (S.enc x).length ≤ queryCap := by unfold preOk at hpre; simp at hpre; exact hpre.2
      cases h0 : L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rw [h0] at hacc; simp at hacc
      | some e₀ =>
        rw [h0, Option.bind_some] at hacc
        rw [Option.bind_some]
        cases h1 : L.find? (fun e => decide (e.1 = S.seedQ e₀.2 x)) with
        | none => rw [h1] at hacc; simp at hacc
        | some e₁ =>
          rw [h1, Option.bind_some] at hacc
          rw [Option.bind_some]
          cases hr : (S.atS x).trun L (S.P x) e₁.2 [] [] body [] with
          | none => rw [hr] at hacc; simp at hacc
          | some res =>
            rw [hr] at hacc
            obtain ⟨b, hf⟩ := res
            simp only [Option.map_some, Option.some.injEq] at hacc
            subst hacc
            simp only [Option.bind_some, ite_true, Option.some.injEq, exists_eq_left']
            -- the seed node
            obtain ⟨hp0, r, hrL, hLr, -⟩ := List.find?_eq_some_iff_getElem.mp h0
            obtain ⟨hp1, j₁, hj₁, hLj₁, -⟩ := List.find?_eq_some_iff_getElem.mp h1
            have he0 : e₀.1 = toQ S.q0 := by simpa using hp0
            have he1 : e₁.1 = S.seedQ e₀.2 x := by simpa using hp1
            have hgr : L[r]? = some (toQ S.q0, e₀.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hrL, by rw [hLr, ← he0]⟩
            have hgj : L[j₁]? = some (S.seedQ e₀.2 x, e₁.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hj₁, by rw [hLj₁, ← he1]⟩
            have hrj : r < j₁ := by
              by_contra hle
              refine not_inWins_of_not_bad hb (i := j₁) (j := r) (by (clear * - hle; omega)) hgj hgr ?_
              refine ⟨by rw [seedQ_size]; exact hcap, 0, mem_refOffsets_zero _, by rw [seedQ_size]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - S x; omega)), ?_⟩
              unfold win seedQ
              rw [qb_toQ, List.drop_zero, dg_toList_append]
            have hN : S.IsNode L j₁ (S.seedNI x) := IsNode.seed x hrj hgr hgj hcap
            obtain ⟨hr', ha', hB', hBp, hD'⟩ := S.trun_accept K hCap hb hS x (S.P x) e₁.2 [] [] body []
              [] j₁ (S.seedNI x) hf hN rfl ⟨_, hgj, rfl⟩ Relation.ReflTransGen.refl
              (fun h' hp' _ hD => by rw [List.prefix_nil.mp hp'] at hD; exact hD) (K.B_nil x)
              (fun h' hp' _ => by rw [List.prefix_nil.mp hp']; exact K.B_nil x)
              (by unfold Align; rfl) hr
            exact K.extract hok hr' ha' hB' hBp hD'
    · rw [ite_eq_right hpre] at hacc; simp at hacc

end Scheme

end Lvm.FS

end ScopeLvmCompileFinal

section ScopeLvmInvCert
-- New for lvm2 (J2C, J2′ at G0): a knowledge certificate from an invariant (J2C-DES §0, D3 "INV": no doom,
-- luck = "the invariant broke, or the extractor's luck"). J2C-DES's Lean probe,
-- as is.



-- (GOLF2 import pruning: dropped LvmSpecRulesCert: unused by this module.)

-- (GOLF2: 1 declarations that `certified` does not use moved verbatim to `LvmInvCertOff`, outside its import closure.)

set_option autoImplicit false
open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast VerifierProgram
open scoped NNReal ENNReal

namespace LeanVM.Protocol.Compile

/-- No doom. -/
def Cert.none (P : VerifierProgram Bool) : Cert P where
  D _ := False
  ε _ := 0
  read _ _ _ h := h
  grind _ _ h := h
  commit _ _ _ _ h := h
  group _ _ _ _ h := h.elim
  final _ _ h := h

namespace Spec
variable {P : VerifierProgram Bool} {Post : Bool → List Ev → Prop} {εmax L : ENNReal}

/-- `Spec.esc_le` for any postcondition, from the empty history. -/
theorem esc_le_inv (S : Spec P (fun h ↦ h = []) Post εmax L 0) :
    ∀ (q : VerifierProgram Bool) {l : List Ev}, P.Reachable l → P.after l = some q →
      esc (S.D []) l q ≤ S.V [] l
  | .ret true, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.retEnd (reach_nil_iff.2 hl) ha hD
  | .ret false, l, _, _ => by simp [esc]
  | .fail, l, _, _ => by simp [esc]
  | .read k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .grind b k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .commit ht w k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .sample k, l, hl, ha => by
    simp only [esc]
    calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, esc (S.D []) (l ++ [Ev.sample c]) (k c)
        ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, S.V [] (l ++ [Ev.sample c]) := by
          gcongr with c
          exact esc_le_inv S (k c) (.sample c hl ha) (by rw [after_snoc _ ha]; simp [after])
      _ ≤ S.V [] l := S.sample (reach_nil_iff.2 hl) ha
  | .query i ps k, l, hl, ha => by
    simp only [esc]
    split
    · rename_i rows hans
      exact (esc_le_inv S (k rows) (.query hl ha hans) (by rw [after_snoc _ ha]; simp [after])).trans
        (S.query (reach_nil_iff.2 hl) ha (by simpa using hans))
    · exact zero_le

/-- The invariant's group bound. -/
theorem inv_group (S : Spec P (fun h ↦ h = []) Post εmax L 0) (hL : L ≤ εmax)
    (hng : ∀ h, P.Reachable h → grindBits h = 0) {h : List Ev} {p : VerifierProgram Bool}
    (hr : P.Reachable h) (hb : Boundary h) (ha : P.after h = some p) (hD : S.D [] h) :
    esc (S.D []) h p ≤ εmax := by
  refine (esc_le_inv S p hr ha).trans ?_
  rcases eq_or_ne h [] with rfl | hne
  · exact (S.start_V [] rfl).trans hL
  · have := S.bound (reach_nil_iff.2 hr) hne ((endsMove_iff_boundary hne).2 hb) hD
    rwa [hng h hr, pow_zero, one_mul] at this

end Spec

/-- Two invariants: the escape of the conjunction is at most the sum. -/
theorem esc_and_le (D₁ D₂ : List Ev → Prop) : ∀ (p : VerifierProgram Bool) (h : List Ev),
    esc (fun h ↦ D₁ h ∧ D₂ h) h p ≤ esc D₁ h p + esc D₂ h p
  | .ret true, h => by
    simp only [esc]; split_ifs <;> simp_all
  | .ret false, h => by simp [esc]
  | .fail, h => by simp [esc]
  | .read k, h => by simp only [esc]; split_ifs <;> simp_all
  | .grind b k, h => by simp only [esc]; split_ifs <;> simp_all
  | .commit ht w k, h => by simp only [esc]; split_ifs <;> simp_all
  | .sample k, h => by
    simp only [esc]
    rw [← mul_add, ← Finset.sum_add_distrib]
    gcongr with c
    exact esc_and_le D₁ D₂ (k c) _
  | .query i ps k, h => by
    simp only [esc]
    split
    · exact esc_and_le D₁ D₂ _ _
    · simp

end LeanVM.Protocol.Compile

namespace Lvm.FS

/-- **A knowledge certificate from an invariant**: no doom; luck is "the invariant broke, or the
extractor's luck". -/
noncomputable def kcertOfInv {S : Scheme} {R : Digest → Wit → Prop} {εI εL : ℝ≥0} {L : ℝ≥0∞}
    {Ext : S.Stmt → List Ev → Prop}
    (SI : ∀ x, Spec (S.P x) (fun h ↦ h = []) (fun b h ↦ b = true → Ext x h) (εI : ℝ≥0∞) L 0)
    (hL : L ≤ εI) (hng : ∀ x h, (S.P x).Reachable h → grindBits h = 0)
    (BL : S.Stmt → List Ev → Prop) (BL_nil : ∀ x, ¬ BL x [])
    (BL_read : ∀ {x h k} (y : E), (S.P x).Reachable h → (S.P x).after h = some (.read k) →
      ¬ BL x h → ¬ BL x (h ++ [Ev.read y]))
    (BL_commit : ∀ {x h ht w k} (word : Word), (S.P x).Reachable h →
      (S.P x).after h = some (.commit ht w k) → WellShaped w word → ¬ BL x h →
      ¬ BL x (h ++ [Ev.commit ht w word]))
    (BL_group : ∀ {x h p}, (S.P x).Reachable h → Boundary h → (S.P x).after h = some p →
      ((∃ k, p = .sample k) ∨ (∃ i ps k, p = .query i ps k)) → ¬ BL x h →
      esc (fun h' => ¬ BL x h') h p ≤ εL)
    (hlt : εI + εL < 1)
    (ext : Digest → S.Stmt → List Ev → Wit)
    (extract : ∀ {c x h}, S.ok c x = true → (S.P x).Reachable h →
      (S.P x).after h = some (.ret true) → Ext x h → ¬ BL x h →
      (∀ h', h' <+: h → Boundary h' → ¬ BL x h') → R c (ext c x h)) : KCert S R where
  cert x := Cert.none _
  ε := 0
  cert_ε _ _ _ _ hD := hD.elim
  ε_lt_one := zero_lt_one
  B x h := ¬ (SI x).D [] h ∨ BL x h
  εB := εI + εL
  εB_lt_one := hlt
  B_nil x := by
    simp only [not_or, not_not]; exact ⟨(SI x).start_D [] rfl, BL_nil x⟩
  B_read {x h k} y hr ha hB := by
    simp only [not_or, not_not] at hB ⊢
    exact ⟨(SI x).read y (reach_nil_iff.2 hr) ha hB.1, BL_read y hr ha hB.2⟩
  B_commit {x h ht w k} word hr ha hw hB := by
    simp only [not_or, not_not] at hB ⊢
    exact ⟨(SI x).commit word (reach_nil_iff.2 hr) ha hw hB.1, BL_commit word hr ha hw hB.2⟩
  B_group {x h p} hr hb ha hp hB := by
    simp only [not_or, not_not] at hB ⊢
    refine (esc_and_le _ _ p h).trans ?_
    rw [ENNReal.coe_add]
    exact add_le_add ((SI x).inv_group hL (hng x) hr hb ha hB.1) (BL_group hr hb ha hp hB.2)
  ext := ext
  extract {c x h} hok hr ha hB hBp _ := by
    simp only [not_or, not_not] at hB
    exact extract hok hr ha ((SI x).post (reach_nil_iff.2 hr) ha hB.1 rfl) hB.2
      (fun h' hp hb ↦ fun hbl ↦ hBp h' hp hb (Or.inr hbl))

end Lvm.FS

end ScopeLvmInvCert
