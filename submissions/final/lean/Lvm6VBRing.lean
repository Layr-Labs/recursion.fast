-- T4' at shape B (`M = 22`, `rf6`: no ring-switch map, §6.5 is the batch group alone, one draw `λ₀`):
-- the Frobenius switch's claim at index 2 of the batch (`claimOfBH`), threshold `batchT`, at most `|st|` values of
-- `λ₀` per bad stack.
import Lvm6PhBRing

/-!
# `ringSpecBH` (`M = 22`, `rf6`: one draw)

* `placeFin`, `card_badBH_le`, `claimOfBH_mleV`.
* `grpET_le_of_card`, `escape_arith1T_le` (`≤ εIB`).
* `ringSpecBHv24`, **`ringSpecBH`**, **`ringSpecBHU`**.
* `ringOpsL` (for `ringPartB sh`), `ringPhaseB_follows`, `ringPhaseB_noCommit`.
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open Lvm6.Ring
open scoped ENNReal

/-! ## The count (one draw) -/

section CountB

/-- §6.5's order at shape B: the two commit claims, the Frobenius switch's claim, the rest. -/
def placeFin (fin : StackClaim6) (st : List StackClaim6) : List StackClaim6 :=
  st.take 2 ++ fin :: st.drop 2

theorem claimOfBH_eq (fin : StackClaim6) (st : List StackClaim6) (lam0 : E2) :
    ProgB.claimOfBH fin st lam0 = batch lam0 (placeFin fin st) :=
  rfl

theorem mem_placeFin {fin x : StackClaim6} {st : List StackClaim6} (hx : x ∈ placeFin fin st) :
    x = fin ∨ x ∈ st := by
  simp only [placeFin, List.mem_append, List.mem_cons] at hx
  rcases hx with h | h | h
  · exact Or.inr (List.mem_of_mem_take h)
  · exact Or.inl h
  · exact Or.inr (List.mem_of_mem_drop h)

theorem placeFin_mem {fin x : StackClaim6} {st : List StackClaim6} (hx : x ∈ st) : x ∈ placeFin fin st := by
  unfold placeFin
  rw [← List.take_append_drop 2 st] at hx
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem fin_mem_placeFin (fin : StackClaim6) (st : List StackClaim6) : fin ∈ placeFin fin st :=
  List.mem_append_right _ List.mem_cons_self

theorem length_placeFin (fin : StackClaim6) (st : List StackClaim6) :
    (placeFin fin st).length = st.length + 1 := by
  unfold placeFin
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

variable (M : ℕ)

/-- **The count behind `ringSpecBH`**: for a stack on which the switch's claim or a stack claim is false, at most
`|st|` values of `λ₀` make the batched claim true (a batch of `|st| + 1` defects is a nonzero polynomial of degree
at most `|st|` in `λ₀`). -/
theorem card_badBH_le (fin : StackClaim6) (st : List StackClaim6) (q : Stack)
    (h : ¬ (fin.Holds M q ∧ ∀ c ∈ st, c.Holds M q)) :
    (univ.filter fun lam : E2 ↦ (ProgB.claimOfBH fin st lam).Holds M q).card ≤ st.length := by
  classical
  let D : List E2 := (placeFin fin st).map fun c ↦ sdef M c q
  have hDlen : D.length = st.length + 1 := by simp [D, length_placeFin]
  have hcard : (univ.filter fun lam : E2 ↦ (ProgB.claimOfBH fin st lam).Holds M q) =
      univ.filter fun lam : E2 ↦ polyEvalF D lam = 0 := by
    ext lam
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, holds_iff_sdef, claimOfBH_eq, sdef_batch, D]
  have hex : ∃ d ∈ D, d ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact h ⟨(holds_iff_sdef M fin q).mpr (hall _ (List.mem_map_of_mem (fin_mem_placeFin fin st))),
      fun c hc ↦ (holds_iff_sdef M c q).mpr (hall _ (List.mem_map_of_mem (placeFin_mem hc)))⟩
  rw [hcard]
  have hle := card_polyEvalF_zero_le D hex
  rw [hDlen, Nat.add_sub_cancel] at hle
  exact hle

/-- **The batched claim's weight is multiaffine** when the switch's claim's and the stacked claims' weights are. -/
theorem claimOfBH_mleV (fin : StackClaim6) (st : List StackClaim6) (lam0 : E2)
    (hfin : Claim.Mle M fin) (hst : ∀ c ∈ st, Claim.Mle M c) :
    Claim.Mle M (ProgB.claimOfBH fin st lam0) := by
  rw [claimOfBH_eq]
  refine mle_batch M _ _ fun c hc ↦ ?_
  rcases mem_placeFin hc with rfl | hc'
  · exact hfin
  · exact hst c hc'

end CountB

/-- A threshold group's escape from a count of its bad values. -/
theorem grpET_le_of_card {T k n : ℕ} {P : (Fin (k + 1) → E2) → Prop}
    (h : ∀ [DecidablePred P], (univ.filter P).card ≤ n) :
    grpET T k P ≤ (T : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 64 * (n : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) ^ (k + 1) := by
  classical
  have h' : (univ.filter P).card ≤ n := h
  unfold grpET
  gcongr

/-- **The batch group's escape is at most `εIB = 2046·2^-139`**: `L·T·2^-64·n/2^128 = L·n·T·2^-192 ≤ εIB` when
`L·n ≤ c` and `admitsT c T`. -/
theorem escape_arith1T_le (L n T c : ℕ) (hc : L * n ≤ c) (h : Params17BS.admitsT c T = true) :
    (L : ℝ≥0∞) * ((T : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 64 * (n : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) ^ (0 + 1)) ≤
      Params17BS.εIB_enn := by
  have h128 : (((2 ^ 128 : ℕ) : ℝ≥0∞))⁻¹ = (2 : ℝ≥0∞)⁻¹ ^ 128 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  have e : (L : ℝ≥0∞) * ((T : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 64 * (n : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) ^ (0 + 1)) =
      ((L * n * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 := by
    rw [card_E2, zero_add, pow_one, div_eq_mul_inv, h128, show (192 : ℕ) = 64 + 128 from rfl, pow_add]
    push_cast
    ring
  have h2 := ENNReal.coe_le_coe.mpr (Params17BS.groupT_le_εI h)
  rw [e, ← Params17BS.εIB_coe]
  have h3 : ((L * n * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 ≤ ((c * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 := by
    gcongr
  refine h3.trans (le_of_eq_of_le ?_ h2)
  push_cast
  rfl

section DslB

variable {β : Type}

/-- **§6.5 in doom shape** (`rf6`: the batch group at threshold `batchT`, one draw `λ₀`, `st.length + 1 ≤ sh.J₀`
batched claims). -/
theorem ringSpecBHv24 [Finite β] {C : List Ev → Set β} {L₀ : ℕ} (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ L₀) (sh : Shape) (fin : StackClaim6) (st : List StackClaim6)
    (hJ : st.length + 1 ≤ sh.J₀) (hL : L₀ ≤ sh.L₀)
    (hfin : Claim.Mle sh.M fin) (hma : ∀ c ∈ st, Claim.Mle sh.M c) (stk : β → Stack) (R : β → Prop) :
    Nonempty (Spec (ProgB.ringPhaseB sh fin st)
      (Doomed C fun q ↦ (fin.Holds sh.M (stk q) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q)
      (fun (out : StackClaim6) h ↦ Claim.Mle sh.M out ∧
        Doomed C (fun q ↦ StackClaim6.Holds sh.M out (stk q) ∧ R q) h)
      Params17BS.εIB_enn 0 0) := by
  classical
  let A : β → Prop := fun q ↦ (fin.Holds sh.M (stk q) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q
  let P : β → (Fin (0 + 1) → E2) → Prop := fun q u ↦
    (ProgB.claimOfBH fin st (u 0)).Holds sh.M (stk q) ∧ R q
  let e : ℝ≥0∞ := (Params17BS.batchT : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 64 * (st.length : ℝ≥0∞) /
    (Fintype.card E2 : ℝ≥0∞) ^ (0 + 1)
  refine ⟨(Spec.require (c := ProgB.ringOKB sh) (Post := fun _ h ↦ Doomed C A h ∧ ProgB.ringOKB sh)
    fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦ ?_⟩
  by_cases hok : ProgB.ringOKB sh
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hok hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  obtain ⟨hadm, hT⟩ := hok
  have hmle : ∀ lam, Claim.Mle sh.M (ProgB.claimOfBH fin st lam) := fun lam ↦
    claimOfBH_mleV sh.M fin st lam hfin hma
  have heI : (L₀ : ℝ≥0∞) * e + 0 ≤ Params17BS.εIB_enn := by
    rw [add_zero]
    exact escape_arith1T_le L₀ st.length Params17BS.batchT ((sh.J₀ - 1) * sh.L₀)
      (by rw [mul_comm]; exact Nat.mul_le_mul (by omega) hL) hadm
  have hesc : ∀ q, ¬ A q →
      grpEscP (powOKT Params17BS.batchT) 0 (fun ys ↦ P q (Whir.gv ys)) ≤ e := by
    intro q hq
    refine (grpEscT_le hT 0 (P q)).trans (grpET_le_of_card ?_)
    intro _
    by_cases hR : R q
    · have hbad : ¬ (fin.Holds sh.M (stk q) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) := fun h ↦ hq ⟨h, hR⟩
      refine (Finset.card_le_card_of_injOn (fun u : Fin (0 + 1) → E2 ↦ u 0) (fun u hu ↦ ?_)
        (fun u _ u' _ he ↦ ?_)).trans (card_badBH_le sh.M fin st (stk q) hbad)
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
        exact hu.1
      · funext i
        rw [Fin.fin_one_eq_zero i]
        exact he
    · have hemp : (univ.filter (P q)) = ∅ := by
        ext u
        simp [P, hR]
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  refine ((doomGrp6P (powOKT Params17BS.batchT) (εmax := Params17BS.εIB_enn) (T₀ := 0) hst hcard (k := 0) A
      (fun ys q ↦ P q (Whir.gv ys)) e hesc Params17BS.εIB_lt_one heI).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl).bind' fun v ↦ ?_
  exact (Spec.ret (Post := fun (out : StackClaim6) h ↦ Claim.Mle sh.M out ∧
        Doomed C (fun q ↦ StackClaim6.Holds sh.M out (stk q) ∧ R q) h) (ProgB.claimOfBH fin st (v.getD 0 0))).mono
    (fun _ hp ↦ ⟨hmle _, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end DslB

open Classical in
private theorem listSpec_ofB {α : Type} {p : VerifierProgram α} {L₀ : ℕ} {Pre' : Stack → Prop}
    {Post' : α → Stack → Prop} {Q : α → Prop}
    (H : ∀ {β : Type} [Finite β] (C : List Ev → Set β), Stable C → (∀ hh, (C hh).ncard ≤ L₀) →
      ∀ (stk : β → Stack),
        Nonempty (Spec p (Doomed C (fun q ↦ Pre' (stk q) ∧ True))
          (fun out hist ↦ Q out ∧ Doomed C (fun q ↦ Post' out (stk q) ∧ True) hist) Params17BS.εIB_enn 0 0))
    (C : List Ev → Set Stack) (G : List Ev → Prop) (hG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀)
    (hfin : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ L₀) :
    Nonempty (Spec p (fun h ↦ G h ∧ Doomed C Pre' h) (fun out h ↦ Q out ∧ Doomed C (Post' out) h)
      Params17BS.εIB_enn 0 0) := by
  let C' : List Ev → Set Stack := fun h₀ ↦ {q | G h₀ ∧ q ∈ C h₀}
  have hsub (h₀ : List Ev) : C' h₀ ⊆ C h₀ := fun _ hq ↦ hq.2
  have hfin' : ∀ h₀, (C' h₀).Finite := fun h₀ ↦ by
    by_cases hg : G h₀
    · exact (hfin h₀ hg).1.subset (hsub h₀)
    · exact Set.finite_empty.subset fun q hq ↦ hg hq.1
  have hcard : ∀ h₀ (hh : List Ev), (Set.univ : Set ↥(C' h₀)).ncard ≤ L₀ := fun h₀ _ ↦ by
    rw [Set.ncard_univ, Nat.card_coe_set_eq]
    by_cases hg : G h₀
    · exact (Set.ncard_le_ncard (hsub h₀) (hfin h₀ hg).1).trans (hfin h₀ hg).2
    · rw [show C' h₀ = ∅ from Set.eq_empty_of_forall_notMem fun q hq ↦ hg hq.1]; simp
  let S : ∀ h₀ : List Ev, Spec p
      (Doomed (fun _ ↦ (Set.univ : Set ↥(C' h₀))) (fun q ↦ Pre' q.1 ∧ True))
      (fun out hist ↦ Q out ∧
        Doomed (fun _ ↦ (Set.univ : Set ↥(C' h₀))) (fun q ↦ Post' out q.1 ∧ True) hist) Params17BS.εIB_enn 0 0 :=
    fun h₀ ↦ (@H ↥(C' h₀) (hfin' h₀).to_subtype (fun _ ↦ Set.univ) (fun _ _ _ ↦ rfl) (hcard h₀)
      Subtype.val).some
  refine ⟨{
    D := fun h₀ l ↦ G h₀ ∧ (S h₀).D h₀ l
    V := fun h₀ l ↦ if G h₀ then (S h₀).V h₀ l else 1
    le_one := ?_, start_D := ?_, start_V := ?_, read := ?_, grind := ?_, commit := ?_,
    sample := ?_, query := ?_, moveEnd := ?_, retEnd := ?_, retDoom := ?_, post := ?_,
    bound := ?_ }⟩
  · intro h₀ l
    split_ifs
    · exact (S h₀).le_one h₀ l
    · exact le_rfl
  · intro h₀ hP; exact ⟨hP.1, (S h₀).start_D h₀ fun q _ hq ↦ hP.2 q.1 q.2.2 hq.1⟩
  · intro h₀ hP; simp only [if_pos hP.1]; exact (S h₀).start_V h₀ fun q _ hq ↦ hP.2 q.1 q.2.2 hq.1
  · intro h₀ l k x hl ha hD; exact ⟨hD.1, (S h₀).read x hl ha hD.2⟩
  · intro h₀ l b k hl ha hD; exact ⟨hD.1, (S h₀).grind hl ha hD.2⟩
  · intro h₀ l ht w k word hl ha hw hD; exact ⟨hD.1, (S h₀).commit word hl ha hw hD.2⟩
  · intro h₀ l k hl ha
    by_cases hg : G h₀
    · simp only [if_pos hg]; exact (S h₀).sample hl ha
    · simp only [if_neg hg]; rw [Finset.sum_const, Finset.card_univ, nsmul_one]
      exact le_of_eq (ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _))
  · intro h₀ l i ps k rows hl ha hans
    by_cases hg : G h₀
    · simp only [if_pos hg]; exact (S h₀).query hl ha hans
    · simp only [if_neg hg, le_refl]
  · intro h₀ l q hl ha hm hD
    by_cases hg : G h₀
    · simp only [if_pos hg]; exact (S h₀).moveEnd hl ha hm fun h ↦ hD ⟨hg, h⟩
    · simp only [if_neg hg, le_refl]
  · intro h₀ l a hl ha hD
    by_cases hg : G h₀
    · simp only [if_pos hg]; exact (S h₀).retEnd hl ha fun h ↦ hD ⟨hg, h⟩
    · simp only [if_neg hg, le_refl]
  · intro h₀ l a hl ha hD; simp only [if_pos hD.1]; exact (S h₀).retDoom hl ha hD.2
  · intro h₀ l a hl ha hD
    refine ⟨((S h₀).post hl ha hD.2).1, fun q hq hh ↦ ?_⟩
    rw [hG h₀ l hD.1] at hq
    exact ((S h₀).post hl ha hD.2).2 ⟨q, hD.1, hq⟩ (Set.mem_univ _) ⟨hh, trivial⟩
  · intro h₀ l hl hne hm hD; simp only [if_pos hD.1]; exact (S h₀).bound hl hne hm hD.2

/-- **T4' at shape B** (list form, `rf6`): §6.5 transfers doom from the Frobenius switch's claim and the stack
claims to the batched claim, which is multiaffine. -/
theorem ringSpecBH (sh : Shape) (fin : StackClaim6) (st : List StackClaim6)
    (hJ : st.length + 1 ≤ sh.J₀) (hfin : fin.Multiaffine sh.M)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hfinC : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Nonempty (Spec (ProgB.ringPhaseB sh fin st)
      (fun h ↦ G h ∧ Doomed C (fun q ↦ fin.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) h)
      (fun out h ↦ out.Multiaffine sh.M ∧ Doomed C (fun q ↦ out.Holds sh.M q) h) Params17BS.εIB_enn 0 0) := by
  have hfin' : Claim.Mle sh.M fin := (multiaffine_iff_mle sh.M fin).mp hfin
  have hma' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc ↦ (multiaffine_iff_mle sh.M c).mp (hma c hc)
  obtain ⟨S⟩ := listSpec_ofB (L₀ := sh.L₀) (Q := Claim.Mle sh.M)
    (Pre' := fun q ↦ fin.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)
    (Post' := fun (out : StackClaim6) q ↦ out.Holds sh.M q) (fun {β} _ C' hst hcard stk ↦
    ringSpecBHv24 hst hcard sh fin st hJ le_rfl hfin' hma' stk (fun _ ↦ True)) C G hG hfinC
  exact ⟨S.mono (fun _ h ↦ h) (fun out _ h ↦ ⟨(multiaffine_iff_mle sh.M out).mpr h.1, h.2⟩)
    le_rfl le_rfl le_rfl⟩

open Classical in
/-- **The batch phase at shape B without doom** (unconditional): on any stable history set `C` with at most
`L₀` members, the batched claim is multiaffine and every member satisfying it satisfies the switch's claim and the
stack claims. -/
noncomputable def ringSpecBHU (sh : Shape) (fin : StackClaim6) (st : List StackClaim6)
    (hJ : st.length + 1 ≤ sh.J₀) (hfin : fin.Multiaffine sh.M)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hC : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hcard : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Spec (ProgB.ringPhaseB sh fin st) G (fun out h ↦ out.Multiaffine sh.M ∧ ∀ q ∈ C h, out.Holds sh.M q →
      fin.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) Params17BS.εIB_enn 0 0 :=
  (ringSpecBH sh fin st hJ hfin hma
    (fun h ↦ {q | q ∈ C h ∧ ¬ (fin.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)}) G
    (fun h₀ l hg ↦ by simp only [hC h₀ l hg])
    (fun h hg ↦ by
      have hsub := Set.sep_subset (C h) fun q ↦
        ¬ (fin.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)
      exact ⟨(hcard h hg).1.subset hsub, (Set.ncard_le_ncard hsub (hcard h hg).1).trans (hcard h hg).2⟩)).some.mono
    (fun _ hg ↦ ⟨hg, fun _ hq ↦ hq.2⟩)
    (fun _ _ hp ↦ ⟨hp.1, fun q hq ho ↦ by_contra fun hn ↦ hp.2 q ⟨hq, hn⟩ ho⟩) le_rfl le_rfl le_rfl

/-- A threshold group follows a read and its draws. -/
theorem follows_grp6T (T k : ℕ) : Follows (grp6T T k) (.rd :: List.replicate (k + 1) .smp) := by
  refine ⟨rfl, fun _ ↦ ⟨rfl, fun c ↦ ?_⟩⟩
  show Follows (if powOKT T c then _ else _) _
  split
  · simpa using follows_drawN (f := fun cs ↦ VerifierProgram.ret (e2OfE c :: cs.map e2OfE))
      (o := []) (fun _ ↦ rfl) k
  · trivial

theorem ringOpsL (sh : Shape) (L : List V.Lev) : opsOf L (ringPartB sh) =
    [] ++ ((.rd :: List.replicate (0 + 1) .smp) ++ []) :=
  rfl

theorem ringPhaseB_follows (sh : Shape) (L : List V.Lev) (fin : StackClaim6) (st : List StackClaim6) :
    Follows (ProgB.ringPhaseB sh fin st) (opsOf L (ringPartB sh)) := by
  rw [ringOpsL]
  exact Follows.bind' (follows_require _) fun _ ↦ Follows.bind' (follows_grp6T _ 0) fun _ ↦ rfl

theorem ringPhaseB_noCommit (sh : Shape) (fin : StackClaim6) (st : List StackClaim6) :
    Stmt.noCommit (ProgB.ringPhaseB sh fin st) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits ((ringPhaseB_follows sh sh.levs fin st).noCommit fun ht w hm ↦ by
    rw [ringOpsL] at hm; simp at hm) hr

theorem retAll_require_bind {α : Type} {c : Prop} {inst : Decidable c} {f : Unit → VerifierProgram α} {Q : α → Prop}
    (h : c → RetAll Q (f ())) : RetAll Q (@VerifierProgram.require c inst >>= f) := by
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · rename_i hc
    exact h hc
  · trivial

end Lvm6
