-- New for H6 (shape B, helper L1e): T4' at shape B (twin of `ringSpec6_asm` for `ProgB.ringPhaseB`): one slice
-- set (the sponge's), its ring claim at index 1 of the batch (`claimOfB`: claim 0, the sponge ring claim, the rest),
-- the same 33 draws and grind; the count `(|st| + 3)·|E2|^32` per bad stack (one ring map instead of two), so the
-- escape computation of `ringSpec6v24` carries over verbatim.
import Lvm6AsmRing
import Lvm6VTwBProg

/-!
# `ringSpecB`

* `placeRingB`, `card_badB_le`, `claimOfB_mleV`.
* `ringSpecBv24` (season 1's doom shape), **`ringSpecB`** (list form: `G ∧ Doomed C (s.Holds ∧ ∀ c ∈ st, Holds)` ⇒
  multiaffine ∧ `Doomed C (out.Holds)`, `εI`, lead 0), **`ringSpecBU`** (the unconditional batching fact).
* `ringPhaseB_follows`, `ringPhaseB_noCommit`, (`MAOKB` is L3's `Lvm6VTwBMA`).
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open Lvm6.Ring
open scoped ENNReal

/-! ## The count -/

section CountB

/-- §6.5's order at shape B: claim 0, the sponge ring claim, the rest. -/
def placeRingB (rs : StackClaim6) (st : List StackClaim6) : List StackClaim6 := st.take 1 ++ rs :: st.drop 1

theorem claimOfB_eq (s : SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) :
    ProgB.claimOfB s st o = batch o.2 (placeRingB (ringOf s o.1.2.1 o.1.2.2) st) := rfl

theorem mem_placeRingB {rs x : StackClaim6} {st : List StackClaim6} (hx : x ∈ placeRingB rs st) :
    x = rs ∨ x ∈ st := by
  unfold placeRingB at hx
  rcases List.mem_append.mp hx with h | h
  · exact Or.inr (List.mem_of_mem_take h)
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_drop h)

theorem placeRingB_mem {rs x : StackClaim6} {st : List StackClaim6} (hx : x ∈ st) : x ∈ placeRingB rs st := by
  unfold placeRingB
  rw [← List.take_append_drop 1 st] at hx
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem rs_mem_placeRingB (rs : StackClaim6) (st : List StackClaim6) : rs ∈ placeRingB rs st :=
  List.mem_append_right _ List.mem_cons_self

theorem length_placeRingB (rs : StackClaim6) (st : List StackClaim6) :
    (placeRingB rs st).length = st.length + 1 := by
  unfold placeRingB
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

variable (M : ℕ)

/-- **The count behind `ringSpecB`**: for a stack whose slice or stack claims are false, at most
`(|st| + 3)·|E2|^32` challenge tuples make the batched claim true. -/
theorem card_badB_le (s : SliceClaim) (st : List StackClaim6) (hlen : s.pt.length = M) (q : Stack)
    (h : ¬ (s.Holds M q ∧ ∀ c ∈ st, c.Holds M q)) :
    (univ.filter fun y : X6 × E2 ↦ (ProgB.claimOfB s st (outL y)).Holds M q).card ≤
      (st.length + 3) * (2 ^ 128) ^ 32 := by
  classical
  let D : X6 → List E2 := fun x ↦ (placeRingB (ringOf s (List.ofFn x.2.1) (List.ofFn x.2.2)) st).map
    fun c ↦ sdef M c q
  have hDlen : ∀ x, (D x).length = st.length + 1 := fun x ↦ by simp [D, length_placeRingB]
  have hcard : (univ.filter fun y : X6 × E2 ↦ (ProgB.claimOfB s st (outL y)).Holds M q) =
      univ.filter fun y : X6 × E2 ↦ polyEvalF (D y.1) y.2 = 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, holds_iff_sdef, claimOfB_eq, outL,
      sdef_batch, D]
  rw [hcard, card_filter_prod_fst']
  have hE : Fintype.card E2 = 2 ^ 128 := card_E2
  have hx : ∀ x, (univ.filter fun lam ↦ polyEvalF (D x) lam = 0).card ≤
      (st.length + 1) + (if ∀ d ∈ D x, d = 0 then 2 ^ 128 else 0) := by
    intro x
    split_ifs with h0
    · exact (Finset.card_le_univ _).trans (by rw [hE]; omega)
    · have hex : ∃ d ∈ D x, d ≠ 0 := by
        by_contra hall; push_neg at hall; exact h0 hall
      have := card_polyEvalF_zero_le _ hex
      rw [hDlen] at this
      omega
  have hpair : Fintype.card ((Fin 8 → E2) × (Fin 8 → E2)) = (2 ^ 128) ^ 16 := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hE, ← pow_add]
  have hZ : (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0).card ≤ 2 * (2 ^ 128) ^ 31 := by
    by_cases hst : ∀ c ∈ st, c.Holds M q
    · have hnc : ¬ s.Holds M q := fun hs ↦ h ⟨hs, hst⟩
      have hsub : (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0) ⊆ univ.filter fun x : X6 ↦
          sdef M (ringOf s (List.ofFn x.2.1) (List.ofFn x.2.2)) q = 0 := by
        intro x hx0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 ⊢
        exact hx0 _ (List.mem_map_of_mem (rs_mem_placeRingB _ _))
      refine (Finset.card_le_card hsub).trans ?_
      rw [card_filter_snd (fun fg : (Fin 8 → E2) × (Fin 8 → E2) ↦
        sdef M (ringOf s (List.ofFn fg.1) (List.ofFn fg.2)) q = 0), hpair]
      have hb := card_ringOfBad_le M s hlen q hnc
      calc _ ≤ (2 ^ 128) ^ 16 * (2 * (2 ^ 128) ^ 15) := Nat.mul_le_mul_left _ hb
        _ = 2 * (2 ^ 128) ^ 31 := by ring
    · have : (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hall
        exact hst fun c hc ↦ (holds_iff_sdef M c q).mpr
          (hall _ (List.mem_map_of_mem (placeRingB_mem hc)))
      rw [this, Finset.card_empty]; exact Nat.zero_le _
  have huniv : Fintype.card X6 = (2 ^ 128) ^ 32 := by
    rw [Fintype.card_prod, hpair, ← pow_add]
  calc ∑ x, (univ.filter fun lam ↦ polyEvalF (D x) lam = 0).card
      ≤ ∑ x : X6, ((st.length + 1) + if ∀ d ∈ D x, d = 0 then 2 ^ 128 else 0) :=
        Finset.sum_le_sum fun x _ ↦ hx x
    _ = (2 ^ 128) ^ 32 * (st.length + 1) +
          (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0).card * 2 ^ 128 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, huniv, smul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ 128) ^ 32 * (st.length + 1) + 2 * (2 ^ 128) ^ 31 * 2 ^ 128 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hZ) _
    _ = (st.length + 3) * (2 ^ 128) ^ 32 := by ring

/-- **The batched claim's weight is multiaffine** when the stacked claims' weights are. -/
theorem claimOfB_mleV (s : SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) (hlen : s.pt.length = M)
    (hst : ∀ c ∈ st, Claim.Mle M c) : Claim.Mle M (ProgB.claimOfB s st o) := by
  rw [claimOfB_eq]
  refine mle_batch M _ _ fun c hc ↦ ?_
  rcases mem_placeRingB hc with rfl | hc'
  · exact ringOf_mle M _ hlen _ _
  · exact hst c hc'

end CountB

section DslB

variable {β : Type}

/-- **§6.5 in season 1's doom shape** (RS's `ringSpec6` for two maps): from doom of "the slice and
stack claims hold, and `R`" to doom of "the batched claim holds, and `R`", lead `0`, the group's
escape `L₀·2^-g·(|st| + 3)/2^128` charged at the nonce's boundary, at most `εI` by `ringOK`. The
returned claim is multiaffine when the stacked claims are (`claimOf6_mle`, W1 F-3): the conjunct
is carried through the escape computation, where the returned value is explicit. -/
theorem ringSpecBv24 [Finite β] {C : List Ev → Set β} {L₀ : ℕ} (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ L₀) (sh : Shape) (s : SliceClaim) (st : List StackClaim6)
    (hJ : st.length ≤ sh.J₀) (hL : L₀ ≤ sh.L₀)
    (hma : ∀ c ∈ st, Claim.Mle sh.M c) (stk : β → Stack) (R : β → Prop) :
    Nonempty (Spec (ProgB.ringPhaseB sh s st)
      (Doomed C fun q ↦ (s.Holds sh.M (stk q) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧
        R q)
      (fun out h ↦ Claim.Mle sh.M out ∧ Doomed C (fun q ↦ out.Holds sh.M (stk q) ∧ R q) h)
      εI 0 0) := by
  classical
  let A : β → Prop := fun q ↦
    (s.Holds sh.M (stk q) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q
  let A' : StackClaim6 → β → Prop := fun out q ↦ out.Holds sh.M (stk q) ∧ R q
  let e : ℝ≥0∞ := grpEpsE L₀ (st.length + 3) sh.gRing
  refine ⟨(Spec.require (c := ProgB.ringOKB sh s) (Post := fun _ h ↦ Doomed C A h ∧ ProgB.ringOKB sh s)
    fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦ ?_⟩
  by_cases hok : ProgB.ringOKB sh s
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hok hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  obtain ⟨hadm, hg, hlen⟩ := hok
  have hmle : ∀ o, Claim.Mle sh.M (ProgB.claimOfB s st o) := fun o ↦
    claimOfB_mleV sh.M s st o hlen hma
  have heI : e ≤ εI := by
    have h1 : e ≤ errG sh.gRing ((sh.J₀ + 3) * sh.L₀) := by
      show grpEpsE L₀ (st.length + 3) sh.gRing ≤ _
      rw [← errG_grpEpsE]
      unfold errG
      have hc : ((L₀ : ℕ) : ℝ≥0∞) * ((st.length + 3 : ℕ) : ℝ≥0∞) ≤
          (((sh.J₀ + 3) * sh.L₀ : ℕ) : ℝ≥0∞) := by
        rw [← Nat.cast_mul]
        exact_mod_cast (show L₀ * (st.length + 3) ≤ (sh.J₀ + 3) * sh.L₀ by
          rw [mul_comm]; exact Nat.mul_le_mul (by omega) hL)
      calc (L₀ : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ sh.gRing * (((st.length + 3 : ℕ) : ℝ≥0∞) *
            ((2 : ℝ≥0∞) ^ 128)⁻¹))
          = (2 : ℝ≥0∞)⁻¹ ^ sh.gRing * (((L₀ : ℕ) : ℝ≥0∞) * ((st.length + 3 : ℕ) : ℝ≥0∞) *
            ((2 : ℝ≥0∞) ^ 128)⁻¹) := by ring
        _ ≤ _ := by gcongr
    exact h1.trans ((errG_le_εI hadm).trans εI_coe.le)
  have he1 : e < 1 := lt_of_le_of_lt heI εI_lt_one
  have he : e + 0 ≤ εI := by rw [add_zero]; exact heI
  have hreq : ∀ P : Prop, ∀ [Decidable P], NoMoves (VerifierProgram.require P) := by
    intro P _
    unfold VerifierProgram.require
    split
    · exact NoMoves.ret ()
    · exact NoMoves.fail
  have hnm : NoMoves (ProgB.ringBodyB sh.gRing s st) :=
    (noMoves_sampleN 33).bind fun l ↦ (hreq _).bind fun _ ↦ NoMoves.ret _
  have hesc : ∀ h₀, Doomed C A h₀ → VerifierProgram.escRet
      (fun o h ↦ Claim.Mle sh.M o ∧ Doomed C (A' o) h) h₀ [] (ProgB.ringBodyB sh.gRing s st) ≤ e := by
    intro h₀ hpre
    have hfin : (C h₀).Finite := Set.toFinite _
    rw [escRet_doomed_stableP hst (Claim.Mle sh.M) A' h₀ _ [] rfl]
    unfold VerifierProgram.escRet
    rw [show ProgB.ringBodyB sh.gRing s st = (VerifierProgram.sampleChallenges 33).bind
        (fun cs ↦ (VerifierProgram.require (powOK sh.gRing (cs.headD 0))).bind fun _ ↦
          VerifierProgram.ret (ProgB.claimOfB s st (ringOut6 cs))) from rfl, retExp_bind]
    let G : List E → ℝ≥0∞ := fun l ↦ if powOK sh.gRing (l.headD 0) then
      (if Doomed C (A' (ProgB.claimOfB s st (ringOut6 l))) h₀ then 0 else 1) else 0
    have hin : (fun (l : List E) (h : List Ev) ↦ VerifierProgram.retExp (fun o (_ : List Ev) ↦
        @ite _ (Claim.Mle sh.M o ∧ Doomed C (A' o) h₀) (Classical.propDecidable _) (0 : ℝ≥0∞) 1)
          h []
          ((VerifierProgram.require (powOK sh.gRing (l.headD 0))).bind fun _ ↦
            VerifierProgram.ret (ProgB.claimOfB s st (ringOut6 l)))) = fun l _ ↦ G l := by
      funext l h
      simp only [G, VerifierProgram.require]
      split_ifs <;> simp_all [VerifierProgram.bind, VerifierProgram.retExp]
    beta_reduce
    rw [hin, retExp_sampleN]
    have hcover : ∀ f : Fin 33 → E, G (List.ofFn f) ≤ ∑ q ∈ hfin.toFinset,
        (if powOK sh.gRing (f 0) ∧ A' (ProgB.claimOfB s st (outL (outOf33 f))) q then 1 else 0 :
          ℝ≥0∞) := by
      intro f
      have hhead : (List.ofFn f).headD 0 = f 0 := by simp [List.ofFn_succ]
      simp only [G, hhead, ringOut6_ofFn]
      split_ifs with hp hd
      · exact zero_le
      · simp only [Doomed, not_forall, not_not, exists_prop] at hd
        obtain ⟨q, hq, hA⟩ := hd
        refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦ (if powOK sh.gRing (f 0) ∧
          A' (ProgB.claimOfB s st (outL (outOf33 f))) q then 1 else 0 : ℝ≥0∞)) (fun _ _ ↦ zero_le)
            (hfin.mem_toFinset.2 hq))
        rw [if_pos ⟨hp, hA⟩]
      · exact zero_le
    have hone : ∀ q ∈ C h₀, (univ.filter fun f : Fin 33 → E ↦ powOK sh.gRing (f 0) ∧
        A' (ProgB.claimOfB s st (outL (outOf33 f))) q).card ≤
          2 ^ (64 - sh.gRing) * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) := by
      intro q hq
      refine (card_powOK_outOf33_le hg (fun y ↦ A' (ProgB.claimOfB s st (outL y)) q)).trans
        (Nat.mul_le_mul_left _ ?_)
      by_cases hR : R q
      · refine (Finset.card_le_card fun y hy ↦ ?_).trans
          (card_badB_le sh.M s st hlen (stk q) fun hsc ↦ hpre q hq ⟨hsc, hR⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A'] at hy ⊢
        exact hy.1
      · have : (univ.filter fun y : X6 × E2 ↦ A' (ProgB.claimOfB s st (outL y)) q) = ∅ := by
          ext y; simp [A', hR]
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ f : Fin 33 → E, G (List.ofFn f)
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ f : Fin 33 → E, ∑ q ∈ hfin.toFinset,
            (if powOK sh.gRing (f 0) ∧ A' (ProgB.claimOfB s st (outL (outOf33 f))) q
              then 1 else 0 : ℝ≥0∞) := by
          gcongr with f; exact hcover f
      _ = (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ q ∈ hfin.toFinset,
            ((univ.filter fun f : Fin 33 → E ↦ powOK sh.gRing (f 0) ∧
              A' (ProgB.claimOfB s st (outL (outOf33 f))) q).card : ℝ≥0∞) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_boole]
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ _q ∈ hfin.toFinset,
            ((2 ^ (64 - sh.gRing) * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) : ℕ) :
              ℝ≥0∞) := by
          gcongr with q hq
          exact_mod_cast hone q (hfin.mem_toFinset.1 hq)
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ((L₀ : ℝ≥0∞) *
            ((2 ^ (64 - sh.gRing) * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) : ℕ) :
              ℝ≥0∞)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          rw [← Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast hcard h₀
      _ = e := escape_arith33 L₀ (st.length + 3) sh.gRing hg
  exact ((doomSep6 (εmax := εI) (T := 0) hst hcard A).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl).bind' fun _ ↦
    (doomRead hst A he).bind' fun _ ↦ Spec.ofNoMove hnm.noMove he1 hesc

end DslB

/-- **T4' at shape B** (list form): §6.5 with one slice set transfers doom from the slice and stack claims to the
batched claim, which is multiaffine. -/
theorem ringSpecB (sh : Shape) (s : SliceClaim) (st : List StackClaim6) (hJ : st.length ≤ sh.J₀)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hfin : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Nonempty (Spec (ProgB.ringPhaseB sh s st)
      (fun h ↦ G h ∧ Doomed C (fun q ↦ s.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) h)
      (fun out h ↦ out.Multiaffine sh.M ∧ Doomed C (fun q ↦ out.Holds sh.M q) h) εI 0 0) := by
  have hma' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc ↦ (multiaffine_iff_mle sh.M c).mp (hma c hc)
  obtain ⟨S⟩ := listSpec_of (L₀ := sh.L₀) (Q := Claim.Mle sh.M)
    (Pre' := fun q ↦ s.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)
    (Post' := fun (out : StackClaim6) q ↦ out.Holds sh.M q) (fun {β} _ C' hst hcard stk ↦
    ringSpecBv24 hst hcard sh s st hJ le_rfl hma' stk (fun _ ↦ True)) C G hG hfin
  exact ⟨S.mono (fun _ h ↦ h) (fun out _ h ↦ ⟨(multiaffine_iff_mle sh.M out).mpr h.1, h.2⟩)
    le_rfl le_rfl le_rfl⟩

open Classical in
/-- **The ring phase at shape B without doom** (twin of `ringSpecU`): on any stable history set `C` with at most
`L₀` members, the batched claim is multiaffine and every member satisfying it satisfies the slice and stack
claims. -/
noncomputable def ringSpecBU (sh : Shape) (s : SliceClaim) (st : List StackClaim6) (hJ : st.length ≤ sh.J₀)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hC : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hcard : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Spec (ProgB.ringPhaseB sh s st) G (fun out h ↦ out.Multiaffine sh.M ∧ ∀ q ∈ C h, out.Holds sh.M q →
      s.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) εI 0 0 :=
  (ringSpecB sh s st hJ hma
    (fun h ↦ {q | q ∈ C h ∧ ¬ (s.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)}) G
    (fun h₀ l hg ↦ by simp only [hC h₀ l hg])
    (fun h hg ↦ by
      have hsub := Set.sep_subset (C h) fun q ↦ ¬ (s.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)
      exact ⟨(hcard h hg).1.subset hsub, (Set.ncard_le_ncard hsub (hcard h hg).1).trans (hcard h hg).2⟩)).some.mono
    (fun _ hg ↦ ⟨hg, fun _ hq ↦ hq.2⟩)
    (fun _ _ hp ↦ ⟨hp.1, fun q hq ho ↦ by_contra fun hn ↦ hp.2 q ⟨hq, hn⟩ ho⟩) le_rfl le_rfl le_rfl

theorem ringOpsL (sh : Shape) (L : List V.Lev) : opsOf L sh.ringPart =
    [] ++ ([.smp] ++ ([.rd] ++ (List.replicate 33 .smp ++ ([] ++ [])))) := by
  simp only [opsOf, Shape.ringPart, V.Prims.walk, V.Prims.item, po_rep_draw]
  simp [PO, List.replicate_succ]

theorem ringPhaseB_follows (sh : Shape) (L : List V.Lev) (s : SliceClaim) (st : List StackClaim6) :
    Follows (ProgB.ringPhaseB sh s st) (opsOf L sh.ringPart) := by
  rw [ringOpsL]
  exact Follows.bind' (follows_require _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_sampleChallenges 33) fun _ ↦
      Follows.bind' (follows_require _) fun _ ↦ rfl

theorem ringPhaseB_noCommit (sh : Shape) (s : SliceClaim) (st : List StackClaim6) :
    Stmt.noCommit (ProgB.ringPhaseB sh s st) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits ((ringPhaseB_follows sh sh.levs s st).noCommit fun ht w hm ↦ by
    rw [ringOps] at hm; simp [List.mem_replicate] at hm) hr

theorem retAll_require_bind {α : Type} {c : Prop} {inst : Decidable c} {f : Unit → VerifierProgram α} {Q : α → Prop}
    (h : c → RetAll Q (f ())) : RetAll Q (@VerifierProgram.require c inst >>= f) := by
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · rename_i hc
    exact h hc
  · trivial

end Lvm6
