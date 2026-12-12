import G3RReplay
import Lvm6AsmRing

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open Lvm6.Ring
open Lvm6.Node.T24 (placeRingOf)
open scoped ENNReal

/-- The parent ring phase with the second ring claim inserted after the indicated tree columns. -/
noncomputable def claimOfAt (n : ℕ) (sl : List SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) : StackClaim6 :=
  Ring.batch o.2 (placeRingOf n (ringOf (sl.getD 0 ⟨[], 0⟩) o.1.1.1 o.1.1.2)
    (ringOf (sl.getD 1 ⟨[], 0⟩) o.1.2.1 o.1.2.2) st)

noncomputable def ringBodyAt (n g : ℕ) (sl : List SliceClaim) (st : List StackClaim6) :
    VerifierProgram StackClaim6 :=
  VerifierProgram.sampleChallenges 33 >>= fun cs ↦
    VerifierProgram.require (powOK g (cs.headD 0)) >>= fun _ ↦ pure (claimOfAt n sl st (ringOut6 cs))

noncomputable def ringPhaseAt (n : ℕ) (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6) :
    VerifierProgram StackClaim6 :=
  VerifierProgram.require (ringOK sh sl) >>= fun _ ↦ e2Sep >>= fun _ ↦
    VerifierProgram.readScalar >>= fun _ ↦ ringBodyAt n sh.gRing sl st

private theorem mem_placeRingAt (n : ℕ) {rt rs : StackClaim6} {st : List StackClaim6} {x : StackClaim6}
    (hx : x ∈ placeRingOf n rt rs st) : x = rt ∨ x = rs ∨ x ∈ st := by
  simp only [placeRingOf, List.mem_append, List.mem_cons] at hx
  rcases hx with ((h | h | h) | h | h)
  · exact Or.inr (Or.inr (List.mem_of_mem_take h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (List.mem_of_mem_drop h))

private theorem placeRing_memAt (n : ℕ) {rt rs : StackClaim6} {st : List StackClaim6} {x : StackClaim6}
    (hx : x ∈ st) : x ∈ placeRingOf n rt rs st := by
  have e : st = st.take 1 ++ ((st.drop 1).take n ++ st.drop (n + 1)) := by
    rw [show st.drop (n + 1) = (st.drop 1).drop n by rw [List.drop_drop, Nat.add_comm], List.take_append_drop,
      List.take_append_drop]
  rw [e] at hx
  simp only [placeRingOf, List.mem_append, List.mem_cons] at hx ⊢
  tauto

private theorem rt_mem_placeRingAt (n : ℕ) (rt rs : StackClaim6) (st : List StackClaim6) :
    rt ∈ placeRingOf n rt rs st := by
  simp [placeRingOf]

private theorem rs_mem_placeRingAt (n : ℕ) (rt rs : StackClaim6) (st : List StackClaim6) :
    rs ∈ placeRingOf n rt rs st := by
  simp [placeRingOf]

private theorem length_placeRingAt (n : ℕ) (rt rs : StackClaim6) (st : List StackClaim6) :
    (placeRingOf n rt rs st).length = st.length + 2 := by
  simp only [placeRingOf, List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

private theorem card_badRingAt_le (n M : ℕ) (sl : List SliceClaim) (st : List StackClaim6) (hsl : sl.length ≤ 2)
    (hlen : ∀ c ∈ sl, c.pt.length = M) (q : Stack)
    (h : ¬ ((∀ c ∈ sl, c.Holds M q) ∧ ∀ c ∈ st, c.Holds M q)) :
    (univ.filter fun y : X6 × E2 ↦ (claimOfAt n sl st (outL y)).Holds M q).card ≤
      (st.length + 3) * (2 ^ 128) ^ 32 := by
  classical
  let s0 : SliceClaim := sl.getD 0 ⟨[], 0⟩
  let s1 : SliceClaim := sl.getD 1 ⟨[], 0⟩
  let D : X6 → List E2 := fun x ↦ (placeRingOf n (ringOf s0 (List.ofFn x.1.1) (List.ofFn x.1.2))
    (ringOf s1 (List.ofFn x.2.1) (List.ofFn x.2.2)) st).map fun c ↦ sdef M c q
  have hDlen : ∀ x, (D x).length = st.length + 2 := fun x ↦ by simp [D, length_placeRingAt]
  have hcard : (univ.filter fun y : X6 × E2 ↦ (claimOfAt n sl st (outL y)).Holds M q) =
      univ.filter fun y : X6 × E2 ↦ polyEvalF (D y.1) y.2 = 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, holds_iff_sdef, claimOfAt, outL,
      sdef_batch, D, s0, s1]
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
    · have hsl' : ¬ ∀ c ∈ sl, c.Holds M q := fun hs ↦ h ⟨hs, hst⟩
      push_neg at hsl'
      obtain ⟨c, hc, hnc⟩ := hsl'
      rcases mem_two hsl hc with e0 | e1
      · have hsub : (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0) ⊆ univ.filter fun x : X6 ↦
            sdef M (ringOf s0 (List.ofFn x.1.1) (List.ofFn x.1.2)) q = 0 := by
          intro x hx0
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 ⊢
          exact hx0 _ (List.mem_map_of_mem (rt_mem_placeRingAt n _ _ _))
        refine (Finset.card_le_card hsub).trans ?_
        rw [card_filter_fst (fun fg : (Fin 8 → E2) × (Fin 8 → E2) ↦
          sdef M (ringOf s0 (List.ofFn fg.1) (List.ofFn fg.2)) q = 0), hpair]
        have hb := card_ringOfBad_le M s0 (by rw [show s0 = c from e0.symm]; exact hlen c hc) q
          (by rw [show s0 = c from e0.symm]; exact hnc)
        calc _ ≤ 2 * (2 ^ 128) ^ 15 * (2 ^ 128) ^ 16 := Nat.mul_le_mul_right _ hb
          _ = 2 * (2 ^ 128) ^ 31 := by ring
      · have hsub : (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0) ⊆ univ.filter fun x : X6 ↦
            sdef M (ringOf s1 (List.ofFn x.2.1) (List.ofFn x.2.2)) q = 0 := by
          intro x hx0
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 ⊢
          exact hx0 _ (List.mem_map_of_mem (rs_mem_placeRingAt n _ _ _))
        refine (Finset.card_le_card hsub).trans ?_
        rw [card_filter_snd (fun fg : (Fin 8 → E2) × (Fin 8 → E2) ↦
          sdef M (ringOf s1 (List.ofFn fg.1) (List.ofFn fg.2)) q = 0), hpair]
        have hb := card_ringOfBad_le M s1 (by rw [show s1 = c from e1.symm]; exact hlen c hc) q
          (by rw [show s1 = c from e1.symm]; exact hnc)
        calc _ ≤ (2 ^ 128) ^ 16 * (2 * (2 ^ 128) ^ 15) := Nat.mul_le_mul_left _ hb
          _ = 2 * (2 ^ 128) ^ 31 := by ring
    · have : (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hall
        exact hst fun c hc ↦ (holds_iff_sdef M c q).mpr
          (hall _ (List.mem_map_of_mem (placeRing_memAt n hc)))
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

private theorem claimOfAt_mle (n M : ℕ) (sl : List SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) (hlen : ∀ c ∈ sl, c.pt.length = M)
    (h2 : sl.length = 2) (hst : ∀ c ∈ st, Claim.Mle M c) : Claim.Mle M (claimOfAt n sl st o) := by
  have h0 : sl.getD 0 ⟨[], 0⟩ ∈ sl := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have h1 : sl.getD 1 ⟨[], 0⟩ ∈ sl := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  refine mle_batch M _ _ fun c hc ↦ ?_
  rcases mem_placeRingAt n hc with rfl | rfl | hc'
  · exact ringOf_mle M _ (hlen _ h0) _ _
  · exact ringOf_mle M _ (hlen _ h1) _ _
  · exact hst c hc'

private theorem ringSpecAtDoom {β : Type} (n : ℕ) [Finite β] {C : List Ev → Set β} {L₀ : ℕ} (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ L₀) (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6)
    (hsl : sl.length ≤ 2) (hJ : st.length ≤ sh.J₀) (hL : L₀ ≤ sh.L₀)
    (hma : ∀ c ∈ st, Claim.Mle sh.M c) (stk : β → Stack) (R : β → Prop) :
    Nonempty (Spec (ringPhaseAt n sh sl st)
      (Doomed C fun q ↦ ((∀ c ∈ sl, c.Holds sh.M (stk q)) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧
        R q)
      (fun out h ↦ Claim.Mle sh.M out ∧ Doomed C (fun q ↦ out.Holds sh.M (stk q) ∧ R q) h)
      εI 0 0) := by
  classical
  let A : β → Prop := fun q ↦
    ((∀ c ∈ sl, c.Holds sh.M (stk q)) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q
  let A' : StackClaim6 → β → Prop := fun out q ↦ out.Holds sh.M (stk q) ∧ R q
  let e : ℝ≥0∞ := grpEpsE L₀ (st.length + 3) sh.gRing
  refine ⟨(Spec.require (c := ringOK sh sl) (Post := fun _ h ↦ Doomed C A h ∧ ringOK sh sl)
    fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦ ?_⟩
  by_cases hok : ringOK sh sl
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hok hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  obtain ⟨hadm, hg, hlen, hsl2⟩ := hok
  have hmle : ∀ o, Claim.Mle sh.M (claimOfAt n sl st o) := fun o ↦
    claimOfAt_mle n sh.M sl st o hlen hsl2 hma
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
  have hnm : NoMoves (ringBodyAt n sh.gRing sl st) :=
    (noMoves_sampleN 33).bind fun l ↦ (hreq _).bind fun _ ↦ NoMoves.ret _
  have hesc : ∀ h₀, Doomed C A h₀ → VerifierProgram.escRet
      (fun o h ↦ Claim.Mle sh.M o ∧ Doomed C (A' o) h) h₀ [] (ringBodyAt n sh.gRing sl st) ≤ e := by
    intro h₀ hpre
    have hfin : (C h₀).Finite := Set.toFinite _
    rw [escRet_doomed_stableP hst (Claim.Mle sh.M) A' h₀ _ [] rfl]
    unfold VerifierProgram.escRet
    rw [show ringBodyAt n sh.gRing sl st = (VerifierProgram.sampleChallenges 33).bind
        (fun cs ↦ (VerifierProgram.require (powOK sh.gRing (cs.headD 0))).bind fun _ ↦
          VerifierProgram.ret (claimOfAt n sl st (ringOut6 cs))) from rfl, retExp_bind]
    let G : List E → ℝ≥0∞ := fun l ↦ if powOK sh.gRing (l.headD 0) then
      (if Doomed C (A' (claimOfAt n sl st (ringOut6 l))) h₀ then 0 else 1) else 0
    have hin : (fun (l : List E) (h : List Ev) ↦ VerifierProgram.retExp (fun o (_ : List Ev) ↦
        @ite _ (Claim.Mle sh.M o ∧ Doomed C (A' o) h₀) (Classical.propDecidable _) (0 : ℝ≥0∞) 1)
          h []
          ((VerifierProgram.require (powOK sh.gRing (l.headD 0))).bind fun _ ↦
            VerifierProgram.ret (claimOfAt n sl st (ringOut6 l)))) = fun l _ ↦ G l := by
      funext l h
      simp only [G, VerifierProgram.require]
      split_ifs <;> simp_all [VerifierProgram.bind, VerifierProgram.retExp]
    beta_reduce
    rw [hin, retExp_sampleN]
    have hcover : ∀ f : Fin 33 → E, G (List.ofFn f) ≤ ∑ q ∈ hfin.toFinset,
        (if powOK sh.gRing (f 0) ∧ A' (claimOfAt n sl st (outL (outOf33 f))) q then 1 else 0 :
          ℝ≥0∞) := by
      intro f
      have hhead : (List.ofFn f).headD 0 = f 0 := by simp [List.ofFn_succ]
      simp only [G, hhead, ringOut6_ofFn]
      split_ifs with hp hd
      · exact zero_le
      · simp only [Doomed, not_forall, not_not, exists_prop] at hd
        obtain ⟨q, hq, hA⟩ := hd
        refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦ (if powOK sh.gRing (f 0) ∧
          A' (claimOfAt n sl st (outL (outOf33 f))) q then 1 else 0 : ℝ≥0∞)) (fun _ _ ↦ zero_le)
            (hfin.mem_toFinset.2 hq))
        rw [if_pos ⟨hp, hA⟩]
      · exact zero_le
    have hone : ∀ q ∈ C h₀, (univ.filter fun f : Fin 33 → E ↦ powOK sh.gRing (f 0) ∧
        A' (claimOfAt n sl st (outL (outOf33 f))) q).card ≤
          2 ^ (64 - sh.gRing) * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) := by
      intro q hq
      refine (card_powOK_outOf33_le hg (fun y ↦ A' (claimOfAt n sl st (outL y)) q)).trans
        (Nat.mul_le_mul_left _ ?_)
      by_cases hR : R q
      · refine (Finset.card_le_card fun y hy ↦ ?_).trans
          (card_badRingAt_le n sh.M sl st hsl hlen (stk q) fun hsc ↦ hpre q hq ⟨hsc, hR⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A'] at hy ⊢
        exact hy.1
      · have : (univ.filter fun y : X6 × E2 ↦ A' (claimOfAt n sl st (outL y)) q) = ∅ := by
          ext y; simp [A', hR]
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ f : Fin 33 → E, G (List.ofFn f)
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ f : Fin 33 → E, ∑ q ∈ hfin.toFinset,
            (if powOK sh.gRing (f 0) ∧ A' (claimOfAt n sl st (outL (outOf33 f))) q
              then 1 else 0 : ℝ≥0∞) := by
          gcongr with f; exact hcover f
      _ = (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ q ∈ hfin.toFinset,
            ((univ.filter fun f : Fin 33 → E ↦ powOK sh.gRing (f 0) ∧
              A' (claimOfAt n sl st (outL (outOf33 f))) q).card : ℝ≥0∞) := by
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

theorem ringSpecAt (n : ℕ) : Stmt.ringSpec6 (ringPhaseAt n) := by
  intro sh sl st hsl hJ hma C G hG hfin
  have hma' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc ↦ (multiaffine_iff_mle sh.M c).mp (hma c hc)
  obtain ⟨S⟩ := listSpec_of (L₀ := sh.L₀) (Q := Claim.Mle sh.M)
    (Pre' := fun q ↦ (∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q)
    (Post' := fun (out : StackClaim6) q ↦ out.Holds sh.M q) (fun {β} _ C' hst hcard stk ↦
    ringSpecAtDoom n hst hcard sh sl st hsl (by omega) le_rfl hma' stk (fun _ ↦ True)) C G hG hfin
  exact ⟨S.mono (fun _ h ↦ h) (fun out _ h ↦ ⟨(multiaffine_iff_mle sh.M out).mpr h.1, h.2⟩)
    le_rfl le_rfl le_rfl⟩

theorem ringPhaseAt_parent : ringPhaseAt 13 = ringPhase6 := rfl

theorem ringPhaseAt_tape : ringPhaseAt 12 = V.T24N.ringPhase24 := rfl

theorem ringSpec24 : Stmt.ringSpec6 V.T24N.ringPhase24 :=
  ringPhaseAt_tape ▸ ringSpecAt 12

end Lvm6
