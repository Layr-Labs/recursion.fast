-- New for H6 (shape B, helper L1e); C12 (H+, task S3): T4' at shape B (twin of `ringSpec6_asm` for
-- `ProgB.ringPhaseB`): two slice sets (the sponge's at ring map 1, the lookup's pointer slices at ring map 0), a unit coefficient for each ring claim and affine coefficients for ordinary claims.
-- The OOD pin bounds the terminal charge by L+17 over the existing 33 draws.
import QuadraticStack
import QuadraticPin
import Lvm6NodeFinMA
import Lvm6VTwBProg

/-!
# `ringSpecBH`

* `placeRingBH`, `card_badBH_le`, `claimOfBH_mleV`.
* `ringSpecBHv24` (season 1's doom shape), **`ringSpecBH`** (list form:
  `G ∧ Doomed C ((s.Holds ∧ p.Holds) ∧ ∀ c ∈ st, Holds)` ⇒ multiaffine ∧ `Doomed C (out.Holds)`, `εI`, lead 0),
  **`ringSpecBHU`** (the unconditional batching fact).
* **`ringOf_ptr`**: the whole-stack ring claim of the pointer slices at `r_u ‖ bits(ptrBlk)` is refv's placed claim
  (`ringClaim 12 r_u s bits(ptrBlk)`: the selector coordinates are `0`/`1`, fixed by the Frobenius).
* `ringPhaseB_follows`, `ringPhaseB_noCommit`, (`MAOKB` is L3's `Lvm6VTwBF`).
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open Lvm6.Ring
open scoped ENNReal

/-! ## The count -/

section CountB

/-- The two-stage affine fiber bound for the nine-claim terminal combiner. The last
    scalar provides two 64-bit challenges to the quadratic claim groups. -/
theorem card_badBH_le (M : ℕ) (s p : SliceClaim) (st : List StackClaim6) (hst : st.length ≤ 17)
    (hs : s.pt.length = M) (hp : p.pt.length = M)
    (q : Stack) (h : ¬ ((s.Holds M q ∧ p.Holds M q) ∧ ∀ c ∈ st, c.Holds M q)) :
    (univ.filter fun y : X6 × E2 ↦ (ProgB.claimOfBH s p st (outL y)).Holds M q).card ≤
      (2 ^ 128) ^ 32 + if (st.headD 0).Holds M q then 17 * (2 ^ 128) ^ 32 else 0 :=
  QuadraticClaim.stack_bad M s p st hst hs hp q h

/-- The sum of the ring claims and affine-weighted ordinary claims is multiaffine. -/
theorem claimOfBH_mleV (M : ℕ) (s p : SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) (hs : s.pt.length = M)
    (hp : p.pt.length = M) (hma : ∀ c ∈ st, Claim.Mle M c) : Claim.Mle M (ProgB.claimOfBH s p st o) :=
  TerminalClaimCombiner.Deployed.rawClaim_mle M s p (QuadraticClaim.pack st o.2) o hs hp
    (QuadraticClaim.pack_mle M st o.2 hma)

end CountB

/-! ## The pointer ring claim is refv's placed claim -/

theorem idxSum_mul_right (cs : List E2) (G : ℕ → E2) (a : E2) :
    idxSum cs (fun k ↦ G k * a) = idxSum cs G * a := by
  rw [idxSum_eq_sum_range, idxSum_eq_sum_range, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

open Lvm6.PhBTab (hotM ptrBlk) in
/-- **The pointer ring claim is refv's** (`placed(PTR_BASE >> 12, 12, ring_weight(r_u, ·, …))`, target
`ring_target(s, f, g)`): the whole-stack ring claim of the slices at `r_u ‖ bits(ptrBlk)` has weight
`eq(bits(ptrBlk), X_{≥12})·ring_weight(r_u, X_{<12})` on a point of 23 coordinates, since the selector's coordinates are
`0`/`1` and the Frobenius fixes them. -/
theorem ringOf_ptr (ru : List E2) (hru : ru.length = hotM) (s : Fin 64 → E2) (f g X : List E2)
    (hX : X.length = 23) :
    (ringOf ⟨ru ++ selPtF ptrBlk 11, s⟩ f g).1 X = (ringClaim hotM ru (List.ofFn s) (selPtF ptrBlk 11) f g).1 X ∧
      (ringOf ⟨ru ++ selPtF ptrBlk 11, s⟩ f g).2 = (ringClaim hotM ru (List.ofFn s) (selPtF ptrBlk 11) f g).2 := by
  have hsel : ∀ k, (selPtF ptrBlk 11 : List E2).map (· ^ 2 ^ k) = selPtF ptrBlk 11 := fun k ↦ by
    simp only [selPtF, List.map_map, Function.comp_def]
    exact List.map_congr_left fun b _ ↦ by split_ifs <;> simp
  have hlen : (ru ++ selPtF ptrBlk 11 : List E2).length = 23 := by simp [hru, selPtF]
  have hmap : ∀ k, (ru.map (· ^ 2 ^ k)).length = (X.take hotM).length := fun k ↦ by
    simp [hru, hX, hotM]
  refine ⟨?_, rfl⟩
  simp only [ringOf, ringClaim, Lvm6.Ring.ringWeight, hlen, List.take_of_length_le (le_of_eq hX)]
  rw [Lvm6.Node.Fin.ringWeight_eq, Lvm6.Node.Fin.ringWeight_eq, zero_add, zero_add,
    show eqEvalF ([] : List E2) (X.drop 23) = 1 from rfl, one_mul, mul_comm (eqEvalF _ _), ← idxSum_mul_right]
  refine congrArg _ (funext fun k ↦ ?_)
  conv_lhs => rw [← List.take_append_drop hotM X]
  rw [List.map_append, hsel, List.zipWith_append (hmap k), List.prod_append, eqEvalF, ← List.prod_eq_foldl]

section DslB

variable {β : Type}

/-- **§6.5 in season 1's doom shape** (RS's `ringSpec6` for two maps): from doom of "the two slice claims and the
stack claims hold, and `R`" to doom of "the batched claim holds, and `R`", lead `0`, the group's escape
`(L₀+17)·2^-g/2^128` charged at the nonce's boundary, at most `εI` by `ringOKB`. The returned claim is
multiaffine when the stacked claims are (`claimOfBH_mleV`): the conjunct is carried through the escape computation,
where the returned value is explicit. -/
theorem ringSpecBHv24 [Finite β] {C : List Ev → Set β} {L₀ : ℕ} (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ L₀) (sh : Shape) (s p : SliceClaim) (st : List StackClaim6)
    (hJ : st.length ≤ sh.J₀) (hL : L₀ ≤ sh.L₀)
    (hma : ∀ c ∈ st, Claim.Mle sh.M c) (stk : β → Stack) (R : β → Prop)
    (hpin : ∀ h, {q | q ∈ C h ∧ (st.headD 0).Holds sh.M (stk q)}.Subsingleton) :
    Nonempty (Spec (ProgB.ringPhaseB sh s p st)
      (Doomed C fun q ↦ ((s.Holds sh.M (stk q) ∧ p.Holds sh.M (stk q)) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧
        R q)
      (fun out h ↦ Claim.Mle sh.M out ∧ Doomed C (fun q ↦ out.Holds sh.M (stk q) ∧ R q) h)
      εI 0 0) := by
  classical
  let A : β → Prop := fun q ↦
    ((s.Holds sh.M (stk q) ∧ p.Holds sh.M (stk q)) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q
  let A' : StackClaim6 → β → Prop := fun out q ↦ out.Holds sh.M (stk q) ∧ R q
  let e : ℝ≥0∞ := grpEpsE (L₀ + 17) 1 sh.gRing
  refine ⟨(Spec.require (c := ProgB.ringOKB sh [s, p]) (Post := fun _ h ↦ Doomed C A h ∧ ProgB.ringOKB sh [s, p])
    fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦ ?_⟩
  by_cases hok : ProgB.ringOKB sh [s, p]
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hok hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  obtain ⟨hadm, hg, hlen, _, hmax⟩ := hok
  have hs : s.pt.length = sh.M := hlen s (by simp)
  have hp : p.pt.length = sh.M := hlen p (by simp)
  have hmle : ∀ o, Claim.Mle sh.M (ProgB.claimOfBH s p st o) := fun o ↦
    claimOfBH_mleV sh.M s p st o hs hp hma
  have heI : e ≤ εI := by
    have heq : e = errG sh.gRing (L₀ + 17) := by
      simp only [e,grpEpsE,errG,Nat.cast_one,one_mul]
      ring
    rw [heq]
    apply (le_trans _ ((errG_le_εI hadm).trans εI_coe.le))
    unfold errG
    gcongr
  have he1 : e < 1 := lt_of_le_of_lt heI εI_lt_one
  have he : e + 0 ≤ εI := by rw [add_zero]; exact heI
  have hreq : ∀ P : Prop, ∀ [Decidable P], NoMoves (VerifierProgram.require P) := by
    intro P _
    unfold VerifierProgram.require
    split
    · exact NoMoves.ret ()
    · exact NoMoves.fail
  have hnm : NoMoves (ProgB.ringBodyB sh.gRing s p st) :=
    (noMoves_sampleN 33).bind fun l ↦ (hreq _).bind fun _ ↦ NoMoves.ret _
  have hesc : ∀ h₀, Doomed C A h₀ → VerifierProgram.escRet
      (fun o h ↦ Claim.Mle sh.M o ∧ Doomed C (A' o) h) h₀ [] (ProgB.ringBodyB sh.gRing s p st) ≤ e := by
    intro h₀ hpre
    have hfin : (C h₀).Finite := Set.toFinite _
    rw [escRet_doomed_stableP hst (Claim.Mle sh.M) A' h₀ _ [] rfl]
    unfold VerifierProgram.escRet
    rw [show ProgB.ringBodyB sh.gRing s p st = (VerifierProgram.sampleChallenges 33).bind
        (fun cs ↦ (VerifierProgram.require (powOK sh.gRing (cs.headD 0))).bind fun _ ↦
          VerifierProgram.ret (ProgB.claimOfBH s p st (ringOut6 cs))) from rfl, retExp_bind]
    let G : List E → ℝ≥0∞ := fun l ↦ if powOK sh.gRing (l.headD 0) then
      (if Doomed C (A' (ProgB.claimOfBH s p st (ringOut6 l))) h₀ then 0 else 1) else 0
    have hin : (fun (l : List E) (h : List Ev) ↦ VerifierProgram.retExp (fun o (_ : List Ev) ↦
        @ite _ (Claim.Mle sh.M o ∧ Doomed C (A' o) h₀) (Classical.propDecidable _) (0 : ℝ≥0∞) 1)
          h []
          ((VerifierProgram.require (powOK sh.gRing (l.headD 0))).bind fun _ ↦
            VerifierProgram.ret (ProgB.claimOfBH s p st (ringOut6 l)))) = fun l _ ↦ G l := by
      funext l h
      simp only [G, VerifierProgram.require]
      split_ifs <;> simp_all [VerifierProgram.bind, VerifierProgram.retExp]
    beta_reduce
    rw [hin, retExp_sampleN]
    have hcover : ∀ f : Fin 33 → E, G (List.ofFn f) ≤ ∑ q ∈ hfin.toFinset,
        (if powOK sh.gRing (f 0) ∧ A' (ProgB.claimOfBH s p st (outL (outOf33 f))) q then 1 else 0 :
          ℝ≥0∞) := by
      intro f
      have hhead : (List.ofFn f).headD 0 = f 0 := by simp [List.ofFn_succ]
      simp only [G, hhead, ringOut6_ofFn]
      split_ifs with hp hd
      · exact zero_le
      · simp only [Doomed, not_forall, not_not, exists_prop] at hd
        obtain ⟨q, hq, hA⟩ := hd
        refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦ (if powOK sh.gRing (f 0) ∧
          A' (ProgB.claimOfBH s p st (outL (outOf33 f))) q then 1 else 0 : ℝ≥0∞)) (fun _ _ ↦ zero_le)
            (hfin.mem_toFinset.2 hq))
        rw [if_pos ⟨hp, hA⟩]
      · exact zero_le
    let pin (q : β) := (st.headD 0).Holds sh.M (stk q)
    let N := 2 ^ (64 - sh.gRing) * (2 ^ 64) ^ 32 * (2 ^ 128) ^ 32
    have hone : ∀ q ∈ C h₀, (univ.filter fun f : Fin 33 → E ↦ powOK sh.gRing (f 0) ∧
        A' (ProgB.claimOfBH s p st (outL (outOf33 f))) q).card ≤
          N + if pin q then 17*N else 0 := by
      intro q hq
      have hh : (univ.filter fun y : X6 × E2 ↦ A' (ProgB.claimOfBH s p st (outL y)) q).card ≤
          (2^128)^32 + if pin q then 17*(2^128)^32 else 0 := by
        by_cases hR : R q
        · refine (Finset.card_le_card fun y hy ↦ ?_).trans
            (card_badBH_le sh.M s p st (hJ.trans hmax) hs hp (stk q) fun hsc ↦ hpre q hq ⟨hsc, hR⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, A'] at hy ⊢
          exact hy.1
        · have : (univ.filter fun y : X6 × E2 ↦ A' (ProgB.claimOfBH s p st (outL y)) q) = ∅ := by
            ext y; simp [A', hR]
          rw [this, Finset.card_empty]
          exact Nat.zero_le _
      refine (card_powOK_outOf33_le hg (fun y ↦ A' (ProgB.claimOfBH s p st (outL y)) q)).trans
        ((Nat.mul_le_mul_left _ hh).trans_eq ?_)
      by_cases hx : pin q <;> simp only [hx,↓reduceIte,add_zero,N] <;> ring
    calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ f : Fin 33 → E, G (List.ofFn f)
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ f : Fin 33 → E, ∑ q ∈ hfin.toFinset,
            (if powOK sh.gRing (f 0) ∧ A' (ProgB.claimOfBH s p st (outL (outOf33 f))) q
              then 1 else 0 : ℝ≥0∞) := by
          gcongr with f; exact hcover f
      _ = (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ q ∈ hfin.toFinset,
            ((univ.filter fun f : Fin 33 → E ↦ powOK sh.gRing (f 0) ∧
              A' (ProgB.claimOfBH s p st (outL (outOf33 f))) q).card : ℝ≥0∞) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_boole]
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 *
            ((∑ q ∈ hfin.toFinset, (N + if pin q then 17*N else 0) : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_sum]
          gcongr with q hq
          exact_mod_cast hone q (hfin.mem_toFinset.1 hq)
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * (((L₀ + 17)*N : ℕ) : ℝ≥0∞) := by
          gcongr 1
          exact_mod_cast pin_sum hfin.toFinset pin L₀ N
            (by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard _) (fun _ h _ h' ↦
              hpin h₀ ⟨hfin.mem_toFinset.mp h.1,h.2⟩ ⟨hfin.mem_toFinset.mp h'.1,h'.2⟩)
      _ = e := by
          simpa only [N, Nat.cast_mul, one_mul] using escape_arith33 (L₀+17) 1 sh.gRing hg
  exact ((doomSep6 (εmax := εI) (T := 0) hst hcard A).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl).bind' fun _ ↦
    (doomRead hst A he).bind' fun _ ↦ Spec.ofNoMove hnm.noMove he1 hesc

end DslB

/-- **T4' at shape B** (list form): §6.5 with two slice sets transfers doom from the slice and stack claims to the
batched claim, which is multiaffine. -/
theorem ringSpecBH (sh : Shape) (s p : SliceClaim) (st : List StackClaim6) (hJ : st.length ≤ sh.J₀)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hfin : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀)
    (hpin : ∀ h, G h → {q | q ∈ C h ∧ (st.headD 0).Holds sh.M q}.Subsingleton) :
    Nonempty (Spec (ProgB.ringPhaseB sh s p st)
      (fun h ↦ G h ∧ Doomed C (fun q ↦ (s.Holds sh.M q ∧ p.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q) h)
      (fun out h ↦ out.Multiaffine sh.M ∧ Doomed C (fun q ↦ out.Holds sh.M q) h) εI 0 0) := by
  have hma' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc ↦ (multiaffine_iff_mle sh.M c).mp (hma c hc)
  obtain ⟨S⟩ := listSpec_of_pin (Pin := fun q ↦ (st.headD 0).Holds sh.M q) (L₀ := sh.L₀) (Q := Claim.Mle sh.M)
    (Pre' := fun q ↦ (s.Holds sh.M q ∧ p.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q)
    (Post' := fun (out : StackClaim6) q ↦ out.Holds sh.M q) (fun {β} _ C' hst hcard stk hp ↦
    ringSpecBHv24 hst hcard sh s p st hJ le_rfl hma' stk (fun _ ↦ True) hp) C G hG hfin hpin
  exact ⟨S.mono (fun _ h ↦ h) (fun out _ h ↦ ⟨(multiaffine_iff_mle sh.M out).mpr h.1, h.2⟩)
    le_rfl le_rfl le_rfl⟩

open Classical in
/-- **The ring phase at shape B without doom** (twin of `ringSpecU`): on any stable history set `C` with at most
`L₀` members, the batched claim is multiaffine and every member satisfying it satisfies the two slice claims and the
stack claims. -/
noncomputable def ringSpecBHU (sh : Shape) (s p : SliceClaim) (st : List StackClaim6) (hJ : st.length ≤ sh.J₀)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hC : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hcard : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀)
    (hpin : ∀ h, G h → {q | q ∈ C h ∧ (st.headD 0).Holds sh.M q}.Subsingleton) :
    Spec (ProgB.ringPhaseB sh s p st) G (fun out h ↦ out.Multiaffine sh.M ∧ ∀ q ∈ C h, out.Holds sh.M q →
      (s.Holds sh.M q ∧ p.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q) εI 0 0 :=
  (ringSpecBH sh s p st hJ hma
    (fun h ↦ {q | q ∈ C h ∧ ¬ ((s.Holds sh.M q ∧ p.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q)}) G
    (fun h₀ l hg ↦ by simp only [hC h₀ l hg])
    (fun h hg ↦ by
      have hsub := Set.sep_subset (C h) fun q ↦ ¬ ((s.Holds sh.M q ∧ p.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q)
      exact ⟨(hcard h hg).1.subset hsub, (Set.ncard_le_ncard hsub (hcard h hg).1).trans (hcard h hg).2⟩)
    (fun h hg _ hi _ hj ↦ hpin h hg ⟨hi.1.1,hi.2⟩ ⟨hj.1.1,hj.2⟩)).some.mono
    (fun _ hg ↦ ⟨hg, fun _ hq ↦ hq.2⟩)
    (fun _ _ hp ↦ ⟨hp.1, fun q hq ho ↦ by_contra fun hn ↦ hp.2 q ⟨hq, hn⟩ ho⟩) le_rfl le_rfl le_rfl

theorem ringOpsL (sh : Shape) (L : List V.Lev) : opsOf L sh.ringPart =
    [] ++ ([.smp] ++ ([.rd] ++ (List.replicate 33 .smp ++ ([] ++ [])))) := by
  simp only [opsOf, Shape.ringPart, V.Prims.walk, V.Prims.item, po_rep_draw]
  simp [PO, List.replicate_succ]

theorem ringPhaseB_follows (sh : Shape) (L : List V.Lev) (s p : SliceClaim) (st : List StackClaim6) :
    Follows (ProgB.ringPhaseB sh s p st) (opsOf L sh.ringPart) := by
  rw [ringOpsL]
  exact Follows.bind' (follows_require _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_sampleChallenges 33) fun _ ↦
      Follows.bind' (follows_require _) fun _ ↦ rfl

theorem ringPhaseB_noCommit (sh : Shape) (s p : SliceClaim) (st : List StackClaim6) :
    Stmt.noCommit (ProgB.ringPhaseB sh s p st) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits ((ringPhaseB_follows sh sh.levs s p st).noCommit fun ht w hm ↦ by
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
