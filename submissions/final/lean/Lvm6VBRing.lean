-- T4' at shape B (`M = 22`, zero Hotwire, 1 ring-switch map `ringPartB`, 17 draws, `εI = 25·2^-133`):
-- single sponge slice claim at index 2 of the batch (`claimOfBH`), threshold `batchT`, count
-- `(|st| + 2)·|E2|^16` per bad stack.
import Lvm6AsmRing
import Lvm6NodeFinMA
import Lvm6VTwBProg

/-!
# `ringSpecBH` (`M = 22`, 1 slice set, 17 draws)

* `placeRingBH`, `X6_1`, `outL1`, `outOf17`, `card_badBH_le`, `claimOfBH_mleV`.
* `card_powOKT_outOf17_le`, `escape_arith17T_le` (`≤ εI = 25·2^-133`).
* `ringSpecBHv24`, **`ringSpecBH`**, **`ringSpecBHU`**.
* `ringOpsL` (for `ringPartB sh`), `ringPhaseB_follows`, `ringPhaseB_noCommit`.
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open Lvm6.Ring
open scoped ENNReal

/-! ## The count (1 ring map, 17 draws) -/

section CountB

/-- §6.5's order at shape B: the two commit claims, the sponge ring claim, the rest. -/
def placeRingBH (rs : StackClaim6) (st : List StackClaim6) : List StackClaim6 :=
  st.take 2 ++ rs :: st.drop 2

theorem claimOfBH_eq (s : SliceClaim) (st : List StackClaim6) (o : (List E2 × List E2) × E2) :
    ProgB.claimOfBH s st o = batch o.2 (placeRingBH (ringOf s o.1.1 o.1.2) st) :=
  rfl

theorem mem_placeRingBH {rs x : StackClaim6} {st : List StackClaim6} (hx : x ∈ placeRingBH rs st) :
    x = rs ∨ x ∈ st := by
  simp only [placeRingBH, List.mem_append, List.mem_cons] at hx
  rcases hx with h | h | h
  · exact Or.inr (List.mem_of_mem_take h)
  · exact Or.inl h
  · exact Or.inr (List.mem_of_mem_drop h)

theorem placeRingBH_mem {rs x : StackClaim6} {st : List StackClaim6} (hx : x ∈ st) :
    x ∈ placeRingBH rs st := by
  unfold placeRingBH
  rw [← List.take_append_drop 2 st] at hx
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem rs_mem_placeRingBH (rs : StackClaim6) (st : List StackClaim6) : rs ∈ placeRingBH rs st :=
  List.mem_append_right _ List.mem_cons_self

theorem length_placeRingBH (rs : StackClaim6) (st : List StackClaim6) :
    (placeRingBH rs st).length = st.length + 1 := by
  unfold placeRingBH
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

/-- Challenge space for one ring-switch map: `f, g ∈ E2^8`. -/
abbrev X6_1 : Type := (Fin 8 → E2) × (Fin 8 → E2)

/-- Convert `(X6_1 × E2)` to `ProgB.ringOutB1`'s list form. -/
def outL1 (y : X6_1 × E2) : (List E2 × List E2) × E2 :=
  ((List.ofFn y.1.1, List.ofFn y.1.2), y.2)

/-- Project 17 `E` challenges to `X6_1 × E2`. -/
def outOf17 (f : Fin 17 → E) : X6_1 × E2 :=
  ((fun i ↦ e2OfE (f ⟨i, by omega⟩), fun j ↦ e2OfE (f ⟨8 + j, by omega⟩)), e2OfE (f 16))

theorem ringOutB1_ofFn (f : Fin 17 → E) : ProgB.ringOutB1 (List.ofFn f) = outL1 (outOf17 f) := by
  unfold ProgB.ringOutB1 outL1 outOf17
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn]
  · apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  · simp [List.getD_eq_getElem?_getD]

variable (M : ℕ)

/-- **The count behind `ringSpecBH`**: for a stack whose slice or stack claims are false, at most
`(|st| + 2)·|E2|^16` challenge tuples out of `|E2|^17` make the batched claim true. -/
theorem card_badBH_le (s : SliceClaim) (st : List StackClaim6) (hs : s.pt.length = M)
    (q : Stack) (h : ¬ (s.Holds M q ∧ ∀ c ∈ st, c.Holds M q)) :
    (univ.filter fun y : X6_1 × E2 ↦ (ProgB.claimOfBH s st (outL1 y)).Holds M q).card ≤
      (st.length + 2) * (2 ^ 128) ^ 16 := by
  classical
  let D : X6_1 → List E2 := fun x ↦ (placeRingBH (ringOf s (List.ofFn x.1) (List.ofFn x.2)) st).map
    fun c ↦ sdef M c q
  have hDlen : ∀ x, (D x).length = st.length + 1 := fun x ↦ by simp [D, length_placeRingBH]
  have hcard : (univ.filter fun y : X6_1 × E2 ↦ (ProgB.claimOfBH s st (outL1 y)).Holds M q) =
      univ.filter fun y : X6_1 × E2 ↦ polyEvalF (D y.1) y.2 = 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, holds_iff_sdef, claimOfBH_eq, outL1,
      sdef_batch, D]
  rw [hcard, card_filter_prod_fst']
  have hE : Fintype.card E2 = 2 ^ 128 := card_E2
  have hx : ∀ x, (univ.filter fun lam ↦ polyEvalF (D x) lam = 0).card ≤
      st.length + (if ∀ d ∈ D x, d = 0 then 2 ^ 128 else 0) := by
    intro x
    split_ifs with h0
    · exact (Finset.card_le_univ _).trans (by rw [hE]; omega)
    · have hex : ∃ d ∈ D x, d ≠ 0 := by
        by_contra hall; push_neg at hall; exact h0 hall
      have := card_polyEvalF_zero_le _ hex
      rw [hDlen] at this
      omega
  have hZ : (univ.filter fun x : X6_1 ↦ ∀ d ∈ D x, d = 0).card ≤ 2 * (2 ^ 128) ^ 15 := by
    by_cases hst : ∀ c ∈ st, c.Holds M q
    · have hns : ¬ s.Holds M q := fun hsH ↦ h ⟨hsH, hst⟩
      have hsub : (univ.filter fun x : X6_1 ↦ ∀ d ∈ D x, d = 0) ⊆ univ.filter fun x : X6_1 ↦
          sdef M (ringOf s (List.ofFn x.1) (List.ofFn x.2)) q = 0 := by
        intro x hx0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 ⊢
        exact hx0 _ (List.mem_map_of_mem (rs_mem_placeRingBH _ _))
      exact (Finset.card_le_card hsub).trans (card_ringOfBad_le M s hs q hns)
    · have : (univ.filter fun x : X6_1 ↦ ∀ d ∈ D x, d = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hall
        exact hst fun c hc ↦ (holds_iff_sdef M c q).mpr
          (hall _ (List.mem_map_of_mem (placeRingBH_mem hc)))
      rw [this, Finset.card_empty]; exact Nat.zero_le _
  have huniv : Fintype.card X6_1 = (2 ^ 128) ^ 16 := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hE, ← pow_add]
  calc ∑ x, (univ.filter fun lam ↦ polyEvalF (D x) lam = 0).card
      ≤ ∑ x : X6_1, (st.length + if ∀ d ∈ D x, d = 0 then 2 ^ 128 else 0) :=
        Finset.sum_le_sum fun x _ ↦ hx x
    _ = (2 ^ 128) ^ 16 * st.length +
          (univ.filter fun x : X6_1 ↦ ∀ d ∈ D x, d = 0).card * 2 ^ 128 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, huniv, smul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ 128) ^ 16 * st.length + 2 * (2 ^ 128) ^ 15 * 2 ^ 128 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hZ) _
    _ = (st.length + 2) * (2 ^ 128) ^ 16 := by ring

/-- **The batched claim's weight is multiaffine** when the stacked claims' weights are. -/
theorem claimOfBH_mleV (s : SliceClaim) (st : List StackClaim6) (o : (List E2 × List E2) × E2)
    (hs : s.pt.length = M) (hst : ∀ c ∈ st, Claim.Mle M c) : Claim.Mle M (ProgB.claimOfBH s st o) := by
  rw [claimOfBH_eq]
  refine mle_batch M _ _ fun c hc ↦ ?_
  rcases mem_placeRingBH hc with rfl | hc'
  · exact ringOf_mle M _ hs _ _
  · exact hst c hc'

end CountB

/-- **The threshold group's count for 17 draws**: at most `T·(2^64)^16·|B|`. -/
theorem card_powOKT_outOf17_le {T : ℕ} (hT : T ≤ 2 ^ 64) (B : X6_1 × E2 → Prop) [DecidablePred B] :
    (univ.filter fun c : Fin 17 → E ↦ powOKT T (c 0) ∧ B (outOf17 c)).card ≤
      T * (2 ^ 64) ^ 16 * (univ.filter B).card := by
  classical
  let Ψ : (Fin 17 → E2) → X6_1 × E2 := fun y ↦
    ((fun i ↦ y ⟨i, by omega⟩, fun j ↦ y ⟨8 + j, by omega⟩), y 16)
  let Y := univ.filter fun y : Fin 17 → E2 ↦ B (Ψ y)
  let Ks := univ.filter fun k : Fin 17 → K ↦ kToNat (k 0) < T
  have h1 : (univ.filter fun c : Fin 17 → E ↦ powOKT T (c 0) ∧ B (outOf17 c)).card ≤
      (Y ×ˢ Ks).card := by
    refine Finset.card_le_card_of_injOn (fun c ↦ (fun i ↦ e2OfE (c i), fun i ↦ (c i).limb 2))
      (fun c hc ↦ ?_) (fun c _ c' _ he ↦ ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Y, Ks]
      exact ⟨hc.2, hc.1⟩
    · funext i
      have e1 := congrFun (congrArg Prod.fst he) i
      have e2 := congrFun (congrArg Prod.snd he) i
      exact eSplit.injective (Prod.ext e1 e2)
  have hY : Y.card ≤ (univ.filter B).card := by
    refine Finset.card_le_card_of_injOn Ψ (fun y hy ↦ ?_) (fun y _ y' _ he ↦ ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Y] at hy ⊢
      exact hy
    · have e1 := congrArg (fun p ↦ p.1.1) he
      have e2 := congrArg (fun p ↦ p.1.2) he
      have e3 := congrArg (fun p ↦ p.2) he
      simp only [Ψ] at e1 e2 e3
      funext t
      obtain ⟨k, hk⟩ := t
      rcases (show k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ k = 16 by omega) with h | h | h
      · exact congrFun e1 ⟨k, h⟩
      · have := congrFun e2 ⟨k - 8, by omega⟩
        simp only at this
        rwa [show (⟨8 + (k - 8), by omega⟩ : Fin 17) = ⟨k, hk⟩ from Fin.ext (by simp; omega)] at this
      · subst h; exact e3
  have hK : Ks.card ≤ T * (2 ^ 64) ^ 16 := by
    refine (Finset.card_le_card_of_injOn (fun k ↦ (k 0, fun i : Fin 16 ↦ k i.succ))
      (t := (univ.filter fun x : K ↦ kToNat x < T) ×ˢ univ)
      (fun k hk ↦ ?_) (fun k _ k' _ he ↦ ?_)).trans ?_
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Ks] at hk
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Finset.coe_univ]
      exact ⟨hk, Set.mem_univ _⟩
    · funext t
      refine Fin.cases ?_ (fun i ↦ ?_) t
      · exact congrArg Prod.fst he
      · exact congrFun (congrArg Prod.snd he) i
    · rw [Finset.card_product, card_kToNat_ltT hT, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
      simp only [BF64.card_bf64, le_refl]
  rw [Finset.card_product] at h1
  calc _ ≤ Y.card * Ks.card := h1
    _ ≤ (univ.filter B).card * (T * (2 ^ 64) ^ 16) := Nat.mul_le_mul hY hK
    _ = _ := by ring

/-- **The 17-draw threshold group's escape is at most `εI = 25·2^-133`**:
`|E|^-17·L·T·(2^64)^16·n·(2^128)^16 = L·n·T·2^-192 ≤ εI` when `L·n ≤ c` and `admitsT c T`. -/
theorem escape_arith17T_le (L n T c : ℕ) (hc : L * n ≤ c) (h : Params17BS.admitsT c T = true) :
    (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 *
        ((L : ℝ≥0∞) * ((T * (2 ^ 64) ^ 16 * (n * (2 ^ 128) ^ 16) : ℕ) : ℝ≥0∞)) ≤ εI := by
  have key : ((2 : ℝ≥0∞) ^ 192)⁻¹ ^ 17 * ((2 ^ 64) ^ 16 * (2 ^ 128) ^ 16) = 2⁻¹ ^ 192 := by
    rw [ENNReal.inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
      show 192 * 17 = (64 * 16 + 128 * 16) + 192 by norm_num, two_inv_pow_mul_two_pow']
  have e : (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 *
        ((L : ℝ≥0∞) * ((T * (2 ^ 64) ^ 16 * (n * (2 ^ 128) ^ 16) : ℕ) : ℝ≥0∞)) =
      ((L * n * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 := by
    rw [card_E, ← key]
    push_cast
    ring
  have h2 := ENNReal.coe_le_coe.mpr (Params17BS.groupT_le_εI h)
  rw [e, ← εI_coe]
  have h3 : ((L * n * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 ≤ ((c * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 := by
    gcongr
  refine h3.trans (le_of_eq_of_le ?_ h2)
  push_cast
  rfl

section DslB

variable {β : Type}

/-- **§6.5 in doom shape** (1 slice set, 17 draws, threshold `batchT`, `1 + st.length ≤ sh.J₀`). -/
theorem ringSpecBHv24 [Finite β] {C : List Ev → Set β} {L₀ : ℕ} (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ L₀) (sh : Shape) (s : SliceClaim) (st : List StackClaim6)
    (hJ : 1 + st.length ≤ sh.J₀) (hL : L₀ ≤ sh.L₀)
    (hma : ∀ c ∈ st, Claim.Mle sh.M c) (stk : β → Stack) (R : β → Prop) :
    Nonempty (Spec (ProgB.ringPhaseB sh s st)
      (Doomed C fun q ↦ (s.Holds sh.M (stk q) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q)
      (fun out h ↦ Claim.Mle sh.M out ∧ Doomed C (fun q ↦ out.Holds sh.M (stk q) ∧ R q) h)
      εI 0 0) := by
  classical
  let A : β → Prop := fun q ↦ (s.Holds sh.M (stk q) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q
  let A' : StackClaim6 → β → Prop := fun out q ↦ out.Holds sh.M (stk q) ∧ R q
  let e : ℝ≥0∞ := (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ((L₀ : ℝ≥0∞) *
    ((Params17BS.batchT * (2 ^ 64) ^ 16 * ((st.length + 2) * (2 ^ 128) ^ 16) : ℕ) : ℝ≥0∞))
  refine ⟨(Spec.require (c := ProgB.ringOKB sh [s]) (Post := fun _ h ↦ Doomed C A h ∧ ProgB.ringOKB sh [s])
    fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦ ?_⟩
  by_cases hok : ProgB.ringOKB sh [s]
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hok hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  obtain ⟨hadm, hT, hlen, -⟩ := hok
  have hs : s.pt.length = sh.M := hlen s (by simp)
  have hmle : ∀ o, Claim.Mle sh.M (ProgB.claimOfBH s st o) := fun o ↦
    claimOfBH_mleV sh.M s st o hs hma
  have heI : e ≤ εI :=
    escape_arith17T_le L₀ (st.length + 2) Params17BS.batchT ((sh.J₀ + 1) * sh.L₀)
      (by rw [mul_comm]; exact Nat.mul_le_mul (by omega) hL) hadm
  have he1 : e < 1 := lt_of_le_of_lt heI εI_lt_one
  have he : e + 0 ≤ εI := by rw [add_zero]; exact heI
  have hreq : ∀ P : Prop, ∀ [Decidable P], NoMoves (VerifierProgram.require P) := by
    intro P _
    unfold VerifierProgram.require
    split
    · exact NoMoves.ret ()
    · exact NoMoves.fail
  have hnm : NoMoves (ProgB.ringBodyB Params17BS.batchT s st) :=
    (noMoves_sampleN 17).bind fun l ↦ (hreq _).bind fun _ ↦ NoMoves.ret _
  have hesc : ∀ h₀, Doomed C A h₀ → VerifierProgram.escRet
      (fun o h ↦ Claim.Mle sh.M o ∧ Doomed C (A' o) h) h₀ [] (ProgB.ringBodyB Params17BS.batchT s st) ≤ e := by
    intro h₀ hpre
    have hfin : (C h₀).Finite := Set.toFinite _
    rw [escRet_doomed_stableP hst (Claim.Mle sh.M) A' h₀ _ [] rfl]
    unfold VerifierProgram.escRet
    rw [show ProgB.ringBodyB Params17BS.batchT s st = (VerifierProgram.sampleChallenges 17).bind
        (fun cs ↦ (VerifierProgram.require (powOKT Params17BS.batchT (cs.headD 0))).bind fun _ ↦
          VerifierProgram.ret (ProgB.claimOfBH s st (ProgB.ringOutB1 cs))) from rfl, retExp_bind]
    let G : List E → ℝ≥0∞ := fun l ↦ if powOKT Params17BS.batchT (l.headD 0) then
      (if Doomed C (A' (ProgB.claimOfBH s st (ProgB.ringOutB1 l))) h₀ then 0 else 1) else 0
    have hin : (fun (l : List E) (h : List Ev) ↦ VerifierProgram.retExp (fun o (_ : List Ev) ↦
        @ite _ (Claim.Mle sh.M o ∧ Doomed C (A' o) h₀) (Classical.propDecidable _) (0 : ℝ≥0∞) 1)
          h []
          ((VerifierProgram.require (powOKT Params17BS.batchT (l.headD 0))).bind fun _ ↦
            VerifierProgram.ret (ProgB.claimOfBH s st (ProgB.ringOutB1 l)))) = fun l _ ↦ G l := by
      funext l h
      simp only [G, VerifierProgram.require]
      split_ifs <;> simp_all [VerifierProgram.bind, VerifierProgram.retExp]
    beta_reduce
    rw [hin, retExp_sampleN]
    have hcover : ∀ f : Fin 17 → E, G (List.ofFn f) ≤ ∑ q ∈ hfin.toFinset,
        (if powOKT Params17BS.batchT (f 0) ∧ A' (ProgB.claimOfBH s st (outL1 (outOf17 f))) q then 1 else 0 :
          ℝ≥0∞) := by
      intro f
      have hhead : (List.ofFn f).headD 0 = f 0 := by simp [List.ofFn_succ]
      simp only [G, hhead, ringOutB1_ofFn]
      split_ifs with hp hd
      · exact zero_le
      · simp only [Doomed, not_forall, not_not, exists_prop] at hd
        obtain ⟨q, hq, hA⟩ := hd
        refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦ (if powOKT Params17BS.batchT (f 0) ∧
          A' (ProgB.claimOfBH s st (outL1 (outOf17 f))) q then 1 else 0 : ℝ≥0∞)) (fun _ _ ↦ zero_le)
            (hfin.mem_toFinset.2 hq))
        rw [if_pos ⟨hp, hA⟩]
      · exact zero_le
    have hone : ∀ q ∈ C h₀, (univ.filter fun f : Fin 17 → E ↦ powOKT Params17BS.batchT (f 0) ∧
        A' (ProgB.claimOfBH s st (outL1 (outOf17 f))) q).card ≤
          Params17BS.batchT * (2 ^ 64) ^ 16 * ((st.length + 2) * (2 ^ 128) ^ 16) := by
      intro q hq
      refine (card_powOKT_outOf17_le hT (fun y ↦ A' (ProgB.claimOfBH s st (outL1 y)) q)).trans
        (Nat.mul_le_mul_left _ ?_)
      by_cases hR : R q
      · refine (Finset.card_le_card fun y hy ↦ ?_).trans
          (card_badBH_le sh.M s st hs (stk q) fun hsc ↦ hpre q hq ⟨hsc, hR⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A'] at hy ⊢
        exact hy.1
      · have : (univ.filter fun y : X6_1 × E2 ↦ A' (ProgB.claimOfBH s st (outL1 y)) q) = ∅ := by
          ext y; simp [A', hR]
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ f : Fin 17 → E, G (List.ofFn f)
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ f : Fin 17 → E, ∑ q ∈ hfin.toFinset,
            (if powOKT Params17BS.batchT (f 0) ∧ A' (ProgB.claimOfBH s st (outL1 (outOf17 f))) q
              then 1 else 0 : ℝ≥0∞) := by
          gcongr with f; exact hcover f
      _ = (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ q ∈ hfin.toFinset,
            ((univ.filter fun f : Fin 17 → E ↦ powOKT Params17BS.batchT (f 0) ∧
              A' (ProgB.claimOfBH s st (outL1 (outOf17 f))) q).card : ℝ≥0∞) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_boole]
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ _q ∈ hfin.toFinset,
            ((Params17BS.batchT * (2 ^ 64) ^ 16 * ((st.length + 2) * (2 ^ 128) ^ 16) : ℕ) :
              ℝ≥0∞) := by
          gcongr with q hq
          exact_mod_cast hone q (hfin.mem_toFinset.1 hq)
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ((L₀ : ℝ≥0∞) *
            ((Params17BS.batchT * (2 ^ 64) ^ 16 * ((st.length + 2) * (2 ^ 128) ^ 16) : ℕ) :
              ℝ≥0∞)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          rw [← Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast hcard h₀
      _ = e := rfl
  exact ((doomSep6 (εmax := εI) (T := 0) hst hcard A).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl).bind' fun _ ↦
    (doomRead hst A he).bind' fun _ ↦ Spec.ofNoMove hnm.noMove he1 hesc

end DslB

/-- **T4' at shape B** (list form): §6.5 with one slice set transfers doom from the slice and stack claims to the
batched claim, which is multiaffine. -/
theorem ringSpecBH (sh : Shape) (s : SliceClaim) (st : List StackClaim6) (hJ : 1 + st.length ≤ sh.J₀)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hfin : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Nonempty (Spec (ProgB.ringPhaseB sh s st)
      (fun h ↦ G h ∧ Doomed C (fun q ↦ s.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) h)
      (fun out h ↦ out.Multiaffine sh.M ∧ Doomed C (fun q ↦ out.Holds sh.M q) h) εI 0 0) := by
  have hma' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc ↦ (multiaffine_iff_mle sh.M c).mp (hma c hc)
  obtain ⟨S⟩ := listSpec_of (L₀ := sh.L₀) (Q := Claim.Mle sh.M)
    (Pre' := fun q ↦ s.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)
    (Post' := fun (out : StackClaim6) q ↦ out.Holds sh.M q) (fun {β} _ C' hst hcard stk ↦
    ringSpecBHv24 hst hcard sh s st hJ le_rfl hma' stk (fun _ ↦ True)) C G hG hfin
  exact ⟨S.mono (fun _ h ↦ h) (fun out _ h ↦ ⟨(multiaffine_iff_mle sh.M out).mpr h.1, h.2⟩)
    le_rfl le_rfl le_rfl⟩

open Classical in
/-- **The ring phase at shape B without doom** (unconditional): on any stable history set `C` with at most
`L₀` members, the batched claim is multiaffine and every member satisfying it satisfies the slice claim and the
stack claims. -/
noncomputable def ringSpecBHU (sh : Shape) (s : SliceClaim) (st : List StackClaim6) (hJ : 1 + st.length ≤ sh.J₀)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hC : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hcard : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Spec (ProgB.ringPhaseB sh s st) G (fun out h ↦ out.Multiaffine sh.M ∧ ∀ q ∈ C h, out.Holds sh.M q →
      s.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) εI 0 0 :=
  (ringSpecBH sh s st hJ hma
    (fun h ↦ {q | q ∈ C h ∧ ¬ (s.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)}) G
    (fun h₀ l hg ↦ by simp only [hC h₀ l hg])
    (fun h hg ↦ by
      have hsub := Set.sep_subset (C h) fun q ↦ ¬ (s.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)
      exact ⟨(hcard h hg).1.subset hsub, (Set.ncard_le_ncard hsub (hcard h hg).1).trans (hcard h hg).2⟩)).some.mono
    (fun _ hg ↦ ⟨hg, fun _ hq ↦ hq.2⟩)
    (fun _ _ hp ↦ ⟨hp.1, fun q hq ho ↦ by_contra fun hn ↦ hp.2 q ⟨hq, hn⟩ ho⟩) le_rfl le_rfl le_rfl

theorem ringOpsL (sh : Shape) (L : List V.Lev) : opsOf L (ringPartB sh) =
    [] ++ ([.smp] ++ ([.rd] ++ (List.replicate 17 .smp ++ ([] ++ [])))) := by
  simp only [opsOf, ringPartB, V.Prims.walk, V.Prims.item, po_rep_draw]
  simp [PO, List.replicate_succ]

theorem ringPhaseB_follows (sh : Shape) (L : List V.Lev) (s : SliceClaim) (st : List StackClaim6) :
    Follows (ProgB.ringPhaseB sh s st) (opsOf L (ringPartB sh)) := by
  rw [ringOpsL]
  exact Follows.bind' (follows_require _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_sampleChallenges 17) fun _ ↦
      Follows.bind' (follows_require _) fun _ ↦ rfl

theorem ringPhaseB_noCommit (sh : Shape) (s : SliceClaim) (st : List StackClaim6) :
    Stmt.noCommit (ProgB.ringPhaseB sh s st) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits ((ringPhaseB_follows sh sh.levs s st).noCommit fun ht w hm ↦ by
    rw [ringOpsL] at hm; simp [List.mem_replicate] at hm) hr

theorem retAll_require_bind {α : Type} {c : Prop} {inst : Decidable c} {f : Unit → VerifierProgram α} {Q : α → Prop}
    (h : c → RetAll Q (f ())) : RetAll Q (@VerifierProgram.require c inst >>= f) := by
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · rename_i hc
    exact h hc
  · trivial

end Lvm6
