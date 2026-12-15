-- New for H6 (shape B, helper L1e); C12 (H+, task S3): T4' at shape B (twin of `ringSpec6_asm` for
-- `ProgB.ringPhaseB`): two slice sets (the sponge's at ring map 1, the lookup's pointer slices at ring map 0), their
-- ring claims at index 1 and last of the batch (`claimOfBH`), the same 33 draws and grind; the count
-- `(|st| + 3)·|E2|^32` per bad stack as A's (`card_bad6_le`), so the escape computation of `ringSpec6v24` carries
-- over verbatim.
import Lvm6AsmRing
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

/-- §6.5's order at shape B with the lookup: the two commit claims, the sponge ring claim, the rest, the pointer
ring claim. -/
def placeRingBH (rs rp : StackClaim6) (st : List StackClaim6) : List StackClaim6 :=
  st.take 2 ++ rs :: st.drop 2 ++ [rp]

theorem claimOfBH_eq (s p : SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) :
    ProgB.claimOfBH s p st o = batch o.2 (placeRingBH (ringOf s o.1.2.1 o.1.2.2) (ringOf p o.1.1.1 o.1.1.2) st) :=
  rfl

theorem mem_placeRingBH {rs rp x : StackClaim6} {st : List StackClaim6} (hx : x ∈ placeRingBH rs rp st) :
    x = rs ∨ x = rp ∨ x ∈ st := by
  simp only [placeRingBH, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (h | h | h) | h
  · exact Or.inr (Or.inr (List.mem_of_mem_take h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (List.mem_of_mem_drop h))
  · exact Or.inr (Or.inl h)

theorem placeRingBH_mem {rs rp x : StackClaim6} {st : List StackClaim6} (hx : x ∈ st) :
    x ∈ placeRingBH rs rp st := by
  unfold placeRingBH
  rw [← List.take_append_drop 2 st] at hx
  refine List.mem_append_left _ ?_
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem rs_mem_placeRingBH (rs rp : StackClaim6) (st : List StackClaim6) : rs ∈ placeRingBH rs rp st :=
  List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

theorem rp_mem_placeRingBH (rs rp : StackClaim6) (st : List StackClaim6) : rp ∈ placeRingBH rs rp st :=
  List.mem_append_right _ (List.mem_singleton_self _)

theorem length_placeRingBH (rs rp : StackClaim6) (st : List StackClaim6) :
    (placeRingBH rs rp st).length = st.length + 2 := by
  unfold placeRingBH
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop, List.length_nil]
  omega

variable (M : ℕ)

/-- **The count behind `ringSpecBH`**: for a stack whose slice or stack claims are false, at most
`(|st| + 3)·|E2|^32` challenge tuples make the batched claim true. -/
theorem card_badBH_le (s p : SliceClaim) (st : List StackClaim6) (hs : s.pt.length = M) (hp : p.pt.length = M)
    (q : Stack) (h : ¬ ((s.Holds M q ∧ p.Holds M q) ∧ ∀ c ∈ st, c.Holds M q)) :
    (univ.filter fun y : X6 × E2 ↦ (ProgB.claimOfBH s p st (outL y)).Holds M q).card ≤
      (st.length + 3) * (2 ^ 128) ^ 32 := by
  classical
  let D : X6 → List E2 := fun x ↦ (placeRingBH (ringOf s (List.ofFn x.2.1) (List.ofFn x.2.2))
    (ringOf p (List.ofFn x.1.1) (List.ofFn x.1.2)) st).map fun c ↦ sdef M c q
  have hDlen : ∀ x, (D x).length = st.length + 2 := fun x ↦ by simp [D, length_placeRingBH]
  have hcard : (univ.filter fun y : X6 × E2 ↦ (ProgB.claimOfBH s p st (outL y)).Holds M q) =
      univ.filter fun y : X6 × E2 ↦ polyEvalF (D y.1) y.2 = 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, holds_iff_sdef, claimOfBH_eq, outL,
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
    · by_cases hsH : s.Holds M q
      · have hnp : ¬ p.Holds M q := fun hpH ↦ h ⟨⟨hsH, hpH⟩, hst⟩
        have hsub : (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0) ⊆ univ.filter fun x : X6 ↦
            sdef M (ringOf p (List.ofFn x.1.1) (List.ofFn x.1.2)) q = 0 := by
          intro x hx0
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 ⊢
          exact hx0 _ (List.mem_map_of_mem (rp_mem_placeRingBH _ _ _))
        refine (Finset.card_le_card hsub).trans ?_
        rw [card_filter_fst (fun fg : (Fin 8 → E2) × (Fin 8 → E2) ↦
          sdef M (ringOf p (List.ofFn fg.1) (List.ofFn fg.2)) q = 0), hpair]
        have hb := card_ringOfBad_le M p hp q hnp
        calc _ ≤ 2 * (2 ^ 128) ^ 15 * (2 ^ 128) ^ 16 := Nat.mul_le_mul_right _ hb
          _ = 2 * (2 ^ 128) ^ 31 := by ring
      · have hsub : (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0) ⊆ univ.filter fun x : X6 ↦
            sdef M (ringOf s (List.ofFn x.2.1) (List.ofFn x.2.2)) q = 0 := by
          intro x hx0
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 ⊢
          exact hx0 _ (List.mem_map_of_mem (rs_mem_placeRingBH _ _ _))
        refine (Finset.card_le_card hsub).trans ?_
        rw [card_filter_snd (fun fg : (Fin 8 → E2) × (Fin 8 → E2) ↦
          sdef M (ringOf s (List.ofFn fg.1) (List.ofFn fg.2)) q = 0), hpair]
        have hb := card_ringOfBad_le M s hs q hsH
        calc _ ≤ (2 ^ 128) ^ 16 * (2 * (2 ^ 128) ^ 15) := Nat.mul_le_mul_left _ hb
          _ = 2 * (2 ^ 128) ^ 31 := by ring
    · have : (univ.filter fun x : X6 ↦ ∀ d ∈ D x, d = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hall
        exact hst fun c hc ↦ (holds_iff_sdef M c q).mpr
          (hall _ (List.mem_map_of_mem (placeRingBH_mem hc)))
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
theorem claimOfBH_mleV (s p : SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) (hs : s.pt.length = M) (hp : p.pt.length = M)
    (hst : ∀ c ∈ st, Claim.Mle M c) : Claim.Mle M (ProgB.claimOfBH s p st o) := by
  rw [claimOfBH_eq]
  refine mle_batch M _ _ fun c hc ↦ ?_
  rcases mem_placeRingBH hc with rfl | rfl | hc'
  · exact ringOf_mle M _ hs _ _
  · exact ringOf_mle M _ hp _ _
  · exact hst c hc'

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

/-- **The threshold group's count** (L14; `card_powOK_outOf33_le` at a threshold `T ≤ 2^64` in place of the bits rule
`2^(64−g)`): the 33 draws whose first answer's lane passes `T` and whose outcome lies in `B` number at most
`T·(2^64)^32·|B|`. -/
theorem card_powOKT_outOf33_le {T : ℕ} (hT : T ≤ 2 ^ 64) (B : X6 × E2 → Prop) [DecidablePred B] :
    (univ.filter fun c : Fin 33 → E ↦ powOKT T (c 0) ∧ B (outOf33 c)).card ≤
      T * (2 ^ 64) ^ 32 * (univ.filter B).card := by
  classical
  let Ψ : (Fin 33 → E2) → X6 × E2 := fun y ↦
    (((fun i ↦ y ⟨i, by omega⟩, fun j ↦ y ⟨8 + j, by omega⟩),
      (fun j ↦ y ⟨16 + j, by omega⟩, fun j ↦ y ⟨24 + j, by omega⟩)), y 32)
  let Y := univ.filter fun y : Fin 33 → E2 ↦ B (Ψ y)
  let Ks := univ.filter fun k : Fin 33 → K ↦ kToNat (k 0) < T
  have h1 : (univ.filter fun c : Fin 33 → E ↦ powOKT T (c 0) ∧ B (outOf33 c)).card ≤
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
    · have e1 := congrArg (fun p ↦ p.1.1.1) he
      have e2 := congrArg (fun p ↦ p.1.1.2) he
      have e3 := congrArg (fun p ↦ p.1.2.1) he
      have e4 := congrArg (fun p ↦ p.1.2.2) he
      have e5 := congrArg (fun p ↦ p.2) he
      simp only [Ψ] at e1 e2 e3 e4 e5
      funext t
      obtain ⟨k, hk⟩ := t
      rcases (show k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨ k = 32 by
        omega) with h | h | h | h | h
      · exact congrFun e1 ⟨k, h⟩
      · have := congrFun e2 ⟨k - 8, by omega⟩
        simp only at this
        rwa [show (⟨8 + (k - 8), by omega⟩ : Fin 33) = ⟨k, hk⟩ from Fin.ext (by simp; omega)]
          at this
      · have := congrFun e3 ⟨k - 16, by omega⟩
        simp only at this
        rwa [show (⟨16 + (k - 16), by omega⟩ : Fin 33) = ⟨k, hk⟩ from Fin.ext (by simp; omega)]
          at this
      · have := congrFun e4 ⟨k - 24, by omega⟩
        simp only at this
        rwa [show (⟨24 + (k - 24), by omega⟩ : Fin 33) = ⟨k, hk⟩ from Fin.ext (by simp; omega)]
          at this
      · subst h; exact e5
  have hK : Ks.card ≤ T * (2 ^ 64) ^ 32 := by
    refine (Finset.card_le_card_of_injOn (fun k ↦ (k 0, fun i : Fin 32 ↦ k i.succ))
      (t := (univ.filter fun x : K ↦ kToNat x < T) ×ˢ univ)
      (fun k hk ↦ ?_) (fun k _ k' _ he ↦ ?_)).trans ?_
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Ks] at hk
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Finset.coe_univ, Set.mem_univ, and_true]
      exact hk
    · funext t
      refine Fin.cases ?_ (fun i ↦ ?_) t
      · exact congrArg Prod.fst he
      · exact congrFun (congrArg Prod.snd he) i
    · rw [Finset.card_product, card_kToNat_ltT hT, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
      simp only [BF64.card_bf64, le_refl]
  rw [Finset.card_product] at h1
  calc _ ≤ Y.card * Ks.card := h1
    _ ≤ (univ.filter B).card * (T * (2 ^ 64) ^ 32) := Nat.mul_le_mul hY hK
    _ = _ := by ring

/-- **The threshold group's escape is at most `εIB`** (L14, H2: `εIB = 2047·2^-139`): `|E|^-33·L·T·(2^64)^32·n·(2^128)^32 = L·n·T·2^-192`,
at most `εIB` when `L·n ≤ c` and the row `c` is admitted at `T` (`Params17BS.admitsT`). -/
theorem escape_arith33T_le (L n T c : ℕ) (hc : L * n ≤ c) (h : Params17BS.admitsT c T = true) :
    (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 *
        ((L : ℝ≥0∞) * ((T * (2 ^ 64) ^ 32 * (n * (2 ^ 128) ^ 32) : ℕ) : ℝ≥0∞)) ≤ Params17BS.εIB_enn := by
  have key : ((2 : ℝ≥0∞) ^ 192)⁻¹ ^ 33 * ((2 ^ 64) ^ 32 * (2 ^ 128) ^ 32) = 2⁻¹ ^ 192 := by
    rw [ENNReal.inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
      show 192 * 33 = (64 * 32 + 128 * 32) + 192 by norm_num, two_inv_pow_mul_two_pow']
  have e : (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 *
        ((L : ℝ≥0∞) * ((T * (2 ^ 64) ^ 32 * (n * (2 ^ 128) ^ 32) : ℕ) : ℝ≥0∞)) =
      ((L * n * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 := by
    rw [card_E, ← key]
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

/-- **§6.5 in season 1's doom shape** (RS's `ringSpec6` for two maps): from doom of "the two slice claims and the
stack claims hold, and `R`" to doom of "the batched claim holds, and `R`", lead `0`, the group's escape
`L₀·T·(|st| + 3)/2^192` at the batch threshold `T = batchT` charged at the nonce's boundary, at most `εI` by
`ringOKB` (the row `(J₀ + 3)·L₀` admitted at `T`). The returned claim is
multiaffine when the stacked claims are (`claimOfBH_mleV`): the conjunct is carried through the escape computation,
where the returned value is explicit. -/
theorem ringSpecBHv24 [Finite β] {C : List Ev → Set β} {L₀ : ℕ} (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ L₀) (sh : Shape) (s p : SliceClaim) (st : List StackClaim6)
    (hJ : st.length ≤ sh.J₀) (hL : L₀ ≤ sh.L₀)
    (hma : ∀ c ∈ st, Claim.Mle sh.M c) (stk : β → Stack) (R : β → Prop) :
    Nonempty (Spec (ProgB.ringPhaseB sh s p st)
      (Doomed C fun q ↦ ((s.Holds sh.M (stk q) ∧ p.Holds sh.M (stk q)) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧
        R q)
      (fun out h ↦ Claim.Mle sh.M out ∧ Doomed C (fun q ↦ out.Holds sh.M (stk q) ∧ R q) h)
      Params17BS.εIB_enn 0 0) := by
  classical
  let A : β → Prop := fun q ↦
    ((s.Holds sh.M (stk q) ∧ p.Holds sh.M (stk q)) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q
  let A' : StackClaim6 → β → Prop := fun out q ↦ out.Holds sh.M (stk q) ∧ R q
  let e : ℝ≥0∞ := (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ((L₀ : ℝ≥0∞) *
    ((Params17BS.batchT * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) : ℕ) : ℝ≥0∞))
  refine ⟨(Spec.require (c := ProgB.ringOKB sh [s, p]) (Post := fun _ h ↦ Doomed C A h ∧ ProgB.ringOKB sh [s, p])
    fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦ ?_⟩
  by_cases hok : ProgB.ringOKB sh [s, p]
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hok hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  obtain ⟨hadm, hT, hlen, -⟩ := hok
  have hs : s.pt.length = sh.M := hlen s (by simp)
  have hp : p.pt.length = sh.M := hlen p (by simp)
  have hmle : ∀ o, Claim.Mle sh.M (ProgB.claimOfBH s p st o) := fun o ↦
    claimOfBH_mleV sh.M s p st o hs hp hma
  have heI : e ≤ Params17BS.εIB_enn :=
    escape_arith33T_le L₀ (st.length + 3) Params17BS.batchT ((sh.J₀ + 3) * sh.L₀)
      (by rw [mul_comm]; exact Nat.mul_le_mul (by omega) hL) hadm
  have he1 : e < 1 := lt_of_le_of_lt heI Params17BS.εIB_lt_one
  have he : e + 0 ≤ Params17BS.εIB_enn := by rw [add_zero]; exact heI
  have hreq : ∀ P : Prop, ∀ [Decidable P], NoMoves (VerifierProgram.require P) := by
    intro P _
    unfold VerifierProgram.require
    split
    · exact NoMoves.ret ()
    · exact NoMoves.fail
  have hnm : NoMoves (ProgB.ringBodyB Params17BS.batchT s p st) :=
    (noMoves_sampleN 33).bind fun l ↦ (hreq _).bind fun _ ↦ NoMoves.ret _
  have hesc : ∀ h₀, Doomed C A h₀ → VerifierProgram.escRet
      (fun o h ↦ Claim.Mle sh.M o ∧ Doomed C (A' o) h) h₀ [] (ProgB.ringBodyB Params17BS.batchT s p st) ≤ e := by
    intro h₀ hpre
    have hfin : (C h₀).Finite := Set.toFinite _
    rw [escRet_doomed_stableP hst (Claim.Mle sh.M) A' h₀ _ [] rfl]
    unfold VerifierProgram.escRet
    rw [show ProgB.ringBodyB Params17BS.batchT s p st = (VerifierProgram.sampleChallenges 33).bind
        (fun cs ↦ (VerifierProgram.require (powOKT Params17BS.batchT (cs.headD 0))).bind fun _ ↦
          VerifierProgram.ret (ProgB.claimOfBH s p st (ringOut6 cs))) from rfl, retExp_bind]
    let G : List E → ℝ≥0∞ := fun l ↦ if powOKT Params17BS.batchT (l.headD 0) then
      (if Doomed C (A' (ProgB.claimOfBH s p st (ringOut6 l))) h₀ then 0 else 1) else 0
    have hin : (fun (l : List E) (h : List Ev) ↦ VerifierProgram.retExp (fun o (_ : List Ev) ↦
        @ite _ (Claim.Mle sh.M o ∧ Doomed C (A' o) h₀) (Classical.propDecidable _) (0 : ℝ≥0∞) 1)
          h []
          ((VerifierProgram.require (powOKT Params17BS.batchT (l.headD 0))).bind fun _ ↦
            VerifierProgram.ret (ProgB.claimOfBH s p st (ringOut6 l)))) = fun l _ ↦ G l := by
      funext l h
      simp only [G, VerifierProgram.require]
      split_ifs <;> simp_all [VerifierProgram.bind, VerifierProgram.retExp]
    beta_reduce
    rw [hin, retExp_sampleN]
    have hcover : ∀ f : Fin 33 → E, G (List.ofFn f) ≤ ∑ q ∈ hfin.toFinset,
        (if powOKT Params17BS.batchT (f 0) ∧ A' (ProgB.claimOfBH s p st (outL (outOf33 f))) q then 1 else 0 :
          ℝ≥0∞) := by
      intro f
      have hhead : (List.ofFn f).headD 0 = f 0 := by simp [List.ofFn_succ]
      simp only [G, hhead, ringOut6_ofFn]
      split_ifs with hp hd
      · exact zero_le
      · simp only [Doomed, not_forall, not_not, exists_prop] at hd
        obtain ⟨q, hq, hA⟩ := hd
        refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦ (if powOKT Params17BS.batchT (f 0) ∧
          A' (ProgB.claimOfBH s p st (outL (outOf33 f))) q then 1 else 0 : ℝ≥0∞)) (fun _ _ ↦ zero_le)
            (hfin.mem_toFinset.2 hq))
        rw [if_pos ⟨hp, hA⟩]
      · exact zero_le
    have hone : ∀ q ∈ C h₀, (univ.filter fun f : Fin 33 → E ↦ powOKT Params17BS.batchT (f 0) ∧
        A' (ProgB.claimOfBH s p st (outL (outOf33 f))) q).card ≤
          Params17BS.batchT * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) := by
      intro q hq
      refine (card_powOKT_outOf33_le hT (fun y ↦ A' (ProgB.claimOfBH s p st (outL y)) q)).trans
        (Nat.mul_le_mul_left _ ?_)
      by_cases hR : R q
      · refine (Finset.card_le_card fun y hy ↦ ?_).trans
          (card_badBH_le sh.M s p st hs hp (stk q) fun hsc ↦ hpre q hq ⟨hsc, hR⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A'] at hy ⊢
        exact hy.1
      · have : (univ.filter fun y : X6 × E2 ↦ A' (ProgB.claimOfBH s p st (outL y)) q) = ∅ := by
          ext y; simp [A', hR]
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ f : Fin 33 → E, G (List.ofFn f)
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ f : Fin 33 → E, ∑ q ∈ hfin.toFinset,
            (if powOKT Params17BS.batchT (f 0) ∧ A' (ProgB.claimOfBH s p st (outL (outOf33 f))) q
              then 1 else 0 : ℝ≥0∞) := by
          gcongr with f; exact hcover f
      _ = (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ q ∈ hfin.toFinset,
            ((univ.filter fun f : Fin 33 → E ↦ powOKT Params17BS.batchT (f 0) ∧
              A' (ProgB.claimOfBH s p st (outL (outOf33 f))) q).card : ℝ≥0∞) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_boole]
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ _q ∈ hfin.toFinset,
            ((Params17BS.batchT * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) : ℕ) :
              ℝ≥0∞) := by
          gcongr with q hq
          exact_mod_cast hone q (hfin.mem_toFinset.1 hq)
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ((L₀ : ℝ≥0∞) *
            ((Params17BS.batchT * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) : ℕ) :
              ℝ≥0∞)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          rw [← Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast hcard h₀
      _ = e := rfl
  exact ((doomSep6 (εmax := Params17BS.εIB_enn) (T := 0) hst hcard A).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl).bind' fun _ ↦
    (doomRead hst A he).bind' fun _ ↦ Spec.ofNoMove hnm.noMove he1 hesc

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

/-- **T4' at shape B** (list form): §6.5 with two slice sets transfers doom from the slice and stack claims to the
batched claim, which is multiaffine. -/
theorem ringSpecBH (sh : Shape) (s p : SliceClaim) (st : List StackClaim6) (hJ : st.length ≤ sh.J₀)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hfin : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Nonempty (Spec (ProgB.ringPhaseB sh s p st)
      (fun h ↦ G h ∧ Doomed C (fun q ↦ (s.Holds sh.M q ∧ p.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q) h)
      (fun out h ↦ out.Multiaffine sh.M ∧ Doomed C (fun q ↦ out.Holds sh.M q) h) Params17BS.εIB_enn 0 0) := by
  have hma' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc ↦ (multiaffine_iff_mle sh.M c).mp (hma c hc)
  obtain ⟨S⟩ := listSpec_ofB (L₀ := sh.L₀) (Q := Claim.Mle sh.M)
    (Pre' := fun q ↦ (s.Holds sh.M q ∧ p.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q)
    (Post' := fun (out : StackClaim6) q ↦ out.Holds sh.M q) (fun {β} _ C' hst hcard stk ↦
    ringSpecBHv24 hst hcard sh s p st hJ le_rfl hma' stk (fun _ ↦ True)) C G hG hfin
  exact ⟨S.mono (fun _ h ↦ h) (fun out _ h ↦ ⟨(multiaffine_iff_mle sh.M out).mpr h.1, h.2⟩)
    le_rfl le_rfl le_rfl⟩

open Classical in
/-- **The ring phase at shape B without doom** (twin of `ringSpecU`): on any stable history set `C` with at most
`L₀` members, the batched claim is multiaffine and every member satisfying it satisfies the two slice claims and the
stack claims. -/
noncomputable def ringSpecBHU (sh : Shape) (s p : SliceClaim) (st : List StackClaim6) (hJ : st.length ≤ sh.J₀)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hC : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hcard : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Spec (ProgB.ringPhaseB sh s p st) G (fun out h ↦ out.Multiaffine sh.M ∧ ∀ q ∈ C h, out.Holds sh.M q →
      (s.Holds sh.M q ∧ p.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q) Params17BS.εIB_enn 0 0 :=
  (ringSpecBH sh s p st hJ hma
    (fun h ↦ {q | q ∈ C h ∧ ¬ ((s.Holds sh.M q ∧ p.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q)}) G
    (fun h₀ l hg ↦ by simp only [hC h₀ l hg])
    (fun h hg ↦ by
      have hsub := Set.sep_subset (C h) fun q ↦ ¬ ((s.Holds sh.M q ∧ p.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q)
      exact ⟨(hcard h hg).1.subset hsub, (Set.ncard_le_ncard hsub (hcard h hg).1).trans (hcard h hg).2⟩)).some.mono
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
