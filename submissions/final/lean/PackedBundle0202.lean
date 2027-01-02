import Lvm6Ring
import Lvm6PhBTyCheck
import Lvm6MultiaffBase
import PackedBundle0171Part2
import Lvm6LeafBlock
import Lvm6MbProg
import PackedBundle0138Part1
import Lvm6VHdr
import PackedBundle0152
import PackedBundle0171Part1
import LvmKeccakCallerTape
section ScopeLvm6AsmRing
set_option autoImplicit false
namespace Lvm6
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open Lvm6.Ring
open scoped ENNReal
def ringOut6 (cs : List E) : ((List E2 × List E2) × (List E2 × List E2)) × E2 :=
  ((((cs.take 8).map e2OfE, ((cs.drop 8).take 8).map e2OfE),
    (((cs.drop 16).take 8).map e2OfE, ((cs.drop 24).take 8).map e2OfE)), e2OfE (cs.getD 32 0))
def placeRing (rt rs : StackClaim6) (st : List StackClaim6) : List StackClaim6 :=
  st.take 1 ++ rt :: (st.drop 1).take 12 ++ rs :: st.drop 13
def ringOf (c : SliceClaim) (f g : List E2) : StackClaim6 :=
  ringClaim c.pt.length c.pt (List.ofFn c.s) [] f g
def claimOf6 (sl : List SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) : StackClaim6 :=
  batch o.2 (placeRing (ringOf (sl.getD 0 ⟨[], 0⟩) o.1.1.1 o.1.1.2)
    (ringOf (sl.getD 1 ⟨[], 0⟩) o.1.2.1 o.1.2.2) st)
def ringOK (sh : Shape) (sl : List SliceClaim) : Prop :=
  Params.admits ((sh.J₀ + 3) * sh.L₀) sh.gRing = true ∧ sh.gRing ≤ 64 ∧
    (∀ c ∈ sl, c.pt.length = sh.M) ∧ sl.length = 2
instance (sh : Shape) (sl : List SliceClaim) : Decidable (ringOK sh sl) := by
  unfold ringOK; infer_instance
def ringBody (g : ℕ) (sl : List SliceClaim) (st : List StackClaim6) :
    VerifierProgram StackClaim6 :=
  VerifierProgram.sampleChallenges 33 >>= fun cs ↦
    VerifierProgram.require (powOK g (cs.headD 0)) >>= fun _ ↦ pure (claimOf6 sl st (ringOut6 cs))
def ringPhase6 (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6) :
    VerifierProgram StackClaim6 :=
  VerifierProgram.require (ringOK sh sl) >>= fun _ ↦ e2Sep >>= fun _ ↦
    VerifierProgram.readScalar >>= fun _ ↦ ringBody sh.gRing sl st
theorem Follows.noCommit {α : Type} : ∀ {p : VerifierProgram α} {os : List Op}, Follows p os →
    (∀ ht w, Op.cap ht w ∉ os) → p.NoCommit
  | .ret _, _, _, _ => trivial
  | .fail, _, _, _ => trivial
  | .grind _ _, _, h, _ => h.elim
  | .read _, _, h, hc => fun x ↦ (h.2 x).noCommit fun ht w hm ↦ hc ht w (List.mem_of_mem_tail hm)
  | .sample _, _, h, hc => fun x ↦ (h.2 x).noCommit fun ht w hm ↦ hc ht w (List.mem_of_mem_tail hm)
  | .commit ht w _, _, h, hc => hc ht w (List.mem_of_mem_head? h.1)
  | .query _ _ _, _, h, hc => fun r ↦ (h.2 r).noCommit fun ht w hm ↦
      hc ht w (List.mem_of_mem_tail hm)
section Bridge
variable (M : ℕ)
instance (M : ℕ) (c : StackClaim6) (q : Stack) : Decidable (c.Holds M q) :=
  inferInstanceAs (Decidable (_ = _))
def sdef (c : StackClaim6) (q : Stack) : E2 :=
  ∑ x : Fin (2 ^ M), c.1 (boolPt M x) * algebraMap K E2 (q x) - c.2
theorem holds_iff_sdef (c : StackClaim6) (q : Stack) : c.Holds M q ↔ sdef M c q = 0 := by
  rw [StackClaim6.Holds, sdef, sub_eq_zero]
theorem sdef_batch (lam : E2) (cs : List StackClaim6) (q : Stack) :
    sdef M (batch lam cs) q = polyEvalF (cs.map fun c ↦ sdef M c q) lam := by
  rw [sdef, batch_snd]
  simp only [batch_fst]
  induction cs with
  | nil => simp [polyEvalF]
  | cons c cs ih =>
    have e : ∀ x : Fin (2 ^ M),
        polyEvalF ((c :: cs).map fun c ↦ c.1 (boolPt M x)) lam * algebraMap K E2 (q x) =
          polyEvalF (cs.map fun c ↦ c.1 (boolPt M x)) lam * algebraMap K E2 (q x) * lam +
            c.1 (boolPt M x) * algebraMap K E2 (q x) := fun x ↦ by
      rw [List.map_cons, polyEvalF_cons]; ring
    rw [Finset.sum_congr rfl fun x _ ↦ e x, Finset.sum_add_distrib, ← Finset.sum_mul,
      List.map_cons, List.map_cons, polyEvalF_cons, polyEvalF_cons, ← ih, sdef]
    ring
def bitsOf (x : Fin (2 ^ M)) : Fin M → Bool := fun i ↦ (x : ℕ).testBit i
theorem bitsOf_bijective : Function.Bijective (bitsOf M) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y h ↦ ?_, by simp⟩
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < M
  · exact congrFun h ⟨i, hi⟩
  · have hp : 2 ^ M ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x.2 hp),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le y.2 hp)]
noncomputable def qb (q : Stack) : (Fin M → Bool) → K :=
  fun u ↦ q ((Equiv.ofBijective _ (bitsOf_bijective M)).symm u)
theorem qb_bitsOf (q : Stack) (x : Fin (2 ^ M)) : qb M q (bitsOf M x) = q x := by
  simp only [qb]
  rw [show (Equiv.ofBijective _ (bitsOf_bijective M)).symm (bitsOf M x) = x from
    Equiv.ofBijective_symm_apply_apply _ _ x]
theorem boolPt_eq (x : Fin (2 ^ M)) :
    boolPt M x = List.ofFn (bitV (bitsOf M x) : Fin M → E2) := by
  apply List.ext_getElem (by simp [boolPt])
  intro i h1 h2
  simp only [boolPt, bitV, bitsOf, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  split_ifs <;> simp_all
theorem eqPt_ofFn {n : ℕ} (a b : Fin n → E2) : eqPt (List.ofFn a) (List.ofFn b) = eqP a b := by
  have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
  unfold eqPt
  rw [show (fun r t : E2 ↦ r * t + (1 + r) * (1 + t)) = (fun r t ↦ 1 + r + t) from
    funext₂ fun r t ↦ by linear_combination (r * t) * h2]
  exact zipWith_prod_ofFn a b
def zS (c : SliceClaim) (q : Stack) (i : Fin 64) : E2 :=
  ∑ x : Fin (2 ^ M), eqPt c.pt (boolPt M x) * bitE (q x) i
theorem sliceHolds_iff (c : SliceClaim) (q : Stack) : c.Holds M q ↔ c.s = zS M c q := by
  constructor
  · intro h; funext i; exact (h i).symm
  · intro h i; rw [h]; rfl
theorem sdef_ringOf (c : SliceClaim) (hc : c.pt.length = M) (f g : Fin 8 → E2) (q : Stack) :
    sdef M (ringOf c (List.ofFn f) (List.ofFn g)) q =
      ∑ i : Fin 64, Ring.ringW i * frobPhi 8 f g (zS M c q i) -
        ringTarget genE2 (List.ofFn c.s) (List.ofFn f) (List.ofFn g) := by
  obtain ⟨r, hpt⟩ : ∃ r : Fin M → E2, c.pt = List.ofFn r :=
    ⟨fun i ↦ c.pt[i.val]'(by rw [hc]; exact i.2),
      List.ext_getElem (by simp [hc]) fun i _ _ ↦ by simp⟩
  have hw : ∀ u : Fin M → Bool, (ringOf c (List.ofFn f) (List.ofFn g)).1
      (List.ofFn (bitV u : Fin M → E2)) = frobPhi 8 f g (eqP r (bitV u)) := by
    intro u
    simp only [ringOf, ringClaim]
    rw [hpt, List.length_ofFn, List.take_of_length_le (by simp), ringWeight_ofFn, frobPhi_eqP]
    simp [eqEvalF]
  have hs : ∀ i, Ring.sliceExt (qb M q) r i = zS M c q i := by
    intro i
    simp only [Ring.sliceExt, zS]
    rw [← (bitsOf_bijective M).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [qb_bitsOf, boolPt_eq, hpt, eqPt_ofFn]
    rfl
  have hsum : ∑ x : Fin (2 ^ M), (ringOf c (List.ofFn f) (List.ofFn g)).1 (boolPt M x) *
      algebraMap K E2 (q x) = ∑ u, frobPhi 8 f g (eqP r (bitV u)) * ofK2 (qb M q u) := by
    rw [← (bitsOf_bijective M).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [boolPt_eq, hw, qb_bitsOf]
  rw [sdef, hsum, ring_complete]
  simp only [hs, ringOf, ringClaim]
end Bridge
section Count
theorem mem_placeRing {rt rs : StackClaim6} {st : List StackClaim6} {x : StackClaim6}
    (hx : x ∈ placeRing rt rs st) : x = rt ∨ x = rs ∨ x ∈ st := by
  simp only [placeRing, List.mem_append, List.mem_cons] at hx
  rcases hx with ((h | h | h) | h | h)
  · exact Or.inr (Or.inr (List.mem_of_mem_take h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (List.mem_of_mem_drop h))
theorem placeRing_mem {rt rs : StackClaim6} {st : List StackClaim6} {x : StackClaim6}
    (hx : x ∈ st) : x ∈ placeRing rt rs st := by
  have e : st = st.take 1 ++ ((st.drop 1).take 12 ++ st.drop 13) := by
    rw [show st.drop 13 = (st.drop 1).drop 12 by rw [List.drop_drop], List.take_append_drop,
      List.take_append_drop]
  rw [e] at hx
  simp only [placeRing, List.mem_append, List.mem_cons] at hx ⊢
  tauto
theorem rt_mem_placeRing (rt rs : StackClaim6) (st : List StackClaim6) :
    rt ∈ placeRing rt rs st := by
  simp [placeRing]
theorem rs_mem_placeRing (rt rs : StackClaim6) (st : List StackClaim6) :
    rs ∈ placeRing rt rs st := by
  simp [placeRing]
theorem length_placeRing (rt rs : StackClaim6) (st : List StackClaim6) :
    (placeRing rt rs st).length = st.length + 2 := by
  simp only [placeRing, List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega
abbrev X6 : Type := ((Fin 8 → E2) × (Fin 8 → E2)) × ((Fin 8 → E2) × (Fin 8 → E2))
def outL (y : X6 × E2) : ((List E2 × List E2) × (List E2 × List E2)) × E2 :=
  (((List.ofFn y.1.1.1, List.ofFn y.1.1.2), (List.ofFn y.1.2.1, List.ofFn y.1.2.2)), y.2)
theorem card_filter_prod_fst' {α γ : Type} [Fintype α] [Fintype γ] (P : α × γ → Prop)
    [DecidablePred P] :
    (univ.filter P).card = ∑ x : α, (univ.filter fun y : γ ↦ P (x, y)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.card_filter]
theorem card_filter_fst {α γ : Type} [Fintype α] [Fintype γ] (P : α → Prop)
    [DecidablePred P] :
    (univ.filter fun z : α × γ ↦ P z.1).card = (univ.filter P).card * Fintype.card γ := by
  rw [show (univ.filter fun z : α × γ ↦ P z.1) = (univ.filter P) ×ˢ (univ : Finset γ) by
    ext z; simp, Finset.card_product, Finset.card_univ]
theorem card_filter_snd {α γ : Type} [Fintype α] [Fintype γ] (P : γ → Prop)
    [DecidablePred P] :
    (univ.filter fun z : α × γ ↦ P z.2).card = Fintype.card α * (univ.filter P).card := by
  rw [show (univ.filter fun z : α × γ ↦ P z.2) = (univ : Finset α) ×ˢ (univ.filter P) by
    ext z; simp, Finset.card_product, Finset.card_univ]
theorem mem_two {sl : List SliceClaim} (hsl : sl.length ≤ 2) {c : SliceClaim} (hc : c ∈ sl) :
    c = sl.getD 0 ⟨[], 0⟩ ∨ c = sl.getD 1 ⟨[], 0⟩ := by
  match sl, hsl, hc with
  | [a], _, hc => left; simpa using hc
  | [a, b], _, hc =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
variable (M : ℕ)
theorem card_ringOfBad_le (c : SliceClaim) (hc : c.pt.length = M) (q : Stack)
    (h : ¬ c.Holds M q) :
    (univ.filter fun fg : (Fin 8 → E2) × (Fin 8 → E2) ↦
      sdef M (ringOf c (List.ofFn fg.1) (List.ofFn fg.2)) q = 0).card ≤ 2 * (2 ^ 128) ^ 15 := by
  have hne : c.s ≠ zS M c q := fun e ↦ h ((sliceHolds_iff M c q).mpr e)
  refine (Finset.card_le_card fun fg hfg ↦ ?_).trans (card_ringBad_le hne)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfg ⊢
  rw [sdef_ringOf M c hc] at hfg
  exact (sub_eq_zero.mp hfg).symm
theorem card_bad6_le (sl : List SliceClaim) (st : List StackClaim6) (hsl : sl.length ≤ 2)
    (hlen : ∀ c ∈ sl, c.pt.length = M) (q : Stack)
    (h : ¬ ((∀ c ∈ sl, c.Holds M q) ∧ ∀ c ∈ st, c.Holds M q)) :
    (univ.filter fun y : X6 × E2 ↦ (claimOf6 sl st (outL y)).Holds M q).card ≤
      (st.length + 3) * (2 ^ 128) ^ 32 := by
  classical
  let s0 : SliceClaim := sl.getD 0 ⟨[], 0⟩
  let s1 : SliceClaim := sl.getD 1 ⟨[], 0⟩
  let D : X6 → List E2 := fun x ↦ (placeRing (ringOf s0 (List.ofFn x.1.1) (List.ofFn x.1.2))
    (ringOf s1 (List.ofFn x.2.1) (List.ofFn x.2.2)) st).map fun c ↦ sdef M c q
  have hDlen : ∀ x, (D x).length = st.length + 2 := fun x ↦ by simp [D, length_placeRing]
  have hcard : (univ.filter fun y : X6 × E2 ↦ (claimOf6 sl st (outL y)).Holds M q) =
      univ.filter fun y : X6 × E2 ↦ polyEvalF (D y.1) y.2 = 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, holds_iff_sdef, claimOf6, outL,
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
          exact hx0 _ (List.mem_map_of_mem (rt_mem_placeRing _ _ _))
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
          exact hx0 _ (List.mem_map_of_mem (rs_mem_placeRing _ _ _))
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
          (hall _ (List.mem_map_of_mem (placeRing_mem hc)))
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
end Count
section Mle
variable (M : ℕ)
theorem ringOf_mle (c : SliceClaim) (hc : c.pt.length = M) (f g : List E2) :
    Claim.Mle M (ringOf c f g) := by
  obtain ⟨r, hpt⟩ : ∃ r : Fin M → E2, c.pt = List.ofFn r :=
    ⟨fun i ↦ c.pt[i.val]'(by rw [hc]; exact i.2),
      List.ext_getElem (by simp [hc]) fun i _ _ ↦ by simp⟩
  have hw : ∀ y : Fin M → E2, (ringOf c f g).1 (List.ofFn y) =
      ∑ k ∈ range (ringCoefficients f g).length,
        (ringCoefficients f g).getD k 0 * eqP (frobPt r k) y := by
    intro y
    simp only [ringOf, ringClaim]
    rw [hpt, List.length_ofFn, List.take_of_length_le (by simp), ringWeight_ofFn,
      idxSum_eq_sum_range]
    simp only [eqEvalF, List.zipWith_nil_left, List.foldl_nil, one_mul]
  intro x
  rw [hw x]
  simp only [hw, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum, sum_eqP_mul_eqP]
theorem claimOf6_mle (sl : List SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) (hlen : ∀ c ∈ sl, c.pt.length = M)
    (h2 : sl.length = 2) (hst : ∀ c ∈ st, Claim.Mle M c) : Claim.Mle M (claimOf6 sl st o) := by
  have h0 : sl.getD 0 ⟨[], 0⟩ ∈ sl := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have h1 : sl.getD 1 ⟨[], 0⟩ ∈ sl := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  refine mle_batch M _ _ fun c hc ↦ ?_
  rcases mem_placeRing hc with rfl | rfl | hc'
  · exact ringOf_mle M _ (hlen _ h0) _ _
  · exact ringOf_mle M _ (hlen _ h1) _ _
  · exact hst c hc'
end Mle
theorem multiaffine_iff_mle (M : ℕ) (c : StackClaim6) : c.Multiaffine M ↔ Claim.Mle M c := by
  constructor
  · intro h y
    rw [h (List.ofFn y) (by simp), ← (bitsOf_bijective M).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [boolPt_eq, eqPt_ofFn]
  · intro h pt hpt
    obtain ⟨y, rfl⟩ : ∃ y : Fin M → E2, pt = List.ofFn y :=
      ⟨fun i ↦ pt[i.val]'(by rw [hpt]; exact i.2),
        List.ext_getElem (by simp [hpt]) fun i _ _ ↦ by simp⟩
    rw [h y, ← (bitsOf_bijective M).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [boolPt_eq, eqPt_ofFn]
section Dsl
def outOf33 (c : Fin 33 → E) : X6 × E2 :=
  (((fun i ↦ e2OfE (c ⟨i, by omega⟩), fun j ↦ e2OfE (c ⟨8 + j, by omega⟩)),
    (fun j ↦ e2OfE (c ⟨16 + j, by omega⟩), fun j ↦ e2OfE (c ⟨24 + j, by omega⟩))), e2OfE (c 32))
theorem ringOut6_ofFn (c : Fin 33 → E) : ringOut6 (List.ofFn c) = outL (outOf33 c) := by
  simp only [ringOut6, outL, outOf33, Prod.mk.injEq]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  all_goals first
    | (apply List.ext_getElem (by simp); intro i h1 h2; simp)
    | simp
theorem card_powOK_outOf33_le {g : ℕ} (hg : g ≤ 64) (B : X6 × E2 → Prop) [DecidablePred B] :
    (univ.filter fun c : Fin 33 → E ↦ powOK g (c 0) ∧ B (outOf33 c)).card ≤
      2 ^ (64 - g) * (2 ^ 64) ^ 32 * (univ.filter B).card := by
  classical
  let Ψ : (Fin 33 → E2) → X6 × E2 := fun y ↦
    (((fun i ↦ y ⟨i, by omega⟩, fun j ↦ y ⟨8 + j, by omega⟩),
      (fun j ↦ y ⟨16 + j, by omega⟩, fun j ↦ y ⟨24 + j, by omega⟩)), y 32)
  let Y := univ.filter fun y : Fin 33 → E2 ↦ B (Ψ y)
  let Ks := univ.filter fun k : Fin 33 → K ↦ kToNat (k 0) < 2 ^ (64 - g)
  have h1 : (univ.filter fun c : Fin 33 → E ↦ powOK g (c 0) ∧ B (outOf33 c)).card ≤
      (Y ×ˢ Ks).card := by
    refine Finset.card_le_card_of_injOn (fun c ↦ (fun i ↦ e2OfE (c i), fun i ↦ (c i).limb 2))
      (fun c hc ↦ ?_) (fun c _ c' _ he ↦ ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Y, Ks]
      exact ⟨hc.2, (powOK_iff_lane2 hg _).mp hc.1⟩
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
  have hK : Ks.card ≤ 2 ^ (64 - g) * (2 ^ 64) ^ 32 := by
    refine (Finset.card_le_card_of_injOn (fun k ↦ (k 0, fun i : Fin 32 ↦ k i.succ))
      (t := (univ.filter fun x : K ↦ kToNat x < 2 ^ (64 - g)) ×ˢ univ)
      (fun k hk ↦ ?_) (fun k _ k' _ he ↦ ?_)).trans ?_
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Ks] at hk
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Finset.coe_univ, Set.mem_univ, and_true]
      exact hk
    · funext t
      refine Fin.cases ?_ (fun i ↦ ?_) t
      · exact congrArg Prod.fst he
      · exact congrFun (congrArg Prod.snd he) i
    · rw [Finset.card_product, card_kToNat_lt (by omega), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
      simp only [BF64.card_bf64, le_refl]
  rw [Finset.card_product] at h1
  calc _ ≤ Y.card * Ks.card := h1
    _ ≤ (univ.filter B).card * (2 ^ (64 - g) * (2 ^ 64) ^ 32) := Nat.mul_le_mul hY hK
    _ = _ := by ring
theorem two_inv_pow_mul_two_pow' (m n : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ^ (m + n) * 2 ^ m = 2⁻¹ ^ n := by
  rw [pow_add, mul_comm ((2 : ℝ≥0∞)⁻¹ ^ m), mul_assoc, ← mul_pow,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
theorem escape_arith33 (L n g : ℕ) (hg : g ≤ 64) :
    (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 *
        ((L : ℝ≥0∞) * ((2 ^ (64 - g) * (2 ^ 64) ^ 32 * (n * (2 ^ 128) ^ 32) : ℕ) : ℝ≥0∞)) =
      grpEpsE L n g := by
  rw [card_E, grpEpsE]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have key : ((2 : ℝ≥0∞) ^ 192)⁻¹ ^ 33 * (2 ^ (64 - g) * (2 ^ 64) ^ 32 * (2 ^ 128) ^ 32) =
      2⁻¹ ^ g * (2 ^ 128)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      show 192 * 33 = (64 - g + 64 * 32 + 128 * 32) + (g + 128) by omega,
      two_inv_pow_mul_two_pow', pow_add]
  calc _ = (L : ℝ≥0∞) * (n * (((2 : ℝ≥0∞) ^ 192)⁻¹ ^ 33 *
          (2 ^ (64 - g) * (2 ^ 64) ^ 32 * (2 ^ 128) ^ 32))) := by ring
    _ = _ := by rw [key]; ring
variable {β : Type}
end Dsl
open Classical in
theorem listSpec_of {α : Type} {p : VerifierProgram α} {L₀ : ℕ} {Pre' : Stack → Prop}
    {Post' : α → Stack → Prop} {Q : α → Prop}
    (H : ∀ {β : Type} [Finite β] (C : List Ev → Set β), Stable C → (∀ hh, (C hh).ncard ≤ L₀) →
      ∀ (stk : β → Stack),
        Nonempty (Spec p (Doomed C (fun q ↦ Pre' (stk q) ∧ True))
          (fun out hist ↦ Q out ∧ Doomed C (fun q ↦ Post' out (stk q) ∧ True) hist) εI 0 0))
    (C : List Ev → Set Stack) (G : List Ev → Prop) (hG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀)
    (hfin : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ L₀) :
    Nonempty (Spec p (fun h ↦ G h ∧ Doomed C Pre' h) (fun out h ↦ Q out ∧ Doomed C (Post' out) h)
      εI 0 0) := by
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
        Doomed (fun _ ↦ (Set.univ : Set ↥(C' h₀))) (fun q ↦ Post' out q.1 ∧ True) hist) εI 0 0 :=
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
  · intro h₀ hP
    exact ⟨hP.1, (S h₀).start_D h₀ fun q _ hq ↦ hP.2 q.1 q.2.2 hq.1⟩
  · intro h₀ hP
    simp only [if_pos hP.1]
    exact (S h₀).start_V h₀ fun q _ hq ↦ hP.2 q.1 q.2.2 hq.1
  · intro h₀ l k x hl ha hD
    exact ⟨hD.1, (S h₀).read x hl ha hD.2⟩
  · intro h₀ l b k hl ha hD
    exact ⟨hD.1, (S h₀).grind hl ha hD.2⟩
  · intro h₀ l ht w k word hl ha hw hD
    exact ⟨hD.1, (S h₀).commit word hl ha hw hD.2⟩
  · intro h₀ l k hl ha
    by_cases hg : G h₀
    · simp only [if_pos hg]
      exact (S h₀).sample hl ha
    · simp only [if_neg hg]
      rw [Finset.sum_const, Finset.card_univ, nsmul_one]
      exact le_of_eq (ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _))
  · intro h₀ l i ps k rows hl ha hans
    by_cases hg : G h₀
    · simp only [if_pos hg]
      exact (S h₀).query hl ha hans
    · simp only [if_neg hg, le_refl]
  · intro h₀ l q hl ha hm hD
    by_cases hg : G h₀
    · simp only [if_pos hg]
      exact (S h₀).moveEnd hl ha hm fun h ↦ hD ⟨hg, h⟩
    · simp only [if_neg hg, le_refl]
  · intro h₀ l a hl ha hD
    by_cases hg : G h₀
    · simp only [if_pos hg]
      exact (S h₀).retEnd hl ha fun h ↦ hD ⟨hg, h⟩
    · simp only [if_neg hg, le_refl]
  · intro h₀ l a hl ha hD
    simp only [if_pos hD.1]
    exact (S h₀).retDoom hl ha hD.2
  · intro h₀ l a hl ha hD
    refine ⟨((S h₀).post hl ha hD.2).1, fun q hq hh ↦ ?_⟩
    rw [hG h₀ l hD.1] at hq
    exact ((S h₀).post hl ha hD.2).2 ⟨q, hD.1, hq⟩ (Set.mem_univ _) ⟨hh, trivial⟩
  · intro h₀ l hl hne hm hD
    simp only [if_pos hD.1]
    exact (S h₀).bound hl hne hm hD.2
end Lvm6
end ScopeLvm6AsmRing
section ScopeLvm6TyFollows
set_option autoImplicit false
namespace Lvm6.Ty
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Mb
open Lvm6 (Op Follows opsOf)
open Lvm.Typed (xVars yVars)
section FollowsP
variable {α β : Type}
def FollowsP (P : α → Prop) : VerifierProgram α → List Op → Prop
  | .ret a, os => os = [] ∧ P a
  | .fail, _ => True
  | .grind _ _, _ => False
  | .read k, os => os.head? = some .rd ∧ ∀ x, FollowsP P (k x) os.tail
  | .sample k, os => os.head? = some .smp ∧ ∀ c, FollowsP P (k c) os.tail
  | .commit ht w k, os => os.head? = some (.cap ht w) ∧ FollowsP P k os.tail
  | .query i _ k, os => os.head? = some (.opn i) ∧ ∀ r, FollowsP P (k r) os.tail
theorem FollowsP.bind {P : α → Prop} {Q : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {o₁ o₂ : List Op} (hp : FollowsP P p o₁) (hf : ∀ a, P a → FollowsP Q (f a) o₂) :
    FollowsP Q (p >>= f) (o₁ ++ o₂) := by
  show FollowsP Q (p.bind f) (o₁ ++ o₂)
  induction p generalizing o₁ with
  | ret a =>
    obtain ⟨h, hP⟩ := hp
    subst h; exact hf a hP
  | fail => trivial
  | grind _ _ _ => exact hp.elim
  | read k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, fun x ↦ ih x (h2 x)⟩
  | sample k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, fun c ↦ ih c (h2 c)⟩
  | commit ht w k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, ih h2⟩
  | query i ps k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, fun r ↦ ih r (h2 r)⟩
theorem fp_ret {P : α → Prop} (a : α) (h : P a) : FollowsP P (pure a) [] := ⟨rfl, h⟩
theorem FollowsP.bind_eq {P : α → Prop} {Q : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {o₁ o₂ os : List Op} (hp : FollowsP P p o₁) (hf : ∀ a, P a → FollowsP Q (f a) o₂) (h : o₁ ++ o₂ = os) :
    FollowsP Q (p >>= f) os := h ▸ FollowsP.bind hp hf
theorem fp_require (c : Prop) {_ : Decidable c} : FollowsP (fun _ ↦ True) (VerifierProgram.require c) [] := by
  unfold VerifierProgram.require; split
  · exact ⟨rfl, trivial⟩
  · trivial
theorem fp_readScalar : FollowsP (fun _ ↦ True) VerifierProgram.readScalar [.rd] := ⟨rfl, fun _ ↦ ⟨rfl, trivial⟩⟩
theorem fp_sampleChallenge : FollowsP (fun _ ↦ True) VerifierProgram.sampleChallenge [.smp] :=
  ⟨rfl, fun _ ↦ ⟨rfl, trivial⟩⟩
end FollowsP
abbrev gOps : List Op := [.rd, .smp]
theorem fp_e2Read : FollowsP (fun _ ↦ True) e2Read [.rd] := by
  unfold e2Read
  exact FollowsP.bind_eq fp_readScalar (fun x _ ↦ fp_ret (P := fun _ : E2 ↦ True) (e2OfE x) trivial) rfl
theorem fp_e2Reads : ∀ n, FollowsP (fun xs : List E2 ↦ xs.length = n) (e2Reads n) (List.replicate n .rd)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    unfold e2Reads
    exact FollowsP.bind_eq fp_e2Read (fun x _ ↦ FollowsP.bind_eq (fp_e2Reads n)
      (fun xs hxs ↦ fp_ret (P := fun xs : List E2 ↦ xs.length = n + 1) (x :: xs) (by simp [hxs])) rfl)
      (by simp [List.replicate_succ])
theorem fp_e2Sample (g : ℕ) : FollowsP (fun _ ↦ True) (e2Sample g) gOps := by
  unfold e2Sample
  exact FollowsP.bind_eq fp_readScalar (fun _ _ ↦ FollowsP.bind_eq fp_sampleChallenge (fun c _ ↦
    FollowsP.bind_eq (fp_require _) (fun _ _ ↦ fp_ret (P := fun _ : E2 ↦ True) (e2OfE c) trivial) rfl) rfl) rfl
theorem fp_e2Samples (g : ℕ) : ∀ n, FollowsP (fun xs : List E2 ↦ xs.length = n) (e2Samples g n)
    (List.replicate n gOps).flatten
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    unfold e2Samples
    exact FollowsP.bind_eq (fp_e2Sample g) (fun x _ ↦ FollowsP.bind_eq (fp_e2Samples g n)
      (fun xs hxs ↦ fp_ret (P := fun xs : List E2 ↦ xs.length = n + 1) (x :: xs) (by simp [hxs])) rfl)
      (by simp [List.replicate_succ])
theorem fp_roundPolyE2 (count : ℕ) (hc : 2 ≤ count) (claim : E2) (mode : Option E2) :
    FollowsP (fun _ ↦ True) (roundPolyE2 count claim mode) (List.replicate (count - 1) .rd) := by
  cases mode with
  | none =>
    unfold roundPolyE2
    exact FollowsP.bind_eq fp_e2Read (fun c0 _ ↦ FollowsP.bind_eq (fp_e2Reads (count - 2)) (fun tail _ ↦
      fp_ret (P := fun _ ↦ True) (c0 :: (claim + sumF tail) :: tail) trivial) rfl)
      (by rw [show count - 1 = count - 2 + 1 by omega, List.replicate_succ]; simp)
  | some r =>
    unfold roundPolyE2
    exact FollowsP.bind_eq (fp_e2Reads (count - 1)) (fun tail _ ↦
      fp_ret (P := fun _ ↦ True) ((claim + r * sumF tail) :: tail) trivial) (by simp)
abbrev rdOps (count : ℕ) : List Op := List.replicate (count - 1) .rd ++ gOps
theorem fp_sumcheckE2 (g count : ℕ) (hc : 2 ≤ count) : ∀ (modes : List (Option E2)) (claim : E2),
    FollowsP (fun rf : List E2 × E2 ↦ rf.1.length = modes.length) (sumcheckE2 g claim count modes)
      (List.replicate modes.length (rdOps count)).flatten
  | [], _ => ⟨rfl, rfl⟩
  | m :: ms, claim => by
    unfold sumcheckE2
    exact FollowsP.bind_eq (fp_roundPolyE2 count hc claim m) (fun msg _ ↦ FollowsP.bind_eq (fp_e2Sample g)
      (fun c _ ↦ FollowsP.bind_eq (fp_sumcheckE2 g count hc ms _) (fun res hres ↦
        fp_ret (P := fun rf : List E2 × E2 ↦ rf.1.length = (m :: ms).length) (c :: res.1, res.2)
          (by simp [hres])) rfl) rfl) (by simp [List.replicate_succ, List.append_assoc])
def NoLev : Lvm6.V.Item → Bool
  | .cap _ => false
  | .pos _ _ => false
  | _ => true
theorem opsOf_noLev (L L' : List Lvm6.V.Lev) : ∀ (l : List Lvm6.V.Item), (∀ it ∈ l, NoLev it = true) →
    opsOf L l = opsOf L' l
  | [], _ => rfl
  | it :: l, h => by
    have ih := opsOf_noLev L L' l fun it' hit' ↦ h it' (List.mem_cons_of_mem _ hit')
    have hit := h it List.mem_cons_self
    show Lvm6.PO.item L it ++ opsOf L l = Lvm6.PO.item L' it ++ opsOf L' l
    rw [ih]
    cases it <;> simp_all [NoLev, Lvm6.V.Prims.item]
end Lvm6.Ty
end ScopeLvm6TyFollows
section ScopeLvm6QDStmt
set_option autoImplicit false
namespace Lvm6.QD
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed
open Lvm6 (Item rep rnd)
open Lvm6.QK (LEv layItems EvMatch PowLay ev2 kv lk)
open Lvm6.Ty (TInst6 zeroProgE wireProgE accProgE lineE hEvalE AccOkE PhiQE TGoodE
  phiVarsE relayRounds gTau gZero gGamma gWire gKappa gT entsE)
def sB : ℕ := 31 * 2 ^ 11
def sigLog : ℕ := 11
def StreamRegs6 (Ti : TInst6) : Prop :=
  ∃ bs bg, Ti.lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨bs, relayRounds, .sflat⟩] ∧
    Ti.lay.yregs.filter (fun r ↦ r.src == .sigma) = [⟨bg, sigLog, .sigma⟩] ∧
    (∀ p < 2 ^ relayRounds, Ti.sflatW (bs + p) = p) ∧ (∀ j < 2 ^ sigLog, Ti.sigmaW (bg + j) = sB + j)
def pubBase (Ti : TInst6) : ℕ := ((Ti.lay.yregs.find? fun r ↦ r.src == .pub).map (·.base)).getD 0
def TyLayOk (Ti : TInst6) : Prop :=
  StreamRegs6 Ti ∧ Ti.lay.yregs.filter (fun r ↦ r.src == .pub) = [⟨pubBase Ti, 10, .pub⟩] ∧
    ∀ r ∈ Ti.lay.yregs, r.src ≠ .qlt
def zeroItems : List Item := rep xVars [.G gTau] ++ rep xVars (rnd 2 gZero) ++ [.E 3]
def wireItems : List Item := [.G gGamma] ++ rep yVars (rnd 2 gWire) ++ [.E 4, .E 4]
structure ZeroOutC where
  rx : List C2
  abc : List C2
structure WireOutC where
  ry : List C2
  vs : List C2
  rv : List C2
end Lvm6.QD
end ScopeLvm6QDStmt
section ScopeLvm6QKRound
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)
variable {c : Ctx} {M : Mem}
theorem ev2_mul {r a b d : C2} (h : r.val M = a.val M * b.val M + d.val M) :
    ev2 M r = ev2 M a * ev2 M b + ev2 M d := by
  simp only [ev2, h, FE2.toE2_add, FE2.fe2_mul_eq]
theorem ev2_add {r a b : C2} (h : r.val M = a.val M + b.val M) : ev2 M r = ev2 M a + ev2 M b := by
  simp only [ev2, h, FE2.toE2_add]
theorem rep_succ (n : ℕ) (l : List Item) : rep (n + 1) l = l ++ rep n l := rfl
theorem lay_rnd2 (g q : ℕ) (rest : List Item) :
    layItems (rnd 2 g ++ rest) q = [.e q, .e (q + 2), .k (q + 4), .d (q + 5) g] ++
      layItems rest (q + 14) := by
  simp [rnd, layItems, List.range_succ]
theorem lay_rnd3 (g q : ℕ) (rest : List Item) :
    layItems (rnd 3 g ++ rest) q = [.e q, .e (q + 2), .e (q + 4), .k (q + 6), .d (q + 7) g] ++
      layItems rest (q + 16) := by
  simp [rnd, layItems, List.range_succ]
theorem runs_plain3 (g : ℕ) (hg : g ≤ 64) (q : ℕ) (claim : E2) :
    Runs M [.e q, .e (q + 2), .k (q + 4), .d (q + 5) g]
      (roundPolyE2 3 claim none >>= fun msg ↦ e2Sample g >>= fun ch ↦ pure (msg, ch))
      (fun res ↦ res = ([ev2 M (ld2 q), claim + ev2 M (ld2 (q + 2)), ev2 M (ld2 (q + 2))],
        ev2 M (ld2 (q + 5)))) := by
  refine runs_bind' (l₁ := [_, _]) (P := fun msg ↦ msg = [ev2 M (ld2 q), claim + ev2 M (ld2 (q + 2)),
    ev2 M (ld2 (q + 2))]) rfl ?_ fun msg hmsg ↦ runs_bind' (l₂ := []) rfl
    (runs_e2Sample M hg (q + 4)) fun ch hch ↦ runs_pure (by rw [hmsg, hch])
  refine runs_bind' (l₁ := [_]) rfl (runs_e2Read M q) fun c0 hc0 ↦ runs_bind' (l₂ := []) rfl
    (runs_e2Reads M 1 (q + 2)) fun tl htl ↦ runs_pure ?_
  simp [hc0, htl, scal, sumF]
theorem sc2_runs (g : ℕ) (hg : g ≤ 64) : ∀ (R q : ℕ) (claim : C2),
    Hs c M (sc2 R q claim) fun o ↦
      Runs M (layItems (rep R (rnd 2 g)) q) (sumcheckE2 g (ev2 M claim) 3 (List.replicate R none))
        (fun res ↦ res.1 = o.1.map (ev2 M) ∧ res.2 = ev2 M o.2)
  | 0, q, claim => hs_pure (runs_pure ⟨rfl, rfl⟩)
  | R + 1, q, claim => by
    refine hs_bind (hs_scRound2 q claim) fun rc ⟨h1, h2⟩ ↦
      hs_bind (sc2_runs g hg R (q + roundLanes2) rc.2) fun res hres ↦ hs_pure ?_
    rw [rep_succ, lay_rnd2]
    show Runs M _ (roundPolyE2 3 (ev2 M claim) none >>= fun msg ↦ e2Sample g >>= fun ch ↦
      sumcheckE2 g (polyEvalF msg ch) 3 (List.replicate R none) >>= fun r ↦ pure (ch :: r.1, r.2)) _
    have e : (roundPolyE2 3 (ev2 M claim) none >>= fun msg ↦ e2Sample g >>= fun ch ↦
        sumcheckE2 g (polyEvalF msg ch) 3 (List.replicate R none) >>= fun r ↦ pure (ch :: r.1, r.2)) =
        ((roundPolyE2 3 (ev2 M claim) none >>= fun msg ↦ e2Sample g >>= fun ch ↦ pure (msg, ch)) >>=
          fun mc ↦ sumcheckE2 g (polyEvalF mc.1 mc.2) 3 (List.replicate R none) >>= fun r ↦
            pure (mc.2 :: r.1, r.2)) := by
      simp only [bind_assoc, pure_bind]
    rw [e]
    refine runs_bind' (l₂ := layItems (rep R (rnd 2 g)) (q + 14)) rfl (runs_plain3 g hg q _)
      fun mc hmc ↦ ?_
    have hv : polyEvalF mc.1 mc.2 = ev2 M rc.2 := by
      rw [hmc]
      simp only [ev2, h2, polyEvalF, List.foldr, scStep2, FE2.toE2_add, FE2.fe2_mul_eq]
      ring
    rw [hv]
    refine runs_bind' (l₂ := []) (List.append_nil _).symm hres fun r hr ↦ runs_pure ?_
    rw [hr.1, hr.2, h1, hmc]
    exact ⟨rfl, rfl⟩
def sc4Round (q : ℕ) (claim : C2) : BM (C2 × C2) :=
  let c0 := ld2 q
  let c2 := ld2 (q + 2)
  let c3 := ld2 (q + 4)
  let r := ld2 (q + 7)
  g2Add claim c2 >>= fun s ↦ g2Add s c3 >>= fun c1 ↦ g2Mul c3 r c2 >>= fun t ↦
    g2Mul t r c1 >>= fun t' ↦ g2Mul t' r c0 >>= fun nc ↦ pure (r, nc)
def sc4 : ℕ → ℕ → C2 → BM (List C2 × C2)
  | 0, _, claim => pure ([], claim)
  | R + 1, q, claim => sc4Round q claim >>= fun rc ↦ sc4 R (q + 16) rc.2 >>= fun res ↦
    pure (rc.1 :: res.1, res.2)
theorem runs_plain4 (g : ℕ) (hg : g ≤ 64) (q : ℕ) (claim : E2) :
    Runs M [.e q, .e (q + 2), .e (q + 4), .k (q + 6), .d (q + 7) g]
      (roundPolyE2 4 claim none >>= fun msg ↦ e2Sample g >>= fun ch ↦ pure (msg, ch))
      (fun res ↦ res = ([ev2 M (ld2 q), claim + ev2 M (ld2 (q + 2)) + ev2 M (ld2 (q + 4)),
        ev2 M (ld2 (q + 2)), ev2 M (ld2 (q + 4))], ev2 M (ld2 (q + 7)))) := by
  refine runs_bind' (l₁ := [_, _, _]) (P := fun msg ↦ msg = [ev2 M (ld2 q),
    claim + ev2 M (ld2 (q + 2)) + ev2 M (ld2 (q + 4)), ev2 M (ld2 (q + 2)), ev2 M (ld2 (q + 4))])
    rfl ?_ fun msg hmsg ↦ runs_bind' (l₂ := []) rfl (runs_e2Sample M hg (q + 6)) fun ch hch ↦
      runs_pure (by rw [hmsg, hch])
  refine runs_bind' (l₁ := [_]) rfl (runs_e2Read M q) fun c0 hc0 ↦ runs_bind' (l₂ := []) rfl
    (runs_e2Reads M 2 (q + 2)) fun tl htl ↦ runs_pure ?_
  simp only [hc0, htl, scal, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, sumF, List.foldl, zero_add]
  ring_nf
theorem hs_sc4Round (q : ℕ) (claim : C2) :
    Hs c M (sc4Round q claim) (fun rc ↦ rc.1 = ld2 (q + 7) ∧
      ev2 M rc.2 = ((ev2 M (ld2 (q + 4)) * ev2 M (ld2 (q + 7)) + ev2 M (ld2 (q + 2))) *
        ev2 M (ld2 (q + 7)) + (ev2 M claim + ev2 M (ld2 (q + 2)) + ev2 M (ld2 (q + 4)))) *
          ev2 M (ld2 (q + 7)) + ev2 M (ld2 q)) :=
  hs_bind (hs_g2Add _ _) fun s hs ↦ hs_bind (hs_g2Add _ _) fun c1 hc1 ↦
    hs_bind (hs_g2Mul _ _ _) fun t ht ↦ hs_bind (hs_g2Mul _ _ _) fun t' ht' ↦
      hs_bind (hs_g2Mul _ _ _) fun nc hnc ↦ hs_pure ⟨rfl, by
        rw [ev2_mul hnc, ev2_mul ht', ev2_mul ht, ev2_add hc1, ev2_add hs]⟩
theorem lay_rnd3' (g q : ℕ) (R : ℕ) :
    layItems (rep (R + 1) (rnd 3 g)) q = [.e q, .e (q + 2), .e (q + 4), .k (q + 6), .d (q + 7) g] ++
      layItems (rep R (rnd 3 g)) (q + 16) := by
  rw [rep_succ, lay_rnd3]
theorem sc4_runs (g : ℕ) (hg : g ≤ 64) : ∀ (R q : ℕ) (claim : C2),
    Hs c M (sc4 R q claim) fun o ↦
      Runs M (layItems (rep R (rnd 3 g)) q) (sumcheckE2 g (ev2 M claim) 4 (List.replicate R none))
        (fun res ↦ res.1 = o.1.map (ev2 M) ∧ res.2 = ev2 M o.2)
  | 0, q, claim => hs_pure (runs_pure ⟨rfl, rfl⟩)
  | R + 1, q, claim => by
    refine hs_bind (hs_sc4Round q claim) fun rc ⟨h1, h2⟩ ↦
      hs_bind (sc4_runs g hg R (q + 16) rc.2) fun res hres ↦ hs_pure ?_
    rw [lay_rnd3']
    show Runs M _ (roundPolyE2 4 (ev2 M claim) none >>= fun msg ↦ e2Sample g >>= fun ch ↦
      sumcheckE2 g (polyEvalF msg ch) 4 (List.replicate R none) >>= fun r ↦ pure (ch :: r.1, r.2)) _
    have e : (roundPolyE2 4 (ev2 M claim) none >>= fun msg ↦ e2Sample g >>= fun ch ↦
        sumcheckE2 g (polyEvalF msg ch) 4 (List.replicate R none) >>= fun r ↦ pure (ch :: r.1, r.2)) =
        ((roundPolyE2 4 (ev2 M claim) none >>= fun msg ↦ e2Sample g >>= fun ch ↦ pure (msg, ch)) >>=
          fun mc ↦ sumcheckE2 g (polyEvalF mc.1 mc.2) 4 (List.replicate R none) >>= fun r ↦
            pure (mc.2 :: r.1, r.2)) := by
      simp only [bind_assoc, pure_bind]
    rw [e]
    refine runs_bind' (l₂ := layItems (rep R (rnd 3 g)) (q + 16)) rfl (runs_plain4 g hg q _)
      fun mc hmc ↦ ?_
    have hv : polyEvalF mc.1 mc.2 = ev2 M rc.2 := by
      rw [hmc, h2]
      simp only [polyEvalF, List.foldr]
      ring
    rw [hv]
    refine runs_bind' (l₂ := []) (List.append_nil _).symm hres fun r hr ↦ runs_pure ?_
    rw [hr.1, hr.2, h1, hmc]
    exact ⟨rfl, rfl⟩
def eqRound6 (q : ℕ) (value r : C2) : BM (C2 × C2) :=
  let c1 := ld2 q
  let c2 := ld2 (q + 2)
  let ch := ld2 (q + 5)
  g2Add c1 c2 >>= fun s ↦ g2Mul r s value >>= fun c0 ↦ g2Mul c2 ch c1 >>= fun t ↦
    g2Mul t ch c0 >>= fun nv ↦ pure (ch, nv)
def eqRounds6 : ℕ → C2 → List C2 → BM (C2 × List C2)
  | _, value, [] => pure (value, [])
  | q, value, r :: rs => eqRound6 q value r >>= fun rc ↦ eqRounds6 (q + 14) rc.2 rs >>= fun res ↦
    pure (res.1, rc.1 :: res.2)
theorem hs_eqRound6 (q : ℕ) (value r : C2) :
    Hs c M (eqRound6 q value r) (fun rc ↦ rc.1 = ld2 (q + 5) ∧
      ev2 M rc.2 = (ev2 M (ld2 (q + 2)) * ev2 M (ld2 (q + 5)) + ev2 M (ld2 q)) * ev2 M (ld2 (q + 5)) +
        (ev2 M r * (ev2 M (ld2 q) + ev2 M (ld2 (q + 2))) + ev2 M value)) :=
  hs_bind (hs_g2Add _ _) fun s hs ↦ hs_bind (hs_g2Mul _ _ _) fun c0 hc0 ↦
    hs_bind (hs_g2Mul _ _ _) fun t ht ↦ hs_bind (hs_g2Mul _ _ _) fun nv hnv ↦ hs_pure ⟨rfl, by
      rw [ev2_mul hnv, ev2_mul ht, ev2_mul hc0, ev2_add hs]⟩
theorem runs_eqMsg (g : ℕ) (hg : g ≤ 64) (q : ℕ) (value r : E2) :
    Runs M [.e q, .e (q + 2), .k (q + 4), .d (q + 5) g]
      (roundPolyE2 3 value (some r) >>= fun msg ↦ e2Sample g >>= fun ch ↦ pure (msg, ch))
      (fun res ↦ res = ([value + r * (ev2 M (ld2 q) + ev2 M (ld2 (q + 2))), ev2 M (ld2 q),
        ev2 M (ld2 (q + 2))], ev2 M (ld2 (q + 5)))) := by
  refine runs_bind' (l₁ := [_, _]) (P := fun msg ↦ msg = [value + r * (ev2 M (ld2 q) +
    ev2 M (ld2 (q + 2))), ev2 M (ld2 q), ev2 M (ld2 (q + 2))]) rfl ?_ fun msg hmsg ↦
      runs_bind' (l₂ := []) rfl (runs_e2Sample M hg (q + 4)) fun ch hch ↦
        runs_pure (by rw [hmsg, hch])
  refine runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Reads M 2 q) fun tl htl ↦
    runs_pure ?_
  simp only [htl, scal, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, sumF, List.foldl, zero_add, mul_zero, add_zero]
theorem eqRounds6_runs (g : ℕ) (hg : g ≤ 64) : ∀ (q : ℕ) (value : C2) (rs : List C2),
    Hs c M (eqRounds6 q value rs) fun o ↦
      Runs M (layItems (rep rs.length (rnd 2 g)) q) (packRoundsN g (rs.map (ev2 M)) (ev2 M value))
        (fun res ↦ res.1 = ev2 M o.1 ∧ res.2 = o.2.map (ev2 M))
  | q, value, [] => hs_pure (runs_pure ⟨rfl, rfl⟩)
  | q, value, r :: rs => by
    refine hs_bind (hs_eqRound6 q value r) fun rc ⟨h1, h2⟩ ↦
      hs_bind (eqRounds6_runs g hg (q + 14) rc.2 rs) fun res hres ↦ hs_pure ?_
    rw [List.length_cons, rep_succ, lay_rnd2]
    show Runs M _ (roundPolyE2 3 (ev2 M value) (some (ev2 M r)) >>= fun msg ↦ e2Sample g >>= fun ch ↦
      packRoundsN g (rs.map (ev2 M)) (polyEvalF msg ch) >>= fun res ↦ pure (res.1, ch :: res.2)) _
    have e : (roundPolyE2 3 (ev2 M value) (some (ev2 M r)) >>= fun msg ↦ e2Sample g >>= fun ch ↦
        packRoundsN g (rs.map (ev2 M)) (polyEvalF msg ch) >>= fun res ↦ pure (res.1, ch :: res.2)) =
        ((roundPolyE2 3 (ev2 M value) (some (ev2 M r)) >>= fun msg ↦ e2Sample g >>= fun ch ↦
          pure (msg, ch)) >>= fun mc ↦ packRoundsN g (rs.map (ev2 M)) (polyEvalF mc.1 mc.2) >>=
            fun res ↦ pure (res.1, mc.2 :: res.2)) := by
      simp only [bind_assoc, pure_bind]
    rw [e]
    refine runs_bind' (l₂ := layItems (rep rs.length (rnd 2 g)) (q + 14)) rfl
      (runs_eqMsg g hg q _ _) fun mc hmc ↦ ?_
    have hv : polyEvalF mc.1 mc.2 = ev2 M rc.2 := by
      rw [hmc, h2]
      simp only [polyEvalF, List.foldr]
      ring
    rw [hv]
    refine runs_bind' (l₂ := []) (List.append_nil _).symm hres fun r' hr ↦ runs_pure ?_
    rw [hr.1, hr.2, h1, hmc]
    exact ⟨rfl, rfl⟩
end Lvm6.QK
end ScopeLvm6QKRound
section ScopeLvm6XFront6Run
set_option autoImplicit false
namespace Lvm6.X
open RecursionFast Lvm Lvm.X Lvm.FS
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
inductive Src
  | rd (off w : ℕ)
  | smp (p : ℕ)
  | cap
  | opn
  deriving DecidableEq, Inhabited
section Walk
variable (cO oc : ℕ → ℕ → ℕ) (t : ℕ → ℕ)
def opnB (cs : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ :=
  match cs[i]? with
  | some (ht, w, lv) => t i * (8 * min (oc ht w) w + 32 * (ht - lv))
  | none => 0
def msgsOp : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → ℕ → List Op → List (ℕ × ℕ)
  | _, _, _, _, [] => []
  | cs, ws, o, b, .rd :: os => msgsOp cs ws.tail (o + ws.getD 0 8) (b + ws.getD 0 8) os
  | cs, ws, o, b, .smp :: os => (o - b, b) :: msgsOp cs ws o 0 os
  | cs, ws, o, b, .cap ht w :: os =>
    msgsOp (cs ++ [(ht, w, cO ht w)]) ws (o + 32 * 2 ^ cO ht w) (b + 32 * 2 ^ cO ht w) os
  | cs, ws, o, b, .opn i :: os => msgsOp cs ws (o + opnB oc t cs i) b os
def capsOp : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → List Op → List (ℕ × ℕ × ℕ)
  | _, _, _, [] => []
  | cs, ws, o, .rd :: os => capsOp cs ws.tail (o + ws.getD 0 8) os
  | cs, ws, o, .smp :: os => capsOp cs ws o os
  | cs, ws, o, .cap ht w :: os => (ht, w, o) :: capsOp (cs ++ [(ht, w, cO ht w)]) ws (o + 32 * 2 ^ cO ht w) os
  | cs, ws, o, .opn i :: os => capsOp cs ws (o + opnB oc t cs i) os
def contigOp : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → List Op → Bool
  | _, _, _, [] => true
  | cs, ws, b, .rd :: os => contigOp cs ws.tail (b + ws.getD 0 8) os
  | cs, ws, _, .smp :: os => contigOp cs ws 0 os
  | cs, ws, b, .cap ht w :: os => contigOp (cs ++ [(ht, w, cO ht w)]) ws (b + 32 * 2 ^ cO ht w) os
  | cs, ws, b, .opn _ :: os => b == 0 && contigOp cs ws b os
def srcsOp : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → ℕ → List Op → List Src
  | _, _, _, _, [] => []
  | cs, ws, o, P, .rd :: os => .rd o (ws.getD 0 8) :: srcsOp cs ws.tail (o + ws.getD 0 8) P os
  | cs, ws, o, P, .smp :: os => .smp (P + 1) :: srcsOp cs ws o (P + 1) os
  | cs, ws, o, P, .cap ht w :: os => .cap :: srcsOp (cs ++ [(ht, w, cO ht w)]) ws (o + 32 * 2 ^ cO ht w) P os
  | cs, ws, o, P, .opn i :: os => .opn :: srcsOp cs ws (o + opnB oc t cs i) P os
end Walk
end Lvm6.X
end ScopeLvm6XFront6Run
