import Lvm6WhirProg
import Lvm6StmtPhase
import PackedBundle0176

section BroadPackedBundle0183
section ScopeLvmWhirParamsJ23


-- The packed certificate uses the affine combiner. Keep the original module dependencies.

end ScopeLvmWhirParamsJ23

section ScopeLvm6WhirOpen
-- New for lvm6 (WP W1). The deployed opening against WP S's candidate seam (CAND decision): the
-- level-0 ball of stacks (`ballD`, the decoded Johnson list of the first commitment's word), the
-- decoding of a level-0 tuple to a stack (`decD`: the low parts of its 64 lanes, read in `K`), and
-- the opening in S's `stackedSpec` form (`openSpecD`): from one commitment and doom over the ball,
-- rejection at `εI`. The decoding is exact on the ball: a tuple agreeing with the `K`-valued word on
-- more columns than its degree has `K` coefficients (`coeff_mem_range_of_agree`), so its low parts
-- are `K` values (`lowMsgF_map`).



/-!
# The opening at S's seam (W1)

* `coeff_mem_range_of_agree`: a polynomial over `E2` of degree `≤ d` with `K` values at `> d`
  points of `K` has `K` coefficients.
* `lowMsgF_map`: the low part commutes with `K → E2`.
* `decD U x`: stack word `x = r + 2^18·slot` is `lowMsg_18(U_slot)(r)` in `K`.
* `ballD h`: the decoded tuples of degree `≤ 2^18 + 5` agreeing with the first commitment's word on
  `≥ 746,798` columns. **`hholdD`**: on the ball, `den (w₀ cl) U = cl.2 → cl.Holds 24 (decD U)`.
* **`openSpecD`**: S's `stackedSpec` body at `P17` with `I.ball := ballD`, for a claim whose weight
  is affine in each of its 24 variables.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Polynomial Finset
open scoped ENNReal

/-! ## `K` coefficients from `K` values -/

/-- The imaginary part of a polynomial's coefficients, as a polynomial over `K`. -/
noncomputable def imPoly (P : E2[X]) : K[X] := ∑ j ∈ range (P.natDegree + 1), C (P.coeff j).im * X ^ j

theorem im_eval_algebraMap (P : E2[X]) (x : K) :
    (P.eval (algebraMap K E2 x)).im = (imPoly P).eval x := by
  rw [eval_eq_sum_range, imPoly, eval_finsetSum]
  rw [show (∑ i ∈ range (P.natDegree + 1), P.coeff i * (algebraMap K E2 x) ^ i).im =
      ∑ i ∈ range (P.natDegree + 1), (P.coeff i * (algebraMap K E2 x) ^ i).im from
    map_sum (QuadraticAlgebra.imₗ _ _ : E2 →ₗ[K] K) _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_pow, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im]
  simp

theorem natDegree_imPoly_le (P : E2[X]) : (imPoly P).natDegree ≤ P.natDegree := by
  unfold imPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

/-- **`K` values at more points than the degree force `K` coefficients.** -/
theorem coeff_mem_range_of_agree {n d : ℕ} (P : E2[X]) (hP : P.natDegree ≤ d) (pts : Fin n → K)
    (hinj : Function.Injective pts) (S : Finset (Fin n)) (hS : d < S.card)
    (hval : ∀ x ∈ S, (P.eval (algebraMap K E2 (pts x))).im = 0) (j : ℕ) :
    P.coeff j ∈ Set.range (algebraMap K E2) := by
  have h0 : imPoly P = 0 := by
    by_contra hne
    have hroots : S.card ≤ (imPoly P).roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn pts (fun x hx ↦ ?_) hinj.injOn
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot, ← im_eval_algebraMap]
      exact hval x hx
    have := (hroots.trans (Multiset.toFinset_card_le _)).trans (card_roots' _)
    have := this.trans ((natDegree_imPoly_le P).trans hP)
    omega
  refine ⟨(P.coeff j).re, QuadraticAlgebra.ext rfl ?_⟩
  rw [QuadraticAlgebra.algebraMap_im]
  by_cases hj : j ≤ P.natDegree
  · have := congrArg (fun Q ↦ Q.coeff j) h0
    simp only [imPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Ne.symm hb]) (fun h ↦ absurd
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h)] at this
    simpa using this.symm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

/-! ## The low part commutes with `K → E2` -/

theorem msgPolyF_map {κ : ℕ} (g : (Fin κ → Bool) → K) :
    msgPolyF (F := E2) κ (fun u ↦ algebraMap K E2 (g u)) = (msgPolyF (F := K) κ g).map (algebraMap K E2) := by
  simp only [msgPolyF, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.map_sum,
    Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, novelF, Polynomial.map_map,
    Algebra.algebraMap_self, RingHom.comp_id]

theorem lowMsgF_map {κ : ℕ} (hκ : κ ≤ 64) (P : K[X]) :
    lowMsgF (F := E2) κ (P.map (algebraMap K E2)) = fun u ↦ algebraMap K E2 (lowMsgF (F := K) κ P u) := by
  apply msgPolyF_injective (F := E2) hκ
  rw [msgPolyF_lowMsgF hκ, msgPolyF_map, msgPolyF_lowMsgF hκ, vanF, vanF, Algebra.algebraMap_self,
    Polynomial.map_id]
  exact (map_modByMonic (algebraMap K E2)
    (show (vanishing κ).Monic from monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _)).symm

/-! ## The level-0 decoding and the ball -/

/-- **The stack a level-0 tuple decodes to**: word `x = r + 2^17·slot` is the `K` part of
`lowMsg_17(U_slot)(r)` (bits `0..16` of `x` are `r`, bits `17..21` the slot). -/
noncomputable def decD (U : Tup E2 (0 + 5)) : Stack := fun x ↦
  (lowMsgF 17 (U fun i ↦ x.testBit (17 + i)) fun i ↦ x.testBit i).re

/-- **The level-0 ball** of a history: the stacks decoded from the tuples of degree `≤ 2^17 + 4`
agreeing with the first commitment's word on at least `532,596` columns. -/
def ballD (h : List Ev) : Set Stack :=
  {q | q ∈ ball ladD decD (532601 - 5) h}

/-- The word of commitment `0` reads `K` values. -/
theorem wordE_im (cs : List (ℕ × ℕ × Word)) (u : Fin (0 + 5) → Bool) (p : Fin (2 ^ 21)) :
    (wordE true 0 (0 + 5) 21 cs u p).im = 0 := by
  unfold wordE
  split
  · simp [laneVal, QuadraticAlgebra.algebraMap_im]
  · rfl

/-- A ball tuple's lanes have `K` coefficients. -/
theorem lane_lifts (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 5))
    (hU : DegLE (2 ^ 17 - 1 + 5) U)
    (hag : 532601 - 5 ≤ (agree (domE 21 (by norm_num)) U (wordE true 0 (0 + 5) 21 cs)).card)
    (u : Fin (0 + 5) → Bool) : U u ∈ Polynomial.lifts (algebraMap K E2) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro j
  refine coeff_mem_range_of_agree (U u) (hU u) (fun p : Fin (2 ^ 21) ↦ K.ofBits p) (fun p q hpq ↦ ?_)
    (agree (domE 21 (by norm_num)) U (wordE true 0 (0 + 5) 21 cs)) (by norm_num at hag ⊢; omega)
    (fun x hx ↦ ?_) j
  · have hp : (p : ℕ) < 2 ^ 64 := lt_of_lt_of_le p.isLt (by norm_num)
    have hq : (q : ℕ) < 2 ^ 64 := lt_of_lt_of_le q.isLt (by norm_num)
    exact Fin.ext (ofBits_injOn hp hq hpq)
  · rw [mem_agree] at hx
    have := hx u
    rw [show domE 21 (by norm_num) x = algebraMap K E2 (K.ofBits x) from rfl] at this
    rw [this, wordE_im]

/-- On the ball, the decoding is exact: `K` parts lose nothing. -/
theorem algebraMap_re_lowMsgF (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 5))
    (hU : DegLE (2 ^ 17 - 1 + 5) U)
    (hag : 532601 - 5 ≤ (agree (domE 21 (by norm_num)) U (wordE true 0 (0 + 5) 21 cs)).card)
    (u : Fin (0 + 5) → Bool) (c : Fin 17 → Bool) :
    algebraMap K E2 (lowMsgF 17 (U u) c).re = lowMsgF 17 (U u) c := by
  obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts _ |>.mp (lane_lifts cs U hU hag u)
  rw [← hQ, lowMsgF_map (by norm_num)]
  rfl

/-- The stack index of a lane and a message point. -/
noncomputable def idxD : (Fin (0 + 5) → Bool) × (Fin 17 → Bool) ≃ Fin (2 ^ 22) :=
  (Equiv.prodComm _ _).trans <| (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans <|
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).trans (bitsEquiv 22)

theorem testBit_idxD (p : (Fin (0 + 5) → Bool) × (Fin 17 → Bool)) (i : Fin 22) :
    (idxD p : ℕ).testBit i = Fin.append p.2 p.1 i := by
  rw [← bitsEquiv_symm_apply]
  simp only [idxD, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
  obtain ⟨u, c⟩ := p
  refine Fin.addCases (m := 17) (n := 5) (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp only [Fin.append_left]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_castAdd a)
  · simp only [Fin.append_right]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_natAdd b)

theorem boolPt_eq (μ x : ℕ) :
    boolPt μ x = List.ofFn fun i : Fin μ ↦ (if x.testBit i then (1 : E2) else 0) :=
  List.ext_getElem (by simp [boolPt]) fun i h1 h2 ↦ by simp [boolPt]

theorem boolPt_idxD (p : (Fin (0 + 5) → Bool) × (Fin 17 → Bool)) :
    boolPt 22 (idxD p) = bl p.2 ++ bl p.1 := by
  rw [boolPt_eq, bl, bl, ← List.ofFn_fin_append]
  congr 1
  funext i
  rw [testBit_idxD]
  refine Fin.addCases (m := 17) (n := 5) (fun a ↦ ?_) (fun b ↦ ?_) i <;>
    simp [Fin.append_left, Fin.append_right]

theorem decD_idxD (U : Tup E2 (0 + 5)) (p : (Fin (0 + 5) → Bool) × (Fin 17 → Bool)) :
    decD U (idxD p) = (lowMsgF 17 (U p.1) p.2).re := by
  have e1 : (fun i : Fin (0 + 5) ↦ (idxD p : ℕ).testBit (17 + i)) = p.1 := by
    funext i
    have := testBit_idxD p (Fin.natAdd 17 i)
    rwa [Fin.val_natAdd, Fin.append_right] at this
  have e2 : (fun i : Fin 17 ↦ (idxD p : ℕ).testBit i) = p.2 := by
    funext i
    have := testBit_idxD p (Fin.castAdd 5 i)
    rwa [Fin.val_castAdd, Fin.append_left] at this
  show (lowMsgF 17 (U fun i ↦ (idxD p : ℕ).testBit (17 + i)) fun i ↦ (idxD p : ℕ).testBit i).re = _
  rw [e1, e2]

theorem den_w₀ (cl : StackClaim6) (U : Tup E2 (0 + 5)) :
    WtE.den (w₀ cl) U = ∑ u : Fin (0 + 5) → Bool, ∑ c : Fin 17 → Bool,
      cl.1 ((bl u ++ bl c).drop 5 ++ (bl u ++ bl c).take 5) * lowMsgF 17 (U u) c := by
  show denE (m := 0 + 5) 17 (w₀ cl).2 U = _
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hp : padD (bl u ++ bl c) = bl u ++ bl c :=
    List.ext_getElem (by simp [padD, bl]) fun i h1 h2 ↦ by
      simp only [padD, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ h2]
  simp only [w₀, hp]

/-- **On the ball the weight `w₀ cl` is the claim**: `den (w₀ cl) U = cl.2 → cl.Holds 22 (dec U)`. -/
theorem hholdD (cl : StackClaim6) (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 5))
    (hU : DegLE (2 ^ 17 - 1 + 5) U)
    (hag : 532601 - 5 ≤ (agree (domE 21 (by norm_num)) U (wordE true 0 (0 + 5) 21 cs)).card)
    (hW : WtE.den (w₀ cl) U = cl.2) : cl.Holds 22 (decD U) := by
  unfold StackClaim6.Holds
  rw [← hW, den_w₀, ← idxD.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hlen : (bl u).length = 5 := by simp [bl]
  rw [boolPt_idxD, decD_idxD, algebraMap_re_lowMsgF cs U hU hag u c,
    List.drop_left' hlen, List.take_left' hlen]

/-- **The deployed opening in S's `stackedSpec` form** (CAND decision, `I.ball := ballD`): from one
commitment and no stack of the level-0 ball satisfying the claim, rejection at `εI`, for a claim
whose weight is affine in each of its 22 variables (in `w₀`'s order). -/
theorem openSpecD (cl : StackClaim6) (hma : MA 22 (w₀ cl).2) :
    Nonempty (Spec (whirP cl)
      (fun h ↦ (commits h).length = 1 ∧ Doomed ballD (fun q ↦ cl.Holds 22 q) h)
      (fun b _ ↦ b = false) Lvm6.εI 0 0) :=
  openSpecL ladD (532601 - 5) ladD_ok decD (fun q ↦ cl.Holds 22 q) (w₀ cl) cl.2 ⟨rfl, hma⟩
    fun cs U hU hag hW ↦ hholdD cl cs U hU hag hW

end Lvm6.Whir

end ScopeLvm6WhirOpen

section ScopeLvm6WhirIface
-- New for lvm6 (WP W1). The candidate seam of WP S (`OpeningIface`, CAND decision) at `P17` (the names
-- are `P18`'s until the port's rename): the level-0 ball `ballD` (W1's decoded Johnson list), the OOD
-- pair `(z₀, y₀)` read from the history after its first commitment (§6.1: `CAP(0)`, `B`, the nonce, 24
-- draws, `E(1)`), the candidates (ball members satisfying claim 0 `q̃(z₀) = y₀`), the pin (the OOD
-- answer present and at most one candidate), and `L₀ = 80` (PARAM's level-0 list).


/-!
# `OpeningIface` at `P17` (W1)

* `firstCommit h`, `oodZ h`, `oodY h`, `claim0 h = (eqPt z₀, y₀)`: the OOD pair of a history.
* `candsD`, `pinnedD`; `ballD_append`, `ballD_card` (`≤ jl = 80`), `candsD_append`.
* **`ID : OpeningIface`**; `I6 sh` (`ID` where `openKey sh`, empty elsewhere).
* `MA_w₀`: S's `Multiaffine 24` gives the level-0 table `wokE` asks.
* **`openSpec6_W1 : Stmt.openSpec6 I6 (whirAt whirP)`**.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Finset

/-! ## The OOD pair of a history -/

/-- The value of an event (draws and reads; lanes 0–1). -/
def evVal : Ev → E2
  | .sample c => e2OfE c
  | .read x => e2OfE x
  | _ => 0

/-- The position of the first commitment (the length if there is none). -/
def firstCommit : List Ev → ℕ
  | [] => 0
  | Ev.commit _ _ _ :: _ => 0
  | _ :: es => firstCommit es + 1

theorem firstCommit_lt : ∀ {h : List Ev}, commits h ≠ [] → firstCommit h < h.length
  | [], hc => absurd rfl hc
  | Ev.commit _ _ _ :: _, _ => by simp [firstCommit]
  | Ev.read _ :: es, hc => by simp only [firstCommit, List.length_cons]; have := firstCommit_lt (h := es) (by simpa [commits] using hc); omega
  | Ev.sample _ :: es, hc => by simp only [firstCommit, List.length_cons]; have := firstCommit_lt (h := es) (by simpa [commits] using hc); omega
  | Ev.grind _ :: es, hc => by simp only [firstCommit, List.length_cons]; have := firstCommit_lt (h := es) (by simpa [commits] using hc); omega
  | Ev.query _ :: es, hc => by simp only [firstCommit, List.length_cons]; have := firstCommit_lt (h := es) (by simpa [commits] using hc); omega

theorem firstCommit_append : ∀ {h : List Ev} (l : List Ev), commits h ≠ [] →
    firstCommit (h ++ l) = firstCommit h
  | [], _, hc => absurd rfl hc
  | Ev.commit _ _ _ :: _, _, _ => rfl
  | Ev.read _ :: es, l, hc => by simp only [List.cons_append, firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]
  | Ev.sample _ :: es, l, hc => by simp only [List.cons_append, firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]
  | Ev.grind _ :: es, l, hc => by simp only [List.cons_append, firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]
  | Ev.query _ :: es, l, hc => by simp only [List.cons_append, firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]

/-- The OOD point: the 22 draws after the commitment, its bind and the nonce. -/
def oodZ (h : List Ev) : List E2 := ((h.drop (firstCommit h + 3)).take 22).map evVal

/-- The OOD value: the read after the point. -/
def oodY (h : List Ev) : E2 := (h[firstCommit h + 25]?.map evVal).getD 0

/-- **Claim 0 of a history**: `q̃(z₀) = y₀`. -/
def claim0 (h : List Ev) : StackClaim6 := (fun pt ↦ eqPt (oodZ h) pt, oodY h)

/-- The history holds its OOD answer. -/
def HasOod (h : List Ev) : Prop := commits h ≠ [] ∧ firstCommit h + 26 ≤ h.length

theorem HasOod.append {h : List Ev} (hp : HasOod h) (l : List Ev) : HasOod (h ++ l) :=
  ⟨by rw [commits_app]; exact fun he ↦ hp.1 (List.append_eq_nil_iff.mp he).1, by
    rw [firstCommit_append l hp.1, List.length_append]; have := hp.2; omega⟩

theorem claim0_append {h : List Ev} (hp : HasOod h) (l : List Ev) : claim0 (h ++ l) = claim0 h := by
  have hf := firstCommit_append l hp.1
  have hl := hp.2
  unfold claim0 oodZ oodY
  rw [hf, List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

/-! ## The ball, the candidates, the pin -/

theorem ballD_append {h : List Ev} (hc : commits h ≠ []) (l : List Ev) :
    ballD (h ++ l) = ballD h := by
  have hw : wordE true 0 (0 + 5) 21 (commits (h ++ l)) = wordE true 0 (0 + 5) 21 (commits h) := by
    funext u p
    rw [commits_app]
    simp only [wordE]
    rw [List.getElem?_append_left (List.length_pos_of_ne_nil hc)]
  show ball ladD decD _ (h ++ l) = ball ladD decD _ h
  unfold ball
  simp only [ladD_word, hw]

/-- **The candidates**: ball members satisfying claim 0 of the history. -/
def candsD (h : List Ev) : Set Stack := {q | q ∈ ballD h ∧ (claim0 h).Holds 22 q}

/-- **The pin**: the OOD answer is in the history and at most one candidate. -/
def pinnedD (h : List Ev) : Prop := HasOod h ∧ (candsD h).Subsingleton

theorem candsD_append {h : List Ev} (hp : HasOod h) (l : List Ev) : candsD (h ++ l) = candsD h := by
  unfold candsD
  rw [ballD_append hp.1, claim0_append hp]

theorem ballD_eq (h : List Ev) : ballD h = decD '' ↑(tupleList (domE 21 (by norm_num))
    (wordE true 0 (0 + 5) 21 (commits h)) (532601 - 5) (2 ^ 17 - 1 + 5)) := by
  show ball ladD decD _ h = _
  unfold ball
  congr 1
  ext U
  simp only [Set.mem_setOf_eq, Finset.mem_coe, mem_tupleList]
  rfl

/-- **The list bound** `L₀ = 95`. -/
theorem ballD_card (h : List Ev) : (ballD h).Finite ∧ (ballD h).ncard ≤ 95 := by
  rw [ballD_eq]
  refine ⟨Set.Finite.image _ (Finset.finite_toSet _), (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

/-- **The candidate seam at `P17`.** -/
noncomputable def ID : OpeningIface where
  cands := candsD
  pinned := pinnedD
  pinned_append h l hp := ⟨hp.1.append l, by rw [candsD_append hp.1]; exact hp.2⟩
  pinned_sub _ hp := hp.2
  ball := ballD
  L₀ := 95
  ball_card h _ := ballD_card h
  ball_append h l hp := ballD_append hp.1.1 l
  cands_append h l hp := candsD_append hp.1 l
  cands_sub _ _ hq := hq.1

/-- The seam elsewhere: nothing (only `P17` is deployed). -/
def Itriv : OpeningIface where
  cands _ := ∅
  pinned _ := True
  pinned_append _ _ _ := trivial
  pinned_sub _ _ := Set.subsingleton_empty
  ball _ := ∅
  L₀ := 0
  ball_card _ _ := ⟨Set.finite_empty, by simp⟩
  ball_append _ _ _ := rfl
  cands_append _ _ _ := rfl
  cands_sub _ := le_rfl

/-! ## Multiaffine claims -/

/-- The first `n` entries of a list, padded with zeros. -/
def padN (n : ℕ) (y : List E2) : List E2 := List.ofFn fun i : Fin n ↦ y.getD i 0

theorem padN_cons (n : ℕ) (X : E2) (x : List E2) : padN (n + 1) (X :: x) = X :: padN n x := by
  simp [padN, List.ofFn_succ]

theorem eqPt_cons (a₀ X : E2) (a x : List E2) :
    eqPt (a₀ :: a) (X :: x) = (a₀ * X + (1 + a₀) * (1 + X)) * eqPt a x := by
  simp [eqPt]

/-- `eq(a, ·)` on the first `|a|` entries is affine in each of them. -/
theorem MA_eqPt_padN : ∀ (a : List E2), MA a.length fun y ↦ eqPt a (padN a.length y)
  | [] => trivial
  | a₀ :: a => by
    refine ⟨fun X x ↦ ?_, fun X ↦ ?_⟩
    · simp only [List.length_cons, padN_cons, eqPt_cons]
      ring
    · simp only [List.length_cons, padN_cons, eqPt_cons]
      exact MA_mul_const _ (MA_eqPt_padN a)

theorem eqPt_rot (b p : List E2) (hb : b.length = 22) (hp : p.length = 22) :
    eqPt b (p.drop 5 ++ p.take 5) = eqPt (b.drop 17 ++ b.take 17) p := by
  unfold eqPt
  conv_lhs => rw [← List.take_append_drop 17 b]
  conv_rhs => rw [← List.take_append_drop 5 p]
  rw [List.zipWith_append (by simp [hb, hp]), List.zipWith_append (by simp [hb, hp]),
    List.prod_append, List.prod_append, mul_comm]

theorem padD_eq_padN (y : List E2) : padD y = padN 22 y := rfl

/-- **A multiaffine claim (S's `Multiaffine`) gives a multiaffine level-0 table** (`wokE`'s `MA`). -/
theorem MA_w₀ (cl : StackClaim6) (hcl : cl.Multiaffine 22) : MA 22 (w₀ cl).2 := by
  have hfun : (w₀ cl).2 = fun y ↦ ∑ x : Fin (2 ^ 22), cl.1 (boolPt 22 x) *
      eqPt ((boolPt 22 x).drop 17 ++ (boolPt 22 x).take 17) (padN 22 y) := by
    funext y
    show cl.1 ((padD y).drop 5 ++ (padD y).take 5) = _
    have hl : ((padD y).drop 5 ++ (padD y).take 5).length = 22 := by simp [padD]
    rw [hcl _ hl]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eqPt_rot _ _ (by simp [boolPt]) (by simp [padD]), padD_eq_padN]
  rw [hfun]
  refine MA_sum _ _ fun x _ ↦ MA_mul_const _ ?_
  have hlen : ((boolPt 22 x).drop 17 ++ (boolPt 22 x).take 17).length = 22 := by simp [boolPt]
  have := MA_eqPt_padN ((boolPt 22 x).drop 17 ++ (boolPt 22 x).take 17)
  rwa [hlen] at this

/-! ## S's `openSpec6` -/

/-- **The seam per shape**: `ID` on shapes with `P17`'s opening constants, empty elsewhere. -/
noncomputable def I6 (sh : Shape) : OpeningIface := if openKey sh = true then ID else Itriv

theorem openKey_M {sh : Shape} (hk : openKey sh = true) : sh.M = 22 := by
  simp only [openKey, Bool.and_eq_true, decide_eq_true_eq] at hk
  rw [hk.1.1.1.1.1.1]
  rfl

/-- **T3 `openSpec6`** (W1): the deployed opening `whirP` (on shapes with `P17`'s opening
constants, `whirAt`) meets `stackedSpec` with W1's candidate seam `I6`. -/
theorem openSpec6_W1 : Stmt.openSpec6 I6 (whirAt whirP) :=
  Stmt.openSpec6_whirAt fun sh hk ↦ by
    have hI : I6 sh = ID := if_pos hk
    rw [hI, openKey_M hk]
    intro cl hcl
    exact openSpecD cl (MA_w₀ cl hcl)

end Lvm6.Whir

end ScopeLvm6WhirIface

section ScopeSubfield32Open
-- New for lvm6 (WP W1). The deployed opening against WP S's candidate seam (CAND decision): the
-- level-0 ball of stacks (`ballD`, the decoded Johnson list of the first commitment's word), the
-- decoding of a level-0 tuple to a stack (`decD`: the low parts of its 64 lanes, read in `K`), and
-- the opening in S's `stackedSpec` form (`openSpecD`): from one commitment and doom over the ball,
-- rejection at `εI`. The decoding is exact on the ball: a tuple agreeing with the `K`-valued word on
-- more columns than its degree has `K` coefficients (`coeff_mem_range_of_agree`), so its low parts
-- are `K` values (`lowMsgF_map`).




/-!
# The opening at S's seam (W1)

* `coeff_mem_range_of_agree`: a polynomial over `E2` of degree `≤ d` with `K` values at `> d`
  points of `K` has `K` coefficients.
* `lowMsgF_map`: the low part commutes with `K → E2`.
* `decD U x`: stack word `x = r + 2^18·slot` is `lowMsg_18(U_slot)(r)` in `K`.
* `ballD h`: the decoded tuples of degree `≤ 2^18 + 5` agreeing with the first commitment's word on
  `≥ 526,650` columns. **`hholdD`**: on the ball, `den (w₀ cl) U = cl.2 → cl.Holds 24 (decD U)`.
* **`openSpecD`**: S's `stackedSpec` body at `P17` with `I.ball := ballD`, for a claim whose weight
  is affine in each of its 24 variables.
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm6.Subfield32.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Polynomial Finset
open scoped ENNReal

/-! ## `K` coefficients from `K` values -/

/-- The imaginary part of a polynomial's coefficients, as a polynomial over `K`. -/
noncomputable def imPoly (P : E2[X]) : K[X] := ∑ j ∈ range (P.natDegree + 1), C (P.coeff j).im * X ^ j

theorem im_eval_algebraMap (P : E2[X]) (x : K) :
    (P.eval (algebraMap K E2 x)).im = (imPoly P).eval x := by
  rw [eval_eq_sum_range, imPoly, eval_finsetSum]
  rw [show (∑ i ∈ range (P.natDegree + 1), P.coeff i * (algebraMap K E2 x) ^ i).im =
      ∑ i ∈ range (P.natDegree + 1), (P.coeff i * (algebraMap K E2 x) ^ i).im from
    map_sum (QuadraticAlgebra.imₗ _ _ : E2 →ₗ[K] K) _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_pow, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im]
  simp

theorem natDegree_imPoly_le (P : E2[X]) : (imPoly P).natDegree ≤ P.natDegree := by
  unfold imPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

/-- **`K` values at more points than the degree force `K` coefficients.** -/
theorem coeff_mem_range_of_agree {n d : ℕ} (P : E2[X]) (hP : P.natDegree ≤ d) (pts : Fin n → K)
    (hinj : Function.Injective pts) (S : Finset (Fin n)) (hS : d < S.card)
    (hval : ∀ x ∈ S, (P.eval (algebraMap K E2 (pts x))).im = 0) (j : ℕ) :
    P.coeff j ∈ Set.range (algebraMap K E2) := by
  have h0 : imPoly P = 0 := by
    by_contra hne
    have hroots : S.card ≤ (imPoly P).roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn pts (fun x hx ↦ ?_) hinj.injOn
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot, ← im_eval_algebraMap]
      exact hval x hx
    have := (hroots.trans (Multiset.toFinset_card_le _)).trans (card_roots' _)
    have := this.trans ((natDegree_imPoly_le P).trans hP)
    omega
  refine ⟨(P.coeff j).re, QuadraticAlgebra.ext rfl ?_⟩
  rw [QuadraticAlgebra.algebraMap_im]
  by_cases hj : j ≤ P.natDegree
  · have := congrArg (fun Q ↦ Q.coeff j) h0
    simp only [imPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Ne.symm hb]) (fun h ↦ absurd
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h)] at this
    simpa using this.symm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

/-! ## The low part commutes with `K → E2` -/

theorem msgPolyF_map {κ : ℕ} (g : (Fin κ → Bool) → K) :
    msgPolyF (F := E2) κ (fun u ↦ algebraMap K E2 (g u)) = (msgPolyF (F := K) κ g).map (algebraMap K E2) := by
  simp only [msgPolyF, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.map_sum,
    Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, novelF, Polynomial.map_map,
    Algebra.algebraMap_self, RingHom.comp_id]

theorem lowMsgF_map {κ : ℕ} (hκ : κ ≤ 64) (P : K[X]) :
    lowMsgF (F := E2) κ (P.map (algebraMap K E2)) = fun u ↦ algebraMap K E2 (lowMsgF (F := K) κ P u) := by
  apply msgPolyF_injective (F := E2) hκ
  rw [msgPolyF_lowMsgF hκ, msgPolyF_map, msgPolyF_lowMsgF hκ, vanF, vanF, Algebra.algebraMap_self,
    Polynomial.map_id]
  exact (map_modByMonic (algebraMap K E2)
    (show (vanishing κ).Monic from monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _)).symm

/-! ## The level-0 decoding and the ball -/


end Lvm6.Subfield32.Deployed

end ScopeSubfield32Open
end BroadPackedBundle0183

section BroadPackedBundle0187Part1
section ScopeLvm6VBOod
-- New for H6 (shape B, helper L1e); L14: the two OOD pairs of a shape-B history. Shape B's §6.1 draws two
-- independent `M = 23`-coordinate points in one group (`G(0) D(45)`: 46 draws, `z₀` the first 23, `z₀'` the next 23),
-- then reads `y₀` and `y₀'`: after the commitment, the bind and the nonce, the points sit at offsets 3 and 26 and the
-- values at offsets 49 and 50. Imports only `Lvm6WhirIface`, so the seam module `Lvm6WOBOpen` can use it.


/-!
# The OOD pair at shape B

* `oodZB h` (the first 23 draws after the commitment, its bind and the nonce), `oodZB1 h` (the next 23),
  `oodYB h`, `oodYB1 h` (the two reads after them), **`claim0B h = (eqPt z₀, y₀)`**,
  **`claim1B h = (eqPt z₀', y₀')`**, **`HasOodB h`** (the 51 events of §6.1 are in), `HasOodB.append`,
  **`claim0B_append`**, **`claim1B_append`**, `firstCommit_pre` (a commit-free prefix shifts the position).
-/

set_option autoImplicit false

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile

/-- The first shape-B OOD point: the first 21 draws after the commitment and nonce (no `.B` separator). -/
def oodZB (h : List Ev) : List E2 := ((h.drop (firstCommit h + 2)).take 21).map evVal

/-- The second shape-B OOD point: the next 21 draws of the same group. -/
def oodZB1 (h : List Ev) : List E2 := ((h.drop (firstCommit h + 23)).take 21).map evVal

/-- The first shape-B OOD value: the first read after the group. -/
def oodYB (h : List Ev) : E2 := (h[firstCommit h + 44]?.map evVal).getD 0

/-- The second shape-B OOD value: the second read after the group. -/
def oodYB1 (h : List Ev) : E2 := (h[firstCommit h + 45]?.map evVal).getD 0

/-- **Claim 0 of a shape-B history**: `q̃(z₀) = y₀` on 21 variables. -/
def claim0B (h : List Ev) : StackClaim6 := (fun pt ↦ eqPt (oodZB h) pt, oodYB h)

/-- **Claim 1 of a shape-B history**: `q̃(z₀') = y₀'` on 21 variables. -/
def claim1B (h : List Ev) : StackClaim6 := (fun pt ↦ eqPt (oodZB1 h) pt, oodYB1 h)

/-- The shape-B history holds its OOD answers (§6.1's 46 events: commit, nonce, 42 draws, 2 reads). -/
def HasOodB (h : List Ev) : Prop := commits h ≠ [] ∧ firstCommit h + 46 ≤ h.length

theorem HasOodB.append {h : List Ev} (hp : HasOodB h) (l : List Ev) : HasOodB (h ++ l) :=
  ⟨by rw [commits_app]; exact fun he ↦ hp.1 (List.append_eq_nil_iff.mp he).1, by
    rw [firstCommit_append l hp.1, List.length_append]; have := hp.2; omega⟩

theorem claim0B_append {h : List Ev} (hp : HasOodB h) (l : List Ev) : claim0B (h ++ l) = claim0B h := by
  have hf := firstCommit_append l hp.1
  have hl := hp.2
  unfold claim0B oodZB oodYB
  rw [hf, List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

theorem claim1B_append {h : List Ev} (hp : HasOodB h) (l : List Ev) : claim1B (h ++ l) = claim1B h := by
  have hf := firstCommit_append l hp.1
  have hl := hp.2
  unfold claim1B oodZB1 oodYB1
  rw [hf, List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

/-- A commit-free prefix shifts the first commitment. -/
theorem firstCommit_pre : ∀ {p : List Ev} (l : List Ev), commits p = [] →
    firstCommit (p ++ l) = p.length + firstCommit l
  | [], l, _ => by simp
  | Ev.commit _ _ _ :: _, _, hc => by simp [commits] at hc
  | Ev.read _ :: es, l, hc => by
    simp only [List.cons_append, firstCommit, List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega
  | Ev.sample _ :: es, l, hc => by
    simp only [List.cons_append, firstCommit, List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega
  | Ev.grind _ :: es, l, hc => by
    simp only [List.cons_append, firstCommit, List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega
  | Ev.query _ :: es, l, hc => by
    simp only [List.cons_append, firstCommit, List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega

end Lvm6.Whir

end ScopeLvm6VBOod

section ScopeSubfield32NumT




namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner Finset
open scoped ENNReal NNReal
theorem eOod2T_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst : ℕ)
    (hadm : Params17BS.oodPairOK Lst (ko + 1) T = true) :
    eOod2T (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst ≤
      Params17BS.εIB_enn := by
  have hn := Params17BS.oodPair_le_εI hadm
  have hc' : ((((Lst.choose 2 * (ko + 1) ^ 2 * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 320 : ℝ≥0) : ℝ≥0∞) ≤
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hn
  rw [Params17BS.εIB_coe] at hc'
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.coe_natCast,
    ENNReal.coe_ofNat] at hc'
  refine le_of_eq_of_le ?_ hc'
  show thrP T * ((Lst.choose 2 * (ko + 1) ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) ^ 2 = _
  simp only [card_E2, thrP_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  rw [div_eq_mul_inv, ← pow_mul, ENNReal.inv_pow]
  ring


theorem eQry2T_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst A : ℕ)
    (hq : 2048 * T * ((A - 1) ^ t * 2 ^ 128 + (t + 2) * Lst * (2 ^ h) ^ t) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    eQry2T (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst A ≤
      Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := (t + 2) * Lst) (by positivity) hq
  unfold eQry2T
  rw [card_E2]
  exact this


theorem eFinT_finE2_le {κ ℓ h kq t c : ℕ} {hκ : κ < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64}
    {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T A : ℕ)
    (hq : 2048 * T * ((A - 1) ^ t * 2 ^ 128) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    eFinT (finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) T A ≤ Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := 0) (by positivity) (by simpa only [zero_mul, add_zero] using hq)
  simp only [Nat.cast_zero, ENNReal.zero_div, zero_add] at this
  exact this

theorem ePosT_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Aeff : ℕ)
    (hq : 2048 * T * ((Aeff - 1) ^ t * 2 ^ 128) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    ePosT (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Aeff ≤
      Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := 0) (by positivity) (by simpa only [zero_mul, add_zero] using hq)
  simp only [Nat.cast_zero, ENNReal.zero_div, zero_add] at this
  exact this

theorem eLamT_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst : ℕ)
    (hadm : Params17BS.lamOKT t 2 Lst T = true) :
    eLamT (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst ≤
      Params17BS.εIB_enn := by
  have h1 : 2048 * T * (0 ^ 1 * 2 ^ 128 + (t + 2) * Lst * 1 ^ 1) ≤ Params17BS.epsIBNum * 2 ^ 64 * 1 ^ 1 := by
    simp only [Params17BS.lamOKT, Params17BS.admitsT, decide_eq_true_eq] at hadm
    linarith
  have h2 := qryT_le (n := 1) (w := 1) (B := 0) (a := (t + 2) * Lst) (by decide) h1
  unfold eLamT
  simpa only [tailE2, card_E2, Nat.cast_zero, ENNReal.zero_div, zero_pow (by decide : 1 ≠ 0), add_zero] using h2

theorem eQry2TMchg_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst Aeff : ℕ)
    (hq : 2048 * T * ((Aeff - 1) ^ t * 2 ^ 128 + 2 * (t + 2) * Lst * (2 ^ h) ^ t) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    eQry2TMchg (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst Aeff ≤
      Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := 2 * (t + 2) * Lst) (by positivity) hq
  unfold eQry2TMchg
  rw [card_E2]
  exact this

end Lvm6.Subfield32.Deployed

end ScopeSubfield32NumT
end BroadPackedBundle0187Part1
