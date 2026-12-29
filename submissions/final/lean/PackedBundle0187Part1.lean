import Lvm6WhirProg
import Lvm6StmtPhase
import PackedBundle0176

section BroadPackedBundle0183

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

theorem boolPt_eq (μ x : ℕ) :
    boolPt μ x = List.ofFn fun i : Fin μ ↦ (if x.testBit i then (1 : E2) else 0) :=
  List.ext_getElem (by simp [boolPt]) fun i h1 h2 ↦ by simp [boolPt]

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

theorem firstCommit_append : ∀ {h : List Ev} (l : List Ev), commits h ≠ [] →
    firstCommit (h ++ l) = firstCommit h
  | [], _, hc => absurd rfl hc
  | Ev.commit _ _ _ :: _, _, _ => rfl
  | Ev.read _ :: es, l, hc => by simp only [List.cons_append, firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]
  | Ev.sample _ :: es, l, hc => by simp only [List.cons_append, firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]
  | Ev.grind _ :: es, l, hc => by simp only [List.cons_append, firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]
  | Ev.query _ :: es, l, hc => by simp only [List.cons_append, firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]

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

end Lvm6.Subfield32.Deployed

end ScopeSubfield32Open
end BroadPackedBundle0183

section BroadPackedBundle0187Part1

end BroadPackedBundle0187Part1
