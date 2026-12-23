import Lvm6MbProg
import LvmE2TWiring
import LvmTypedLHolds
import LvmAccSpec
import LvmKeccakLayerSum

section
-- LvmTypedSpecP
section
-- LvmTypedAcc
-- New for lvm2 (roll 8 = B1, B1-S0 skeleton; B-DES §1.2 step 3): A23's accumulator at `Φ_Q`. `LvmAccSpec` is
-- generic in `Φ` and is used unchanged: `Φ := PhiQ Q lay`, the fixed claims are the four matrix values, `κ` is
-- the selector point `o`. Reuses `LvmAccSpec`'s `line`, `eqPoly`, `accProg`, `AccHyp`, `accSpecG`.

-- (GOLF2: 8 declarations that `certified` does not use moved verbatim to `LvmMPMidTOff`, outside its import closure.)

/-!
# The accumulator at `Φ_Q`

B-DES §1.2: after the wiring sumcheck at `(r_x, r_y)` the prover sends `v_o = M̃_o(r_x, r_y)`, `o < 4`
(`A`, `B`, `D`, `W`). A23 folds them with the incoming accumulator: `κ ∈ E^2` is the selector point, the line
runs from `acc_in.pt` to `b(κ) = κ ++ r_x ++ r_y` (`o` is `Φ_Q`'s low coordinates), `h` has `44` coefficients.

* `yOwnQ vs κ = Σ_o eq(κ, o)·v_o`, `bOfQ`, `deltaQ` (`δ_o = v_o − M̃_o(r_x, r_y)`), **`accProgQ`**;
* **`lineDeg_sparse`** (proved): an `E`-valued sparse multilinear sum `Σ c_n·eq(·, n)` on a line is a
  polynomial of degree at most the number of variables (`lineDeg_mle` for `E`-valued tables);
* `phiQ_eq_sum` (proved): `Φ_Q` over `E` is that sum; `phiQ_fold` (L-B): the selector split, which gives
  `AccHyp.fold`;
* **`accHypQ`**: `AccHyp` at `Φ_Q` (from `phiQ_fold`); **`accSpecQ`**: `accSpecG` applies unchanged.
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakGkr
open Lvm.Acc Polynomial Finset
open scoped ENNReal

/-! ## The line-degree lemma for an `E`-valued multilinear map -/

/-- **The line-degree lemma, `E`-valued**: on the line from `a` to `b`, a sparse sum `Σ_{(n, c)} c·eq(·, n)` is
a polynomial of degree at most `|a|` in `t`. -/
theorem lineDeg_sparse (es : List (ℕ × E)) (a b : List E) :
    ∃ g : E[X], g.natDegree ≤ a.length ∧
      ∀ t, g.eval t = (es.map fun p ↦ p.2 * eqAt (line a b t) p.1).sum := by
  induction es with
  | nil => exact ⟨0, by simp, fun t ↦ by simp⟩
  | cons p es ih =>
    obtain ⟨g, hg, hgv⟩ := ih
    refine ⟨C p.2 * eqPoly a b p.1 + g, ?_, fun t ↦ ?_⟩
    · exact (natDegree_add_le _ _).trans
        (max_le ((natDegree_C_mul_le _ _).trans (natDegree_eqPoly a b p.1)) hg)
    · rw [eval_add, eval_mul, eval_C, eval_eqPoly, hgv, List.map_cons, List.sum_cons]

/-! ## `Φ_Q` as a sum over `E` -/

/-- The executable equality weight read over `E` (`LvmAccSpecPhi.toExt3_eqW`, restated here to keep this module off
the bus side's imports). -/
theorem toExt3_eqW' : ∀ (l : List E) (w : ℕ), FE.toExt3 (eqW (l.map FE.ofExt3) w) = eqAt l w
  | [], _ => by simp [eqW]
  | r :: l, w => by
    simp only [List.map_cons, eqW, eqAt_cons, FE.toExt3_mul, toExt3_eqW' l]
    split_ifs
    · simp
    · rw [FE.toExt3_sub, FE.toExt3_one, FE.toExt3_ofExt3, CharTwo.sub_eq_add]

/-! ## The instance -/

/-- `y_own(κ) = Σ_o eq(κ, o)·v_o`: the four matrix values against the selector point. -/
def yOwnQ (vs : List E) (κ : List E) : E := Verifier.dot (Verifier.eqKernel κ) vs

/-- The line's far end: the selector point, then `r_x ++ r_y`. -/
def bOfQ (rxy : List E) (κ : List E) : List E := κ ++ rxy

/-- **Phase 3b at `Φ_Q`** (B-DES §1.2 step 3): `κ` (2 samples), `h` (`phiVars + 1 = 44` coefficients), `t`, the
zero scalar; `ok` is the phase's pass check (B1-V). -/
def accProgQ (Q : Program) (lay : Lay) (ok : Bool) (yIn : E) (a rxy vs : List E) : VerifierProgram Unit :=
  accProg 2 phiVars ok yIn a (yOwnQ vs) (bOfQ rxy) (PhiQ Q lay)

/-- A filtered fold of entries, read over `E`, is the sum of the read terms. -/
theorem toExt3_foldr_ents (l : List Ent) (g : Ent → FE) :
    FE.toExt3 (l.foldr (fun e acc ↦ g e + acc) 0) = (l.map fun e ↦ FE.toExt3 (g e)).sum := by
  induction l with
  | nil => simp
  | cons e l ih => rw [List.foldr_cons, FE.toExt3_add, ih, List.map_cons, List.sum_cons]

end Lvm.Typed

end

-- New for lvm2 (roll 8 = B1, wave L, L-B): the generic pieces of `typedSpecR` (LvmTypedSpec): equality-mode
-- `sumcheck` rounds over doomed candidates (`eqSumcheckSpec`, after WP-2's `sumcheckSpec`/`packSpec` of
-- `LvmKeccakRounds`), the cube-sum families of the zerocheck, the wiring and the relayout, the quadratic escape of
-- `γ`, and the matrices' sums over their entries.

-- (GOLF2: 9 declarations that `certified` does not use moved verbatim to `LvmMPMidTOff`, outside its import closure.)

/-!
# The typed phases' generic specifications

* `roundError_eq`: `roundError L₀ d = L₀ · errE d` (the two forms of a round's escape).
* **`eqSumcheckSpec`**: `sumcheck claim count (r.map some)` (equality mode, the zerocheck's `gkrStep` form) from
  doom of `claim = F q acc` to doom of `final = F q (acc ++ point)` for an `EqFamily` at `r`; each challenge
  escapes at `L₀ · d/|E|` (WP-2's `sumcheckSpec` for the plain rounds, `packSpec` for the scaled ones).
* `tCubeSum n g acc = Σ_u g (acc ++ bits u)` (a plain family when `g` has degree `d` in each coordinate) and
  `eqCubeSum r n g acc = Σ_u eq(r_{≥|acc|}, u) · g (acc ++ bits u)` (an equality family at `r`).
* `quadT_escape`: `a + γ b + γ² c` against a different triple's agrees at `2/|E|` of the `γ`.
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.KeccakGkr
open Polynomial Finset
open scoped ENNReal NNReal

/-! ## Errors -/

/-- **A round's escape in both forms.** -/
theorem roundError_eq (L₀ d : ℕ) : roundError L₀ d = L₀ * errE d := by
  unfold roundError errE
  rw [Nat.card_eq_fintype_card]
  have h0 : (Fintype.card E : ℝ≥0) ≠ 0 := by
    rw [card_E]; positivity
  rw [ENNReal.coe_div h0, ENNReal.coe_natCast, ENNReal.coe_natCast, div_eq_mul_inv]

/-! ## Equality-mode `sumcheck` rounds -/

section Eq

variable {β : Type} {C : List Ev → Set β} {εmax T : ℝ≥0∞}

/-- The escape of an equality-mode `sumcheck` round's challenge: the message against the family's next claim, a
polynomial identity of degree `d`. -/
theorem eqf_escape {F : β → List E → E} {r : List E} {d : ℕ} (hF : EqFamily F r d) (R : β → Prop)
    {acc msg : List E} (hacc : acc.length < r.length) (hd : msg.length - 1 ≤ d) (q : β)
    (hq : ¬ ((∀ x, polyEval msg x = F q (acc ++ [x])) ∧ R q)) :
    avgE (fun c ↦ indE (polyEval msg c = F q (acc ++ [c]) ∧ R q)) ≤ errE d := by
  by_cases hR : R q
  · have hne : ¬ ∀ x, polyEval msg x = F q (acc ++ [x]) := fun h ↦ hq ⟨h, hR⟩
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
      (msg_escape hd (hF q acc hacc).1 hne (fun _ ↦ 1) (PolyLE.const 0 1) ⟨0, one_ne_zero⟩)
    simp only [one_mul]
    exact hc.1
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2).trans ?_
    exact (avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le

variable [Finite β] {L₀ : ℕ}

/-- **Equality-mode `sumcheck` rounds** (`sumcheck claim count (rs.map some)`, the zerocheck's) at the point `r`,
from the challenges `acc` drawn (`rs = r.drop acc.length` left): from doom of `claim = F q acc` to doom of
`final = F q (acc ++ point)`, each challenge escaping at `L₀ · d/|E|`. Lead `T` (`0` when a round is left). -/
noncomputable def eqSumcheckSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (R : β → Prop) {F : β → List E → E} {r : List E} {d : ℕ} (hF : EqFamily F r d) {count : ℕ}
    (hc : 2 ≤ count) (hcd : count - 1 ≤ d) (hT : T ≤ εmax)
    (he : (L₀ : ℝ≥0∞) * errE d + T ≤ εmax) :
    (rs : List E) → (acc : List E) → (claim : E) → rs = r.drop acc.length →
      Spec (sumcheck claim count (rs.map some))
        (Doomed C (fun q ↦ claim = F q acc ∧ R q))
        (fun res h ↦ res.1.length = rs.length ∧ Doomed C (fun q ↦ res.2 = F q (acc ++ res.1) ∧ R q) h)
        εmax T T
  | [], acc, claim, _ =>
    (Spec.ret (Post := fun (res : List E × E) h ↦ res.1.length = 0 ∧
        Doomed C (fun q ↦ res.2 = F q (acc ++ res.1) ∧ R q) h) ([], claim)).mono
      (fun _ h ↦ ⟨rfl, by simpa using h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | rk :: rs, acc, claim, hrs => by
    have hlt : acc.length < r.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hrs
      exact List.cons_ne_nil _ _ hrs
    have hrk : r[acc.length] = rk := by
      have := congrArg List.head? hrs
      rw [List.head?_drop, List.getElem?_eq_getElem hlt] at this
      simpa using this.symm
    refine ((roundSpec (T := (L₀ : ℝ≥0∞) * errE d + T) hst _ he count hc claim (some rk)).mono
      (fun _ h ↦ h) (fun msg h (hm : msg.length = count ∧ _ ∧ _) ↦ hm) le_rfl zero_le
      le_rfl).bind' fun msg ↦ ?_
    by_cases hm : msg.length = count
    · refine ((doomSample (εmax := εmax) (T := T) hst hcard
        (fun q ↦ (∀ x, polyEval msg x = F q (acc ++ [x])) ∧ R q)
        (fun c q ↦ polyEval msg c = F q (acc ++ [c]) ∧ R q) (errE d)
        (fun q hq ↦ eqf_escape hF R hlt (by omega) q hq)).mono
          (fun h (hh : msg.length = count ∧
              RoundSplit (some rk) claim (polyEval msg 0) (polyEval msg 1) ∧
              Doomed C (fun q ↦ claim = F q acc ∧ R q) h) ↦
            Doomed.mono hh.2.2 fun q ⟨hall, hR⟩ ↦ ⟨by
              have hs := hh.2.1
              rw [RoundSplit, hall, hall, ← hrk] at hs
              rw [← hs, (hF q acc hlt).2], hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
      · refine (eqSumcheckSpec hst hcard R hF hc hcd hT he rs (acc ++ [c]) (polyEval msg c)
          ?_).bind' fun res ↦ ?_
        · rw [List.length_append, List.length_singleton, ← List.drop_drop, ← hrs]
          rfl
        · exact (Spec.ret (c :: res.1, res.2)).mono
            (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h ↦ hm h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Eq

/-! ## Cube sums -/

/-- `Σ_u g (acc ++ bits u)` over the cube of the `n − |acc|` coordinates left. -/
noncomputable def tCubeSum (n : ℕ) (g : List E → E) (acc : List E) : E :=
  ∑ u ∈ range (2 ^ (n - acc.length)), g (acc ++ bitsE u (n - acc.length))

/-- `Σ_u eq(r_{≥|acc|}, u) · g (acc ++ bits u)` over the cube of the `n − |acc|` coordinates left. -/
noncomputable def eqCubeSum (r : List E) (n : ℕ) (g : List E → E) (acc : List E) : E :=
  ∑ u ∈ range (2 ^ (n - acc.length)), eqAt (r.drop acc.length) u * g (acc ++ bitsE u (n - acc.length))

theorem tCubeSum_nil (n : ℕ) (g : List E → E) :
    tCubeSum n g [] = ∑ u ∈ range (2 ^ n), g (bitsE u n) := by
  simp [tCubeSum]

theorem tCubeSum_full (n : ℕ) (g : List E → E) {acc : List E} (h : acc.length = n) :
    tCubeSum n g acc = g acc := by
  simp [tCubeSum, h, bitsE]

theorem eqCubeSum_nil (r : List E) (n : ℕ) (g : List E → E) :
    eqCubeSum r n g [] = ∑ u ∈ range (2 ^ n), eqAt r u * g (bitsE u n) := by
  simp [eqCubeSum]

theorem eqCubeSum_full (r : List E) (n : ℕ) (g : List E → E) {acc : List E} (h : acc.length = n)
    (hr : r.length = n) : eqCubeSum r n g acc = g acc := by
  simp only [eqCubeSum, h, Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton, bitsE,
    List.append_nil]
  rw [List.drop_eq_nil_of_le (by (clear * - hr; omega)), eqAt_nil, one_mul]

/-- **A cube sum is a plain family** when its summand has degree `d` in each coordinate. -/
theorem tCubeSum_plainFamily {β : Type} (n d : ℕ) (G : β → List E → E)
    (hG : ∀ q pre post, PolyLE d fun x ↦ G q (pre ++ x :: post)) :
    PlainFamily (fun q acc ↦ tCubeSum n (G q) acc) d n := by
  intro q acc hacc
  have hm : n - acc.length = (n - (acc.length + 1)) + 1 := by (clear * - hacc; omega)
  refine ⟨?_, ?_⟩
  · refine PolyLE.congr (f := fun x ↦ ∑ u ∈ range (2 ^ (n - (acc.length + 1))),
      G q (acc ++ x :: bitsE u (n - (acc.length + 1)))) ?_ fun x ↦ ?_
    · exact PolyLE.sum _ fun u _ ↦ hG q acc _
    · simp only [tCubeSum, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
  · simp only [tCubeSum, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsE_two_mul, bitsE_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

/-- **An equality cube sum is an equality family** at `r` (`|r| = n`) when its summand has degree `d` in each
coordinate (as `FP_eqFamily`). -/
theorem eqCubeSum_eqFamily {β : Type} (r : List E) (n d : ℕ) (hr : r.length = n) (G : β → List E → E)
    (hG : ∀ q pre post, PolyLE d fun x ↦ G q (pre ++ x :: post)) :
    EqFamily (fun q acc ↦ eqCubeSum r n (G q) acc) r d := by
  intro q acc hacc
  have hm : n - acc.length = (n - (acc.length + 1)) + 1 := by (clear * - hr hacc; omega)
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · refine PolyLE.congr (f := fun x ↦ ∑ u ∈ range (2 ^ (n - (acc.length + 1))),
      eqAt (r.drop (acc.length + 1)) u * G q (acc ++ x :: bitsE u (n - (acc.length + 1)))) ?_ fun x ↦ ?_
    · exact PolyLE.sum _ fun u _ ↦ PolyLE.const_mul (hG q acc _) _
    · simp only [eqCubeSum, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
  · simp only [eqCubeSum, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succ, hdrop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [eqAt_cons, eqAt_cons, bitsE_two_mul, bitsE_two_mul_add_one]
    have h1 : 2 * u % 2 = 0 := by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
    have h2 : (2 * u + 1) % 2 = 1 := by (clear * - h1; omega)
    have h3 : 2 * u / 2 = u := by (clear * - h1; omega)
    have h4 : (2 * u + 1) / 2 = u := by (clear * - h1 h2; omega)
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false, List.append_assoc,
      List.singleton_append]
    ring

/-! ## Degrees -/

/-- A list sum of functions of degree `d`. -/
theorem polyLE_listSum {γ : Type} (d : ℕ) (l : List γ) (F : γ → E → E) (h : ∀ a ∈ l, PolyLE d (F a)) :
    PolyLE d fun x ↦ (l.map fun a ↦ F a x).sum := by
  induction l with
  | nil => exact (PolyLE.const d 0).congr fun x ↦ by simp
  | cons a l ih =>
    refine (PolyLE.add (h a (List.mem_cons_self ..)) (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))).congr
      fun x ↦ ?_
    simp

/-! ## The quadratic escape of `γ` -/

/-! ## The matrices over their entries -/

/-- The multilinear extension of `f` on `n` coordinates at `pt`. -/
noncomputable def mleZ (n : ℕ) (f : ℕ → E) (pt : List E) : E := ∑ x ∈ range (2 ^ n), eqAt pt x * f x

/-- A word of `z` over `E`. -/
noncomputable def zwE (z : ℕ → FK) (y : ℕ) : E := FE.toExt3 (FE.ofK (z y))

/-- `(M_o z)(x)` over `E`. -/
noncomputable def matE (Q : Program) (lay : Lay) (z : ℕ → FK) (o x : ℕ) : E := FE.toExt3 (matZ Q lay o z x)

/-- The slot relation over `E`: `(A z)(B z) + ((D z) + (W z))` at `x`. -/
noncomputable def relE (Q : Program) (lay : Lay) (z : ℕ → FK) (x : ℕ) : E :=
  matE Q lay z 0 x * matE Q lay z 1 x + (matE Q lay z 2 x + matE Q lay z 3 x)

/-- The wiring's batching weights: `1, γ, γ², γ²` on `A, B, D, W`. -/
def wG (γ : E) (o : ℕ) : E := if o = 0 then 1 else if o = 1 then γ else γ * γ

/-- **The zerocheck's summand**: `Ã(pt)·B̃(pt) + C̃(pt)`, the slot extensions of `A z`, `B z`, `(D + W) z`. -/
noncomputable def zeroGT (Q : Program) (lay : Lay) (z : ℕ → FK) (pt : List E) : E :=
  mleZ xVars (matE Q lay z 0) pt * mleZ xVars (matE Q lay z 1) pt +
    mleZ xVars (fun x ↦ matE Q lay z 2 x + matE Q lay z 3 x) pt

/-- **The wiring's matrix weight** at `(r_x, pt)`: `Σ_e w_γ(o)·c·eq(r_x, x)·eq(pt, y)`. -/
noncomputable def wireM (Q : Program) (lay : Lay) (γ : E) (rx pt : List E) : E :=
  ((ents Q lay).map fun e ↦ wG γ e.o * FE.toExt3 e.c * eqAt rx e.x * eqAt pt e.y).sum

/-- **The wiring's summand**: the matrix weight times `z̃(pt)`. -/
noncomputable def wireGT (Q : Program) (lay : Lay) (z : ℕ → FK) (γ : E) (rx pt : List E) : E :=
  wireM Q lay γ rx pt * mleZ yVars (zwE z) pt

/-- The slot extension of a matrix's per-slot sums is the sum over its entries (slots below `2^n`). -/
theorem mle_filter (n o : ℕ) (r : List E) (f : Ent → E) :
    ∀ l : List Ent, (∀ e ∈ l, e.x < 2 ^ n) →
      ∑ x ∈ range (2 ^ n), eqAt r x * ((l.filter fun e ↦ e.o == o && e.x == x).map f).sum =
        ((l.filter fun e ↦ e.o == o).map fun e ↦ eqAt r e.x * f e).sum
  | [], _ => by simp
  | e :: l, hl => by
    have ih := mle_filter n o r f l fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')
    have he : e.x < 2 ^ n := hl e (List.mem_cons_self ..)
    rw [Finset.sum_congr rfl fun x _ ↦ show eqAt r x * (((e :: l).filter fun e ↦ e.o == o && e.x == x).map f).sum =
        (if e.x = x then (if e.o = o then eqAt r e.x * f e else 0) else 0) +
          eqAt r x * ((l.filter fun e ↦ e.o == o && e.x == x).map f).sum by
      by_cases hx : e.x = x
      · subst hx
        by_cases ho : e.o = o
        · simp [ho, mul_add]
        · simp [ho]
      · simp [hx]]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr he), ih]
    by_cases ho : e.o = o
    · simp [ho]
    · simp [ho]

/-- A finite sum of list sums is the list sum of the finite sums. -/
theorem sum_list_swap {α ι : Type} (s : Finset ι) (l : List α) (f : α → ι → E) :
    ∑ u ∈ s, (l.map fun a ↦ f a u).sum = (l.map fun a ↦ ∑ u ∈ s, f a u).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- **The zerocheck's claim**: before any challenge, the family is the `eq(τ, ·)`-weighted slot relation. -/
theorem zero_nil (Q : Program) (lay : Lay) (z : ℕ → FK) (τ : List E) :
    eqCubeSum τ xVars (zeroGT Q lay z) [] = ∑ w ∈ range (2 ^ xVars), eqAt τ w * relE Q lay z w := by
  rw [eqCubeSum_nil]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.mp hu
  unfold zeroGT mleZ relE
  rw [sum_eqAt_bitsE hu', sum_eqAt_bitsE hu', sum_eqAt_bitsE hu']

/-! ## Degrees of the summands -/

theorem polyLE_mleZ (n : ℕ) (f : ℕ → E) (pre post : List E) :
    PolyLE 1 fun x ↦ mleZ n f (pre ++ x :: post) :=
  polyLE_mle pre post _ f

theorem polyLE_zeroG (Q : Program) (lay : Lay) (z : ℕ → FK) (pre post : List E) :
    PolyLE 2 fun x ↦ zeroGT Q lay z (pre ++ x :: post) :=
  PolyLE.add (PolyLE.mul (polyLE_mleZ _ _ pre post) (polyLE_mleZ _ _ pre post))
    ((polyLE_mleZ _ _ pre post).mono (by norm_num))

/-! ## Cube points and fields -/

/-- `boolPoint` is `bitsE`. -/
theorem boolPoint_eq_bitsE : ∀ (m x : ℕ), LeanVM.Protocol.EndToEnd.boolPoint m x = bitsE x m
  | 0, _ => rfl
  | m + 1, x => by
    have h : LeanVM.Protocol.EndToEnd.boolPoint (m + 1) x =
        (if x.testBit 0 then 1 else 0) :: LeanVM.Protocol.EndToEnd.boolPoint m (x / 2) := by
      simp only [LeanVM.Protocol.EndToEnd.boolPoint, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      simp [Nat.testBit_succ]
    rw [h, boolPoint_eq_bitsE m (x / 2), bitsE, Nat.testBit_zero]
    simp

/-- A cube sum against equality weights picks the index (`n < 2^μ`). -/
theorem sum_fin_eqAt (μ n : ℕ) (hn : n < 2 ^ μ) (g : ℕ → E) :
    ∑ x : Fin (2 ^ μ), eqAt (LeanVM.Protocol.EndToEnd.boolPoint μ x) n * g x = g n := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ eqAt (LeanVM.Protocol.EndToEnd.boolPoint μ x) n * g x)]
  rw [Finset.sum_congr rfl fun x hx ↦ by
    rw [boolPoint_eq_bitsE, eqAt_bitsE_lt (Finset.mem_range.mp hx) hn]]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq (range (2 ^ μ)) n, ite_eq_left (Finset.mem_range.mpr hn)]

/-- The same over a range. -/
theorem sum_range_eqAt (μ n : ℕ) (hn : n < 2 ^ μ) (g : ℕ → E) :
    ∑ u ∈ range (2 ^ μ), eqAt (bitsE u μ) n * g u = g n := by
  rw [Finset.sum_congr rfl fun u hu ↦ by rw [eqAt_bitsE_lt (Finset.mem_range.mp hu) hn]]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq (range (2 ^ μ)) n, ite_eq_left (Finset.mem_range.mpr hn)]

/-- A list sum over a range is the finite sum. -/
theorem listRange_sum (n : ℕ) (f : ℕ → E) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- A base-field word read over `E`. -/
theorem zE_ofBF64 (k : K) : FE.toExt3 (FE.ofK (Lvm.FK.ofBF64 k)) = ofK k := by
  rw [FE.toExt3_ofK]; rfl

/-! ## Regions of the word space -/

/-- A region holds the word. -/
abbrev YReg.Has (r : YReg) (y : ℕ) : Prop := r.base ≤ y ∧ y < r.base + 2 ^ r.log

/-- `regSum`'s body over a region list. -/
noncomputable def regSumL (L : List YReg) (S : YSrc → Bool) (f : ℕ → E) (r : List E) : E :=
  (L.map fun reg ↦ if S reg.src then
    ((List.range (2 ^ reg.log)).map fun i ↦ eqAt r (reg.base + i) * f (reg.base + i)).sum else 0).sum

/-- `TInst.src?`'s body over a region list. -/
def ysrcL (L : List YReg) (y : ℕ) : Option YSrc :=
  (L.find? fun r ↦ decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)).map (·.src)

/-- Sorted regions are pairwise disjoint and below `2^yVars`. -/
theorem yregsSorted_pairwise : ∀ L : List YReg, yregsSorted L = true →
    L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log ≤ r'.base) ∧ ∀ r ∈ L, r.base + 2 ^ r.log ≤ 2 ^ yVars
  | [], _ => ⟨List.Pairwise.nil, by simp⟩
  | [r], h => by
    simp only [yregsSorted, decide_eq_true_eq] at h
    exact ⟨List.pairwise_singleton _ _, by simpa using h.2⟩
  | r :: r' :: rs, h => by
    simp only [yregsSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, hb⟩ := yregsSorted_pairwise (r' :: rs) h.2
    have hr' : ∀ r'' ∈ r' :: rs, r'.base ≤ r''.base := by
      intro r'' hr''
      rcases List.mem_cons.mp hr'' with rfl | hr''
      · exact le_rfl
      · have := List.rel_of_pairwise_cons hp hr''
        have := Nat.two_pow_pos r'.log
        (clear h hb hp hr''; omega)
    refine ⟨List.Pairwise.cons (fun r'' hr'' ↦ (h.1.2.trans (hr' r'' hr''))) hp, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · have := hb r' (List.mem_cons_self ..)
      have := Nat.two_pow_pos r'.log
      (clear hb hp hr' hx; omega)
    · exact hb x hx

/-- **A region's words have its source** (sorted regions). -/
theorem ysrcL_of_mem {L : List YReg} (hP : L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log ≤ r'.base))
    {reg : YReg} (hreg : reg ∈ L) {i : ℕ} (hi : i < 2 ^ reg.log) :
    ysrcL L (reg.base + i) = some reg.src := by
  induction L with
  | nil => simp at hreg
  | cons r rs ih =>
    unfold ysrcL
    by_cases hr : reg = r
    · subst hr
      rw [List.find?_cons_of_pos (by simp; omega)]
      rfl
    · have hreg' : reg ∈ rs := (List.mem_cons.mp hreg).resolve_left hr
      have hle := List.rel_of_pairwise_cons hP hreg'
      rw [List.find?_cons_of_neg (by simp; (clear * - hle; omega))]
      exact ih (List.Pairwise.of_cons hP) hreg'

/-- A word outside every region has no source. -/
theorem ysrcL_none {L : List YReg} {y : ℕ} (h : ∀ reg ∈ L, ¬ reg.Has y) : ysrcL L y = none := by
  unfold ysrcL
  rw [List.find?_eq_none.mpr fun r hr ↦ by simpa [YReg.Has] using h r hr]
  rfl

/-- **The cube sum splits into the regions' sums** (sorted regions inside `[0, N)`, `f` zero off them). -/
theorem sum_regions (N : ℕ) : ∀ (L : List YReg), L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log ≤ r'.base) →
    (∀ r ∈ L, r.base + 2 ^ r.log ≤ N) → ∀ (f : ℕ → E), (∀ y, (∀ reg ∈ L, ¬ reg.Has y) → f y = 0) →
    ∑ y ∈ range N, f y = (L.map fun reg ↦ ∑ i ∈ range (2 ^ reg.log), f (reg.base + i)).sum
  | [], _, _, f, hf => by
    simp only [List.map_nil, List.sum_nil]
    exact Finset.sum_eq_zero fun y _ ↦ hf y (by simp)
  | r :: rs, hP, hN, f, hf => by
    have hrN := hN r (List.mem_cons_self ..)
    have hsplit : ∑ y ∈ range N, f y = ∑ y ∈ range N, (if r.Has y then f y else 0) +
        ∑ y ∈ range N, (if r.Has y then 0 else f y) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    have h1 : ∑ y ∈ range N, (if r.Has y then f y else 0) = ∑ i ∈ range (2 ^ r.log), f (r.base + i) := by
      rw [← Finset.sum_filter]
      have hset : (range N).filter (fun y ↦ r.Has y) = Finset.Ico r.base (r.base + 2 ^ r.log) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, YReg.Has]; (clear * - hrN; omega)
      rw [hset, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have h2 := sum_regions N rs (List.Pairwise.of_cons hP) (fun x hx ↦ hN x (List.mem_cons_of_mem _ hx))
      (fun y ↦ if r.Has y then 0 else f y) (fun y hy ↦ by
        split_ifs with hr
        · rfl
        · exact hf y fun reg hreg ↦ by
            rcases List.mem_cons.mp hreg with rfl | hreg
            · exact hr
            · exact hy reg hreg)
    rw [hsplit, h1, h2, List.map_cons, List.sum_cons]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ Finset.sum_congr rfl fun i hi ↦ ?_)
    have hle := List.rel_of_pairwise_cons hP hreg
    rw [ite_eq_right (by simp only [YReg.Has]; (clear * - hle; omega))]

/-- **The seven sources' region sums** add up to the regions' sums. -/
theorem regSumL_sources (L : List YReg) (f : ℕ → E) (r : List E) :
    regSumL L (· == .com) f r + regSumL L (· == .sflat) f r + regSumL L (· == .sigma) f r +
        regSumL L (· == .ks) f r + (regSumL L (· == .pub) f r + regSumL L (· == .qlt) f r +
          regSumL L (· == .one) f r) =
      (L.map fun reg ↦ ∑ i ∈ range (2 ^ reg.log), eqAt r (reg.base + i) * f (reg.base + i)).sum := by
  induction L with
  | nil => simp [regSumL]
  | cons reg L ih =>
    simp only [regSumL, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih, listRange_sum]
    cases reg.src <;> simp <;> ring

/-- Region sums agree when their functions agree on the regions' words. -/
theorem regSumL_congr (L : List YReg) (S : YSrc → Bool) {f g : ℕ → E} (r : List E)
    (h : ∀ reg ∈ L, S reg.src = true → ∀ i < 2 ^ reg.log, f (reg.base + i) = g (reg.base + i)) :
    regSumL L S f r = regSumL L S g r := by
  unfold regSumL
  refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ ?_)
  split_ifs with hS
  · refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    rw [h reg hreg hS i (List.mem_range.mp hi)]
  · rfl

/-- **A region claim holds** iff its value is the region sum of the commitment's words (the maps inside the
commitment). -/
theorem holds_regClaim (μ : ℕ) (L : List YReg) (S : YSrc → Bool) (w : ℕ → ℕ) (r : List E) (v : E) (q : Column μ)
    (hw : ∀ reg ∈ L, S reg.src = true → ∀ i < 2 ^ reg.log, w (reg.base + i) < 2 ^ μ) :
    LeanVM.Protocol.EndToEnd.StackClaim.Holds μ (fun X ↦ regSumL L S (fun y ↦ eqAt X (w y)) r, v) q ↔
      regSumL L S (fun y ↦ ofK (q.values.getD (w y) 0)) r = v := by
  unfold LeanVM.Protocol.EndToEnd.StackClaim.Holds
  refine Eq.congr_left ?_
  simp only [regSumL]
  simp only [← List.sum_map_mul_right]
  rw [sum_list_swap]
  refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ ?_)
  split_ifs with hS
  · simp only [← List.sum_map_mul_right]
    rw [sum_list_swap]
    refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    rw [← sum_fin_eqAt μ (w (reg.base + i)) (hw reg hreg hS i (List.mem_range.mp hi))
      (fun x ↦ ofK (q.values.getD x 0)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  · simp

/-! ## The relayout's family -/

/-- The relayout's kernel over a region list (`relayKern`'s body). -/
noncomputable def relayKernL (L : List YReg) (sw : ℕ → ℕ) (ry pt : List E) : E :=
  regSumL L (· == .sflat) (fun y ↦ eqAt pt (sw y)) ry

/-- **The relayout's summand**: the kernel times `C_rec`'s extension. -/
noncomputable def relayGT (L : List YReg) (sw : ℕ → ℕ) (ry : List E) (μ : ℕ) (f : ℕ → E) (pt : List E) : E :=
  relayKernL L sw ry pt * mleZ μ f pt

theorem polyLE_regSumL (L : List YReg) (S : YSrc → Bool) (ry : List E) (g : ℕ → ℕ) (pre post : List E) :
    PolyLE 1 fun x ↦ regSumL L S (fun y ↦ eqAt (pre ++ x :: post) (g y)) ry := by
  unfold regSumL
  refine polyLE_listSum 1 _ _ fun reg _ ↦ ?_
  by_cases hS : S reg.src = true
  · simp only [hS, ite_true]
    exact polyLE_listSum 1 _ _ fun i _ ↦ PolyLE.const_mul (polyLE_eqAt pre post _) _
  · simp only [hS, Bool.false_eq_true, ite_false]
    exact PolyLE.const 1 0

theorem polyLE_relayG (L : List YReg) (sw : ℕ → ℕ) (ry : List E) (μ : ℕ) (f : ℕ → E) (pre post : List E) :
    PolyLE 2 fun x ↦ relayGT L sw ry μ f (pre ++ x :: post) :=
  PolyLE.mul (polyLE_regSumL L _ ry sw pre post) (polyLE_mleZ μ f pre post)

/-- **The relayout's claim**: before any challenge, the family is the region sum of `C_rec`'s words through the
map (the map inside `C_rec`). -/
theorem relay_nil (L : List YReg) (sw : ℕ → ℕ) (ry : List E) (μ : ℕ) (f : ℕ → E)
    (hw : ∀ reg ∈ L, reg.src = .sflat → ∀ i < 2 ^ reg.log, sw (reg.base + i) < 2 ^ μ) :
    tCubeSum μ (relayGT L sw ry μ f) [] = regSumL L (· == .sflat) (fun y ↦ f (sw y)) ry := by
  rw [tCubeSum_nil]
  have hz : ∀ u < 2 ^ μ, mleZ μ f (bitsE u μ) = f u := fun u hu ↦ by
    unfold mleZ; exact sum_eqAt_bitsE hu _
  unfold relayGT relayKernL regSumL
  rw [Finset.sum_congr rfl fun u hu ↦ by rw [hz u (Finset.mem_range.mp hu), ← List.sum_map_mul_right],
    sum_list_swap]
  refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ ?_)
  split_ifs with hS
  · simp only [← List.sum_map_mul_right]
    rw [sum_list_swap]
    refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    rw [← sum_range_eqAt μ _ (hw reg hreg (by simpa using hS) i (List.mem_range.mp hi)) f, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  · simp

end Lvm.Typed

end

-- New for lvm6 Y1 (2026-11-22): the typed phases at `E = GF(2^128)` (zerocheck, wiring, A23),
-- re-parameterised from season 1's S2GT/S2GL (`LvmE2TProg`, `LvmS2GLMid`): one `E` relation per slot (two `K`
-- coordinates, no `ω`), `Φ_Q` in 43 variables, claims at `E` (no re/im split); and the frozen
-- statement `TypedSpecEStmt` (docs/lvm6/stages/Y1-typed.md §2.1). Definitions only; proofs in `Lvm6Ty*`.

/-!
# The typed phases at `E2` (definitions and the frozen statement)

Season 1's typed phases were already at `E2` with a nonce per challenge (S2GT, `typedSpecT`). Three `E3` residues
are removed here (A1 Q1):
* **The relation** (`relE`, `WiringRelE`): `Q`'s `E` cells are two-limb `E2` twin rows, so the relation at a slot
  is one `E2` equation `A·B + C = 0` on the coordinate-`0` matrices of `entsT` (`matZT Q lay m`, `m < 4`); S1's
  `E3 ⊗_K E2` product `mulY3` and the batching challenge `ω` are gone. A program without `E3` rows
  (`NoE3`) has no other entries, so `WiringRelE` is then S1's relation (`Lvm6TyZero.wiringRelE_iff`).
* **`Φ_Q`** (`PhiQE`) is the sparse extension of the four matrices in `phiVarsE = 2 + 20 + 21 = 43` variables
  (matrix in 2 bits, then `x`, then `y`); A23 draws `κ ∈ E2^2`.
* **The claims** are `E2` claims (`Lvm6.Mb.ClaimE`), one per region (`S_flat` and `σ′` on `C_rec`, `com` and `KS`
  on `C_main`).

The order on the wire (FORMAT6-T-typed.md §1): `τ` (20 groups `G(1)`), 20 equality-mode rounds (`E(2)`, `G(2)`),
`A, B, C`; `γ` (`G(2)`), 21 rounds (`E(2)`, `G(2)`), four matrix and four region values; `κ` (2 groups `G(1)`),
`h` (44 scalars), `t` (`G(6)`).
-/

set_option autoImplicit false

namespace Lvm6.Ty

open Lvm.Loop Lvm.Typed Lvm.E2V LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front
open Lvm6.Mb (ClaimE kG)
open scoped ENNReal

/-! ## Proof-of-work bits (`g = ⌈log₂(8c/7)⌉`, PARAM §1) -/

/-- `τ_i`: numerator 1. -/
abbrev gTau : ℕ := 1
/-- Zerocheck rounds: numerator 3 (as S1; the proof needs 2, the equality factor peeled). -/
abbrev gZero : ℕ := 2
/-- `γ`: numerator 2 (three values). -/
abbrev gGamma : ℕ := 2
/-- Wiring and relayout rounds: numerator 2. -/
abbrev gWire : ℕ := 2
/-- `κ_j`: numerator 1. -/
abbrev gKappa : ℕ := 1
/-- A23's `t`: numerator `phiVarsE = 43`. -/
abbrev gT : ℕ := 6

/-! ## The typed instance -/

/-- **A typed instance at `E2`** (season 1's `TInst` without the statement's public values, which the phases take
as an argument): the program, its layout, and where the regions live. -/
structure TInst6 where
  /-- The program. -/
  Q : Program
  /-- Its typed layout. -/
  lay : Lay
  /-- The `C_main` word of a committed word. -/
  comW : ℕ → ℕ
  /-- The `C_main` word of a `KS` alias word. -/
  ksW : ℕ → ℕ
  /-- The `C_rec` word of an `S_flat` word. -/
  sflatW : ℕ → ℕ
  /-- The `C_rec` word of a `σ′` word. -/
  sigmaW : ℕ → ℕ
  /-- The `QLT` words (public). -/
  qltV : ℕ → Lvm.FK

namespace TInst6

variable (Ti : TInst6)

/-- The source of word `y`. -/
def src? (y : ℕ) : Option YSrc :=
  (Ti.lay.yregs.find? fun r ↦ decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)).map (·.src)

/-- Cell `n` of commitment `rec` (`C_rec` if `rec`, else `C_main`; `0` past it). -/
def comCell (L : Lvm.M3.Lay) (qm : Column L.nuMain) (qr : Column L.nuRec) (rec : Bool) (n : ℕ) : K :=
  if rec then (if h : n < 2 ^ L.nuRec then qr.values[n] else 0)
  else (if h : n < 2 ^ L.nuMain then qm.values[n] else 0)

/-- **A candidate pair's words**: committed and `KS` words from `C_main`, `S_flat` and `σ′` from `C_rec`, `PUB`
from the public words `pw`, `QLT`, the constant `1`. -/
def zOf (L : Lvm.M3.Lay) (pw : ℕ → Lvm.FK) (qm : Column L.nuMain) (qr : Column L.nuRec) (y : ℕ) : Lvm.FK :=
  match Ti.src? y with
  | some .com => Lvm.FK.ofBF64 (comCell L qm qr false (Ti.comW y))
  | some .ks => Lvm.FK.ofBF64 (comCell L qm qr false (Ti.ksW y))
  | some .sflat => Lvm.FK.ofBF64 (comCell L qm qr true (Ti.sflatW y))
  | some .sigma => Lvm.FK.ofBF64 (comCell L qm qr true (Ti.sigmaW y))
  | some .pub => pw y
  | some .qlt => Ti.qltV y
  | some .one => 1
  | none => 0

/-- **The instance check**: the layout is one of `Q`, and its word `1` lies in a `one` region. -/
def Ok : Prop := Ti.lay.Ok Ti.Q ∧ Ti.src? Ti.lay.one = some .one

/-- **The region maps land in the commitments.** -/
def MapsFit (L : Lvm.M3.Lay) : Prop :=
  ∀ y, match Ti.src? y with
    | some .com => Ti.comW y < 2 ^ L.nuMain
    | some .ks => Ti.ksW y < 2 ^ L.nuMain
    | some .sflat => Ti.sflatW y < 2 ^ L.nuRec
    | some .sigma => Ti.sigmaW y < 2 ^ L.nuRec
    | _ => True

end TInst6

/-- The `C_rec` window's log size: 16 at Strike 2B (`C_rec = ⟨16, 45·2^16⟩`, `2^16` words). -/
abbrev relayRounds : ℕ := 16

/-! ## The relation at `E2` and `Φ_Q` -/

/-- **The relation at slot `x`**: `A·B + C` in `E2`, `A = M_0 z`, `B = M_1 z`, `C = M_2 z + M_3 z` (the
coordinate-`0` matrices of `entsT`). -/
def relE (Q : Program) (lay : Lay) (z : ℕ → Lvm.FK) (x : ℕ) : Lvm.FE2 :=
  matZT Q lay 0 z x * matZT Q lay 1 z x + (matZT Q lay 2 z x + matZT Q lay 3 z x)

/-- **The wiring relation at `E2`**: the relation vanishes at every slot. -/
def WiringRelE (Q : Program) (lay : Lay) (z : ℕ → Lvm.FK) : Prop := ∀ x, relE Q lay z x = 0

/-- `Q` has no `E3` row: every entry's coefficient is in `K` (the static condition under which `WiringRelE` is
season 1's relation). -/
def NoE3 (Q : Program) (lay : Lay) : Prop := ∀ e ∈ entsX Q lay, e.c.c₁ = 0 ∧ e.c.c₂ = 0

/-- The selector bits of `Φ_Q` at `E2`: four matrices. -/
abbrev selBitsE : ℕ := 2

/-- **`Φ_Q`'s variables at `E2`**: `2 + 20 + 21 = 43`. -/
abbrev phiVarsE : ℕ := selBitsE + xVars + yVars

/-- The four matrices' entries at `E2` (the coordinate-`0` entries of `entsT`). -/
def entsE (Q : Program) (lay : Lay) : List EntT := (entsT Q lay).filter fun e ↦ decide (e.o < 4)

/-- An entry's index on `Φ_Q`'s cube at `E2`: matrix (2 bits), slot, word. -/
def EntT.idxE (e : EntT) : ℕ := e.o + 4 * (e.x + 2 ^ xVars * e.y)

/-- **`Φ_Q` executably at `E2`**, at a point of `phiVarsE` coordinates. -/
def PhiQFE (Q : Program) (lay : Lay) (pt : List Lvm.FE2) : Lvm.FE2 :=
  (entsE Q lay).foldr (fun e acc ↦ e.c * eqWT pt (EntT.idxE e) + acc) 0

/-- **`Φ_Q` over `E2`** (A23's `Φ` at v6, 43 variables). -/
def PhiQE (Q : Program) (lay : Lay) (pt : List E2) : E2 := Lvm.FE2.toE2 (PhiQFE Q lay (pt.map ofE2))

/-! ## Region sums and the executable part of `z̃` -/

/-- `Σ_{regions of a source in S} Σ_{y in the region} f(y)`. -/
def regSumW {α : Type} [Add α] [Zero α] (Ti : TInst6) (S : YSrc → Bool) (f : ℕ → α) : α :=
  (Ti.lay.yregs.map fun reg ↦ if S reg.src then
    ((List.range (2 ^ reg.log)).map fun i ↦ f (reg.base + i)).sum else 0).sum

/-- `Σ eq(r, y)·f(y)` over the regions of a source in `S`, at `E2`. -/
def regSumT (Ti : TInst6) (S : YSrc → Bool) (f : ℕ → E2) (r : List E2) : E2 :=
  regSumW Ti S fun y ↦ eqAtF r y * f y

/-- **The executable part of `z̃(r_y)`**: `PUB`, `QLT`, `1`. -/
def virtE (Ti : TInst6) (pw : ℕ → Lvm.FK) (ry : List E2) : E2 :=
  regSumT Ti (fun s ↦ s == .pub) (fun y ↦ kG (pw y)) ry +
    regSumT Ti (fun s ↦ s == .qlt) (fun y ↦ kG (Ti.qltV y)) ry +
    regSumT Ti (fun s ↦ s == .one) (fun _ ↦ 1) ry

/-! ## The phases -/

/-- **Zerocheck at `E2`**: `τ` (20 ground coordinates), 20 equality-mode rounds from `0` (degree 2 after the peeled
factor), `A, B, C` at `r_x`, the final claim `A·B + C`. Returns `(r_x, [A, B, C])`. -/
def zeroProgE : VerifierProgram (List E2 × List E2) :=
  e2Samples gTau xVars >>= fun τ ↦ sumcheckE2 gZero 0 3 (τ.map some) >>= fun rf ↦ e2Reads 3 >>= fun v ↦
    VerifierProgram.require (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0) >>= fun _ ↦ pure (rf.1, v)

/-- The wiring's start: `A + γ·B + γ²·C`. -/
def wBatchE (γ : E2) (v : List E2) : E2 := v.getD 0 0 + γ * v.getD 1 0 + γ ^ 2 * v.getD 2 0

/-- The wiring's batch of the four matrix values: `v_A + γ·v_B + γ²·(v_D + v_W)`. -/
def wGE (γ : E2) (vs : List E2) : E2 := vs.getD 0 0 + γ * vs.getD 1 0 + γ ^ 2 * (vs.getD 2 0 + vs.getD 3 0)

/-- **Wiring at `E2`**: `γ`; 21 rounds of degree 2; four matrix values, four region values (committed, `S_flat`,
`σ′`, `KS`); the final claim against `wGE γ vs · z̃(r_y)`. Returns `(r_y, matrix values, region values)`. -/
def wireProgE (Ti : TInst6) (pw : ℕ → Lvm.FK) (v : List E2) : VerifierProgram (List E2 × List E2 × List E2) :=
  e2Sample gGamma >>= fun γ ↦ sumcheckE2 gWire (wBatchE γ v) 3 (List.replicate yVars none) >>= fun rf ↦
    e2Reads 4 >>= fun vs ↦ e2Reads 4 >>= fun rv ↦
      VerifierProgram.require (rf.2 = wGE γ vs * (sumF rv + virtE Ti pw rf.1)) >>= fun _ ↦ pure (rf.1, vs, rv)

/-- A23's line from `a` to `b`. -/
def lineE (a b : List E2) (t : E2) : List E2 := List.zipWith (fun x y ↦ x + t * (x + y)) a b

/-- The line polynomial's value. -/
def hEvalE (hs : List E2) (t : E2) : E2 := hs.foldr (fun c acc ↦ c + t * acc) 0

/-- `y_own(κ) = Σ_o eq(κ, o)·v_o` over the four matrix values. -/
def yOwnE (vs κ : List E2) : E2 := dotF (eqKernelF κ) vs

/-- **A23 at `Φ_Q` in 43 variables**: `κ` (2 ground coordinates), `h` (44 scalars), `t`; the checks. -/
def accProgE (Q : Program) (lay : Lay) (yIn : E2) (a rxy vs : List E2) : VerifierProgram Unit :=
  e2Samples gKappa selBitsE >>= fun κ ↦ e2Reads (phiVarsE + 1) >>= fun hs ↦ e2Sample gT >>= fun t ↦
    VerifierProgram.require (hEvalE hs 0 = yIn ∧ hEvalE hs 1 = yOwnE vs κ ∧
      PhiQE Q lay (lineE a (κ ++ rxy) t) = hEvalE hs t)

/-! ## The claims -/

/-- **A region claim at `E2`**: `Σ_{y, src y = s} eq(r, y)·q[w(y)] = v`, the weight on the commitment's cube. -/
def regClaimE (Ti : TInst6) (s : YSrc) (w : ℕ → ℕ) (r : List E2) (v : E2) : ClaimE :=
  (fun X ↦ regSumT Ti (fun s' ↦ s' == s) (fun y ↦ eqAtF X (w y)) r, v)

/-- The claims the typed phases hand the opening: on `C_rec`, on `C_main`. -/
abbrev OpenClaimsE : Type := List ClaimE × List ClaimE

/-- **The typed claims at `E2`**: on `C_rec` the `S_flat` and `σ′` region claims; on `C_main` the committed block's
and the `KS` aliases' region claims. -/
def typedClaimsE (Ti : TInst6) (ry rv : List E2) : OpenClaimsE :=
  ([regClaimE Ti .sflat Ti.sflatW ry (rv.getD 1 0), regClaimE Ti .sigma Ti.sigmaW ry (rv.getD 2 0)],
    [regClaimE Ti .com Ti.comW ry (rv.getD 0 0), regClaimE Ti .ks Ti.ksW ry (rv.getD 3 0)])

/-- **The typed phases at `E2`**: zerocheck, wiring, A23 at `Φ_Q` (the incoming accumulator `acc`); the four
region claims. -/
@[irreducible] noncomputable def typedProgE (Ti : TInst6) (_L : Lvm.M3.Lay) (pw : ℕ → Lvm.FK)
    (acc : List E2 × E2) : VerifierProgram OpenClaimsE :=
  zeroProgE >>= fun z ↦ wireProgE Ti pw z.2 >>= fun w ↦
    accProgE Ti.Q Ti.lay acc.2 acc.1 (z.1 ++ w.1) w.2.1 >>= fun _ ↦
      pure (typedClaimsE Ti w.1 w.2.2)

/-! ## The relation, the accumulator, the errors -/

/-- **The typed half of a good pair at `E2`**: the relation at `E2` on the candidate's words. -/
def TGoodE (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → Lvm.FK)
    (p : Column L.nuMain × Column L.nuRec) : Prop :=
  WiringRelE Ti.Q Ti.lay (Ti.zOf L pw p.1 p.2)

/-- **The incoming accumulator holds at `Φ_Q`** (43 variables). -/
def AccOkE (Ti : TInst6) (acc : List E2 × E2) : Prop := PhiQE Ti.Q Ti.lay acc.1 = acc.2

/-- The returned claims hold on a pair. -/
def TClaimsHoldE (L : Lvm.M3.Lay) (out : OpenClaimsE) (p : Column L.nuMain × Column L.nuRec) : Prop :=
  (∀ c ∈ out.1, ClaimE.Holds L.nuRec c p.2) ∧ (∀ c ∈ out.2, ClaimE.Holds L.nuMain c p.1)

/-- **The typed phases' error side conditions at `E2`**: every group's escape (`L₀·errG g c`; A23's `κ` and `t`
without `L₀`, their escapes do not depend on the candidates). -/
structure TErrsE (L₀ : ℕ) (εmax : ℝ≥0∞) : Prop where
  tau : (L₀ : ℝ≥0∞) * errG gTau 1 ≤ εmax
  zero : (L₀ : ℝ≥0∞) * errG gZero 3 ≤ εmax
  gamma : (L₀ : ℝ≥0∞) * errG gGamma 2 ≤ εmax
  wire : (L₀ : ℝ≥0∞) * errG gWire 2 ≤ εmax
  kappa : errG gKappa 1 ≤ εmax
  t : errG gT phiVarsE ≤ εmax

/-- `εI = 25·2^-133`, every group's cap (PARAM §1). -/
noncomputable def εI : ℝ≥0∞ := 25 * (2 : ℝ≥0∞)⁻¹ ^ 133

/-! ## The frozen statement -/

/-- **`typedSpecE`'s statement**: from `G ∧ Doomed C (TGoodE ∧ R ∧ AccOkE)` to the doom of the returned `E2` claims
with `R`, generic in the candidate sets `C` and the carried `R`; lead `0`, follower `0`; the errors `TErrsE`. -/
def TypedSpecEStmt : Prop :=
  ∀ (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (C : List Ev → Set (Column L.nuMain × Column L.nuRec)) (R : Column L.nuMain × Column L.nuRec → Prop)
    {L₀ : ℕ} {εmax : ℝ≥0∞} (G : List Ev → Prop),
    Ti.Ok → Ti.MapsFit L → acc.1.length = phiVarsE →
    (∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) → (∀ h, (C h).Finite) → (∀ h, (C h).ncard ≤ L₀) →
    TErrsE L₀ εmax →
    Nonempty (Spec (typedProgE Ti L pw acc)
      (fun h ↦ G h ∧ Doomed C (fun p ↦ TGoodE Ti L pw p ∧ R p ∧ AccOkE Ti acc) h)
      (fun out h ↦ Doomed C (fun p ↦ TClaimsHoldE L out p ∧ R p) h) εmax 0 0)

end Lvm6.Ty
