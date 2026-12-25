import LvmKeccakCallerRing
import LvmFrontBusSpec
import LvmFrontBusGkr
import LvmFrontMech
import PackedBundle0132
import PackedBundle0095Part2
import PackedBundle0102

section BroadPackedBundle0146
section ScopeLvmAccSpec
-- new for lvm (AC-S, BLUEPRINT §12 A23): phase 3b, the accumulator fold, on the wire. Reuses WP-8's
-- zero test `Lvm.KG.zeroSpec` (`LvmKeccakCallerRing`, leanVM's `zt_escape`), WP-2's `readNSuccSpec`,
-- `Spec.sampleE`/`readE`/`require`, the Schwartz-Zippel bound `sz_escape` (`LvmKeccakRounds`) and
-- WP-14's `Spec.orStable` (`LvmCertSFrame`).





/-!
# Phase 3b: folding the incoming accumulator with the proof's own fixed claims

BLUEPRINT §12.4: after the table sumcheck, the verifier samples `κ ∈ E^dk`, reads the `D + 1`
coefficients `h₀ … h_D` of a line polynomial, samples `t`, reads one scalar that must be zero, and
checks `h(0) = acc_in.y`, `h(1) = y_own(κ)` and `AccOk (line(t), h(t))`, where
`line(t) = a + t·(a + b)` (characteristic two) runs from `a = acc_in.pt` to `b = r ++ κ`.

Generic in the evaluator `Φ` (the fixed multilinear polynomial) and in `y_own`, `b`:

* `line`, `hEval` (Horner), `hPoly`; **`lineDeg_mle`**: the restriction of any multilinear
  extension to a line is a polynomial of degree at most the number of variables;
* `accProg`: the phase on the wire;
* `AccHyp`: what the instance must give (`Φ ∘ line` of degree `≤ D`, the endpoints, and
  `y_own(κ) − Φ(b(κ)) = Σ_w eq(κ, w)·δ_w` for the claims' errors `δ`); `AccGood`: the pass check
  holds, `Φ(a) = y_in` (`AccOk acc_in`) and every `δ_w` is zero;
* **`accBadSpec`**: outside `AccGood` the phase never returns in doom; escape `1/|E|` per `κ_j`
  (the `dk` samples are one group, charged `dk/|E|` as the lead), `D/|E|` at `t` (§12.6's table);
* **`accSpecG`**: from `¬AccGood ∨ M` to `M` for any predicate `M` the phase keeps
  (`Spec.orStable`); the instance takes `M` = the committed claims' doom;
* **`accProg_complete`** (non-vacuity): under `AccGood` the honest coefficients pass for every `t`.
-/

namespace Lvm.Acc

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr CompPoly CMlPolynomialEval Polynomial Finset
open scoped ENNReal

/-! ## The line and the line polynomial -/

/-- The line through `a` (at `t = 0`) and `b` (at `t = 1`): `a_i + t·(a_i + b_i)`
(characteristic two, BLUEPRINT §12.4 step 4). -/
def line (a b : List E) (t : E) : List E := List.zipWith (fun x y ↦ x + t * (x + y)) a b

theorem length_line (a b : List E) (t : E) : (line a b t).length = min a.length b.length := by
  simp [line]

theorem line_zero : ∀ (a b : List E), a.length = b.length → line a b 0 = a
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    have ih := line_zero a b (by simpa using h)
    simp only [line, List.zipWith_cons_cons, zero_mul, add_zero] at ih ⊢
    rw [ih]

theorem line_one : ∀ (a b : List E), a.length = b.length → line a b 1 = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    have ih := line_one a b (by simpa using h)
    simp only [line, List.zipWith_cons_cons, one_mul] at ih ⊢
    rw [ih, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- `h(t) = Σ_j h_j t^j` (Horner; `h₀` the constant coefficient). -/
def hEval (hs : List E) (t : E) : E := hs.foldr (fun c acc ↦ c + t * acc) 0

theorem hEval_zero (hs : List E) : hEval hs 0 = hs.headD 0 := by
  cases hs <;> simp [hEval]

theorem hEval_one : ∀ hs : List E, hEval hs 1 = hs.sum
  -- not `rfl`: the kernel's `foldr … = List.sum []` check compared the two folds' functions (0.6 s)
  | [] => List.sum_nil.symm
  | c :: hs => by simp [hEval, ← hEval_one hs]

theorem hEval_cons (c : E) (hs : List E) (t : E) : hEval (c :: hs) t = c + t * hEval hs t := rfl

/-- Horner over a run of indices is the power sum. -/
theorem hEval_range' (f : ℕ → E) (t : E) : ∀ (m k : ℕ),
    hEval ((List.range' k m).map f) t * t ^ k = ∑ i ∈ Finset.Ico k (k + m), f i * t ^ i
  | 0, k => by simp [hEval]
  | m + 1, k => by
    rw [List.range'_succ, List.map_cons, hEval_cons,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : k < k + (m + 1)),
      show k + (m + 1) = k + 1 + m by omega, ← hEval_range' f t m (k + 1), pow_succ]
    ring

/-- The polynomial of a coefficient list. -/
noncomputable def hPoly (hs : List E) : E[X] := hs.foldr (fun c acc ↦ C c + X * acc) 0

theorem eval_hPoly (hs : List E) (t : E) : (hPoly hs).eval t = hEval hs t := by
  induction hs with
  | nil => simp [hPoly, hEval]
  | cons c hs ih =>
    simp only [hPoly, List.foldr_cons, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X] at ih ⊢
    rw [ih]; rfl

theorem natDegree_hPoly : ∀ (hs : List E) (n : ℕ), hs.length ≤ n + 1 → (hPoly hs).natDegree ≤ n
  | [], _, _ => by simp [hPoly]
  | c :: hs, n, h => by
    simp only [hPoly, List.foldr_cons]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    rcases hs with _ | ⟨c', hs'⟩
    · simp
    · have hn : 1 ≤ n := by simp at h; omega
      refine (natDegree_mul_le).trans ?_
      have := natDegree_hPoly (c' :: hs') (n - 1) (by simp at h ⊢; omega)
      have hX : (X : E[X]).natDegree ≤ 1 := natDegree_X_le
      simp only [hPoly] at this
      omega

/-! ## The restriction of a multilinear extension to a line -/

/-- `eq(line(t), w)` as a polynomial in `t`. -/
noncomputable def eqPoly : List E → List E → ℕ → E[X]
  | x :: a, y :: b, w =>
    (if w % 2 = 1 then C x + X * C (x + y) else 1 + (C x + X * C (x + y))) * eqPoly a b (w / 2)
  | _, _, _ => 1

theorem eval_eqPoly : ∀ (a b : List E) (w : ℕ) (t : E), (eqPoly a b w).eval t = eqAt (line a b t) w
  | [], _, _, _ => by simp [eqPoly, line]
  | _ :: _, [], _, _ => by simp [eqPoly, line]
  | x :: a, y :: b, w, t => by
    simp only [eqPoly, line, List.zipWith_cons_cons, eval_mul, eqAt_cons]
    rw [← line, ← eval_eqPoly a b (w / 2) t]
    split_ifs <;> simp

theorem natDegree_eqPoly : ∀ (a b : List E) (w : ℕ), (eqPoly a b w).natDegree ≤ a.length
  | [], _, _ => by simp [eqPoly]
  | _ :: _, [], _ => by simp [eqPoly]
  | x :: a, y :: b, w => by
    simp only [eqPoly, List.length_cons]
    have ha := natDegree_eqPoly a b (w / 2)
    have hl : (C x + X * C (x + y) : E[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by
        have := natDegree_X_le (R := E); simp only [natDegree_C]; omega)))
    split_ifs
    · exact (natDegree_mul_le).trans (by omega)
    · refine (natDegree_mul_le).trans ?_
      have : (1 + (C x + X * C (x + y)) : E[X]).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) hl)
      omega

/-- **The degree bound of the line restriction**: on the line from `a` to `b`, the extension of a
column of `2^D` cells is a polynomial of degree at most `D` in `t`. -/
theorem lineDeg_mle {D : ℕ} (q : Column D) (a b : List E) (ha : a.length = D) (hb : b.length = D) :
    ∃ g : E[X], g.natDegree ≤ D ∧
      ∀ t, g.eval t = eval₂Mle q.values (algebraMap K E) (vecOf D (line a b t)) := by
  refine ⟨∑ x ∈ range (2 ^ D), C (ofK (q.values.getD x 0)) * eqPoly a b x, ?_, fun t ↦ ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun x _ ↦ (natDegree_C_mul_le _ _).trans ?_
    exact ha ▸ natDegree_eqPoly a b x
  · have hl : (line a b t).length = D := by rw [length_line, ha, hb, min_self]
    rw [← sum_eqEval_mul, toList_vecOf _ hl, eval_finsetSum,
      Fin.sum_univ_eq_sum_range (fun x ↦ Verifier.eqEval (line a b t) (EndToEnd.boolPoint D x) *
        ofK (q.values.getD x 0))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have he := eqEval_boolPoint_eqAt (line a b t) x
    rw [hl] at he
    rw [eval_mul, eval_C, eval_eqPoly, he, mul_comm]

/-! ## The phase -/

/-- **Phase 3b on the wire** (BLUEPRINT §12.3–§12.4): `κ` (`dk` samples), the line polynomial's
`D + 1` coefficients, `t`, the zero scalar; then the checks: `ok` (the fixed columns outside `Φ`,
i.e. `PUB`), `h(0) = y_in`, `h(1) = y_own(κ)`, the zero scalar, and `AccOk accOut`:
`Φ(line(a, b(κ), t)) = h(t)`. -/
def accProg (dk D : ℕ) (ok : Bool) (yIn : E) (a : List E) (yOwn : List E → E)
    (bOf : List E → List E) (Φ : List E → E) : VerifierProgram Unit :=
  (VerifierProgram.sampleChallenges dk).bind fun κ ↦
    (VerifierProgram.readScalars (D + 1)).bind fun hs ↦
      VerifierProgram.sampleChallenge.bind fun t ↦
        VerifierProgram.readScalar.bind fun z ↦
          VerifierProgram.require (ok = true ∧ hEval hs 0 = yIn ∧ hEval hs 1 = yOwn κ ∧ z = 0 ∧
            Φ (line a (bOf κ) t) = hEval hs t)

/-- **What the instance gives**: `Φ` on the line from `a` to `b(κ)` has degree at most `D`; the
line's endpoints are `a` and `b(κ)`; `y_own(κ) − Φ(b(κ))` is the multilinear extension in `κ` of
the claims' errors `δ` (BLUEPRINT §12.6: `Σ_k eq(κ, k)(v_fix[k] − F̃_k(r))`). -/
structure AccHyp (dk D : ℕ) (a : List E) (yOwn : List E → E) (bOf : List E → List E)
    (Φ : List E → E) (δ : ℕ → E) : Prop where
  line_deg : ∀ κ : List E, κ.length = dk →
    ∃ g : E[X], g.natDegree ≤ D ∧ ∀ t, g.eval t = Φ (line a (bOf κ) t)
  at0 : ∀ κ : List E, κ.length = dk → line a (bOf κ) 0 = a
  at1 : ∀ κ : List E, κ.length = dk → line a (bOf κ) 1 = bOf κ
  fold : ∀ κ : List E, κ.length = dk → yOwn κ - Φ (bOf κ) = ∑ w ∈ range (2 ^ dk), eqAt κ w * δ w

/-- **Nothing to fold away**: the pass check holds, the incoming claim is true (`AccOk acc_in`),
and every fixed claim is (`δ = 0`). -/
def AccGood (dk : ℕ) (ok : Bool) (yIn : E) (a : List E) (Φ : List E → E) (δ : ℕ → E) : Prop :=
  ok = true ∧ Φ a = yIn ∧ ∀ w < 2 ^ dk, δ w = 0

/-! ## Outside `AccGood`: the phase never returns in doom -/

section Bad

variable {dk D : ℕ} {ok : Bool} {yIn : E} {a : List E} {yOwn : List E → E}
  {bOf : List E → List E} {Φ : List E → E} {δ : ℕ → E} {εmax T : ℝ≥0∞}

/-- The one candidate of a history-free doom. -/
abbrev unitC : List Ev → Set Unit := fun _ ↦ Set.univ

theorem stable_unitC : Stable unitC := fun _ _ _ ↦ rfl

theorem ncard_unitC (h : List Ev) : (unitC h).ncard ≤ 1 := by simp [unitC]

theorem doomed_unitC {A : Unit → Prop} {h : List Ev} : Doomed unitC A h ↔ ¬ A () := by
  constructor
  · intro hd ha; exact hd () (Set.mem_univ _) ha
  · intro hn q _ hq; exact hn hq

/-- The doom after `t`: the checks cannot all pass at `t`. -/
def DoomT (ok : Bool) (yIn : E) (a : List E) (yOwn : List E → E) (bOf : List E → List E)
    (Φ : List E → E) (κ hs : List E) (t : E) : Prop :=
  ¬ (ok = true ∧ hEval hs 0 = yIn ∧ hEval hs 1 = yOwn κ ∧ hEval hs t = Φ (line a (bOf κ) t))

open Classical in
/-- The escape at `t`: a wrong line polynomial agrees with `Φ ∘ line` at `D` points at most. -/
theorem escape_t (H : AccHyp dk D a yOwn bOf Φ δ) {κ hs : List E} (hκ : κ.length = dk)
    (hhs : hs.length = D + 1) (hd : ¬ (ZeroOn δ κ dk ∧ (ok = true ∧ Φ a = yIn))) :
    (Fintype.card E : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun c ↦
      ¬ DoomT ok yIn a yOwn bOf Φ κ hs c).card : ℝ≥0∞) ≤ errE D := by
  classical
  rw [card_filter_eq_avgE]
  by_cases hp : ok = true ∧ hEval hs 0 = yIn ∧ hEval hs 1 = yOwn κ
  · obtain ⟨g, hg, hgv⟩ := H.line_deg κ hκ
    have hne : hPoly hs ≠ g := by
      intro he
      have e0 := hgv 0
      have e1 := hgv 1
      rw [← he, eval_hPoly, H.at0 κ hκ] at e0
      rw [← he, eval_hPoly, H.at1 κ hκ] at e1
      refine hd ⟨(zeroOn_full δ hκ).mpr ?_, hp.1, by rw [← e0, hp.2.1]⟩
      rw [← H.fold κ hκ, ← e1, hp.2.2, sub_self]
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
      (sz_escape hne (natDegree_hPoly hs D (by omega)) hg)
    rw [eval_hPoly, hgv]
    exact (not_not.mp hc).2.2.2
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun hc ↦ ?_).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
    have hc' := not_not.mp hc
    exact hp ⟨hc'.1, hc'.2.1, hc'.2.2.1⟩

open Classical in
/-- **Outside `AccGood` the phase never returns in doom**: each `κ_j` escapes with `1/|E|` (WP-8's
zero test; the `dk` samples are one group, so the lead is `dk/|E|`), `t` with `D/|E|` (a wrong line
polynomial), the reads keep doom, and the checks reject. -/
noncomputable def accBadSpec (H : AccHyp dk D a yOwn bOf Φ δ) (hD : errE D ≤ εmax)
    (hT : T ≤ εmax) :
    Spec (accProg dk D ok yIn a yOwn bOf Φ) (fun _ ↦ ¬ AccGood dk ok yIn a Φ δ)
      (fun _ _ ↦ False) εmax (dk * errE 1) T :=
  let R : Unit → Prop := fun _ ↦ ok = true ∧ Φ a = yIn
  ((Lvm.KG.zeroSpec (C := unitC) (L₀ := 1) (εmax := εmax) (T := 0) stable_unitC ncard_unitC
      (fun _ ↦ δ) R (n := dk) (m := dk) le_rfl).bind fun κ ↦
    (readNSuccSpec (εmax := εmax) (T := errE D + 0)
        (fun hist ↦ κ.length = dk ∧ Doomed unitC (fun q ↦ ZeroOn δ κ dk ∧ R q) hist)
        (fun _ _ h ↦ h) (by rwa [add_zero]) D).bind fun hs ↦
      (Spec.sampleE (εmax := εmax) (T := 0) (errE D)
          (Pre := fun hist ↦ hs.length = D + 1 ∧
            (κ.length = dk ∧ Doomed unitC (fun q ↦ ZeroOn δ κ dk ∧ R q) hist))
          (Post := fun t _ ↦ DoomT ok yIn a yOwn bOf Φ κ hs t)
          (fun _ ⟨hhs, hκ, hd⟩ ↦ escape_t H hκ hhs (doomed_unitC.mp hd))).bind fun t ↦
        (Spec.readE (εmax := εmax) (T := T) (Post := fun _ _ ↦ DoomT ok yIn a yOwn bOf Φ κ hs t)
            (fun _ _ h ↦ h) hT).bind fun z ↦
          Spec.require (Pre := fun _ ↦ DoomT ok yIn a yOwn bOf Φ κ hs t) (Post := fun _ _ ↦ False)
            fun _ (hd : DoomT ok yIn a yOwn bOf Φ κ hs t)
              (hc : ok = true ∧ hEval hs 0 = yIn ∧ hEval hs 1 = yOwn κ ∧ z = 0 ∧
                Φ (line a (bOf κ) t) = hEval hs t) ↦
            hd ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.2.symm⟩).mono
    (fun _ hg ↦ by
      rw [doomed_unitC]
      rintro ⟨hz, hok, hΦ⟩
      exact hg ⟨hok, hΦ, (zeroOn_nil δ dk).mp hz⟩)
    (fun _ _ h ↦ h) le_rfl (by simp) le_rfl

end Bad

/-! ## The phase: outside `AccGood` rejected, inside it the follower's doom carried -/

section Spec

variable {dk D : ℕ} {ok : Bool} {yIn : E} {a : List E} {yOwn : List E → E}
  {bOf : List E → List E} {Φ : List E → E} {δ : ℕ → E} {εmax T : ℝ≥0∞}

/-- **The phase's specification** (BLUEPRINT §12.6 `accSpec`, generic): from `¬AccGood ∨ M` to
`M`, for a predicate `M` of the history the phase keeps (the committed claims' doom). Escape
`1/|E|` per `κ_j`, `D/|E|` at `t`; lead the larger of `dk/|E|` and the follower's. -/
noncomputable def accSpecG (H : AccHyp dk D a yOwn bOf Φ δ) (M : List Ev → Prop)
    (hM : ∀ h₀ l, (accProg dk D ok yIn a yOwn bOf Φ).Reach h₀ l → M h₀ → M (h₀ ++ l))
    (hD : errE D ≤ εmax) (hT : T ≤ εmax) :
    Spec (accProg dk D ok yIn a yOwn bOf Φ) (fun h ↦ ¬ AccGood dk ok yIn a Φ δ ∨ M h)
      (fun _ h ↦ M h) εmax (max (dk * errE 1) T) T :=
  (accBadSpec H hD hT).orStable hM hT

/-- **Completeness (non-vacuity)**: under `AccGood`, the honest coefficients (those of `Φ ∘ line`)
pass every check of the phase, for every `κ` and `t`, with the zero scalar `0`. -/
theorem accProg_complete (H : AccHyp dk D a yOwn bOf Φ δ) (hg : AccGood dk ok yIn a Φ δ)
    (κ : List E) (hκ : κ.length = dk) :
    ∃ hs : List E, hs.length = D + 1 ∧ ∀ t : E,
      ok = true ∧ hEval hs 0 = yIn ∧ hEval hs 1 = yOwn κ ∧ (0 : E) = 0 ∧
        Φ (line a (bOf κ) t) = hEval hs t := by
  obtain ⟨g, hgd, hgv⟩ := H.line_deg κ hκ
  have hev : ∀ t, hEval ((List.range (D + 1)).map g.coeff) t = g.eval t := fun t ↦ by
    have key := hEval_range' g.coeff t (D + 1) 0
    rw [pow_zero, mul_one, zero_add, ← List.range_eq_range', ← Finset.range_eq_Ico] at key
    rw [key, eval_eq_sum_range' (n := D + 1) (by omega)]
  refine ⟨(List.range (D + 1)).map g.coeff, by simp, fun t ↦ ⟨hg.1, ?_, ?_, rfl, ?_⟩⟩
  · rw [hev, hgv, H.at0 κ hκ, hg.2.1]
  · rw [hev, hgv, H.at1 κ hκ, ← sub_eq_zero, ← neg_sub, H.fold κ hκ, neg_eq_zero]
    exact Finset.sum_eq_zero fun w hw ↦ by rw [hg.2.2 w (Finset.mem_range.mp hw), mul_zero]
  · rw [hev, hgv]

end Spec

end Lvm.Acc

end ScopeLvmAccSpec

section ScopeLvmKeccakCaller
-- New for lvm (WP-8): the Keccak GKR with caller claims (BLUEPRINT §4.1–4.2, §11 A6), on WP-2's port
-- of leanVM's `gkrSpec` (`LvmKeccakGkr`).


/-!
# The Keccak phase with the caller's output claims

V_S's phases 4 (`CH`) and 6 (`KS`) run, on a 64-slot block `qk` of `2^h` steps:

```
r ← h challenges;  v ← 25 scalars (all output lanes, bound before any lane challenge, A6);
res ← verifyKeccak h r v;  ring ← ringSwitch res.slicePoint res.slices
```

leanVM's `OutputClaim` is one value per lane at one instance point (`keccak_gkr/src/lib.rs:124-133`);
leanVM's `gkrSpec` starts from doom of "the lane claims against the committed middle state hold
at `inst`, and the middle state agrees with twelve rounds of the input at `inst`" (`midAgree`),
and leaves the region's validity at every step to the phase that draws `inst`. Here that phase
is the `r` samples themselves: they are a **zero test** of 64 tables over the steps (`callDelta`):
the 25 middle-state mismatches `midDelta`, and for each tied lane `l < nt` the mismatch between the
caller's column `Y l` and lane `l` of the permutation's output. So:

* Pre: doom of `RegionValid ∧ OutRel ∧ R` (the middle state is twelve rounds of the input at every
  step, and `Y l x = keccakF(in_x)[l]` for every tied lane and step);
* Post: doom of `RingColTrue (the switched slices) ∧ colTrue (the committed-output word) ∧
  TiedTrue (Ỹ_l(r) = v_l for the tied lanes) ∧ R`.

Groups: the `h` samples at `L₀/|E|` each (lead), the GKR's (largest `L₀·46/|E|`), ring
switching's six at `L₀/|E|`. Instances: `CH` ties lanes `0 … 3` to slots `52 … 55` (`chY`), `KS`
ties all 25 (`nt = 25`; V_S's `ksOutputClaims0` layout is the caller's choice of `Y`).
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

/-! ## The program -/

/-- **The Keccak phase with caller claims** (V_S phases 4 and 6). -/
def callerProg (h : ℕ) :
    VerifierProgram (List E × List E × (List ColumnClaim × List E × List E) × (E × (List E → E))) :=
  VerifierProgram.sampleChallenges h >>= fun r ↦
  VerifierProgram.readScalars 25 >>= fun v ↦
  verifyKeccak h r v >>= fun res ↦
  ringSwitch res.2.1 res.2.2 >>= fun ring ↦
  VerifierProgram.ret (r, v, res, ring)

/-! ## The relation and the claims -/

variable (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K)

/-- The caller's tied lanes `l < nt` are the permutation's output lanes at every step. -/
def OutRel : Prop := ∀ l < nt, ∀ x < 2 ^ h, Y l x = laneWord (keccakF1600 (inState h col 0 x)) l

/-- The tied lanes' claims at the instance point `r`: `Ỹ_l(r) = v_l`. -/
def TiedTrue (r v : List E) : Prop := ∀ l < nt, stepMle h r (Y l) = v.getD l 0

/-- The zero-test table of the `r` samples: table `t < 25` the middle-state mismatch, table
`25 + l` (`l < nt`) the tied lane's mismatch, index `x + 2^h·t`. -/
def callDelta (w : ℕ) : E :=
  if w / 2 ^ h < 25 then midDelta h col (w / 2 ^ h) (w % 2 ^ h)
  else if w / 2 ^ h < 25 + nt then
    ofK (Y (w / 2 ^ h - 25) (w % 2 ^ h)) +
      ofK (laneWord (roundsFrom 12 12 (inState h col 1 (w % 2 ^ h))) (w / 2 ^ h - 25))
  else 0

theorem laneWord_inState (m x l : ℕ) (hl : l < 25) :
    laneWord (inState h col m x) l = col (x + 2 ^ h * (25 * m + l)) := by
  rw [laneWord, lane_inState h col m x hl]
  rfl

/-- **The table vanishes** on a valid region with true tied lanes. -/
theorem callDelta_zero (hv : RegionValid h col) (ho : OutRel h nt col Y) :
    ZeroOn (callDelta h nt col Y) [] (h + 6) := by
  rw [zeroOn_nil]
  intro w hw
  have hx : w % 2 ^ h < 2 ^ h := Nat.mod_lt _ (Nat.two_pow_pos h)
  have hv' := hv _ hx
  unfold callDelta
  split_ifs with h1 h2
  · rw [midDelta, ← hv', laneWord_inState h col 1 _ _ h1, Nat.mul_one]
    exact CharTwo.add_self_eq_zero _
  · rw [ho _ (by (clear * - h1 h2; omega)) _ hx, keccakF_eq, ← hv']
    exact CharTwo.add_self_eq_zero _
  · rfl

theorem lane_ofLane' (w : UInt64) : K.lane (K.ofLane w) = w := rfl

theorem ofK_injective : Function.Injective (ofK : K → E) := (algebraMap K E).injective

/-- **Conversely, a vanishing table** is a valid region with true tied lanes (the start of the
zero test is the relation itself). -/
theorem valid_of_callDelta_zero (hnt : nt ≤ 25) (hz : ZeroOn (callDelta h nt col Y) [] (h + 6)) :
    RegionValid h col ∧ OutRel h nt col Y := by
  rw [zeroOn_nil] at hz
  have hp := Nat.two_pow_pos h
  have at_ : ∀ x < 2 ^ h, ∀ t < 64, callDelta h nt col Y (x + 2 ^ h * t) = 0 := fun x hx t ht ↦
    hz _ (by rw [pow_add]; nlinarith)
  have e1 : ∀ x < 2 ^ h, ∀ t, (x + 2 ^ h * t) / 2 ^ h = t := fun x hx t ↦ by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, zero_add]
  have e2 : ∀ x < 2 ^ h, ∀ t, (x + 2 ^ h * t) % 2 ^ h = x := fun x hx t ↦ by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hmid : ∀ x < 2 ^ h, ∀ t < 25,
      laneWord (roundsFrom 0 12 (inState h col 0 x)) t = col (x + 2 ^ h * (25 + t)) := by
    intro x hx t ht
    have := at_ x hx t (by (clear * - ht; omega))
    simp only [callDelta, e1 x hx, e2 x hx, ht, ite_true, midDelta] at this
    exact ofK_injective (add_eq_zero_iff_E.1 this)
  have hv : RegionValid h col := by
    intro x hx
    refine Vector.ext fun l hl ↦ ?_
    rw [← LeanVM.Protocol.KeccakGkr.lane_eq _ hl, ← LeanVM.Protocol.KeccakGkr.lane_eq _ hl,
      lane_inState h col 1 x hl, Nat.mul_one, ← hmid x hx l hl, laneWord, lane_ofLane']
  refine ⟨hv, fun l hl x hx ↦ ?_⟩
  have := at_ x hx (25 + l) (by (clear * - hnt hl; omega))
  simp only [callDelta, e1 x hx, e2 x hx, show ¬ 25 + l < 25 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), ite_false,
    show 25 + l < 25 + nt by (clear * - hl; omega), ite_true, Nat.add_sub_cancel_left] at this
  rw [ofK_injective (add_eq_zero_iff_E.1 this), keccakF_eq, hv x hx]

/-- **The table's extension vanishes at `r`** when the GKR's starting claims and the tied lanes'
claims hold there. -/
theorem callDelta_zeroOn {r v : List E} (hr : r.length = h) (hnt : nt ≤ 25)
    (hout : outClaimsTrueMid h col r v) (hmid : midAgree h col r)
    (htied : TiedTrue h nt Y r v) : ZeroOn (callDelta h nt col Y) r (h + 6) := by
  intro t ht
  rw [hr, show h + 6 - h = 6 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)] at ht
  unfold foldT
  rw [hr]
  have e : ∀ w ∈ range (2 ^ h), callDelta h nt col Y (w + 2 ^ h * t) =
      if t < 25 then midDelta h col t w
      else if t < 25 + nt then
        ofK (Y (t - 25) w) + ofK (laneWord (roundsFrom 12 12 (inState h col 1 w)) (t - 25))
      else 0 := by
    intro w hw
    have hw' := Finset.mem_range.1 hw
    have hp := Nat.two_pow_pos h
    have e1 : (w + 2 ^ h * t) / 2 ^ h = t := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hw', zero_add]
    have e2 : (w + 2 ^ h * t) % 2 ^ h = w := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw']
    simp only [callDelta, e1, e2]
  rw [Finset.sum_congr rfl fun w hw ↦ by rw [e w hw]]
  split_ifs with h1 h2
  · have := hmid t h1
    simp only [stepMle] at this
    simp only [midDelta, mul_add, Finset.sum_add_distrib, this]
    exact CharTwo.add_self_eq_zero _
  · have h3 := htied (t - 25) (by (clear * - ht h1 h2; omega))
    have h4 := hout (t - 25) (by (clear * - hnt ht h1 h2; omega))
    simp only [stepMle] at h3 h4
    simp only [mul_add, Finset.sum_add_distrib, h3, h4]
    exact CharTwo.add_self_eq_zero _
  · simp

/-! ## The specification -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ}

/-- The postcondition of the phase. -/
def CallerPost (P nt : ℕ) (qk : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop)
    (out : List E × List E × (List ColumnClaim × List E × List E) × (E × (List E → E)))
    (hist : List Ev) : Prop :=
  out.1.length = P + 4 ∧ out.2.1.length = 25 ∧
    Doomed C (fun q ↦ RingColTrue (P + 4) (qk q) out.2.2.2 ∧
      (∀ c ∈ out.2.2.1.1, colTrue (P + 4) (qk q) c) ∧ TiedTrue (P + 4) nt (Y q) out.1 out.2.1 ∧
      R q) hist

/-- **The Keccak phase with caller claims**, round by round: from doom of "the region is valid,
the tied lanes are the permutation's output, and `R`" to doom of "the switched slice claim, the
committed-output word claim, the tied lanes' claims at `r`, and `R`". Lead `h·L₀/|E|`. -/
noncomputable def callerSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (P nt : ℕ)
    (hnt : nt ≤ 25) (qk : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) {εmax T : ℝ≥0∞}
    (h46 : (L₀ : ℝ≥0∞) * errE 46 ≤ εmax)
    (hring : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + T ≤ εmax) :
    Spec (callerProg (P + 4))
      (Doomed C (fun q ↦ RegionValid (P + 4) (qk q) ∧ OutRel (P + 4) nt (qk q) (Y q) ∧ R q))
      (CallerPost (C := C) P nt qk Y R) εmax (((P + 4 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) T :=
  have h6 : (L₀ : ℝ≥0∞) * errE 6 ≤ εmax := le_trans (by gcongr; exact errE_mono (by norm_num)) h46
  ((zeroSpec (T := 0) hst hcard (fun q ↦ callDelta (P + 4) nt (qk q) (Y q)) R
      (n := P + 4 + 6) (m := P + 4) (by omega)).mono
    (fun hist (hd : Doomed C (fun q ↦ RegionValid (P + 4) (qk q) ∧
        OutRel (P + 4) nt (qk q) (Y q) ∧ R q) hist) ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦
      ⟨(valid_of_callDelta_zero (P + 4) nt (qk q) (Y q) hnt hz).1,
        (valid_of_callDelta_zero (P + 4) nt (qk q) (Y q) hnt hz).2, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr : r.length = P + 4 then
    ((doomReadN (T := (L₀ : ℝ≥0∞) * errE 6) hst
        (fun q ↦ ZeroOn (callDelta (P + 4) nt (qk q) (Y q)) r (P + 4 + 6) ∧ R q) h6 24).mono
      (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun v ↦
    if hv : v.length = 25 then
      ((specWithRet (gkrSpec (T := (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + T) hst hcard
          (fun q ↦ TiedTrue (P + 4) nt (Y q) r v ∧ R q) qk P hr hv hring h46)
          (retOK_verifyKeccak_point (P + 4) r v (by omega) hr)).mono
        (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout, hmid, htied, hR⟩ ↦
          ⟨callDelta_zeroOn (P + 4) nt (qk q) (Y q) hr hnt hout hmid htied, hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦
      if hres : res.2.1.length = P + 4 + 6 ∧ res.2.2.length = 64 then
        ((ringColSpec (T := T) hst hcard (P + 4) qk
            (fun q ↦ (∀ c ∈ res.1, colTrue (P + 4) (qk q) c) ∧ TiedTrue (P + 4) nt (Y q) r v ∧ R q)
            res.2.1 res.2.2 hres).mono
          (fun _ (hd : (res.2.1.length = r.length + 6 ∧ res.2.2.length = 64) ∧ _) ↦
            Doomed.mono hd.2 fun q ⟨hsl, hcol, htied, hR⟩ ↦ ⟨hcol, hsl, htied, hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun ring ↦
        (Spec.ret (r, v, res, ring)).mono (fun _ hd ↦ ⟨hr, hv, hd⟩) (fun _ _ h ↦ h) le_rfl
          le_rfl le_rfl
      else Spec.dead.mono (fun _ (hd : (res.2.1.length = r.length + 6 ∧ res.2.2.length = 64) ∧ _) ↦
        hres ⟨by rw [hd.1.1, hr], hd.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hv hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The two instances -/

/-- `CH`'s output lanes `0 … 3` at slots `ys + l` of its block (`ys = 52` in `M3.v0`). -/
def chY (hN ys : ℕ) (col : ℕ → K) (l x : ℕ) : K := col (x + 2 ^ hN * (ys + l))

/-- `KS`'s output lanes in `M3.v0`'s layout: lanes `0 … 13` at slots `50 … 63` of its block, lanes
`14 … 24` in `C_main` at `y2 + (l − 14)·2^hk`. -/
def ksY (hk y2 : ℕ) (main : ℕ → K) (ks : ℕ → K) (l x : ℕ) : K :=
  if l < 14 then ks (x + 2 ^ hk * (50 + l)) else main (y2 + (l - 14) * 2 ^ hk + x)

end Lvm.KG

end ScopeLvmKeccakCaller

section ScopeLvmSpongeTableLink
-- New for lvm (WP-8): the KS sponge link as a doom specification (BLUEPRINT §4.2): V_S's `M3.v0` KS link
-- (`ksLink0`, `contShift`) on leanVM's DSL.





-- ===== merged from `LvmChainTableLinkMath` (GOLF module merge: `LvmChainTableLinkMath.lean` is now a stub importing `LvmSpongeTableLink`) =====
section
-- New for lvm (WP-8): the algebra of the CH link (BLUEPRINT §4.1): V_S's `M3.v0` link formulas over `E`,
-- the zero-test tables and the identities the link's specification (`LvmChainTableLink`) needs.

/-!
# The `CH` link: formulas and identities

The link `in_{x+1} = Pad43(Y_x)` (`x + 1 < 2^h`) is checked bitwise on lanes `0 … 7` by a zero test
at `(ρ, λ, ζ) ∈ E^h × E^3 × E^6` and a shift sumcheck, and on lanes `8 … 24` (constants) by a zero
test riding on the shift sumcheck's challenges. With `ω(l, p) = eq(λ, l)·eq(ζ, p)`:

* `padWeightE`, `padConstE`, `chShiftTargetE`, `chSc2TargetE`, `wtE`: V_S's `padWeight`,
  `padConst`, `chShiftTarget0`, `chSc2Target0`, `wt` (`LvmDecideV0`) over `E`, with `eqAt` for the
  verifier's `eq` tables;
* **`padSum_eq`**: `Σ_{l<8, p<64} ω(l,p)·Pad43(y)[64l + p] = padConst + Σ_{m<4, q<64} W(m,q)·y[64m + q]`;
* `linkDelta`, `constDelta`: the zero-test tables; **`linkBits_of_zero`**, **`const_of_zero`**: they
  vanish exactly on the relation; **`linkZero_iff`**: at full length the link table's extension is
  `target + F(0)`, the shift sumcheck's claim (`shiftSum`);
* the sumcheck families `Fsh` (shift, `h` rounds) and `G2` (the `Y` lane, 2 rounds) and their ends
  (`Fsh_end`, `G2_nil`, `G2_end`) in the slices at `(ρ', λ, 0, 0, 0)` and `(ρ', μ, sel(ys/4))`.
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.Ring Finset

/-! ## V_S's link formulas over `E` -/

/-- `ρ`, `λ`, `ζ` from the link's `h + 9` challenges. -/
def chRho (h : ℕ) (chal : List E) : List E := chal.take h
/-- The lane challenges `λ` (3). -/
def chLam (h : ℕ) (chal : List E) : List E := (chal.drop h).take 3
/-- The bit challenges `ζ` (6). -/
def chZeta (h : ℕ) (chal : List E) : List E := chal.drop (h + 3)

/-- `ω(l, p) = eq(λ, l)·eq(ζ, p)`. -/
def omegaE (lam zeta : List E) (l p : ℕ) : E := eqAt lam l * eqAt zeta p

/-- The weight of bit `q` of `Y` lane `m` through `Pad43` (V_S's `padWeight`). -/
def padWeightE (lam zeta : List E) (m q : ℕ) : E :=
  if q ≤ 55 then omegaE lam zeta m (q + 8) else omegaE lam zeta (m + 1) (q - 56)

/-- The constant bits of `Pad43`'s lanes `0 … 7` (V_S's `padConst`): `0x43`, and `0x01` at bit 8
of lane 4. -/
def padConstE (lam zeta : List E) : E :=
  (∑ p ∈ range 8, if (0x43 : ℕ).testBit p then omegaE lam zeta 0 p else 0) + omegaE lam zeta 4 8

/-- The shift sumcheck's claim `C·(1 + eq(ρ, 1^h))` (V_S's `chShiftTarget0`). -/
def chShiftTargetE (h : ℕ) (chal : List E) : E :=
  padConstE (chLam h chal) (chZeta h chal) * (1 + prodE (chRho h chal))

/-- The two-round sumcheck's claim `f₁ + S(ρ, ρ')·Σ_p eq(ζ, p) inS_p` (V_S's `chSc2Target0`). -/
def chSc2TargetE (h : ℕ) (chal : List E) (shift : List E × E) (inS : List E) : E :=
  shift.2 + shiftEvalE (chRho h chal) shift.1 *
    ∑ p ∈ range 64, eqAt (chZeta h chal) p * inS.getD p 0

/-- `W̃(μ, q) = Σ_m eq(μ, m)·W(m, q)` (V_S's `wt`). -/
def wtE (lam zeta mu : List E) (q : ℕ) : E := ∑ m ∈ range 4, eqAt mu m * padWeightE lam zeta m q

/-- The point of the `in` slices: `(ρ', λ, 0, 0, 0)` (slots `0 … 7`). -/
def chInPt (h : ℕ) (chal : List E) (shift : List E × E) : List E :=
  shift.1 ++ chLam h chal ++ [0, 0, 0]

/-- The point of the `Y` slices: `(ρ', μ, sel(ys / 4))` (slots `ys … ys + 3`). -/
def chYPt (ys : ℕ) (shift sc2 : List E × E) : List E := shift.1 ++ sc2.1 ++ selectorPoint (ys / 4) 4

/-! ## The `Pad43` weights -/

theorem bitE_add_eq_zero {a b : Bool} (h : bitE a + bitE b = 0) : a = b := by
  cases a <;> cases b <;> simp_all [bitE]

theorem bitE_add_self (a : Bool) : bitE a + bitE a = 0 := CharTwo.add_self_eq_zero _

/-- **The `Pad43` weights**: the link's lanes `0 … 7` weighted by `ω` are the constant bits plus
the `Y` bits through `padWeightE`. -/
theorem padSum_eq (lam zeta : List E) (y : ℕ → Bool) :
    ∑ l ∈ range 8, ∑ p ∈ range 64, omegaE lam zeta l p * bitE (pad43Bit y (64 * l + p)) =
      padConstE lam zeta +
        ∑ m ∈ range 4, ∑ q ∈ range 64, padWeightE lam zeta m q * bitE (y (64 * m + q)) := by
  let F : ℕ → E := fun j ↦ omegaE lam zeta (j / 64) (j % 64) * bitE (pad43Bit y j)
  have hL : ∑ l ∈ range 8, ∑ p ∈ range 64, omegaE lam zeta l p * bitE (pad43Bit y (64 * l + p)) =
      ∑ j ∈ range (8 * 64), F j := by
    rw [sum_range_mul]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_range.1 hp
    simp only [F, Nat.mul_add_div (by decide : 0 < 64), Nat.div_eq_of_lt hp', Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hp']
  rw [hL, show 8 * 64 = 8 + (4 * 64 + 248) from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ j ∈ range 8, F j =
      ∑ p ∈ range 8, if (0x43 : ℕ).testBit p then omegaE lam zeta 0 p else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_range.1 hp
    have hp64 : p < 64 := Nat.lt_of_lt_of_le hp' (by decide)
    simp only [F, pad43Bit, if_pos hp', Nat.div_eq_of_lt hp64, Nat.mod_eq_of_lt hp64]
    cases (0x43 : ℕ).testBit p <;> simp [bitE]
  have h2 : ∑ j ∈ range (4 * 64), F (8 + j) =
      ∑ m ∈ range 4, ∑ q ∈ range 64, padWeightE lam zeta m q * bitE (y (64 * m + q)) := by
    rw [sum_range_mul]
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    have hm' := Finset.mem_range.1 hm
    have hq' := Finset.mem_range.1 hq
    simp only [F, pad43Bit, if_neg (Nat.not_lt.2 (Nat.le_add_right 8 _)),
      if_pos (show 8 + (64 * m + q) < 264 by omega), Nat.add_sub_cancel_left, padWeightE]
    split_ifs with h55
    · have hq8 : q + 8 < 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_right h55 8) (by decide)
      rw [show 8 + (64 * m + q) = 64 * m + (q + 8) by ring, Nat.mul_add_div (by decide : 0 < 64),
        Nat.div_eq_of_lt hq8, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hq8]
    · obtain ⟨t, rfl⟩ : ∃ t, q = 56 + t := ⟨q - 56, (Nat.add_sub_cancel' (Nat.lt_of_not_le h55)).symm⟩
      have ht : t < 64 := Nat.lt_of_le_of_lt (Nat.le_add_left t 56) hq'
      rw [show 8 + (64 * m + (56 + t)) = 64 * (m + 1) + t by ring, Nat.mul_add_div (by decide : 0 < 64),
        Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.add_sub_cancel_left]
  have h3 : ∑ j ∈ range 248, F (8 + (4 * 64 + j)) = omegaE lam zeta 4 8 := by
    rw [Finset.sum_range_succ']
    have hz : ∑ j ∈ range 247, F (8 + (4 * 64 + (j + 1))) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj' := Finset.mem_range.1 hj
        simp only [F, pad43Bit, if_neg (show ¬ 8 + (4 * 64 + (j + 1)) < 8 by omega),
          if_neg (show ¬ 8 + (4 * 64 + (j + 1)) < 264 by omega)]
        have : ¬ (8 + (4 * 64 + (j + 1)) = 264 ∨ 8 + (4 * 64 + (j + 1)) = 1087) := by omega
        rw [decide_eq_false this, bitE_false, mul_zero]
    rw [hz, zero_add]
    simp [F, pad43Bit, bitE]
  rw [h1, h2, h3, padConstE]
  ring

/-! ## The zero-test tables -/

variable (h ys : ℕ) (col : ℕ → K)

/-- The link's mismatch at row `x`, lane `l < 8`, bit `p` (rows `x + 1 < 2^h`). -/
def linkD (x l p : ℕ) : E :=
  if x + 1 < 2 ^ h then
    bitE ((col (x + 1 + 2 ^ h * l)).toBitVec.getLsbD p) + bitE (pad43Bit (yBits h ys col x) (64 * l + p))
  else 0

/-- The link's zero-test table on `h + 9` bits: row low, then lane (3 bits), then bit (6). -/
def linkDelta (w : ℕ) : E := linkD h ys col (w % 2 ^ h) (w / 2 ^ h % 8) (w / 2 ^ h / 8)

/-- The constant lanes' zero-test table on `h + 5` bits: row low, then lane. -/
def constDelta (w : ℕ) : E :=
  if 8 ≤ w / 2 ^ h ∧ w / 2 ^ h < 25 then
    ofK (col (w % 2 ^ h + 2 ^ h * (w / 2 ^ h))) + ofK (K.ofLane (padConstLane (w / 2 ^ h)))
  else 0

theorem idx_div {x t : ℕ} (hx : x < 2 ^ h) : (x + 2 ^ h * t) / 2 ^ h = t := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos h), Nat.div_eq_of_lt hx, zero_add]

theorem idx_mod {x t : ℕ} (hx : x < 2 ^ h) : (x + 2 ^ h * t) % 2 ^ h = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

/-- **A vanishing link table is the link** on lanes `0 … 7`. -/
theorem linkBits_of_zero (hz : ZeroOn (linkDelta h ys col) [] (h + 9)) : LinkBits h ys col := by
  rw [zeroOn_nil] at hz
  intro x hx l hl p hp
  have hx' : x < 2 ^ h := Nat.lt_of_succ_lt hx
  have := hz (x + 2 ^ h * (l + 8 * p)) (by
    rw [show 2 ^ (h + 9) = 2 ^ h * 512 by rw [pow_add]; rfl]
    calc x + 2 ^ h * (l + 8 * p) < 2 ^ h * (l + 8 * p) + 2 ^ h := by
          rw [Nat.add_comm]; exact Nat.add_lt_add_left hx' _
      _ = 2 ^ h * (l + 8 * p + 1) := (Nat.mul_succ _ _).symm
      _ ≤ 2 ^ h * 512 := Nat.mul_le_mul_left _ (by omega))
  have e1 : (l + 8 * p) % 8 = l := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
  have e2 : (l + 8 * p) / 8 = p := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hl, Nat.zero_add]
  simp only [linkDelta, idx_div h hx', idx_mod h hx', e1, e2, linkD, if_pos hx] at this
  exact bitE_add_eq_zero this

theorem ofK_injective' : Function.Injective (ofK : K → E) := (algebraMap K E).injective

/-- **A vanishing constant table is the constant lanes.** -/
theorem const_of_zero (hz : ZeroOn (constDelta h col) [] (h + 5)) : ConstLanes h col := by
  rw [zeroOn_nil] at hz
  intro x hx t h8 h25
  have := hz (x + 2 ^ h * t) (by
    rw [show 2 ^ (h + 5) = 2 ^ h * 32 by rw [pow_add]; rfl]
    calc x + 2 ^ h * t < 2 ^ h * t + 2 ^ h := by
          rw [Nat.add_comm]; exact Nat.add_lt_add_left hx _
      _ = 2 ^ h * (t + 1) := (Nat.mul_succ _ _).symm
      _ ≤ 2 ^ h * 32 := Nat.mul_le_mul_left _ (Nat.le_trans h25 (by decide)))
  simp only [constDelta, idx_div h hx, idx_mod h hx, h8, h25, and_self, if_true] at this
  exact ofK_injective' (add_eq_zero_iff_E.1 this)

/-- The constant lanes' claims at `ρ'`: `in_t(ρ') = c_t` for `t = 8 … 24` (V_S's 17 word claims). -/
def ConstClaims (pt : List E) : Prop :=
  ∀ t, 8 ≤ t → t < 25 → stepMle h pt (fun x ↦ col (x + 2 ^ h * t)) = ofK (K.ofLane (padConstLane t))

/-- The constant claims make the constant table's extension vanish at `ρ'`. -/
theorem constZero_of_claims {pt : List E} (hpt : pt.length = h) (hc : ConstClaims h col pt) :
    ZeroOn (constDelta h col) pt (h + 5) := by
  intro t ht
  unfold foldT
  rw [hpt]
  have e : ∀ x ∈ range (2 ^ h), constDelta h col (x + 2 ^ h * t) =
      if 8 ≤ t ∧ t < 25 then ofK (col (x + 2 ^ h * t)) + ofK (K.ofLane (padConstLane t)) else 0 :=
    fun x hx ↦ by simp only [constDelta, idx_div h (Finset.mem_range.1 hx),
      idx_mod h (Finset.mem_range.1 hx)]
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [e x hx]]
  split_ifs with ht'
  · have h1 : ∑ x ∈ range (2 ^ h), eqAt pt x * ofK (col (x + 2 ^ h * t)) =
        ofK (K.ofLane (padConstLane t)) := hc t ht'.1 ht'.2
    have h2 : ∑ x ∈ range (2 ^ h), eqAt pt x * ofK (K.ofLane (padConstLane t)) =
        ofK (K.ofLane (padConstLane t)) := by
      rw [← Finset.sum_mul, ← hpt, sum_eqAt, one_mul]
    rw [Finset.sum_congr rfl fun x _ ↦ mul_add _ _ _, Finset.sum_add_distrib, h1, h2]
    exact CharTwo.add_self_eq_zero _
  · simp

/-! ## The shift sumcheck -/

variable (lam zeta : List E)

/-- `A(k) = Σ_{l<8, p<64} ω(l,p)·bit_p(in_k[l])`. -/
def linkA (k : ℕ) : E :=
  ∑ l ∈ range 8, ∑ p ∈ range 64, omegaE lam zeta l p * bitE ((col (k + 2 ^ h * l)).toBitVec.getLsbD p)

/-- `B(k) = Σ_{m<4, q<64} W(m,q)·bit_q(Y_k[m])`. -/
def linkB (k : ℕ) : E :=
  ∑ m ∈ range 4, ∑ q ∈ range 64, padWeightE lam zeta m q * bitE (yBits h ys col k (64 * m + q))

/-- The shift sumcheck's family: `Σ_k S(ρ, k)·A(k) + Eq'(ρ, k)·B(k)` over the rows not bound. -/
noncomputable def Fsh (rho : List E) (acc : List E) : E :=
  cubeSum (fun pt ↦ (∑ k ∈ range (2 ^ h), eqAt pt k * shiftK rho k) *
      (∑ k ∈ range (2 ^ h), eqAt pt k * linkA h col lam zeta k) +
    (∑ k ∈ range (2 ^ h), eqAt pt k * maskK rho k) *
      (∑ k ∈ range (2 ^ h), eqAt pt k * linkB h ys col lam zeta k)) h acc

theorem Fsh_plain {β : Type} (cq : β → ℕ → K) (rho : List E) :
    PlainFamily (fun q acc ↦ Fsh h ys (cq q) lam zeta rho acc) 2 h :=
  cube_plainFamily _ h fun _ pre post ↦ PolyLE.add (polyLE_mle_mul _ _ _ _ pre post)
    (polyLE_mle_mul _ _ _ _ pre post)

/-- The family before the rounds: the sum over the rows. -/
theorem Fsh_nil (rho : List E) :
    Fsh h ys col lam zeta rho [] = ∑ k ∈ range (2 ^ h),
      (shiftK rho k * linkA h col lam zeta k + maskK rho k * linkB h ys col lam zeta k) := by
  rw [Fsh, cubeSum_nil]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [sum_eqAt_bitsE hu', sum_eqAt_bitsE hu', sum_eqAt_bitsE hu', sum_eqAt_bitsE hu']

/-- Three nested sums in the other order. -/
theorem sum_comm3 {a b c : ℕ} (g : ℕ → ℕ → ℕ → E) :
    ∑ x ∈ range a, ∑ l ∈ range b, ∑ p ∈ range c, g x l p =
      ∑ p ∈ range c, ∑ l ∈ range b, ∑ x ∈ range a, g x l p := by
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm,
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm]

/-- The link table's extension at `(ρ, λ, ζ)`, regrouped: row, then lane, then bit. -/
theorem linkDelta_sum {rho : List E} (hr : rho.length = h) (hl : lam.length = 3)
    (hz : zeta.length = 6) :
    ∑ w ∈ range (2 ^ (h + 9)), eqAt (rho ++ lam ++ zeta) w * linkDelta h ys col w =
      ∑ x ∈ range (2 ^ h), eqAt rho x *
        ∑ l ∈ range 8, ∑ p ∈ range 64, omegaE lam zeta l p * linkD h ys col x l p := by
  have e1 : ∑ w ∈ range (2 ^ (h + 9)), eqAt (rho ++ lam ++ zeta) w * linkDelta h ys col w =
      ∑ o ∈ range (2 ^ (3 + zeta.length)), eqAt (lam ++ zeta) o *
        ∑ x ∈ range (2 ^ h), eqAt rho x * linkD h ys col x (o % 8) (o / 8) := by
    have := col_split (s := lam ++ zeta) hr (linkDelta h ys col)
    rw [show (lam ++ zeta).length = 9 by simp [hl, hz], ← List.append_assoc] at this
    rw [this, hz]
    refine Finset.sum_congr rfl fun o _ ↦ congrArg _ (Finset.sum_congr rfl fun x hx ↦ ?_)
    rw [linkDelta, idx_div h (Finset.mem_range.1 hx), idx_mod h (Finset.mem_range.1 hx)]
  have e2 := col_split (h := 3) (a := lam) (s := zeta) hl
    (fun o ↦ ∑ x ∈ range (2 ^ h), eqAt rho x * linkD h ys col x (o % 8) (o / 8))
  rw [e1, e2, hz]
  simp only [Finset.mul_sum]
  rw [sum_comm3]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun l hl' ↦
    Finset.sum_congr rfl fun p _ ↦ ?_
  have hl'' := Finset.mem_range.1 hl'
  rw [show (l + 2 ^ 3 * p) % 8 = l from
      (Nat.add_mul_mod_self_left l 8 p).trans (Nat.mod_eq_of_lt hl''),
    show (l + 2 ^ 3 * p) / 8 = p from (Nat.add_mul_div_left l p (by decide : 0 < 8)).trans
      (by rw [Nat.div_eq_of_lt hl'', Nat.zero_add]), omegaE]
  ring

/-- **The link table's extension is the shift sumcheck's claim plus its target.** -/
theorem linkDelta_eq {rho : List E} (hr : rho.length = h) (hl : lam.length = 3)
    (hz : zeta.length = 6) :
    ∑ w ∈ range (2 ^ (h + 9)), eqAt (rho ++ lam ++ zeta) w * linkDelta h ys col w =
      Fsh h ys col lam zeta rho [] + padConstE lam zeta * (1 + prodE rho) := by
  rw [linkDelta_sum h ys col lam zeta hr hl hz, Fsh_nil, ← sum_maskK_one, hr]
  have hrow : ∀ x ∈ range (2 ^ h), eqAt rho x *
      ∑ l ∈ range 8, ∑ p ∈ range 64, omegaE lam zeta l p * linkD h ys col x l p =
      maskK rho x * (linkA h col lam zeta (x + 1) + linkB h ys col lam zeta x +
        padConstE lam zeta) := by
    intro x _
    unfold maskK
    rw [hr]
    split_ifs with hx
    · simp only [linkD, if_pos hx, mul_add, Finset.sum_add_distrib]
      rw [padSum_eq, linkA, linkB]
      simp only [yBits]
      ring
    · simp [linkD, hx]
  rw [Finset.sum_congr rfl hrow, Finset.mul_sum, ← Finset.sum_add_distrib]
  -- the shifted `A` terms: row `x + 1` under `maskK` is row `k` under `shiftK`
  have hp := Nat.two_pow_pos h
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ h = M + 1 := ⟨2 ^ h - 1, by omega⟩
  have hA : ∑ x ∈ range (2 ^ h), maskK rho x * linkA h col lam zeta (x + 1) =
      ∑ k ∈ range (2 ^ h), shiftK rho k * linkA h col lam zeta k := by
    rw [hM, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [maskK, hr, hM, show ¬ (M + 1 < M + 1) by omega, ite_false, zero_mul, add_zero,
      shiftK, show ¬ (1 ≤ 0) by omega, Nat.le_add_left, ite_true, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [if_pos (by have := Finset.mem_range.1 hx; omega)]
  have : ∀ x ∈ range (2 ^ h), maskK rho x * (linkA h col lam zeta (x + 1) +
      linkB h ys col lam zeta x + padConstE lam zeta) =
      maskK rho x * linkA h col lam zeta (x + 1) + (maskK rho x * linkB h ys col lam zeta x +
        padConstE lam zeta * maskK rho x) := fun x _ ↦ by ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, hA, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- **The shift sumcheck's claim at `(ρ, λ, ζ)` is the zero test**: if the claim holds, the link
table's extension vanishes there. -/
theorem zero_of_shiftClaim {chal : List E} (hc : chal.length = h + 9)
    (H : chShiftTargetE h chal = Fsh h ys col (chLam h chal) (chZeta h chal) (chRho h chal) []) :
    ZeroOn (linkDelta h ys col) chal (h + 9) := by
  have hsplit : chal = chRho h chal ++ chLam h chal ++ chZeta h chal := by
    simp only [chRho, chLam, chZeta, List.append_assoc, List.take_append_drop,
      ← List.drop_drop]
  have hr : (chRho h chal).length = h := by simp [chRho, hc]
  have hl : (chLam h chal).length = 3 := by simp [chLam, hc]
  have hz : (chZeta h chal).length = 6 := by simp [chZeta, hc]
  rw [zeroOn_full _ hc]
  conv_lhs => rw [hsplit]
  rw [linkDelta_eq h ys col _ _ hr hl hz, ← H, chShiftTargetE]
  exact CharTwo.add_self_eq_zero _

/-! ## The ends of the two sumchecks -/

/-- Slice `q` of `Y` lane `m` at the rows' point `pt`. -/
def ysl (pt : List E) (m q : ℕ) : E :=
  ∑ x ∈ range (2 ^ h), eqAt pt x * bitE ((col (x + 2 ^ h * (ys + m))).toBitVec.getLsbD q)

theorem eqAt_000 (t : ℕ) (ht : t < 8) : eqAt [0, 0, 0] t = if t = 0 then 1 else 0 := by
  have := eqAt_bitsE_lt (m := 3) (z := 0) (w := t) (by norm_num) (by simpa using ht)
  simpa [bitsE] using this

/-- **The `in` slices at `(ρ', λ, 0, 0, 0)`**: the lanes `0 … 7` weighted by `eq(λ, ·)`. -/
theorem sliceExt_in {pt : List E} (hpt : pt.length = h) (hl : lam.length = 3) (p : ℕ) :
    sliceExt h col (pt ++ lam ++ [0, 0, 0]) p = ∑ l ∈ range 8, eqAt lam l *
      ∑ x ∈ range (2 ^ h), eqAt pt x * bitE ((col (x + 2 ^ h * l)).toBitVec.getLsbD p) := by
  unfold sliceExt
  have := col_split (s := lam ++ ([0, 0, 0] : List E)) hpt
    (fun n ↦ bitE ((col n).toBitVec.getLsbD p))
  rw [show (lam ++ ([0, 0, 0] : List E)).length = 6 by simp [hl], ← List.append_assoc] at this
  rw [this]
  have e2 := col_split (h := 3) (a := lam) (s := ([0, 0, 0] : List E)) hl
    (fun o ↦ ∑ x ∈ range (2 ^ h), eqAt pt x * bitE ((col (x + 2 ^ h * o)).toBitVec.getLsbD p))
  rw [show ([0, 0, 0] : List E).length = 3 from rfl] at e2
  rw [show (6 : ℕ) = 3 + 3 from rfl, e2, Finset.sum_eq_single 0]
  · simp [eqAt_000]
  · intro t ht h0
    rw [eqAt_000 t (by simpa using ht), if_neg h0, zero_mul]
  · simp

/-- **The `Y` slices at `(ρ', μ, sel(ys / 4))`**: the lanes `ys … ys + 3` weighted by `eq(μ, ·)`. -/
theorem sliceExt_y {pt mu : List E} (hpt : pt.length = h) (hmu : mu.length = 2)
    (hys : ys % 4 = 0) (hys' : ys / 4 < 16) (q : ℕ) :
    sliceExt h col (pt ++ mu ++ selectorPoint (ys / 4) 4) q =
      ∑ m ∈ range 4, eqAt mu m * ysl h ys col pt m q := by
  unfold sliceExt
  have hsel : (selectorPoint (ys / 4) 4) = bitsE (ys / 4) 4 := by
    rw [selectorPoint_eq_boolPoint]
    clear hys hys'
    generalize ys / 4 = z
    induction (4 : ℕ) generalizing z with
    | zero => rfl
    | succ n ih =>
      rw [boolPoint_succ, bitsE, ih, Nat.testBit_zero]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one z with h0 | h1 <;> simp [*]
  have := col_split (s := mu ++ selectorPoint (ys / 4) 4) hpt
    (fun n ↦ bitE ((col n).toBitVec.getLsbD q))
  rw [show (mu ++ selectorPoint (ys / 4) 4).length = 6 by simp [hmu, selectorPoint],
    ← List.append_assoc] at this
  rw [this]
  have e2 := col_split (h := 2) (a := mu) (s := selectorPoint (ys / 4) 4) hmu
    (fun o ↦ ∑ x ∈ range (2 ^ h), eqAt pt x * bitE ((col (x + 2 ^ h * o)).toBitVec.getLsbD q))
  rw [show (selectorPoint (ys / 4) 4).length = 4 by simp [selectorPoint]] at e2
  rw [show (6 : ℕ) = 2 + 4 from rfl, e2, hsel, sum_eqAt_bitsE hys']
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [ysl, show m + 2 ^ 2 * (ys / 4) = ys + m by omega]

/-- `B` at the rows' point: the `Y` slices weighted by `W`. -/
theorem linkB_mle (pt : List E) :
    ∑ k ∈ range (2 ^ h), eqAt pt k * linkB h ys col lam zeta k =
      ∑ m ∈ range 4, ∑ q ∈ range 64, padWeightE lam zeta m q * ysl h ys col pt m q := by
  simp only [linkB, ysl, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  · have := Finset.mem_range.1 hq
    simp only [yBits, show (64 * m + q) / 64 = m by omega, show (64 * m + q) % 64 = q by omega]
    ring

/-- `A` at the rows' point: the `in` slices weighted by `eq(ζ, ·)`. -/
theorem linkA_mle {pt : List E} (hpt : pt.length = h) (hl : lam.length = 3) :
    ∑ k ∈ range (2 ^ h), eqAt pt k * linkA h col lam zeta k =
      ∑ p ∈ range 64, eqAt zeta p * sliceExt h col (pt ++ lam ++ [0, 0, 0]) p := by
  simp only [sliceExt_in h col lam hpt hl, linkA, omegaE, Finset.mul_sum]
  rw [sum_comm3]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun x _ ↦ by ring

/-- **The shift sumcheck's end** at `ρ'`. -/
theorem Fsh_end {rho pt : List E} (hr : rho.length = h) (hpt : pt.length = h)
    (hl : lam.length = 3) :
    Fsh h ys col lam zeta rho pt =
      shiftEvalE rho pt * ∑ p ∈ range 64, eqAt zeta p * sliceExt h col (pt ++ lam ++ [0, 0, 0]) p +
        eqMaskedE rho pt *
          ∑ m ∈ range 4, ∑ q ∈ range 64, padWeightE lam zeta m q * ysl h ys col pt m q := by
  rw [Fsh, cubeSum_full _ hpt, ← hr, sum_shiftK rho pt (by rw [hr, hpt]),
    sum_maskK rho pt (by rw [hr, hpt]), hr, linkA_mle h col lam zeta hpt hl, linkB_mle]

/-- The `Y` lane sumcheck's family (2 rounds over the lane `m` of `Y`). -/
noncomputable def G2 (rho pt : List E) (acc : List E) : E :=
  cubeSum (fun mpt ↦ eqMaskedE rho pt * ∑ q ∈ range 64,
    (∑ m ∈ range 4, eqAt mpt m * padWeightE lam zeta m q) *
      (∑ m ∈ range 4, eqAt mpt m * ysl h ys col pt m q)) 2 acc

theorem G2_plain {β : Type} (cq : β → ℕ → K) (rho pt : List E) :
    PlainFamily (fun q acc ↦ G2 h ys (cq q) lam zeta rho pt acc) 2 2 :=
  cube_plainFamily _ 2 fun _ pre post ↦ PolyLE.const_mul (PolyLE.sum _ fun _ _ ↦
    polyLE_mle_mul _ _ _ _ pre post) _

theorem G2_nil (rho pt : List E) :
    G2 h ys col lam zeta rho pt [] = eqMaskedE rho pt *
      ∑ m ∈ range 4, ∑ q ∈ range 64, padWeightE lam zeta m q * ysl h ys col pt m q := by
  rw [G2, cubeSum_nil, ← Finset.mul_sum]
  refine congrArg _ ?_
  rw [show (2 : ℕ) ^ 2 = 4 from rfl]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hm' : m < 2 ^ 2 := Finset.mem_range.1 hm
  have e1 := sum_eqAt_bitsE hm' (fun m' ↦ padWeightE lam zeta m' q)
  have e2 := sum_eqAt_bitsE hm' (fun m' ↦ ysl h ys col pt m' q)
  rw [show (2 : ℕ) ^ 2 = 4 from rfl] at e1 e2
  rw [e1, e2]

theorem G2_end (rho pt : List E) {mu : List E} (hmu : mu.length = 2) :
    G2 h ys col lam zeta rho pt mu = eqMaskedE rho pt * ∑ q ∈ range 64,
      wtE lam zeta mu q * ∑ m ∈ range 4, eqAt mu m * ysl h ys col pt m q := by
  rw [G2, cubeSum_full _ hmu]
  rfl

end Lvm.KG
end
-- ===== end of `LvmChainTableLinkMath` =====

-- ===== merged from `LvmChainTableLink` (GOLF module merge: `LvmChainTableLink.lean` is now a stub importing `LvmSpongeTableLink`) =====
section
-- New for lvm (WP-8): the CH link as a doom specification (BLUEPRINT §4.1, §7.2 `linkSpec`). The
-- sumcheck with a riding zero test (`sumcheckZSpec`) is leanVM's `sumcheckSpec` (`LvmKeccakRounds`)
-- with the zero test of `zeroOn_escape` carried along the rounds.

/-!
# The `CH` link

`chLinkProg` is V_S's phase 5 (`LvmDecide`, with `M3.v0`'s `chShiftTarget0`, `chSc2Target0`,
`chLink0`) on leanVM's DSL, read for read and sample for sample:

```
chal ← h + 9 challenges (ρ, λ, ζ);  shift ← h plain rounds of degree 2 on chShiftTarget;
inS ← 64 scalars;  ringIn ← ringSwitch (ρ', λ, 0, 0, 0) inS;
sc2 ← 2 plain rounds on chSc2Target;  yS ← 64 scalars;  ringY ← ringSwitch (ρ', μ, sel(ys/4)) yS;
5 challenges (unused);  require sc2.2 = Eq'(ρ, ρ')·Σ_q W̃(μ, q)·yS_q
```

**`chLinkSpec`**: from doom of `LinkBits ∧ ConstLanes ∧ R` (the link `in_{x+1} = Pad43(Y_x)` on every
row but the last, A9) to doom of the two ring claims (`RingColTrue`), the 17 constant-lane claims
at `ρ'` (`ConstClaims`) and `R`. Groups: `ρλζ`, `(h + 9)·L₀/|E|` (lead); each shift round
`L₀·2/|E|`, the constant lanes' zero test riding on the same challenges; each ring switch
`6·L₀/|E|`; each `Y`-lane round `L₀·2/|E|`.
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset
open scoped ENNReal

/-! ## The program -/

/-- What the `CH` link returns. -/
structure ChLinkOut where
  /-- `ρ ‖ λ ‖ ζ`. -/
  chal : List E
  /-- The shift sumcheck's point `ρ'` and final claim. -/
  shift : List E × E
  /-- The 64 `in` slices at `(ρ', λ, 0, 0, 0)`. -/
  inS : List E
  /-- Their ring switch. -/
  ringIn : E × (List E → E)
  /-- The `Y`-lane sumcheck's point `μ` and final claim. -/
  sc2 : List E × E
  /-- The 64 `Y` slices at `(ρ', μ, sel(ys / 4))`. -/
  yS : List E
  /-- Their ring switch. -/
  ringY : E × (List E → E)

/-- **The `CH` link** (V_S phase 5, `M3.v0`). -/
def chLinkProg (h ys : ℕ) : VerifierProgram ChLinkOut :=
  VerifierProgram.sampleChallenges (h + 9) >>= fun chal ↦
  sumcheck (chShiftTargetE h chal) 3 (List.replicate h none) >>= fun shift ↦
  VerifierProgram.readScalars 64 >>= fun inS ↦
  ringSwitch (chInPt h chal shift) inS >>= fun ringIn ↦
  sumcheck (chSc2TargetE h chal shift inS) 3 (List.replicate 2 none) >>= fun sc2 ↦
  VerifierProgram.readScalars 64 >>= fun yS ↦
  ringSwitch (chYPt ys shift sc2) yS >>= fun ringY ↦
  VerifierProgram.sampleChallenges 5 >>= fun _ ↦
  VerifierProgram.require (sc2.2 = eqMaskedE (chRho h chal) shift.1 *
    ∑ q ∈ range 64, wtE (chLam h chal) (chZeta h chal) sc2.1 q * yS.getD q 0) >>= fun _ ↦
  VerifierProgram.ret ⟨chal, shift, inS, ringIn, sc2, yS, ringY⟩

/-- Characteristic two moves a summand across. -/
theorem char2_move {a b c : E} (h : a + b = c) : a = b + c := by
  linear_combination h - b * CharTwo.two_eq_zero (R := E)

/-! ## A sumcheck with a riding zero test -/

variable {β : Type} {C : List Ev → Set β}

/-- The escape of a round's challenge when a zero test rides on it. -/
theorem zplain_escape {F : β → List E → E} {d N : ℕ} (hF : PlainFamily F d N) (hd : 1 ≤ d)
    (κ : β → ℕ → E) (nZ : ℕ) (R : β → Prop) {acc msg : List E} (hacc : acc.length < N)
    (haccZ : acc.length < nZ) (hdm : msg.length - 1 ≤ d) (q : β)
    (hq : ¬ ((∀ x, polyEval msg x = F q (acc ++ [x])) ∧ ZeroOn (κ q) acc nZ ∧ R q)) :
    avgE (fun c ↦ indE (polyEval msg c = F q (acc ++ [c]) ∧ ZeroOn (κ q) (acc ++ [c]) nZ ∧ R q)) ≤
      errE d := by
  by_cases hR : R q
  swap
  · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  by_cases hZ : ZeroOn (κ q) acc nZ
  · have hm : ¬ ((∀ x, polyEval msg x = F q (acc ++ [x])) ∧ True) := fun h ↦ hq ⟨h.1, hZ, hR⟩
    exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, trivial⟩).trans
      (plain_escape hF (fun _ ↦ True) hacc hdm q hm)
  · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ hc.2.1).trans
      ((zeroOn_escape (κ q) haccZ hZ).trans (errE_mono hd))

variable [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **Plain sumcheck rounds with a riding zero test** (leanVM's `sumcheckSpec` with
`ZeroOn (κ q) acc nZ` carried): from doom of `claim = F q acc ∧ ZeroOn κ acc ∧ R` to doom of
`final = F q (acc ++ point) ∧ ZeroOn κ (acc ++ point) ∧ R`; each challenge at `L₀·d/|E|`. -/
noncomputable def sumcheckZSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (R : β → Prop) (κ : β → ℕ → E) (nZ : ℕ) {F : β → List E → E} {d N : ℕ}
    (hF : PlainFamily F d N) (hd1 : 1 ≤ d) {count : ℕ} (hc : 2 ≤ count) (hcd : count - 1 ≤ d)
    (hT : T ≤ εmax) (he : (L₀ : ℝ≥0∞) * errE d + T ≤ εmax) :
    (n : ℕ) → (acc : List E) → (claim : E) → acc.length + n ≤ N → acc.length + n ≤ nZ →
      Spec (sumcheck claim count (List.replicate n none))
        (Doomed C (fun q ↦ claim = F q acc ∧ ZeroOn (κ q) acc nZ ∧ R q))
        (fun res h ↦ res.1.length = n ∧
          Doomed C (fun q ↦ res.2 = F q (acc ++ res.1) ∧ ZeroOn (κ q) (acc ++ res.1) nZ ∧ R q) h)
        εmax T T
  | 0, acc, claim, _, _ =>
    (Spec.ret (Post := fun (res : List E × E) h ↦ res.1.length = 0 ∧
        Doomed C (fun q ↦ res.2 = F q (acc ++ res.1) ∧ ZeroOn (κ q) (acc ++ res.1) nZ ∧ R q) h)
        ([], claim)).mono
      (fun _ h ↦ ⟨rfl, by simpa using h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, acc, claim, hN, hZ => by
    refine ((roundSpec (T := (L₀ : ℝ≥0∞) * errE d + T) hst _ he count hc claim none).mono
      (fun _ h ↦ h) (fun msg h (hm : msg.length = count ∧ _ ∧ _) ↦ hm) le_rfl zero_le
      le_rfl).bind' fun msg ↦ ?_
    by_cases hm : msg.length = count
    · refine ((doomSample (εmax := εmax) (T := T) hst hcard
        (fun q ↦ (∀ x, polyEval msg x = F q (acc ++ [x])) ∧ ZeroOn (κ q) acc nZ ∧ R q)
        (fun c q ↦ polyEval msg c = F q (acc ++ [c]) ∧ ZeroOn (κ q) (acc ++ [c]) nZ ∧ R q) (errE d)
        (fun q hq ↦ zplain_escape hF hd1 κ nZ R (by omega) (by omega) (by omega) q hq)).mono
          (fun h (hh : msg.length = count ∧
              RoundSplit none claim (polyEval msg 0) (polyEval msg 1) ∧
              Doomed C (fun q ↦ claim = F q acc ∧ ZeroOn (κ q) acc nZ ∧ R q) h) ↦
            Doomed.mono hh.2.2 fun q ⟨hall, hZq, hR⟩ ↦ ⟨by
              have hs := hh.2.1
              rw [RoundSplit, hall, hall] at hs
              rw [← hs]
              exact (hF q acc (by omega)).2.symm, hZq, hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
      · refine (sumcheckZSpec hst hcard R κ nZ hF hd1 hc hcd hT he n (acc ++ [c]) (polyEval msg c)
          (by simp; omega) (by simp; omega)).bind' fun res ↦ ?_
        exact (Spec.ret (c :: res.1, res.2)).mono
          (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h ↦ hm h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- Challenges nobody uses keep doom; the lead is the follower's. -/
noncomputable def samplesKeep (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (A : β → Prop)
    (n : ℕ) : Spec (VerifierProgram.sampleChallenges n) (Doomed C A) (fun _ h ↦ Doomed C A h)
      εmax T T :=
  (doomSampleN hst hcard (fun _ q ↦ A q) (fun _ ↦ 0)
      (fun _ q hq ↦ avgE_le_of_le fun _ ↦ (indE_of_not hq).le) n []).mono (fun _ h ↦ h)
    (fun _ _ h ↦ h.2) le_rfl (by simp) le_rfl

/-! ## The specification -/

/-- The postcondition of the `CH` link. -/
def ChLinkPost (h : ℕ) (col : β → ℕ → K) (R : β → Prop) (out : ChLinkOut) (hist : List Ev) :
    Prop :=
  out.shift.1.length = h ∧ Doomed C (fun q ↦ RingColTrue h (col q) out.ringIn ∧
    RingColTrue h (col q) out.ringY ∧ ConstClaims h (col q) out.shift.1 ∧ R q) hist

/-- **The `CH` link**, round by round: from doom of the link (`LinkBits`, `ConstLanes`) and `R` to
doom of the two ring-switched slice claims, the 17 constant-lane claims at `ρ'`, and `R`. -/
noncomputable def chLinkSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (h ys : ℕ)
    (hys : ys % 4 = 0) (hys' : ys / 4 < 16) (col : β → ℕ → K) (R : β → Prop)
    (h2 : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax)
    (hr0 : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + 0 ≤ εmax)
    (hrT : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + T ≤ εmax) :
    Spec (chLinkProg h ys)
      (Doomed C (fun q ↦ LinkBits h ys (col q) ∧ ConstLanes h (col q) ∧ R q))
      (ChLinkPost (C := C) h col R) εmax (((h + 9 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) T :=
  ((zeroSpec (T := 0) hst hcard (fun q ↦ linkDelta h ys (col q))
      (fun q ↦ ZeroOn (constDelta h (col q)) [] (h + 5) ∧ R q) (n := h + 9) (m := h + 9)
      le_rfl).mono
    (fun hist (hd : Doomed C (fun q ↦ LinkBits h ys (col q) ∧ ConstLanes h (col q) ∧ R q) hist) ↦
      Doomed.mono hd fun q ⟨hz, hk, hR⟩ ↦
        ⟨linkBits_of_zero h ys (col q) hz, const_of_zero h (col q) hk, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun chal ↦
  if hc : chal.length = h + 9 then
    ((sumcheckZSpec (T := 0) hst hcard R (fun q ↦ constDelta h (col q)) (h + 5)
        (Fsh_plain h ys (chLam h chal) (chZeta h chal) col (chRho h chal)) (by norm_num)
        (count := 3) (by norm_num) (by norm_num) zero_le h2 h [] (chShiftTargetE h chal)
        (by simp) (by simp)).mono
      (fun _ (hd : chal.length = h + 9 ∧ Doomed C (fun q ↦ ZeroOn (linkDelta h ys (col q)) chal
          (h + 9) ∧ (ZeroOn (constDelta h (col q)) [] (h + 5) ∧ R q)) _) ↦
        Doomed.mono hd.2 fun q ⟨hcl, hk, hR⟩ ↦ ⟨zero_of_shiftClaim h ys (col q) hc hcl, hk, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun shift ↦
    if hs : shift.1.length = h then
      ((doomReadN (T := (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + 0) hst
          (fun q ↦ shift.2 = Fsh h ys (col q) (chLam h chal) (chZeta h chal) (chRho h chal)
            ([] ++ shift.1) ∧ ZeroOn (constDelta h (col q)) ([] ++ shift.1) (h + 5) ∧ R q)
          hr0 63).mono (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun inS ↦
      if hi : inS.length = 64 then
        ((ringColSpec (T := 0) hst hcard h col
            (fun q ↦ chSc2TargetE h chal shift inS =
                G2 h ys (col q) (chLam h chal) (chZeta h chal) (chRho h chal) shift.1 [] ∧
              ZeroOn (constDelta h (col q)) shift.1 (h + 5) ∧ R q)
            (chInPt h chal shift) inS ⟨by simp [chInPt, chLam, hs, hc], hi⟩).mono
          (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hsl, h2c, hk, hR⟩ ↦ ⟨by
              have hr : (chRho h chal).length = h := by simp [chRho, hc]
              have hl : (chLam h chal).length = 3 := by simp [chLam, hc]
              rw [List.nil_append, Fsh_end h ys (col q) _ _ hr hs hl]
              rw [chSc2TargetE, G2_nil] at h2c
              have hin : ∑ p ∈ range 64, eqAt (chZeta h chal) p * inS.getD p 0 =
                  ∑ p ∈ range 64, eqAt (chZeta h chal) p *
                    sliceExt h (col q) (shift.1 ++ chLam h chal ++ [0, 0, 0]) p :=
                Finset.sum_congr rfl fun p hp ↦ by rw [hsl.2.2 p (Finset.mem_range.1 hp)]; rfl
              rw [hin] at h2c
              exact char2_move h2c, by simpa using hk, hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun ringIn ↦
        ((sumcheckSpec (T := 0) hst hcard
            (fun q ↦ RingColTrue h (col q) ringIn ∧ ZeroOn (constDelta h (col q)) shift.1 (h + 5) ∧
              R q)
            (G2_plain h ys (chLam h chal) (chZeta h chal) col (chRho h chal) shift.1)
            (count := 3) (by norm_num) (by norm_num) zero_le h2 2 [] (chSc2TargetE h chal shift inS)
            (by simp)).mono
          (fun _ hd ↦ Doomed.mono hd fun q ⟨hc2, hRc, hk, hR⟩ ↦ ⟨hRc, hc2, hk, hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sc2 ↦
        if hm : sc2.1.length = 2 then
          ((doomReadN (T := (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + T) hst
              (fun q ↦ sc2.2 = G2 h ys (col q) (chLam h chal) (chZeta h chal) (chRho h chal)
                shift.1 ([] ++ sc2.1) ∧ (RingColTrue h (col q) ringIn ∧
                  ZeroOn (constDelta h (col q)) shift.1 (h + 5) ∧ R q)) hrT 63).mono
            (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun yS ↦
          if hy : yS.length = 64 then
            ((ringColSpec (T := T) hst hcard h col
                (fun q ↦ (sc2.2 = eqMaskedE (chRho h chal) shift.1 *
                    ∑ q ∈ range 64, wtE (chLam h chal) (chZeta h chal) sc2.1 q * yS.getD q 0) ∧
                  (RingColTrue h (col q) ringIn ∧
                    ZeroOn (constDelta h (col q)) shift.1 (h + 5) ∧ R q))
                (chYPt ys shift sc2) yS
                ⟨by simp [chYPt, hs, hm, selectorPoint], hy⟩).mono
              (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hsl, hcheck, hrest⟩ ↦ ⟨by
                  rw [List.nil_append, G2_end h ys (col q) _ _ _ _ hm, hcheck]
                  refine congrArg _ (Finset.sum_congr rfl fun qq hqq ↦ ?_)
                  rw [hsl.2.2 qq (Finset.mem_range.1 hqq)]
                  exact congrArg _ (sliceExt_y h ys (col q) hs hm hys hys' qq), hrest⟩)
              (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun ringY ↦
            (samplesKeep (T := T) hst hcard
              (fun q ↦ RingColTrue h (col q) ringY ∧
                ((sc2.2 = eqMaskedE (chRho h chal) shift.1 *
                    ∑ q ∈ range 64, wtE (chLam h chal) (chZeta h chal) sc2.1 q * yS.getD q 0) ∧
                  (RingColTrue h (col q) ringIn ∧
                    ZeroOn (constDelta h (col q)) shift.1 (h + 5) ∧ R q))) 5).bind' fun _ ↦
            (Spec.require (Post := fun _ hist ↦ Doomed C (fun q ↦ RingColTrue h (col q) ringY ∧
                RingColTrue h (col q) ringIn ∧ ZeroOn (constDelta h (col q)) shift.1 (h + 5) ∧
                  R q) hist)
              (fun _ hd hcond ↦ Doomed.mono hd fun q ⟨hy', hin, hk, hR⟩ ↦
                ⟨hy', hcond, hin, hk, hR⟩)).bind' fun _ ↦
            (Spec.ret (⟨chal, shift, inS, ringIn, sc2, yS, ringY⟩ : ChLinkOut)).mono
              (fun _ hd ↦ ⟨hs, Doomed.mono hd fun q ⟨hin, hy', hcc, hR⟩ ↦
                ⟨hy', hin, constZero_of_claims h (col q) hs hcc, hR⟩⟩)
              (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
          else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
        else Spec.dead.mono (fun _ hd ↦ hm hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hd ↦ hi hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm.KG
end
-- ===== end of `LvmChainTableLink` =====

/-!
# The `KS` sponge link

For every row `i < 2^hk` and lane `l < 25`: `in_i[l] = cont_i·Y_{i−1}[l] + [l < 17]·Msg_l[i]`, where
`Msg_l[i]` is `C_rec`'s stream column `M_l` below the split `s = 2^hk − 2^xl` and `C_main`'s `X_l` (17 columns
of `2^xl` rows) from it, and `cont_i = [i ∈ rows]` (V_S's `contRows`, `0 ∉ rows`). This is
`SpongeRel.link` (`LvmSpongeTable`) with `msg = ksMsg s`. (lvm2 CR-K, KS14: at `P20` `hk = 14`, `xl = 10`, the
split 15,360 and the selector `x₁₃x₁₂x₁₁x₁₀`; v1's layout is `xl = hk − 1`, split `2^(hk−1)`, selector `x_{hk−1}`.)
The rows from the split are the subcube whose coordinates `xl … hk − 1` are all one, so their weight at `ρ'`
is `sel(ρ') · eq(ρ'_{<xl}, ·)` with `sel(ρ') = Π_{j ≥ xl} ρ'_j` (`selX`, `eqAt_split`).

`ksLinkProg` is V_S's phase 7, read for read:

```
kchal ← hk + 5 challenges (ρ, λ);  kshift ← hk plain rounds of degree 2 on the claim 0;
vals ← 4 scalars (Y_ω(ρ'), in_ω(ρ'), M_ω(ρ') on the rows below the split, X_ω(ρ'_{<xl}));
require f = Sc(ρ, ρ')·Y_ω + eq(ρ, ρ')·(in_ω + M_ω + sel(ρ')·X_ω)
```

**`ksLinkSpec`**: from doom of `SpongeLink ∧ R` to doom of the four combined claims (`KsClaims`)
and `R`. `contShiftE_eq` proves V_S's `contShift` (a sum over the rows of `cont`) is the shifted
kernel's extension. Groups: `ρλ`, `(hk + 5)·L₀/|E|`; each round `L₀·2/|E|`.
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open Finset
open scoped ENNReal

/-! ## V_S's formulas over `E` -/

/-- V_S's `contShift`: `Sc(ρ, ρ') = Σ_{i ∈ rows} eq(ρ, i)·eq(ρ', i − 1)`. -/
def contShiftE (rows : List ℕ) (rho rho' : List E) : E :=
  (rows.map fun i ↦ eqAt rho i * eqAt rho' (i - 1)).sum

/-- The message lane `l` of row `i`: `M` below the split `s`, `X` (indexed from the split) from it. -/
def ksMsg (s : ℕ) (M X : ℕ → ℕ → K) (i l : ℕ) : K := if i < s then M i l else X (i - s) l

/-- The split of `2^hk` rows when `X` has `2^xl`: `2^hk − 2^xl`. -/
def ksSplitN (hk xl : ℕ) : ℕ := 2 ^ hk - 2 ^ xl

theorem ksSplitN_add {hk xl : ℕ} (hxl : xl ≤ hk) : ksSplitN hk xl + 2 ^ xl = 2 ^ hk := by
  have := Nat.pow_le_pow_right two_pos hxl
  unfold ksSplitN; (clear * - this; omega)

/-- **V_S's selector** of the rows from the split: `Π_{j ≥ xl} ρ'_j`. -/
def selX (xl : ℕ) (pt : List E) : E := (pt.drop xl).prod

/-- **The sponge link** on every row (`SpongeRel.link`, `cont i = [i ∈ rows]`). -/
def SpongeLink (hk : ℕ) (rows : List ℕ) (ks : ℕ → K) (Y msg : ℕ → ℕ → K) : Prop :=
  ∀ i < 2 ^ hk, ∀ l < 25,
    ks (i + 2 ^ hk * l) = (if i ∈ rows then Y (i - 1) l else 0) + (if l < 17 then msg i l else 0)

/-- **The `KS` link** (V_S phase 7, `M3.v0`; `X` on `2^xl` rows). -/
def ksLinkProg (hk xl : ℕ) (rows : List ℕ) :
    VerifierProgram (List E × (List E × E) × List E) :=
  VerifierProgram.sampleChallenges (hk + 5) >>= fun kchal ↦
  sumcheck 0 3 (List.replicate hk none) >>= fun kshift ↦
  VerifierProgram.readScalars 4 >>= fun vals ↦
  VerifierProgram.require (kshift.2 =
    contShiftE rows (kchal.take hk) kshift.1 * vals.getD 0 0 +
      eqEval (kchal.take hk) kshift.1 * (vals.getD 1 0 + vals.getD 2 0 +
        selX xl kshift.1 * vals.getD 3 0)) >>= fun _ ↦
  VerifierProgram.ret (kchal, kshift, vals)

/-- **The four combined claims** at `ρ'` (V_S's `yC`, `inC`, `mC`, `xC`): `M`'s on the rows below the split
(`eq(ρ', ·)` cut at `2^hk − 2^xl`), `X`'s at `ρ'_{<xl}`. -/
def KsClaims (hk xl : ℕ) (ks : ℕ → K) (Y M X : ℕ → ℕ → K) (lam rho' vals : List E) : Prop :=
  vals.getD 0 0 = ∑ l ∈ range 25, eqAt lam l * stepMle hk rho' (fun x ↦ Y x l) ∧
  vals.getD 1 0 = ∑ l ∈ range 25, eqAt lam l * stepMle hk rho' (fun x ↦ ks (x + 2 ^ hk * l)) ∧
  vals.getD 2 0 = ∑ l ∈ range 17, eqAt lam l * ∑ x ∈ range (ksSplitN hk xl), eqAt rho' x * ofK (M x l) ∧
  vals.getD 3 0 = ∑ l ∈ range 17, eqAt lam l * stepMle xl (rho'.take xl) (fun x ↦ X x l)

/-! ## `contShift` is the shifted kernel's extension -/

/-- The shifted continuation kernel on the cube: `Sc(ρ, k) = [k + 1 ∈ rows]·eq(ρ, k + 1)`. -/
def scK (rows : List ℕ) (rho : List E) (k : ℕ) : E := if k + 1 ∈ rows then eqAt rho (k + 1) else 0

theorem contShiftE_eq (n : ℕ) {rows : List ℕ} (hnd : rows.Nodup)
    (hrows : ∀ i ∈ rows, 1 ≤ i ∧ i < 2 ^ n) (rho rho' : List E) :
    contShiftE rows rho rho' = ∑ k ∈ range (2 ^ n), eqAt rho' k * scK rows rho k := by
  classical
  rw [contShiftE, ← List.sum_toFinset _ hnd]
  simp only [scK, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun i ↦ i - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have := hrows i (List.mem_toFinset.1 hi)
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by (clear * - this; omega), by rw [show i - 1 + 1 = i by (clear * - this; omega)]; exact List.mem_toFinset.1 hi⟩
  · intro k hk
    simp only [Finset.mem_filter] at hk
    exact List.mem_toFinset.2 hk.2
  · intro i hi
    have := hrows i (List.mem_toFinset.1 hi)
    (clear * - this; omega)
  · intro k _
    simp
  · intro i hi
    have := hrows i (List.mem_toFinset.1 hi)
    simp only [show i - 1 + 1 = i by (clear * - this; omega)]
    ring

/-! ## The zero test and the sumcheck family -/

variable (hk xl : ℕ) (rows : List ℕ) (ks : ℕ → K) (Y M X : ℕ → ℕ → K) (lam : List E)

/-- The sponge link's zero-test table on `hk + 5` bits: row low, lane high. -/
def ksDelta (w : ℕ) : E :=
  if w / 2 ^ hk < 25 then
    ofK (ks (w % 2 ^ hk + 2 ^ hk * (w / 2 ^ hk))) +
      (if w % 2 ^ hk ∈ rows then ofK (Y (w % 2 ^ hk - 1) (w / 2 ^ hk)) else 0) +
      (if w / 2 ^ hk < 17 then ofK (ksMsg (ksSplitN hk xl) M X (w % 2 ^ hk) (w / 2 ^ hk)) else 0)
  else 0

theorem ofK_add' (a b : K) : ofK (a + b) = ofK a + ofK b := map_add (algebraMap K E) a b

theorem ofK_zero' : ofK (0 : K) = 0 := map_zero (algebraMap K E)

theorem char2_sum3 {a b c : E} (h : a + b + c = 0) : a = b + c := by
  linear_combination h - (b + c) * CharTwo.two_eq_zero (R := E)

/-- A vanishing table is the sponge link. -/
theorem spongeLink_of_zero (hz : ZeroOn (ksDelta hk xl rows ks Y M X) [] (hk + 5)) :
    SpongeLink hk rows ks Y (ksMsg (ksSplitN hk xl) M X) := by
  rw [zeroOn_nil] at hz
  intro i hi l hl
  have := hz (i + 2 ^ hk * l) (by
    rw [show 2 ^ (hk + 5) = 2 ^ hk * 32 by rw [pow_add]; rfl]
    calc i + 2 ^ hk * l < 2 ^ hk * l + 2 ^ hk := by
          rw [Nat.add_comm]; exact Nat.add_lt_add_left hi _
      _ = 2 ^ hk * (l + 1) := (Nat.mul_succ _ _).symm
      _ ≤ 2 ^ hk * 32 := Nat.mul_le_mul_left _ (Nat.le_trans hl (by decide)))
  simp only [ksDelta, idx_div hk hi, idx_mod hk hi, if_pos hl] at this
  apply ofK_injective'
  rw [ofK_add', apply_ite ofK, apply_ite ofK, ofK_zero']
  exact char2_sum3 this

/-- `Y_ω(k)`, `in_ω(k)`, `Msg_ω(k)`: the lanes combined by `eq(λ, ·)`. -/
def yOm (k : ℕ) : E := ∑ l ∈ range 25, eqAt lam l * ofK (Y k l)
/-- `in_ω(k)`. -/
def inOm (k : ℕ) : E := ∑ l ∈ range 25, eqAt lam l * ofK (ks (k + 2 ^ hk * l))
/-- `Msg_ω(k)`. -/
def msgOm (k : ℕ) : E := ∑ l ∈ range 17, eqAt lam l * ofK (ksMsg (ksSplitN hk xl) M X k l)

/-- The `KS` link sumcheck's family. -/
noncomputable def Fks (rho acc : List E) : E :=
  cubeSum (fun pt ↦ (∑ k ∈ range (2 ^ hk), eqAt pt k * scK rows rho k) *
      (∑ k ∈ range (2 ^ hk), eqAt pt k * yOm Y lam k) +
    (∑ k ∈ range (2 ^ hk), eqAt pt k * eqAt rho k) *
      (∑ k ∈ range (2 ^ hk), eqAt pt k * (inOm hk ks lam k + msgOm hk xl M X lam k))) hk acc

theorem Fks_plain {β : Type} (kq : β → ℕ → K) (Yq Mq Xq : β → ℕ → ℕ → K) (rho : List E) :
    PlainFamily (fun q acc ↦ Fks hk xl rows (kq q) (Yq q) (Mq q) (Xq q) lam rho acc) 2 hk :=
  cube_plainFamily _ hk fun _ pre post ↦ PolyLE.add (polyLE_mle_mul _ _ _ _ pre post)
    (polyLE_mle_mul _ _ _ _ pre post)

/-- One row of the table, its lanes combined by `eq(λ, ·)`. -/
theorem ksDelta_row (hl : lam.length = 5) {x : ℕ} (hx : x < 2 ^ hk) :
    ∑ o ∈ range (2 ^ lam.length), eqAt lam o * ksDelta hk xl rows ks Y M X (x + 2 ^ hk * o) =
      inOm hk ks lam x + (if x ∈ rows then yOm Y lam (x - 1) else 0) + msgOm hk xl M X lam x := by
  rw [hl, show (2 : ℕ) ^ 5 = 25 + 7 from rfl, Finset.sum_range_add]
  have h7 : ∑ o ∈ range 7, eqAt lam (25 + o) * ksDelta hk xl rows ks Y M X (x + 2 ^ hk * (25 + o)) =
      0 := by
    refine Finset.sum_eq_zero fun o _ ↦ ?_
    rw [ksDelta, idx_div hk hx, if_neg (by (clear * -; omega)), mul_zero]
  rw [h7, add_zero]
  have e : ∀ o ∈ range 25, eqAt lam o * ksDelta hk xl rows ks Y M X (x + 2 ^ hk * o) =
      eqAt lam o * ofK (ks (x + 2 ^ hk * o)) +
        ((if x ∈ rows then eqAt lam o * ofK (Y (x - 1) o) else 0) +
          (if o < 17 then eqAt lam o * ofK (ksMsg (ksSplitN hk xl) M X x o) else 0)) := by
    intro o ho
    rw [ksDelta, idx_div hk hx, idx_mod hk hx, if_pos (Finset.mem_range.1 ho), mul_add, mul_add,
      mul_ite, mul_ite, mul_zero, add_assoc]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hY : ∑ o ∈ range 25, (if x ∈ rows then eqAt lam o * ofK (Y (x - 1) o) else 0) =
      if x ∈ rows then yOm Y lam (x - 1) else 0 := by
    split_ifs <;> simp [yOm]
  have hM : ∑ o ∈ range 25, (if o < 17 then eqAt lam o * ofK (ksMsg (ksSplitN hk xl) M X x o) else 0) =
      msgOm hk xl M X lam x := by
    rw [show 25 = 17 + 8 from rfl, Finset.sum_range_add, msgOm,
      Finset.sum_eq_zero (s := range 8) fun o _ ↦ if_neg (by (clear * -; omega)), add_zero]
    exact Finset.sum_congr rfl fun o ho ↦ if_pos (Finset.mem_range.1 ho)
  rw [hY, hM, inOm, add_assoc]

/-- **The zero test at `(ρ, λ)` is the claim `0`.** -/
theorem ks_zero_of_claim (h0 : 0 ∉ rows) (hrows : ∀ i ∈ rows, i < 2 ^ hk) {kchal : List E}
    (hc : kchal.length = hk + 5)
    (H : (0 : E) = Fks hk xl rows ks Y M X (kchal.drop hk) (kchal.take hk) []) :
    ZeroOn (ksDelta hk xl rows ks Y M X) kchal (hk + 5) := by
  have hr : (kchal.take hk).length = hk := by simp [hc]
  have hl : (kchal.drop hk).length = 5 := by simp [hc]
  set ρ := kchal.take hk with hρ
  set lm := kchal.drop hk with hlm
  rw [zeroOn_full _ hc]
  have hsplit : kchal = ρ ++ lm := (List.take_append_drop hk kchal).symm
  have e1 : ∑ w ∈ range (2 ^ (hk + 5)), eqAt kchal w * ksDelta hk xl rows ks Y M X w =
      ∑ x ∈ range (2 ^ hk), eqAt ρ x *
        (inOm hk ks lm x + (if x ∈ rows then yOm Y lm (x - 1) else 0) + msgOm hk xl M X lm x) := by
    conv_lhs => rw [hsplit]
    rw [show hk + 5 = hk + lm.length by rw [hl], col_split hr]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← ksDelta_row hk xl rows ks Y M X lm hl (Finset.mem_range.1 hx), Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ ↦ by ring
  rw [e1]
  refine Eq.trans ?_ H.symm
  rw [Fks, cubeSum_nil]
  have hcube : ∀ u ∈ range (2 ^ hk),
      (∑ k ∈ range (2 ^ hk), eqAt (bitsE u hk) k * scK rows ρ k) *
        (∑ k ∈ range (2 ^ hk), eqAt (bitsE u hk) k * yOm Y lm k) +
      (∑ k ∈ range (2 ^ hk), eqAt (bitsE u hk) k * eqAt ρ k) *
        (∑ k ∈ range (2 ^ hk), eqAt (bitsE u hk) k * (inOm hk ks lm k + msgOm hk xl M X lm k)) =
      scK rows ρ u * yOm Y lm u + eqAt ρ u * (inOm hk ks lm u + msgOm hk xl M X lm u) := by
    intro u hu
    have hu' := Finset.mem_range.1 hu
    rw [sum_eqAt_bitsE hu', sum_eqAt_bitsE hu', sum_eqAt_bitsE hu', sum_eqAt_bitsE hu']
  rw [Finset.sum_congr rfl hcube, Finset.sum_add_distrib]
  have hp := Nat.two_pow_pos hk
  obtain ⟨Mk, hMk⟩ : ∃ Mk, 2 ^ hk = Mk + 1 := ⟨2 ^ hk - 1, by (clear * - hp; omega)⟩
  have hshift : ∑ u ∈ range (2 ^ hk), scK rows ρ u * yOm Y lm u =
      ∑ x ∈ range (2 ^ hk), eqAt ρ x * (if x ∈ rows then yOm Y lm (x - 1) else 0) := by
    rw [hMk, Finset.sum_range_succ, Finset.sum_range_succ']
    have hlast : Mk + 1 ∉ rows := fun hm ↦ by have := hrows _ hm; (clear * - hMk this; omega)
    simp only [scK, hlast, ite_false, zero_mul, add_zero, h0, mul_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [hshift, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-! ## The end of the sumcheck -/

/-- `eq` at the all-ones index of a point is the product of its coordinates. -/
theorem eqAt_ones : ∀ pt : List E, eqAt pt (2 ^ pt.length - 1) = pt.prod
  | [] => by simp
  | r :: rs => by
    have h1 : 1 ≤ 2 ^ rs.length := Nat.one_le_two_pow
    obtain ⟨M, hM⟩ : ∃ M, 2 ^ rs.length = M + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h1).symm⟩
    have e : 2 ^ rs.length * 2 - 1 = 1 + 2 * M := by
      rw [hM, show (M + 1) * 2 = 1 + 2 * M + 1 by ring, Nat.add_sub_cancel]
    have hm : (2 ^ rs.length * 2 - 1) % 2 = 1 := by rw [e, Nat.add_mul_mod_self_left]
    have hd : (2 ^ rs.length * 2 - 1) / 2 = 2 ^ rs.length - 1 := by
      rw [e, Nat.add_mul_div_left _ _ (by decide), hM, Nat.add_sub_cancel, show 1 / 2 = 0 from rfl,
        Nat.zero_add]
    rw [eqAt_cons, List.length_cons, List.prod_cons, pow_succ, hm, hd, eqAt_ones rs, if_pos rfl]

/-- **A row from the split**: `eq(pt, 2^hk − 2^xl + j) = eq(pt_{<xl}, j)·sel(pt)`. -/
theorem eqAt_split {hk xl : ℕ} (hxl : xl ≤ hk) {pt : List E} (hpt : pt.length = hk) {j : ℕ}
    (hj : j < 2 ^ xl) : eqAt pt (ksSplitN hk xl + j) = eqAt (pt.take xl) j * selX xl pt := by
  have hd : (pt.drop xl).length = hk - xl := by simp [hpt]
  have ht : (pt.take xl).length = xl := by simp [hpt]; omega
  have hp : 2 ^ hk = 2 ^ xl * 2 ^ (hk - xl) := by rw [← pow_add]; congr 1; (clear * - hxl hpt ht; omega)
  have h1 : 1 ≤ 2 ^ (hk - xl) := Nat.one_le_two_pow
  have hw : ksSplitN hk xl + j = j + 2 ^ xl * (2 ^ (hk - xl) - 1) := by
    have e := ksSplitN_add hxl
    rw [hp] at e
    rw [Nat.mul_sub_one]
    have : 2 ^ xl ≤ 2 ^ xl * 2 ^ (hk - xl) := Nat.le_mul_of_pos_right _ (by positivity)
    (clear * - e; omega)
  conv_lhs => rw [← List.take_append_drop xl pt]
  rw [eqAt_append, ht, hw, eqAt_mod (pt.take xl), ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hj, zero_add, ← hd, eqAt_ones, selX]

/-- **The messages split at `2^hk − 2^xl`**: `M` on the rows below, `X` (its `xl` low coordinates) times the
selector on the rows from it. -/
theorem msgOm_mle (hxl : xl ≤ hk) {pt : List E} (hpt : pt.length = hk) :
    ∑ k ∈ range (2 ^ hk), eqAt pt k * msgOm hk xl M X lam k =
      ∑ x ∈ range (ksSplitN hk xl), eqAt pt x * ∑ l ∈ range 17, eqAt lam l * ofK (M x l) +
        selX xl pt * ∑ x ∈ range (2 ^ xl), eqAt (pt.take xl) x *
          ∑ l ∈ range 17, eqAt lam l * ofK (X x l) := by
  rw [show range (2 ^ hk) = range (ksSplitN hk xl + 2 ^ xl) by rw [ksSplitN_add hxl],
    Finset.sum_range_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [msgOm, ksMsg, if_pos (Finset.mem_range.1 hx)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    simp only [msgOm, ksMsg, if_neg (show ¬ ksSplitN hk xl + j < ksSplitN hk xl by (clear * -; omega)),
      Nat.add_sub_cancel_left, eqAt_split hxl hpt hj']
    ring

/-- **The cut at the split** (char 2): the extension over all `2^hk` rows plus `sel(pt)` times the rows from the
split at `pt_{<xl}` is the extension over the rows below the split (V_S's `M` claim, KS14). -/
theorem cut_split {hk xl : ℕ} (hxl : xl ≤ hk) {pt : List E} (hpt : pt.length = hk) (F : ℕ → E) :
    ∑ n ∈ range (2 ^ hk), eqAt pt n * F n +
        selX xl pt * ∑ n ∈ range (2 ^ xl), eqAt (pt.take xl) n * F (ksSplitN hk xl + n) =
      ∑ n ∈ range (ksSplitN hk xl), eqAt pt n * F n := by
  have hz : ∑ j ∈ range (2 ^ xl), (eqAt pt (ksSplitN hk xl + j) * F (ksSplitN hk xl + j) +
      selX xl pt * (eqAt (pt.take xl) j * F (ksSplitN hk xl + j))) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [eqAt_split hxl hpt (Finset.mem_range.1 hj),
        show selX xl pt * (eqAt (pt.take xl) j * F (ksSplitN hk xl + j)) =
          eqAt (pt.take xl) j * selX xl pt * F (ksSplitN hk xl + j) by ring]
      exact CharTwo.add_self_eq_zero _
  rw [show range (2 ^ hk) = range (ksSplitN hk xl + 2 ^ xl) by rw [ksSplitN_add hxl],
    Finset.sum_range_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib, hz, add_zero]

/-- **The `KS` link sumcheck's end** at `ρ'`, in V_S's closed forms. -/
theorem Fks_end (hxl : xl ≤ hk) (hnd : rows.Nodup) (hrows : ∀ i ∈ rows, 1 ≤ i ∧ i < 2 ^ hk)
    {rho pt : List E} (hr : rho.length = hk) (hpt : pt.length = hk) :
    Fks hk xl rows ks Y M X lam rho pt =
      contShiftE rows rho pt * ∑ l ∈ range 25, eqAt lam l * stepMle hk pt (fun x ↦ Y x l) +
        eqEval rho pt * (∑ l ∈ range 25, eqAt lam l * stepMle hk pt (fun x ↦ ks (x + 2 ^ hk * l)) +
          ∑ l ∈ range 17, eqAt lam l * ∑ x ∈ range (ksSplitN hk xl), eqAt pt x * ofK (M x l) +
          selX xl pt * ∑ l ∈ range 17, eqAt lam l * stepMle xl (pt.take xl) (fun x ↦ X x l)) := by
  rw [Fks, cubeSum_full _ hpt, ← contShiftE_eq hk hnd hrows]
  have hee : ∑ k ∈ range (2 ^ hk), eqAt pt k * eqAt rho k = eqEval rho pt := by
    rw [← sum_eqAt_mul_eqAt rho pt (by rw [hr, hpt]), hr]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hy : ∑ k ∈ range (2 ^ hk), eqAt pt k * yOm Y lam k =
      ∑ l ∈ range 25, eqAt lam l * stepMle hk pt (fun x ↦ Y x l) := by
    simp only [yOm, stepMle, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hin : ∑ k ∈ range (2 ^ hk), eqAt pt k * inOm hk ks lam k =
      ∑ l ∈ range 25, eqAt lam l * stepMle hk pt (fun x ↦ ks (x + 2 ^ hk * l)) := by
    simp only [inOm, stepMle, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hm : ∀ (n : ℕ) (a : List E) (Z : ℕ → ℕ → K), ∑ x ∈ range n, eqAt a x *
      ∑ l ∈ range 17, eqAt lam l * ofK (Z x l) =
      ∑ l ∈ range 17, eqAt lam l * ∑ x ∈ range n, eqAt a x * ofK (Z x l) := fun n a Z ↦ by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hee, hy, Finset.sum_congr rfl fun k _ ↦ mul_add _ _ _, Finset.sum_add_distrib, hin,
    msgOm_mle hk xl M X lam hxl hpt, hm, hm]
  simp only [stepMle]
  ring

/-! ## The specification -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **The `KS` sponge link**, round by round: from doom of the sponge link and `R` to doom of the
four combined claims at `ρ'` and `R`. Lead `(hk + 5)·L₀/|E|`. -/
noncomputable def ksLinkSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (hk xl : ℕ)
    (hxl : xl ≤ hk) (rows : List ℕ) (hnd : rows.Nodup)
    (hrows : ∀ i ∈ rows, 1 ≤ i ∧ i < 2 ^ hk) (ks : β → ℕ → K) (Y M X : β → ℕ → ℕ → K)
    (R : β → Prop) (h2 : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax) (hT : T ≤ εmax) :
    Spec (ksLinkProg hk xl rows)
      (Doomed C (fun q ↦ SpongeLink hk rows (ks q) (Y q) (ksMsg (ksSplitN hk xl) (M q) (X q)) ∧ R q))
      (fun out hist ↦ out.2.1.1.length = hk ∧ Doomed C (fun q ↦
        KsClaims hk xl (ks q) (Y q) (M q) (X q) (out.1.drop hk) out.2.1.1 out.2.2 ∧ R q) hist)
      εmax (((hk + 5 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) T :=
  have h0 : 0 ∉ rows := fun h ↦ by have := hrows 0 h; omega
  ((zeroSpec (T := 0) hst hcard (fun q ↦ ksDelta hk xl rows (ks q) (Y q) (M q) (X q)) R
      (n := hk + 5) (m := hk + 5) le_rfl).mono
    (fun hist (hd : Doomed C (fun q ↦ SpongeLink hk rows (ks q) (Y q) (ksMsg (ksSplitN hk xl) (M q) (X q)) ∧
        R q) hist) ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦
      ⟨spongeLink_of_zero hk xl rows (ks q) (Y q) (M q) (X q) hz, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kchal ↦
  if hc : kchal.length = hk + 5 then
    ((sumcheckSpec (T := 0) hst hcard R
        (Fks_plain hk xl rows (kchal.drop hk) ks Y M X (kchal.take hk)) (count := 3)
        (by norm_num) (by norm_num) zero_le h2 hk [] 0 (by simp)).mono
      (fun _ (hd : kchal.length = hk + 5 ∧ Doomed C (fun q ↦
          ZeroOn (ksDelta hk xl rows (ks q) (Y q) (M q) (X q)) kchal (hk + 5) ∧ R q) _) ↦
        Doomed.mono hd.2 fun q ⟨hcl, hR⟩ ↦
          ⟨ks_zero_of_claim hk xl rows (ks q) (Y q) (M q) (X q) h0
            (fun i hi ↦ (hrows i hi).2) hc hcl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kshift ↦
    if hs : kshift.1.length = hk then
      ((doomReadN (T := T) hst
          (fun q ↦ kshift.2 = Fks hk xl rows (ks q) (Y q) (M q) (X q) (kchal.drop hk)
            (kchal.take hk) ([] ++ kshift.1) ∧ R q) hT 3).mono
        (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun vals ↦
      (Spec.require (Post := fun _ hist ↦ Doomed C (fun q ↦
          KsClaims hk xl (ks q) (Y q) (M q) (X q) (kchal.drop hk) kshift.1 vals ∧ R q) hist)
        (fun _ hd hcond ↦ Doomed.mono hd.2 fun q ⟨⟨h1, h2', h3, h4⟩, hR⟩ ↦ ⟨by
          rw [List.nil_append, Fks_end hk xl rows (ks q) (Y q) (M q) (X q) _ hxl hnd hrows
            (by simp [hc]) hs, hcond, h1, h2', h3, h4], hR⟩)).bind' fun _ ↦
      (Spec.ret (kchal, kshift, vals)).mono (fun _ hd ↦ ⟨hs, hd⟩) (fun _ _ h ↦ h) le_rfl
        le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm.KG

end ScopeLvmSpongeTableLink
end BroadPackedBundle0146

section BroadPackedBundle0156
section ScopeLvmKeccakCallerPhases
-- New for lvm (WP-8): V_S phases 4–7 composed under `Spec.bind'` (BLUEPRINT §3.2, §4.1–4.2), and the
-- table relations they consume tied to `chain_of_CH` and the sponge digests.


/-!
# The `CH` and `KS` phases, composed

* `CHRel`: the `CH` table's constraints (the region, the tied output lanes `0 … 3`, the link
  bitwise, the constant lanes); **`chain_of_CHRel`**: with the two boundary claims (A1) and
  `1 ≤ n ≤ 2^h`, they prove `chainEnd s n = hd`.
* `KSRel`: the `KS` table's constraints (the region, all 25 output lanes tied, the sponge link);
  **`spongeRel_of_KSRel`**: they are `SpongeRel` (`LvmSpongeTable`), whence the digests.
* **`chPhaseSpec`** (V_S phases 4–5: `callerSpec` then `chLinkSpec`), **`ksPhaseSpec`** (6–7:
  `callerSpec` then `ksLinkSpec`), **`kgSpec`** (4–7): from doom of the relations and `R` to doom of
  every claim the phases leave for the openings, and `R`. Each phase's claims are carried by the
  next phase's `R`; the leads chain as the calculus requires (a phase's follower lead is the next
  phase's lead, the groups that straddle two phases bounded by the `hring…` hypotheses).
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

/-! ## The relations -/

/-- **`CH`'s constraints** on its 64-slot block (`Y` lanes at slots `ys … ys + 3`). -/
structure CHRel (h ys : ℕ) (col : ℕ → K) : Prop where
  /-- The middle state is twelve rounds of the input on every row. -/
  region : RegionValid h col
  /-- The output lanes `0 … 3` are the permutation's on every row. -/
  out : OutRel h 4 col (chY h ys col)
  /-- The link on lanes `0 … 7`, bitwise. -/
  bits : LinkBits h ys col
  /-- The constant lanes `8 … 24`. -/
  consts : ConstLanes h col

/-- `KS`'s output lanes as a row-by-lane table. -/
def ksYRow (hk y2 : ℕ) (main ks : ℕ → K) (i l : ℕ) : K := ksY hk y2 main ks l i

/-- **`KS`'s constraints** (V_S's layout: `Y` lanes `0 … 13` in the block, `14 … 24` at `y2`; messages from `M`
below the split `2^hk − 2^xl`, from `X` (`2^xl` rows) from it; lvm2 CR-K, KS14). -/
structure KSRel (hk xl y2 : ℕ) (rows : List ℕ) (main ks : ℕ → K) (M X : ℕ → ℕ → K) : Prop where
  /-- The middle state is twelve rounds of the input on every row. -/
  region : RegionValid hk ks
  /-- All 25 output lanes are the permutation's on every row. -/
  out : OutRel hk 25 ks (ksY hk y2 main ks)
  /-- The sponge link. -/
  link : SpongeLink hk rows ks (ksYRow hk y2 main ks) (ksMsg (ksSplitN hk xl) M X)

/-- **`KS`'s constraints are a sponge table** (`SpongeRel`, whence `traceDigest_of_KS`,
`wotsLeaf_of_KS`, `wotsStep_of_KS`, `sigNode_of_KS`, …), `cont i = [i ∈ rows]`. -/
theorem spongeRel_of_KSRel {hk xl y2 : ℕ} {rows : List ℕ} {main ks : ℕ → K} {M X : ℕ → ℕ → K}
    (H : KSRel hk xl y2 rows main ks M X) (h0 : 0 ∉ rows) :
    SpongeRel hk ks (ksYRow hk y2 main ks) (ksMsg (ksSplitN hk xl) M X) (fun i ↦ decide (i ∈ rows)) where
  out i hi l hl := H.out l hl i hi
  link i hi l hl := by simpa using H.link i hi l hl
  cont0 := by simpa using h0

/-! ## The phases composed -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- The claims a Keccak phase with caller claims leaves (`CallerPost` without the lengths). -/
def CallerClaims (h nt : ℕ) (qk : ℕ → K) (Y : ℕ → ℕ → K)
    (co : List E × List E × (List ColumnClaim × List E × List E) × (E × (List E → E))) : Prop :=
  RingColTrue h qk co.2.2.2 ∧ (∀ c ∈ co.2.2.1.1, colTrue h qk c) ∧ TiedTrue h nt Y co.1 co.2.1

/-- The claims the `CH` link leaves. -/
def ChLinkClaims (h : ℕ) (col : ℕ → K) (lo : ChLinkOut) : Prop :=
  RingColTrue h col lo.ringIn ∧ RingColTrue h col lo.ringY ∧ ConstClaims h col lo.shift.1

/-- **V_S phases 4–5**: the `CH` Keccak phase with caller claims, then the `CH` link. -/
noncomputable def chPhaseSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (P ys : ℕ)
    (hys : ys % 4 = 0) (hys' : ys / 4 < 16) (col : β → ℕ → K) (R : β → Prop)
    (h46 : (L₀ : ℝ≥0∞) * errE 46 ≤ εmax) (h2 : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax)
    (hr0 : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + 0 ≤ εmax)
    (hrT : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + T ≤ εmax)
    (hrL : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) +
      (((P + 4 + 9 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) ≤ εmax) :
    Spec (callerProg (P + 4) >>= fun co ↦ chLinkProg (P + 4) ys >>= fun lo ↦
        VerifierProgram.ret (co, lo))
      (Doomed C (fun q ↦ CHRel (P + 4) ys (col q) ∧ R q))
      (fun out hist ↦ (out.1.1.length = P + 4 ∧ out.1.2.1.length = 25 ∧
        out.2.shift.1.length = P + 4) ∧
        Doomed C (fun q ↦ CallerClaims (P + 4) 4 (col q) (chY (P + 4) ys (col q))
          out.1 ∧ ChLinkClaims (P + 4) (col q) out.2 ∧ R q) hist)
      εmax (((P + 4 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) T :=
  ((callerSpec hst hcard P 4 (by norm_num) col (fun q ↦ chY (P + 4) ys (col q))
      (fun q ↦ LinkBits (P + 4) ys (col q) ∧ ConstLanes (P + 4) (col q) ∧ R q) h46 hrL).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, ho, hb, hc, hR⟩ ↦ ⟨⟨hv, ho, hb, hc⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun co ↦
  if hco : co.1.length = P + 4 ∧ co.2.1.length = 25 then
    ((chLinkSpec hst hcard (P + 4) ys hys hys' col
        (fun q ↦ CallerClaims (P + 4) 4 (col q) (chY (P + 4) ys (col q)) co ∧ R q) h2 hr0 hrT).mono
      (fun _ hd ↦ Doomed.mono hd.2.2 fun q ⟨hb, hc, ⟨hring, hcol, htied⟩, hR⟩ ↦
        ⟨hring, hcol, htied, hb, hc, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lo ↦
    (Spec.ret (co, lo)).mono
      (fun _ hd ↦ ⟨⟨hco.1, hco.2, hd.1⟩,
        Doomed.mono hd.2 fun _ ⟨hcl, ⟨hin, hy, hcc⟩, hR⟩ ↦ ⟨hin, hy, hcc, hcl, hR⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hco ⟨hd.1, hd.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- The claims the `KS` link leaves. -/
def KsLinkClaims (hk xl : ℕ) (ks : ℕ → K) (Y M X : ℕ → ℕ → K)
    (lo : List E × (List E × E) × List E) : Prop :=
  KsClaims hk xl ks Y M X (lo.1.drop hk) lo.2.1.1 lo.2.2

/-- **V_S phases 6–7**: the `KS` Keccak phase with all 25 lanes tied, then the sponge link. -/
noncomputable def ksPhaseSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (Pk xl y2 : ℕ)
    (hxl : xl ≤ Pk + 4) (rows : List ℕ) (hnd : rows.Nodup)
    (hrows : ∀ i ∈ rows, 1 ≤ i ∧ i < 2 ^ (Pk + 4)) (main ks : β → ℕ → K) (M X : β → ℕ → ℕ → K)
    (R : β → Prop) (h46 : (L₀ : ℝ≥0∞) * errE 46 ≤ εmax) (h2 : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax)
    (hT : T ≤ εmax)
    (hrL : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) +
      (((Pk + 4 + 5 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) ≤ εmax) :
    Spec (callerProg (Pk + 4) >>= fun co ↦ ksLinkProg (Pk + 4) xl rows >>= fun lo ↦
        VerifierProgram.ret (co, lo))
      (Doomed C (fun q ↦ KSRel (Pk + 4) xl y2 rows (main q) (ks q) (M q) (X q) ∧ R q))
      (fun out hist ↦ (out.1.1.length = Pk + 4 ∧ out.1.2.1.length = 25 ∧
        out.2.2.1.1.length = Pk + 4) ∧ Doomed C (fun q ↦
        CallerClaims (Pk + 4) 25 (ks q) (ksY (Pk + 4) y2 (main q) (ks q)) out.1 ∧
        KsLinkClaims (Pk + 4) xl (ks q) (ksYRow (Pk + 4) y2 (main q) (ks q)) (M q) (X q) out.2 ∧
          R q) hist)
      εmax (((Pk + 4 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) T :=
  ((callerSpec hst hcard Pk 25 le_rfl ks (fun q ↦ ksY (Pk + 4) y2 (main q) (ks q))
      (fun q ↦ SpongeLink (Pk + 4) rows (ks q) (ksYRow (Pk + 4) y2 (main q) (ks q))
        (ksMsg (ksSplitN (Pk + 4) xl) (M q) (X q)) ∧ R q) h46 hrL).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, ho, hl, hR⟩ ↦ ⟨⟨hv, ho, hl⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun co ↦
  if hco : co.1.length = Pk + 4 ∧ co.2.1.length = 25 then
    ((ksLinkSpec hst hcard (Pk + 4) xl hxl rows hnd hrows ks
        (fun q ↦ ksYRow (Pk + 4) y2 (main q) (ks q)) M X
        (fun q ↦ CallerClaims (Pk + 4) 25 (ks q) (ksY (Pk + 4) y2 (main q) (ks q)) co ∧ R q)
        h2 hT).mono
      (fun _ hd ↦ Doomed.mono hd.2.2 fun _ ⟨hl, ⟨hring, hcol, htied⟩, hR⟩ ↦
        ⟨hring, hcol, htied, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lo ↦
    (Spec.ret (co, lo)).mono
      (fun _ hd ↦ ⟨⟨hco.1, hco.2, hd.1⟩, Doomed.mono hd.2 fun _ ⟨hcl, hk, hR⟩ ↦ ⟨hk, hcl, hR⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hco ⟨hd.1, hd.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **V_S phases 4–7**: `CH` (Keccak with caller claims, link), then `KS` (Keccak with all lanes
tied, sponge link), from doom of both tables' relations and `R` to doom of every claim they leave
and `R`. -/
noncomputable def kgSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (P ys Pk xl y2 : ℕ)
    (hys : ys % 4 = 0) (hys' : ys / 4 < 16) (hxl : xl ≤ Pk + 4) (rows : List ℕ)
    (hnd : rows.Nodup) (hrows : ∀ i ∈ rows, 1 ≤ i ∧ i < 2 ^ (Pk + 4))
    (col main ks : β → ℕ → K) (M X : β → ℕ → ℕ → K) (R : β → Prop)
    (h46 : (L₀ : ℝ≥0∞) * errE 46 ≤ εmax) (h2 : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax)
    (hr0 : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + 0 ≤ εmax)
    (hrK : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) +
      (((Pk + 4 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) ≤ εmax)
    (hrL : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) +
      (((P + 4 + 9 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) ≤ εmax)
    (hrKL : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) +
      (((Pk + 4 + 5 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) ≤ εmax) (hT : T ≤ εmax) :
    Spec ((callerProg (P + 4) >>= fun co ↦ chLinkProg (P + 4) ys >>= fun lo ↦
          VerifierProgram.ret (co, lo)) >>= fun ch ↦
        (callerProg (Pk + 4) >>= fun co ↦ ksLinkProg (Pk + 4) xl rows >>= fun lo ↦
          VerifierProgram.ret (co, lo)) >>= fun kso ↦ VerifierProgram.ret (ch, kso))
      (Doomed C (fun q ↦ CHRel (P + 4) ys (col q) ∧
        KSRel (Pk + 4) xl y2 rows (main q) (ks q) (M q) (X q) ∧ R q))
      (fun out hist ↦ ((out.1.1.1.length = P + 4 ∧ out.1.1.2.1.length = 25 ∧
          out.1.2.shift.1.length = P + 4) ∧ (out.2.1.1.length = Pk + 4 ∧
          out.2.1.2.1.length = 25 ∧ out.2.2.2.1.1.length = Pk + 4)) ∧ Doomed C (fun q ↦
        (CallerClaims (P + 4) 4 (col q) (chY (P + 4) ys (col q)) out.1.1 ∧
          ChLinkClaims (P + 4) (col q) out.1.2) ∧
        (CallerClaims (Pk + 4) 25 (ks q) (ksY (Pk + 4) y2 (main q) (ks q)) out.2.1 ∧
          KsLinkClaims (Pk + 4) xl (ks q) (ksYRow (Pk + 4) y2 (main q) (ks q)) (M q) (X q)
            out.2.2) ∧ R q) hist)
      εmax (((P + 4 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) T :=
  (chPhaseSpec hst hcard P ys hys hys' col
      (fun q ↦ KSRel (Pk + 4) xl y2 rows (main q) (ks q) (M q) (X q) ∧ R q) h46 h2 hr0 hrK
      hrL).bind' fun ch ↦
  if hch : ch.1.1.length = P + 4 ∧ ch.1.2.1.length = 25 ∧ ch.2.shift.1.length = P + 4 then
    ((ksPhaseSpec hst hcard Pk xl y2 hxl rows hnd hrows main ks M X
        (fun q ↦ (CallerClaims (P + 4) 4 (col q) (chY (P + 4) ys (col q)) ch.1 ∧
          ChLinkClaims (P + 4) (col q) ch.2) ∧ R q) h46 h2 hT hrKL).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun _ ⟨hk, hc, hR⟩ ↦ ⟨hc.1, hc.2, hk, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kso ↦
    (Spec.ret (ch, kso)).mono
      (fun _ hd ↦ ⟨⟨hch, hd.1⟩, Doomed.mono hd.2 fun _ ⟨hc, hk, hR⟩ ↦ ⟨hk.1, hk.2, hc, hR⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hch hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm.KG

end ScopeLvmKeccakCallerPhases

section ScopeLvmWireSpec
-- New for lvm2 (WP T-W): the tape's wiring phase (BLUEPRINT2 §1.2 T3–T4) as doom specifications on
-- leanVM's DSL. The pieces are v1's: plain sumcheck rounds (`sumcheckSpec`, `LvmKeccakRounds`), the
-- lane sumcheck before a ring switch (`G2`/`sliceExt_y`, `LvmChainTableLinkMath`) made generic in the
-- block (`slotSpec`), and ring switching with a carried predicate (`ringColSpec`); the kernels are
-- T-K's (`LvmWireKernel`).





-- ===== merged from `LvmTapeRel` (GOLF module merge: `LvmTapeRel.lean` is now a stub importing `LvmWireSpec`) =====
section
-- New for lvm2 (WP T-W): the tape relation (BLUEPRINT2 §1.1) and the chain it proves. The chain
-- induction is v1's `chain_of_CH` (`LvmChainTable`, K2-LC's induction over K2-LS `BlockPerm`s through
-- `chainStep_pad43`) with the committed input replaced by the virtual one.

/-!
# The tape relation

The chain region of the tape has `2^w` rows (`w = 20`); row `x` is chain step `x + 1`. Only the
digest lanes `D x l` (`l < 4`) are committed; the input of a row is **virtual** (`chainIn`), an affine
function of the committed digests, the public start `s` and the public mask `[i < n]`:

| row | `in(i)` |
|---|---|
| `i = 0` | `Pad43(s)` |
| `1 ≤ i < n` | `Pad43(D[i − 1])` |
| `n ≤ i` | `0` |

* `ChainTapeRel`: what the tape's Keccak phases (T1, T2 and the wiring T3–T4) prove about `D`:
  (a) lanes `0 … 3` of `Keccak-f(in(x))` are `D x` on every row `x < 2^w`; (c) `D[n − 1] = hd`.
* **`chain_of_tape`**: `1 ≤ n ≤ 2^w` and `ChainTapeRel` give `chainEnd s n = hd`. Dead rows
  (`x ≥ n`) are forced to `Keccak-f(0)` and carry no statement.

**The sponge region (stage S3, optional, BLUEPRINT2 §11).** Rows `2^w + j`, `j < 2^hs`, are v1's `KS`
rows with a virtual input: lane `l` of row `j` is `cont_j·Y_l[j − 1] + [l < 17]·Msg_l[j]`, the
virtual column `ksVirt` read as `inState`; the rest of the tape (rows up to `2^(w+1)`) is void (zero
input). `Msg = msgOf hr M XM`: `C_rec`'s `M` below `2^hr`, `C_main`'s `XM` above (R-BP2's B2: `XM`'s
lower half is never read, so its value carries no statement).

* `TapeRel`: `ChainTapeRel` and (b): all 25 lanes of `Keccak-f(in(2^w + j))` are `Y j`.
* **`spongeRel_of_tape`**: with `cont 0 = false`, the sponge region is v1's `SpongeRel` on `ksVirt`
  (K2-LS's `spongeRel_of_KSRel` with the link now definitional), whence `traceDigest_of_KS`,
  `wotsLeaf_of_KS`, `wotsStep_of_KS`, `sigNode_of_KS` unchanged; `msgOf_eq_ksMsg` is v1's message
  map.
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr Lvm.KSponge

/-! ## The virtual input -/

/-- Bit `j` of row `x` of a lane table `F x l` (bit `j % 64` of lane `j / 64`). -/
def rowBits (F : ℕ → ℕ → K) (x j : ℕ) : Bool := (F x (j / 64)).toBitVec.getLsbD (j % 64)

/-- **The virtual input of a chain row** from the start `s`, the length `n` and the digest lanes `D`. -/
def chainIn (s : RecursionFast.Digest) (n : ℕ) (D : ℕ → ℕ → K) (i : ℕ) : RecursionFast.Keccak.State :=
  if i = 0 then pad43St (digestBits s)
  else if i < n then pad43St (rowBits D (i - 1))
  else zeroSt

/-- **The chain part of `TapeRel`** (BLUEPRINT2 §1.1 (a) and (c), stage S2). -/
structure ChainTapeRel (w : ℕ) (s : RecursionFast.Digest) (n : ℕ) (hd : RecursionFast.Digest)
    (D : ℕ → ℕ → K) : Prop where
  /-- (a) The digest lanes are the permutation's output on every row of the chain region. -/
  out : ∀ x < 2 ^ w, ∀ l < 4, D x l = laneWord (keccakF1600 (chainIn s n D x)) l
  /-- (c) The last live row is the claimed chain end. -/
  last : ∀ l < 4, D (n - 1) l = K.ofLane (RecursionFast.Keccak.blockLane hd.toArray l)

/-! ## The chain -/

/-- The digest bits of a row whose lanes `0 … 3` are those of `Keccak-f(a)`. -/
theorem rowBits_eq {D : ℕ → ℕ → K} {x : ℕ} {a : RecursionFast.Keccak.State}
    (hout : ∀ l < 4, D x l = laneWord (keccakF1600 a) l) {j : ℕ} (hj : j < 256) :
    rowBits D x j = digestBits (stDigest (RecursionFast.Keccak.keccakF a)) j := by
  rw [rowBits, hout _ (by (clear * - hj; omega)), digestBits, dite_eq_left hj,
    stDigest_bit _ (by (clear * - hj; omega)) (Nat.mod_lt _ (by decide)), keccakF1600_eq',
    show 8 * (j / 8) + j % 8 = j from Nat.div_add_mod j 8, stBit, dite_eq_left (by (clear * - hj; omega)), laneWord,
    K.ofLane, lane_eq _ (by (clear * - hj; omega))]
  rfl

/-! ## The sponge region (S3) -/

/-- The virtual `KS` input column: word `j + 2^hs·l` is `cont_j·Y_l[j − 1] + [l < 17]·Msg_l[j]`. -/
def ksVirt (hs : ℕ) (Y Msg : ℕ → ℕ → K) (cont : ℕ → Bool) (k : ℕ) : K :=
  (if cont (k % 2 ^ hs) then Y (k % 2 ^ hs - 1) (k / 2 ^ hs) else 0) +
    (if k / 2 ^ hs < 17 then Msg (k % 2 ^ hs) (k / 2 ^ hs) else 0)

/-- The message lanes: `M` (from `C_rec`) below `2^hr`, `XM` (from `C_main`) above. -/
def msgOf (hr : ℕ) (M XM : ℕ → ℕ → K) (j l : ℕ) : K := if j < 2 ^ hr then M j l else XM j l

/-- **The virtual input of a tape row**: the chain region below `2^w`, the sponge region
`2^w + j` (`j < 2^hs`), zero above. -/
def tapeIn (w hs : ℕ) (s : RecursionFast.Digest) (n : ℕ) (D Y Msg : ℕ → ℕ → K) (cont : ℕ → Bool)
    (i : ℕ) : RecursionFast.Keccak.State :=
  if i < 2 ^ w then chainIn s n D i
  else if i - 2 ^ w < 2 ^ hs then inState hs (ksVirt hs Y Msg cont) 0 (i - 2 ^ w)
  else zeroSt

/-- **The tape relation** (BLUEPRINT2 §1.1, stage S3): (a), (c) on the chain region and (b). -/
structure TapeRel (w hs : ℕ) (s : RecursionFast.Digest) (n : ℕ) (hd : RecursionFast.Digest)
    (D Y Msg : ℕ → ℕ → K) (cont : ℕ → Bool) : Prop where
  /-- (a) and (c). -/
  chain : ChainTapeRel w s n hd D
  /-- (b) All 25 lanes of a sponge row's permutation output are `Y`. -/
  sponge : ∀ j < 2 ^ hs, ∀ l < 25,
    Y j l = laneWord (keccakF1600 (tapeIn w hs s n D Y Msg cont (2 ^ w + j))) l

/-- **`spongeRel_of_tape`**: the tape's sponge region is a sponge table (`SpongeRel`) on the
virtual input column, with the message lanes `Msg` and `cont` (`cont 0 = false`). -/
theorem spongeRel_of_tape {w hs : ℕ} {s hd : RecursionFast.Digest} {n : ℕ} {D Y Msg : ℕ → ℕ → K}
    {cont : ℕ → Bool} (H : TapeRel w hs s n hd D Y Msg cont) (h0 : cont 0 = false) :
    SpongeRel hs (ksVirt hs Y Msg cont) Y Msg cont where
  out i hi l hl := by
    rw [H.sponge i hi l hl, tapeIn, if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - w i; omega))), if_pos (by (clear * - hi; omega)), Nat.add_sub_cancel_left]
  link i hi l hl := by
    rw [ksVirt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos hs), Nat.div_eq_of_lt hi, zero_add]
  cont0 := h0

/-- v1's message map (`ksMsg`, `X` indexed from `2^r`) is `msgOf` with `XM` indexed by the row. -/
theorem msgOf_eq_ksMsg (hr : ℕ) (M XM : ℕ → ℕ → K) :
    msgOf hr M XM = ksMsg (2 ^ hr) M (fun i l ↦ XM (i + 2 ^ hr) l) := by
  funext j l
  unfold msgOf ksMsg
  split_ifs with h
  · rfl
  · show XM j l = XM (j - 2 ^ hr + 2 ^ hr) l
    rw [Nat.sub_add_cancel (by (clear * - hr j h; omega))]

end Lvm.KG
end
-- ===== end of `LvmTapeRel` =====

/-!
# The wiring phase (stage S2: the chain)

The tape's GKR (T-G) ends at the **input claim** on the virtual inputs (`InClaimTrue`):

  `C_in = Σ_{i<2^w} ι(i)·⟨ω, in(i)⟩`,  `ι = Lvm.WK.iota ρ μ`,  `⟨ω, a⟩ = Σ_{j<1600} ω_j·a_j`

(`ρ`, `μ`, `ω`, `C_in` the claim's `point`, `mu`, `weights`, `value`). With `chainIn`
(`LvmTapeRel`) it is an identity in the committed digests `D` (**`wire_identity_ch`**):

  `C_in = const + Σ_{x<2^w} K_ch(x)·G_D(x)`,
  `const = ι(0)·⟨ω, Pad43(s)⟩ + ⟨ω, c43⟩·Σ_{i=1}^{m} ι(i)`,
  `K_ch(x) = ι(x + 1)·[x + 1 ≤ m]` (T-K's `msK ρ μ 0 m`), `G_D(x) = Σ_{p<256} ω_{8+p}·bit_p(D[x])`,

`m = n − 1`. `wireChProg` (V_S's wire phase at S2) is, read for read and sample for sample:

```
sc ← w plain rounds of degree 2 on C_in + const;  g ← 1 scalar (g_D);
require sc.final = K̃_ch(σ)·g_D;                       -- `msEval ρ μ σ 0 m`
slotProg D: 2 plain rounds of degree 2 on g_D;  64 slices at (σ, τ, sel(dsel));
            require final = Σ_z W̃_z(τ)·slice_z;  ringSwitch (6 samples)
```

* `slotProg`/**`slotSpec`** (T4, generic): a claim `v = Σ_{o<2^b} Σ_{z<64} W(o, z)·S_z(pt, o)` on the
  64 bit slices `S_z(pt, o)` of slot `o` of a block of `2^b` slots of `2^k` words (`slotSum`) is
  reduced by `b` rounds to 64 slice claims at `(pt, τ, sel(blk))`, then ring-switched to one claim
  on the column (`RingColTrue`). D is the block `dsel` of 4 slots of `2^w` words: lane `l` of row
  `x` is word `x + 2^w·(l + 4·dsel)` of `C_main` (`dOf`).
* **`wireChSpec`**: from doom of `InClaimTrue ∧ R` to doom of the ring claim on `C_main` and `R`.
  Groups: each wiring and slot round `L₀·2/|E|`; the ring switch `6·L₀/|E|` plus the follower's
  lead. Lead `0` (the phase starts with a read).
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open Lvm.KSponge Lvm.WK Finset
open scoped ENNReal

/-! ## The input claim -/

/-- `⟨ω, a⟩`: the position weights `ω` paired with the 1600 bits of a state. -/
def omegaDot (ω : List E) (a : RecursionFast.Keccak.State) : E :=
  ∑ j ∈ range 1600, ω.getD j 0 * bitE (sbit a j)

/-- **The GKR's input claim** on the virtual inputs `inp i` of the rows `i < 2^lg`. -/
def InClaimTrue (lg : ℕ) (inp : ℕ → RecursionFast.Keccak.State) (claim : KeccakClaim) : Prop :=
  claim.value = ∑ i ∈ range (2 ^ lg), iota claim.point claim.mu i * omegaDot claim.weights (inp i)

/-- **T-G's GKR end is the input claim** (`tapeGkrSpec`'s post, one segment, `P + 1` pack
coordinates): T-G's `claimTrue_tapeStates`, unfolded. The glue uses `.mpr` (`claimTrue_of_inClaim`): doom of
`ClaimTrue` gives doom of `InClaimTrue`. -/
theorem inClaim_iff_tape {P : ℕ} (I : ℕ → RecursionFast.Keccak.State) (c : KeccakClaim) :
    ClaimTrue (tapeStates P I 24) P c ↔ InClaimTrue (P + 5) I c := by
  rw [claimTrue_tapeStates]
  rfl

/-- The direction the doom glue needs: a true input claim is a true GKR claim. -/
theorem claimTrue_of_inClaim {P : ℕ} (I : ℕ → RecursionFast.Keccak.State) (c : KeccakClaim)
    (h : InClaimTrue (P + 5) I c) : ClaimTrue (tapeStates P I 24) P c :=
  (inClaim_iff_tape I c).mpr h

/-- **T-G's post is the wiring phase's pre** (doom of the GKR claim gives doom of the input claim). -/
theorem doomed_inClaim_of_tape {β : Type} {C : List Ev → Set β} {P : ℕ}
    (Iq : β → ℕ → RecursionFast.Keccak.State) (c : KeccakClaim) (R : β → Prop) {hist : List Ev}
    (hd : Doomed C (fun q ↦ ClaimTrue (tapeStates P (Iq q) 24) P c ∧ R q) hist) :
    Doomed C (fun q ↦ InClaimTrue (P + 5) (Iq q) c ∧ R q) hist :=
  Doomed.mono hd fun q ⟨h, hR⟩ ↦ ⟨claimTrue_of_inClaim (Iq q) c h, hR⟩

/-! ## The wiring identity -/

/-- `⟨ω, Pad43(y)⟩` for the 256 digest bits `y`. -/
def padDot (ω : List E) (y : ℕ → Bool) : E := ∑ j ∈ range 1600, ω.getD j 0 * bitE (pad43Bit y j)

/-- `⟨ω, c43⟩`: the constant bits of `Pad43` (`0x43`, `0x01` at bit 264, `0x80` at bit 1087). -/
def c43Dot (ω : List E) : E := padDot ω (fun _ ↦ false)

/-- The digest part of a row: `G_D(x) = Σ_{p<256} ω_{8+p}·bit_p(D[x])`. -/
def gDT (ω : List E) (D : ℕ → ℕ → K) (x : ℕ) : E :=
  ∑ p ∈ range 256, ω.getD (8 + p) 0 * bitE (rowBits D x p)

/-- **The wiring target** `C_in + const` (characteristic two), with T-K's threshold evaluator:
`Σ_{i=1}^{m} ι(i) = thrEval ρ μ m − ι(0)`. -/
def wireTarget (s : RecursionFast.Digest) (n : ℕ) (claim : KeccakClaim) : E :=
  claim.value + iota claim.point claim.mu 0 * padDot claim.weights (digestBits s) +
    c43Dot claim.weights * (thrEval claim.point claim.mu (n - 1) + iota claim.point claim.mu 0)

theorem omegaDot_pad43 (ω : List E) (y : ℕ → Bool) : omegaDot ω (pad43St y) = padDot ω y := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [← stBit_eq_sbit _ hj', pad43St, stBit_ofBits _ hj']

theorem omegaDot_zero (ω : List E) : omegaDot ω zeroSt = 0 :=
  Finset.sum_eq_zero fun j hj ↦ by
    rw [← stBit_eq_sbit _ (Finset.mem_range.1 hj), stBit_zeroSt, bitE_false, mul_zero]

/-- `Pad43`'s pairing splits into the constant bits and the digest bits. -/
theorem padDot_split (ω : List E) (y : ℕ → Bool) :
    padDot ω y = c43Dot ω + ∑ p ∈ range 256, ω.getD (8 + p) 0 * bitE (y p) := by
  have hj : ∀ j, bitE (pad43Bit y j) = bitE (pad43Bit (fun _ ↦ false) j) +
      if 8 ≤ j ∧ j < 264 then bitE (y (j - 8)) else 0 := by
    intro j
    unfold pad43Bit
    split_ifs <;> first | omega | simp
  rw [c43Dot, padDot, padDot, Finset.sum_congr rfl fun j _ ↦ by rw [hj j, mul_add],
    Finset.sum_add_distrib]
  refine congrArg (HAdd.hAdd _) ?_
  rw [show 1600 = 8 + (256 + 1336) from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ j ∈ range 8, ω.getD j 0 * (if 8 ≤ j ∧ j < 264 then bitE (y (j - 8)) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [if_neg (by have := Finset.mem_range.1 hj; (clear * - this; omega)), mul_zero]
  have h3 : ∑ j ∈ range 1336, ω.getD (8 + (256 + j)) 0 *
      (if 8 ≤ 8 + (256 + j) ∧ 8 + (256 + j) < 264 then bitE (y (8 + (256 + j) - 8)) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - j; omega))), mul_zero]
  rw [h1, h3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [if_pos (by have := Finset.mem_range.1 hp; (clear * - this; omega)), Nat.add_sub_cancel_left]

/-- **The wiring identity (chain)**: the input claim's sum over the chain rows is the constant plus
the kernel-weighted digest parts. -/
theorem wire_identity_ch (ρ μ ω : List E) (s : RecursionFast.Digest) {n : ℕ} (D : ℕ → ℕ → K)
    {w : ℕ} (hn : 1 ≤ n) (hN : n ≤ 2 ^ w) :
    ∑ i ∈ range (2 ^ w), iota ρ μ i * omegaDot ω (chainIn s n D i) =
      iota ρ μ 0 * padDot ω (digestBits s) + c43Dot ω * ∑ i ∈ range (n - 1), iota ρ μ (i + 1) +
        ∑ x ∈ range (2 ^ w), msK ρ μ 0 (n - 1) x * gDT ω D x := by
  have hp := Nat.two_pow_pos w
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ w = M + 1 := ⟨2 ^ w - 1, by (clear * - hp; omega)⟩
  -- each row `x + 1`: its input is `Pad43(D[x])` below `n`, zero above
  have hrow : ∀ x, iota ρ μ (x + 1) * omegaDot ω (chainIn s n D (x + 1)) =
      msK ρ μ 0 (n - 1) x * (c43Dot ω + gDT ω D x) := by
    intro x
    rw [chainIn, if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - x; omega))), msK, Nat.zero_add]
    split_ifs with h1 h2 h2
    · rw [omegaDot_pad43, padDot_split, Nat.add_sub_cancel, gDT]
    · (clear * - hn h1 h2; omega)
    · (clear * - hn h1 h2; omega)
    · rw [omegaDot_zero, mul_zero, zero_mul]
  have hlast : msK ρ μ 0 (n - 1) M * (c43Dot ω + gDT ω D M) = 0 := by
    rw [msK, if_neg (by (clear * - hn hN hM; omega)), zero_mul]
  have hK : ∑ x ∈ range (2 ^ w), msK ρ μ 0 (n - 1) x = ∑ i ∈ range (n - 1), iota ρ μ (i + 1) := by
    rw [show 2 ^ w = (n - 1) + (2 ^ w - (n - 1)) by (clear * - hn hN hM; omega), Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s := range (2 ^ w - (n - 1))) fun x _ ↦ by rw [msK, if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - n x; omega)))],
      add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [msK, if_pos (by have := Finset.mem_range.1 hi; (clear * - this; omega)), Nat.zero_add]
  rw [hM] at hK
  rw [hM, Finset.sum_range_succ', Finset.sum_congr rfl fun x _ ↦ hrow x]
  rw [show (∑ x ∈ range M, msK ρ μ 0 (n - 1) x * (c43Dot ω + gDT ω D x)) =
      ∑ x ∈ range (M + 1), msK ρ μ 0 (n - 1) x * (c43Dot ω + gDT ω D x) by
    rw [Finset.sum_range_succ, hlast, add_zero]]
  rw [← hK, chainIn, if_pos rfl, omegaDot_pad43, Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  simp only [mul_comm (c43Dot ω)]
  ring

/-! ## The wiring sumcheck -/

/-- The extension of a table over `2^k` rows at `pt`. -/
def extE (k : ℕ) (pt : List E) (f : ℕ → E) : E := ∑ x ∈ range (2 ^ k), eqAt pt x * f x

/-- The wiring sumcheck's family (chain): `Σ_x K̃_ch(x)·G̃_D(x)` over the rows not bound. -/
noncomputable def wireChF (w : ℕ) (ρ μ ω : List E) (m : ℕ) (D : ℕ → ℕ → K) (acc : List E) : E :=
  cubeSum (fun pt ↦ extE w pt (msK ρ μ 0 m) * extE w pt (gDT ω D)) w acc

theorem wireChF_plain {β : Type} (w : ℕ) (ρ μ ω : List E) (m : ℕ) (D : β → ℕ → ℕ → K) :
    PlainFamily (fun q acc ↦ wireChF w ρ μ ω m (D q) acc) 2 w :=
  cube_plainFamily _ w fun _ pre post ↦ polyLE_mle_mul _ _ _ _ pre post

theorem wireChF_nil (w : ℕ) (ρ μ ω : List E) (m : ℕ) (D : ℕ → ℕ → K) :
    wireChF w ρ μ ω m D [] = ∑ x ∈ range (2 ^ w), msK ρ μ 0 m x * gDT ω D x := by
  rw [wireChF, cubeSum_nil]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [extE, extE, sum_eqAt_bitsE hu', sum_eqAt_bitsE hu']

/-- The family's end: `K̃_ch(σ)` is T-K's `msEval`. -/
theorem wireChF_end {w : ℕ} (ρ μ ω : List E) {m : ℕ} (D : ℕ → ℕ → K) {σ : List E}
    (hσ : σ.length = w) (h4 : 4 ≤ w) (hρ : w - 4 ≤ ρ.length) (hm : m < 2 ^ w) :
    wireChF w ρ μ ω m D σ = msEval ρ μ σ 0 m * extE w σ (gDT ω D) := by
  subst hσ
  rw [wireChF, cubeSum_full _ rfl, extE, sum_msK_zero ρ μ σ m h4 hρ hm]

/-! ## Slot reductions (T4) -/

/-- Slice `z` of slot `o` of block `blk` (`2^b` slots of `2^k` words) at the rows' point `pt`. -/
def slotSlice (k b blk : ℕ) (col : ℕ → K) (pt : List E) (o z : ℕ) : E :=
  ∑ x ∈ range (2 ^ k), eqAt pt x * bitE ((col (x + 2 ^ k * (o + 2 ^ b * blk))).toBitVec.getLsbD z)

/-- The slot weights `W(o, z)` paired with the block's slices. -/
def slotSum (k b blk : ℕ) (W : ℕ → ℕ → E) (col : ℕ → K) (pt : List E) : E :=
  ∑ o ∈ range (2 ^ b), ∑ z ∈ range 64, W o z * slotSlice k b blk col pt o z

/-- `W̃_z(τ) = Σ_o eq(τ, o)·W(o, z)`, the slot weights at the slot point. -/
def slotWE (b : ℕ) (W : ℕ → ℕ → E) (τ : List E) (z : ℕ) : E :=
  ∑ o ∈ range (2 ^ b), eqAt τ o * W o z

/-- What a slot reduction returns. -/
structure SlotOut where
  /-- The slot point `τ` and the last claim. -/
  sl : List E × E
  /-- The 64 slices at `(pt, τ, sel(blk))`. -/
  sv : List E
  /-- Their ring switch. -/
  ring : E × (List E → E)

/-- **A slot reduction** (T4): `b` plain rounds, 64 slices, the check, the ring switch. -/
def slotProg (b sb blk : ℕ) (W : ℕ → ℕ → E) (pt : List E) (v : E) : VerifierProgram SlotOut :=
  sumcheck v 3 (List.replicate b none) >>= fun sl ↦
  VerifierProgram.readScalars 64 >>= fun sv ↦
  VerifierProgram.require (sl.2 = ∑ z ∈ range 64, slotWE b W sl.1 z * sv.getD z 0) >>= fun _ ↦
  ringSwitch (pt ++ sl.1 ++ selectorPoint blk sb) sv >>= fun ring ↦
  VerifierProgram.ret ⟨sl, sv, ring⟩

/-- The slot rounds' family: `Σ_z W̃_z(τ)·S̃_z(pt, τ)` over the slot bits not bound. -/
noncomputable def slotF (k b blk : ℕ) (W : ℕ → ℕ → E) (col : ℕ → K) (pt : List E)
    (acc : List E) : E :=
  cubeSum (fun τ ↦ ∑ z ∈ range 64, slotWE b W τ z *
    ∑ o ∈ range (2 ^ b), eqAt τ o * slotSlice k b blk col pt o z) b acc

theorem slotF_plain {β : Type} (k b blk : ℕ) (W : ℕ → ℕ → E) (col : β → ℕ → K) (pt : List E) :
    PlainFamily (fun q acc ↦ slotF k b blk W (col q) pt acc) 2 b :=
  cube_plainFamily _ b fun _ pre post ↦ PolyLE.sum _ fun _ _ ↦ polyLE_mle_mul _ _ _ _ pre post

theorem slotF_nil (k b blk : ℕ) (W : ℕ → ℕ → E) (col : ℕ → K) (pt : List E) :
    slotF k b blk W col pt [] = slotSum k b blk W col pt := by
  rw [slotF, cubeSum_nil, slotSum]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [slotWE, sum_eqAt_bitsE hu', sum_eqAt_bitsE hu']

theorem slotF_end (k b blk : ℕ) (W : ℕ → ℕ → E) (col : ℕ → K) (pt : List E) {τ : List E}
    (hτ : τ.length = b) :
    slotF k b blk W col pt τ = ∑ z ∈ range 64, slotWE b W τ z *
      ∑ o ∈ range (2 ^ b), eqAt τ o * slotSlice k b blk col pt o z := by
  rw [slotF, cubeSum_full _ hτ]

/-- **The slices of a block**: the column's bit slices at `(pt, τ, sel(blk))` are the block's
slices at `pt` weighted by `eq(τ, ·)`. -/
theorem sliceExt_slot {k b sb blk h : ℕ} (hk : k + b + sb = h + 6) (hblk : blk < 2 ^ sb)
    (col : ℕ → K) {pt τ : List E} (hpt : pt.length = k) (hτ : τ.length = b) (z : ℕ) :
    sliceExt h col (pt ++ τ ++ selectorPoint blk sb) z =
      ∑ o ∈ range (2 ^ b), eqAt τ o * slotSlice k b blk col pt o z := by
  unfold sliceExt
  have hsel : selectorPoint blk sb = bitsE blk sb := by
    rw [selectorPoint_eq_boolPoint]
    clear hblk hk
    induction sb generalizing blk with
    | zero => rfl
    | succ n ih =>
      rw [boolPoint_succ, bitsE, ih, Nat.testBit_zero]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one blk with h0 | h1 <;> simp [*]
  have hsl : (τ ++ selectorPoint blk sb).length = b + sb := by
    simp [hτ, selectorPoint]
  have e1 := col_split (s := τ ++ selectorPoint blk sb) hpt
    (fun n ↦ bitE ((col n).toBitVec.getLsbD z))
  rw [hsl, ← List.append_assoc, show k + (b + sb) = h + 6 by (clear * - hk; omega)] at e1
  rw [e1]
  have e2 := col_split (h := b) (a := τ) (s := selectorPoint blk sb) hτ
    (fun o ↦ ∑ x ∈ range (2 ^ k), eqAt pt x * bitE ((col (x + 2 ^ k * o)).toBitVec.getLsbD z))
  rw [show (selectorPoint blk sb).length = sb by simp [selectorPoint]] at e2
  rw [e2, hsel, sum_eqAt_bitsE hblk]
  rfl

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **A slot reduction** as a specification: from doom of `v = slotSum ∧ R` to doom of the ring
claim on the column and `R`. Each round `L₀·2/|E|`; the ring switch `6·L₀/|E|` plus `T`. -/
noncomputable def slotSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    {k b sb blk h : ℕ} (hk : k + b + sb = h + 6) (hblk : blk < 2 ^ sb) (W : ℕ → ℕ → E)
    (col : β → ℕ → K) (R : β → Prop) {pt : List E} (hpt : pt.length = k) (v : E)
    (h2 : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax)
    (hrT : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + T ≤ εmax) :
    Spec (slotProg b sb blk W pt v) (Doomed C (fun q ↦ v = slotSum k b blk W (col q) pt ∧ R q))
      (fun out hist ↦ out.sl.1.length = b ∧
        Doomed C (fun q ↦ RingColTrue h (col q) out.ring ∧ R q) hist) εmax 0 T :=
  ((sumcheckSpec (T := 0) hst hcard R (slotF_plain k b blk W col pt) (count := 3) (by norm_num)
      (by norm_num) zero_le h2 b [] v (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨hv.trans (slotF_nil k b blk W (col q) pt), hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sl ↦
  if hm : sl.1.length = b then
    ((doomReadN (T := (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + T) hst
        (fun q ↦ sl.2 = slotF k b blk W (col q) pt ([] ++ sl.1) ∧ R q) hrT 63).mono
      (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sv ↦
    if hy : sv.length = 64 then
      (Spec.require (Pre := fun hist ↦ sv.length = 63 + 1 ∧
          Doomed C (fun q ↦ sl.2 = slotF k b blk W (col q) pt ([] ++ sl.1) ∧ R q) hist)
        (Post := fun _ hist ↦ Doomed C (fun q ↦
          slicesTrue h (col q) (pt ++ sl.1 ++ selectorPoint blk sb) sv ∧ R q) hist)
        (fun _ hd hcond ↦ Doomed.mono hd.2 fun q (hq : slicesTrue h (col q)
            (pt ++ sl.1 ++ selectorPoint blk sb) sv ∧ R q) ↦ ⟨by
          have hsl := hq.1
          rw [List.nil_append, slotF_end _ _ _ _ _ _ hm, hcond]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          rw [hsl.2.2 z (Finset.mem_range.1 hz)]
          exact congrArg (HMul.hMul _) (sliceExt_slot hk hblk (col q) hpt hm z), hq.2⟩)).bind' fun _ ↦
      (ringColSpec (T := T) hst hcard h col R (pt ++ sl.1 ++ selectorPoint blk sb) sv
          ⟨by simp [hpt, hm, selectorPoint]; omega, hy⟩).bind' fun ring ↦
        (Spec.ret (⟨sl, sv, ring⟩ : SlotOut)).mono (fun _ hd ↦ ⟨hm, hd⟩) (fun _ _ h ↦ h) le_rfl
          le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hm hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The chain wiring phase -/

/-- `D`'s lanes in `C_main`: lane `l` of row `x` at word `x + 2^w·(l + 4·dsel)`. -/
def dOf (w dsel : ℕ) (col : ℕ → K) (x l : ℕ) : K := col (x + 2 ^ w * (l + 4 * dsel))

/-- `D`'s slot weights: `W(l, z) = ω_{8 + 64l + z}`. -/
def dW (ω : List E) (l z : ℕ) : E := ω.getD (8 + 64 * l + z) 0

/-- **`G̃_D` is `D`'s slot sum.** -/
theorem gD_slot (w dsel : ℕ) (ω : List E) (col : ℕ → K) (pt : List E) :
    extE w pt (gDT ω (dOf w dsel col)) = slotSum w 2 dsel (dW ω) col pt := by
  simp only [extE, gDT, slotSum, slotSlice, Finset.mul_sum]
  rw [Finset.sum_comm, show 256 = 4 * 64 from rfl, sum_range_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z hz ↦
    Finset.sum_congr rfl fun x _ ↦ ?_
  have hz' := Finset.mem_range.1 hz
  simp only [rowBits, dOf, dW, show (64 * l + z) / 64 = l by (clear * - hz'; omega),
    show (64 * l + z) % 64 = z by (clear * - hz'; omega), show 8 + (64 * l + z) = 8 + 64 * l + z by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  ring

/-- **The wiring sumcheck's claim is the input claim**: `C_in + const = Σ_x K_ch(x)·G_D(x)` gives
`InClaimTrue` on the virtual chain inputs. -/
theorem inClaim_of_target {w : ℕ} (s : RecursionFast.Digest) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 2 ^ w)
    (claim : KeccakClaim) (hρ : claim.point.length + 4 = w) (D : ℕ → ℕ → K)
    (hv : wireTarget s n claim = wireChF w claim.point claim.mu claim.weights (n - 1) D []) :
    InClaimTrue w (chainIn s n D) claim := by
  rw [wireChF_nil] at hv
  have hS := sum_range_iota_succ claim.point claim.mu (n - 1) (by rw [hρ]; (clear * - hn hN; omega))
  rw [CharTwo.sub_eq_add] at hS
  rw [InClaimTrue, wire_identity_ch _ _ _ s D hn hN, hS]
  rw [wireTarget] at hv
  linear_combination hv - (iota claim.point claim.mu 0 * padDot claim.weights (digestBits s) +
    c43Dot claim.weights * (thrEval claim.point claim.mu (n - 1) + iota claim.point claim.mu 0)) *
      CharTwo.two_eq_zero (R := E)

/-- What the chain wiring phase returns. -/
structure WireChOut where
  /-- The wiring point `σ` and the final claim. -/
  sc : List E × E
  /-- `[g_D]`. -/
  g : List E
  /-- `D`'s slot reduction. -/
  d : SlotOut

/-- **The chain wiring phase** (S2: T3 with `T = K_ch·G_D`, T4's `D` row). -/
def wireChProg (w sb dsel : ℕ) (s : RecursionFast.Digest) (n : ℕ) (claim : KeccakClaim) :
    VerifierProgram WireChOut :=
  sumcheck (wireTarget s n claim) 3 (List.replicate w none) >>= fun sc ↦
  VerifierProgram.readScalars 1 >>= fun g ↦
  VerifierProgram.require (sc.2 = msEval claim.point claim.mu sc.1 0 (n - 1) * g.getD 0 0) >>=
    fun _ ↦
  slotProg 2 sb dsel (dW claim.weights) sc.1 (g.getD 0 0) >>= fun d ↦
  VerifierProgram.ret ⟨sc, g, d⟩

/-- **The chain wiring phase** as a specification: from doom of the GKR's input claim on the
virtual chain inputs and `R` to doom of the ring claim on `D`'s block of `C_main` and `R`. -/
noncomputable def wireChSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    {w sb dsel h : ℕ} (hw : w + 2 + sb = h + 6) (hsel : dsel < 2 ^ sb)
    (s : RecursionFast.Digest) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 2 ^ w)
    (claim : KeccakClaim) (hρ : claim.point.length + 4 = w)
    (colM : β → ℕ → K) (R : β → Prop)
    (h2 : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax)
    (hrT : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + T ≤ εmax) :
    Spec (wireChProg w sb dsel s n claim)
      (Doomed C (fun q ↦ InClaimTrue w (chainIn s n (dOf w dsel (colM q))) claim ∧ R q))
      (fun out hist ↦ out.sc.1.length = w ∧ out.d.sl.1.length = 2 ∧
        Doomed C (fun q ↦ RingColTrue h (colM q) out.d.ring ∧ R q) hist) εmax 0 T :=
  have h4 : 4 ≤ w := by omega
  have hρ' : w - 4 ≤ claim.point.length := by omega
  ((sumcheckSpec (T := 0) hst hcard R (wireChF_plain w claim.point claim.mu claim.weights (n - 1)
      (fun q ↦ dOf w dsel (colM q))) (count := 3) (by norm_num) (by norm_num) zero_le h2 w []
      (wireTarget s n claim) (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨inClaim_of_target s hn hN claim hρ (dOf w dsel (colM q)) hv, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sc ↦
  if hs : sc.1.length = w then
    ((doomReadN (T := 0) hst (fun q ↦ sc.2 = wireChF w claim.point claim.mu claim.weights (n - 1)
        (dOf w dsel (colM q)) ([] ++ sc.1) ∧ R q) zero_le 0).mono
      (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun g ↦
    (Spec.require (Pre := fun hist ↦ g.length = 0 + 1 ∧ Doomed C (fun q ↦ sc.2 =
        wireChF w claim.point claim.mu claim.weights (n - 1) (dOf w dsel (colM q)) ([] ++ sc.1) ∧
          R q) hist)
      (Post := fun _ hist ↦ Doomed C (fun q ↦
        g.getD 0 0 = slotSum w 2 dsel (dW claim.weights) (colM q) sc.1 ∧ R q) hist)
      (fun _ hd hcond ↦ Doomed.mono hd.2 fun q (hq : g.getD 0 0 =
          slotSum w 2 dsel (dW claim.weights) (colM q) sc.1 ∧ R q) ↦ ⟨by
        have hg := hq.1
        rw [List.nil_append, wireChF_end _ _ _ _ hs h4 hρ' (by omega), hcond, hg, gD_slot], hq.2⟩)).bind'
      fun _ ↦
    (slotSpec (T := T) hst hcard (k := w) (b := 2) hw hsel (dW claim.weights) colM R hs (g.getD 0 0)
        h2 hrT).bind' fun d ↦
    (Spec.ret (⟨sc, g, d⟩ : WireChOut)).mono (fun _ hd ↦ ⟨hs, hd.1, hd.2⟩) (fun _ _ h ↦ h) le_rfl
      le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm.KG

end ScopeLvmWireSpec
end BroadPackedBundle0156

section BroadLvmKeccakCallerTape
-- New for lvm2 (WP T-V, stage S2): the tape caller (lvm2 BLUEPRINT2 §1.2 T1–T5, §2.2, §5): V_S's
-- tape and wire phases as one program of the verifier language, and their specification from the
-- chain part of `TapeRel` (T-W's `ChainTapeRel.out`) to the claims on `C_main`.


/-!
# The tape caller (S2)

V_S's phases 4–5 at stage S2 (`LvmDecideTape.dTape`, `dWire`), over `E`:

```
r ← w challenges;  v ← 25 scalars;  claim ← tapeGkr w r v;  wo ← wireChProg w sb dsel s n claim
```

* T1: `r` is a zero test of the four digest lanes against the permutation's output on the virtual
  inputs (`chainIn`); the 25 scalars are `a_l = Z̃_l(r)` (lanes `l ≥ 4` free, BLUEPRINT2 §1.5).
  The table is `tapeDelta` (`w + 2` variables, the two lane bits not sampled):
  `zeroOn_tapeDelta_iff` (it vanishes iff `TapeOut`), `tapeDelta_zeroOn` (the output claims and
  `TiedD` at `r` make its extension vanish there).
* T2: T-G's `tapeGkr` (`tapeGkrSpec`: doom of the 25 output claims to doom of the input claim).
* T3–T4: T-W's `wireChProg` (`wireChSpec`), glued by `doomed_inClaim_of_tape`.
* The claims left for the openings: the four tied lanes `D̃_l(r) = a_l` (`TiedD`), the ring claim on
  `C_main`; T5's boundary claims `D̃_l(bits(n − 1)) = h_l` are placed by V_S directly.

**`tapeSpec`**: from doom of "`D` is the permutation's output on `chainIn` at every row" (T-W's
`ChainTapeRel.out`) and `R`, to doom of the ring claim, the tied lanes' claims and `R`.
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open Lvm.KSponge Lvm.WK Finset
open scoped ENNReal

/-- What the tape caller returns: `r`, the 25 scalars, the input claim, the wiring phase's output. -/
abbrev TapeOutE : Type := List E × List E × KeccakClaim × WireChOut

/-- **The tape caller** (V_S phases 4–5 at S2, `w = logN` row variables; `sb`, `dsel` place `D`'s
block in `C_main`, T-W's `dOf`). -/
def tapeProg (w sb dsel : ℕ) (s : RecursionFast.Digest) (n : ℕ) : VerifierProgram TapeOutE :=
  VerifierProgram.sampleChallenges w >>= fun r ↦
  VerifierProgram.readScalars 25 >>= fun v ↦
  tapeGkr w r v >>= fun claim ↦
  VerifierProgram.require (1 ≤ n ∧ n ≤ 2 ^ w) >>= fun _ ↦
  wireChProg w sb dsel s n claim >>= fun wo ↦
  VerifierProgram.ret (r, v, claim, wo)

/-- `D`'s lane `l < 4` of row `x` is the permutation's output lane on the virtual input (T-W's
`ChainTapeRel.out`, BLUEPRINT2 §1.1 `TapeRel` (a)). -/
def TapeOut (w : ℕ) (s : RecursionFast.Digest) (n : ℕ) (D : ℕ → ℕ → K) : Prop :=
  ∀ x < 2 ^ w, ∀ l < 4, D x l = laneWord (keccakF1600 (chainIn s n D x)) l

/-- T1's tied claims: `D̃_l(r) = a_l` for the four digest lanes. -/
def TiedD (w : ℕ) (D : ℕ → ℕ → K) (r v : List E) : Prop :=
  ∀ l < 4, stepMle w r (fun x ↦ D x l) = v.getD l 0

/-! ## T1's zero test -/

/-- **T1's zero-test table** on `w + 2` variables: entry `x + 2^w·l` (`x < 2^w`) is, for `l < 4`,
the mismatch of `D`'s lane `l` at row `x` and lane `l` of the permutation's output on the virtual
input `chainIn s n D x`; `0` for `l ≥ 4`. The `w` samples `r` bind the row variables; the two lane
variables stay free (one zero test per lane). -/
def tapeDelta (w : ℕ) (s : RecursionFast.Digest) (n : ℕ) (D : ℕ → ℕ → K) (v : ℕ) : E :=
  if v / 2 ^ w < 4 then
    ofK (D (v % 2 ^ w) (v / 2 ^ w)) +
      ofK (laneWord (keccakF1600 (chainIn s n D (v % 2 ^ w))) (v / 2 ^ w))
  else 0

/-- **The table vanishes exactly when `TapeOut` holds.** -/
theorem zeroOn_tapeDelta_iff (w : ℕ) (s : RecursionFast.Digest) (n : ℕ) (D : ℕ → ℕ → K) :
    ZeroOn (tapeDelta w s n D) [] (w + 2) ↔ TapeOut w s n D := by
  rw [zeroOn_nil]
  have hp := Nat.two_pow_pos w
  constructor
  · intro hz x hx l hl
    have := hz (x + 2 ^ w * l) (by rw [pow_add]; nlinarith)
    have e1 : (x + 2 ^ w * l) / 2 ^ w = l := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, zero_add]
    have e2 : (x + 2 ^ w * l) % 2 ^ w = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    simp only [tapeDelta, e1, e2, hl, ite_true] at this
    exact Lvm.KG.ofK_injective (add_eq_zero_iff_E.1 this)
  · intro ho v _
    unfold tapeDelta
    split_ifs with hl
    · rw [← ho _ (Nat.mod_lt _ hp) _ hl]
      exact CharTwo.add_self_eq_zero _
    · rfl

/-- **The table's extension vanishes at `r`** when the `25` output claims of the GKR and the tied
lanes' claims hold there (`v_l` is both `Z̃_l(r)` and `D̃_l(r)`). -/
theorem tapeDelta_zeroOn {w : ℕ} (s : RecursionFast.Digest) (n : ℕ) (D : ℕ → ℕ → K)
    {r v : List E} (hr : r.length = w)
    (hout : ∀ l < 25, stepMle w r (fun x ↦ laneWord (keccakF1600 (chainIn s n D x)) l) =
      v.getD l 0)
    (htied : TiedD w D r v) : ZeroOn (tapeDelta w s n D) r (w + 2) := by
  intro t ht
  rw [hr, show w + 2 - w = 2 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)] at ht
  have ht4 : t < 4 := lt_of_lt_of_eq ht (by norm_num)
  unfold foldT
  rw [hr]
  have hp := Nat.two_pow_pos w
  have e : ∀ x ∈ range (2 ^ w), tapeDelta w s n D (x + 2 ^ w * t) =
      ofK (D x t) + ofK (laneWord (keccakF1600 (chainIn s n D x)) t) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have e1 : (x + 2 ^ w * t) / 2 ^ w = t := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx', zero_add]
    have e2 : (x + 2 ^ w * t) % 2 ^ w = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
    simp only [tapeDelta, e1, e2, ht4, ite_true]
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [e x hx]]
  have h3 := htied t ht4
  have h4 := hout t (by (clear * - ht; omega))
  simp only [stepMle] at h3 h4
  simp only [mul_add, Finset.sum_add_distrib, h3, h4]
  exact CharTwo.add_self_eq_zero _

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ}

/-- The postcondition of the tape caller. -/
def TapePost (w h sb dsel : ℕ) (colM : β → ℕ → K) (R : β → Prop) (out : TapeOutE)
    (hist : List Ev) : Prop :=
  out.1.length = w ∧ out.2.1.length = 25 ∧ out.2.2.2.sc.1.length = w ∧
    out.2.2.2.d.sl.1.length = 2 ∧
    Doomed C (fun q ↦ RingColTrue h (colM q) out.2.2.2.d.ring ∧
      TiedD w (dOf w dsel (colM q)) out.1 out.2.1 ∧ R q) hist

/-- **The tape caller** (V_S phases 4–5 at S2, `w = P + 5` row variables), round by round: from
doom of "`D` is the permutation's output on the virtual chain inputs at every row (`TapeOut`), and
`R`" to doom of "the ring claim on `C_main`, the tied lanes' claims `D̃_l(r) = v_l`, and `R`".
Groups: the `w` zero-test samples at `L₀/|E|` each (the lead), the GKR's (largest `L₀·46/|E|`),
A1's range of `n` checked by a `require` (no transcript change, so no hypothesis on `n`), the
wiring and slot rounds' `L₀·2/|E|`, ring switching's six at `L₀/|E|` with the follower's
lead `T`. -/
noncomputable def tapeSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {P sb dsel h : ℕ}
    (hw : P + 5 + 2 + sb = h + 6) (hsel : dsel < 2 ^ sb) (s : RecursionFast.Digest) {n : ℕ}
    (colM : β → ℕ → K) (R : β → Prop) {εmax T : ℝ≥0∞}
    (h46 : (L₀ : ℝ≥0∞) * errE 46 ≤ εmax)
    (hrT : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + T ≤ εmax) :
    Spec (tapeProg (P + 5) sb dsel s n)
      (Doomed C (fun q ↦ TapeOut (P + 5) s n (dOf (P + 5) dsel (colM q)) ∧ R q))
      (TapePost (C := C) (P + 5) h sb dsel colM R) εmax
      (((P + 5 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) T :=
  have h5 : (L₀ : ℝ≥0∞) * errE 5 ≤ εmax := le_trans (by gcongr; exact errE_mono (by norm_num)) h46
  have h2 : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax := by
    rw [add_zero]; exact le_trans (by gcongr; exact errE_mono (by norm_num)) h46
  ((zeroSpec (T := 0) hst hcard (fun q ↦ tapeDelta (P + 5) s n (dOf (P + 5) dsel (colM q))) R
      (n := P + 5 + 2) (m := P + 5) (by omega)).mono
    (fun hist (hd : Doomed C (fun q ↦ TapeOut (P + 5) s n (dOf (P + 5) dsel (colM q)) ∧ R q)
        hist) ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦ ⟨(zeroOn_tapeDelta_iff _ s n _).1 hz, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr : r.length = P + 5 then
    ((doomReadN (T := (L₀ : ℝ≥0∞) * errE 5) hst
        (fun q ↦ ZeroOn (tapeDelta (P + 5) s n (dOf (P + 5) dsel (colM q))) r (P + 5 + 2) ∧ R q)
        h5 24).mono
      (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun v ↦
    if hv : v.length = 25 then
      ((tapeGkrSpec (T := 0) hst hcard
          (fun q ↦ TiedD (P + 5) (dOf (P + 5) dsel (colM q)) r v ∧ R q)
          (fun q ↦ chainIn s n (dOf (P + 5) dsel (colM q))) P hr hv h46 h2).mono
        (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout, htied, hR⟩ ↦
          ⟨tapeDelta_zeroOn s n _ hr hout htied, hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun claim ↦
      if hc : claim.point.length + 4 = P + 5 then
        (Spec.require (T := 0) (c := 1 ≤ n ∧ n ≤ 2 ^ (P + 5))
          (Post := fun _ hist ↦ (1 ≤ n ∧ n ≤ 2 ^ (P + 5)) ∧ (ClaimShape P claim ∧
            Doomed C (fun q ↦ ClaimTrue (tapeStates P (chainIn s n (dOf (P + 5) dsel (colM q))) 24) P
              claim ∧ (TiedD (P + 5) (dOf (P + 5) dsel (colM q)) r v ∧ R q)) hist))
          (fun _ hp hcond ↦ ⟨hcond, hp⟩)).bind' fun _ ↦
        if hb : 1 ≤ n ∧ n ≤ 2 ^ (P + 5) then
          ((wireChSpec (T := T) hst hcard hw hsel s hb.1 hb.2 claim hc colM
              (fun q ↦ TiedD (P + 5) (dOf (P + 5) dsel (colM q)) r v ∧ R q) h2 hrT).mono
            (fun _ hd ↦ doomed_inClaim_of_tape _ claim _ hd.2.2)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun wo ↦
          (Spec.ret (r, v, claim, wo)).mono (fun _ hd ↦ ⟨hr, hv, hd.1, hd.2.1, hd.2.2⟩)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
        else Spec.dead.mono (fun _ hd ↦ hb hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ (hd : ClaimShape P claim ∧ _) ↦ hc (by
          obtain ⟨-, h1, -⟩ := hd.1; omega)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hv hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm.KG
end BroadLvmKeccakCallerTape
