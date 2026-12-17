-- New for RF7 (hunt 29): a second sumcheck riding the rounds of a first one. The generic side: what the riders
-- hand on (`RideOut`), the typed phase as the sponge specs see it (`Rider`), closure of the round families under
-- sums, constants and shifts, the joining draw, equality rounds with a side predicate that moves with the
-- challenges, and the rider's own families.
import Lvm6KPack
import LvmE2VZero
import Lvm6TySpecP

/-!
# Riding sumchecks

A sumcheck round message is linear in the claim, so two sumchecks that bind their variables to the same challenges
can send the sum of their round polynomials. This module has no sponge and no typed content.

* `RideOut`: what the riders hand to the typed end (`x*`, `γ`, `r_y`, the wiring's end value).
* `Rider β`: a zero test on 21 bits and a wiring sum on 21 bits, per candidate.
* Families: `EqFamilyF.add`, `.const_mul`, `.const`, `.add_const`, `.take`, `.addMul`; `PlainFamilyF.add`,
  `.const_mul`, `.mono`, `.le`, `.shift`, `.addMul`.
* Draws: `joinSpec` (a rider joins with a fresh scalar), `batch3Spec` (`γ`), `zeroMoreSpec` (more zero-test
  coordinates after `acc`), `zeroOn_dyn_escape`.
* `packGNSpecDyn`: the normalized equality rounds with a side predicate that moves with the challenges.
* The rider's families: `Rider.zEq` (equality mode at `τ`), `Rider.zPl` (the last five zero-test rounds as plain
  rounds with the weight multiplied in), `Rider.wPl` (the wiring), their starts, bridges and ends.
-/

set_option autoImplicit false

namespace Lvm6.Ride

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm.E2T Lvm6.KPack
open Lvm6.Ty (wBatchE zfinE gamma_escapeE)
open Polynomial Finset
open scoped ENNReal

/-- **What the riders hand to the typed end**: the zerocheck's point `x* = r_x ‖ t_x` (21 coordinates), the wiring's
batching challenge `γ`, the wiring's point `r_y` (21 coordinates) and the wiring's end value. -/
structure RideOut where
  /-- `x* = r_x ‖ t_x` (21 coordinates). -/
  xpt : List E2
  /-- The wiring's batching challenge. -/
  γ : E2
  /-- `r_y` (21 coordinates). -/
  ry : List E2
  /-- The wiring's end value. -/
  wfin : E2

/-- **The typed side as the sponge specs see it**, per candidate `q : β`: a zero-test table on 21 bits with its
summand and three column values, and a wiring summand on 21 bits that starts at the batch of the three values. -/
structure Rider (β : Type) where
  /-- The zero-test table on 21 bits. -/
  δ : β → ℕ → E2
  /-- The zero test's summand: quadratic in each coordinate. -/
  G : β → List E2 → E2
  /-- The three column values at a point. -/
  vals : β → List E2 → List E2
  /-- The wiring summand `W q γ x* pt`: quadratic in each coordinate of `pt`. -/
  W : β → E2 → List E2 → List E2 → E2
  hG : ∀ q pre post, PolyLEF 2 fun x ↦ G q (pre ++ x :: post)
  cube : ∀ q τ, τ.length = 21 → eqCubeSumF τ 21 (G q) [] = foldTF (δ q) τ 0
  fin : ∀ q pt, pt.length = 21 → G q pt = zfinE (vals q pt)
  vlen : ∀ q pt, (vals q pt).length = 3
  hW : ∀ q γ xs pre post, PolyLEF 2 fun x ↦ W q γ xs (pre ++ x :: post)
  wnil : ∀ q γ xs, xs.length = 21 → tCubeSumF 21 (W q γ xs) [] = wBatchE γ (vals q xs)


/-! ## Closure of the round families -/

section Families

variable {F : Type} [Field F] {β : Type} {Fm Gm : β → List F → F} {r : List F} {d d' N N' : ℕ}

/-- The sum of two equality families at one point. -/
theorem _root_.Lvm.E2V.EqFamilyF.add (hF : EqFamilyF Fm r d) (hG : EqFamilyF Gm r d) :
    EqFamilyF (fun q acc ↦ Fm q acc + Gm q acc) r d := fun q acc h ↦
  ⟨(hF q acc h).1.add (hG q acc h).1, by
    show Fm q acc + Gm q acc = _
    rw [(hF q acc h).2, (hG q acc h).2]; ring⟩

/-- A constant multiple of an equality family. -/
theorem _root_.Lvm.E2V.EqFamilyF.const_mul (hF : EqFamilyF Fm r d) (a : F) :
    EqFamilyF (fun q acc ↦ a * Fm q acc) r d := fun q acc h ↦
  ⟨(hF q acc h).1.const_mul a, by
    show a * Fm q acc = _
    rw [(hF q acc h).2]; ring⟩

/-- A value that does not depend on the challenges is an equality family at every point (characteristic two:
`(1 + r)·K + r·K = K`). -/
theorem _root_.Lvm.E2V.EqFamilyF.const [CharP F 2] (K : β → F) (r : List F) (d : ℕ) :
    EqFamilyF (fun q _ ↦ K q) r d := fun q acc h ↦
  ⟨PolyLEF.const d (K q), by
    show K q = (1 + r[acc.length]) * K q + r[acc.length] * K q
    rw [add_mul, one_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩

/-- An equality family with a waiting value carried along. -/
theorem _root_.Lvm.E2V.EqFamilyF.add_const [CharP F 2] (hF : EqFamilyF Fm r d) (K : β → F) :
    EqFamilyF (fun q acc ↦ Fm q acc + K q) r d :=
  hF.add (EqFamilyF.const K r d)

/-- An equality family at `r ++ s` is one at `r` (its first `|r|` rounds). -/
theorem _root_.Lvm.E2V.EqFamilyF.take {s : List F} (hF : EqFamilyF Fm (r ++ s) d) : EqFamilyF Fm r d :=
  fun q acc h ↦ by
    have h' : acc.length < (r ++ s).length := by rw [List.length_append]; omega
    have := hF q acc h'
    rwa [List.getElem_append_left h] at this

/-- **A rider on equality rounds**: `Fm + a·Gm` at the host's point, the rider of at most the host's degree. -/
theorem _root_.Lvm.E2V.EqFamilyF.addMul (hF : EqFamilyF Fm r d) (hG : EqFamilyF Gm r d') (hd : d' ≤ d) (a : F) :
    EqFamilyF (fun q acc ↦ Fm q acc + a * Gm q acc) r d :=
  hF.add ((Lvm6.KPack.EqFamilyF.mono hG hd).const_mul a)

/-- The sum of two plain families. -/
theorem _root_.Lvm.E2V.PlainFamilyF.add (hF : PlainFamilyF Fm d N) (hG : PlainFamilyF Gm d N) :
    PlainFamilyF (fun q acc ↦ Fm q acc + Gm q acc) d N := fun q acc h ↦
  ⟨(hF q acc h).1.add (hG q acc h).1, by
    show Fm q acc + Gm q acc = _
    rw [(hF q acc h).2, (hG q acc h).2]; ring⟩

/-- A constant multiple of a plain family. -/
theorem _root_.Lvm.E2V.PlainFamilyF.const_mul (hF : PlainFamilyF Fm d N) (a : F) :
    PlainFamilyF (fun q acc ↦ a * Fm q acc) d N := fun q acc h ↦
  ⟨(hF q acc h).1.const_mul a, by
    show a * Fm q acc = _
    rw [(hF q acc h).2]; ring⟩

/-- A larger degree bound keeps a plain family. -/
theorem _root_.Lvm.E2V.PlainFamilyF.mono (hF : PlainFamilyF Fm d N) (hd : d ≤ d') : PlainFamilyF Fm d' N :=
  fun q acc h ↦ ⟨(hF q acc h).1.mono hd, (hF q acc h).2⟩

/-- Fewer rounds keep a plain family. -/
theorem _root_.Lvm.E2V.PlainFamilyF.le (hF : PlainFamilyF Fm d N) (hN : N' ≤ N) : PlainFamilyF Fm d N' :=
  fun q acc h ↦ hF q acc (lt_of_lt_of_le h hN)

/-- **A plain family after the challenges `pre`** (a rider that has already run `|pre|` rounds elsewhere). -/
theorem _root_.Lvm.E2V.PlainFamilyF.shift (hF : PlainFamilyF Fm d N) (pre : List F) :
    PlainFamilyF (fun q acc ↦ Fm q (pre ++ acc)) d (N - pre.length) := fun q acc h ↦ by
  have h' : (pre ++ acc).length < N := by rw [List.length_append]; omega
  obtain ⟨h1, h2⟩ := hF q (pre ++ acc) h'
  refine ⟨h1.congr fun x ↦ by rw [List.append_assoc], ?_⟩
  show Fm q (pre ++ acc) = Fm q (pre ++ (acc ++ [0])) + Fm q (pre ++ (acc ++ [1]))
  rw [h2, List.append_assoc, List.append_assoc]

/-- **A rider on plain rounds**: `Fm + a·Gm`, the rider of at most the host's degree and with at least the host's
rounds left. -/
theorem _root_.Lvm.E2V.PlainFamilyF.addMul (hF : PlainFamilyF Fm d N) (hG : PlainFamilyF Gm d' N') (hd : d' ≤ d)
    (hN : N ≤ N') (a : F) : PlainFamilyF (fun q acc ↦ Fm q acc + a * Gm q acc) d N :=
  hF.add (((hG.mono hd).le hN).const_mul a)

/-! ## Equality weights as a product -/

private theorem foldl_mul_one' : ∀ (l : List F) (c : F), l.foldl (· * ·) c = c * l.foldl (· * ·) 1 := by
  intro l
  induction l with
  | nil => simp
  | cons d l ih => intro c; rw [List.foldl_cons, List.foldl_cons, ih, ih (1 * d)]; ring

private theorem eqEvalF_cons' (a b : F) (x y : List F) :
    eqEvalF (a :: x) (b :: y) = (1 + a + b) * eqEvalF x y := by
  unfold eqEvalF
  rw [List.zipWith_cons_cons, List.foldl_cons, one_mul]
  exact foldl_mul_one' _ _

private theorem eqEvalF_nil_left (y : List F) : eqEvalF ([] : List F) y = 1 := by
  simp [eqEvalF]

private theorem eqEvalF_nil_right (x : List F) : eqEvalF x ([] : List F) = 1 := by
  simp [eqEvalF]

/-- `eq_eval(τ, ·)` is affine in each coordinate. -/
theorem polyLEF_eqEvalF : ∀ (τ pre post : List F), PolyLEF 1 fun x ↦ eqEvalF τ (pre ++ x :: post)
  | [], pre, post => (PolyLEF.const 1 (1 : F)).congr fun x ↦ (eqEvalF_nil_left _).symm
  | t :: ts, [], post =>
    (PolyLEF.const_mul (PolyLEF.affine (1 + t) 1) (eqEvalF ts post)).congr fun x ↦ by
      rw [List.nil_append, eqEvalF_cons']; ring
  | t :: ts, p :: ps, post =>
    (PolyLEF.const_mul (polyLEF_eqEvalF ts ps post) (1 + t + p)).congr fun x ↦ by
      rw [List.cons_append, eqEvalF_cons']

/-- **`eq_eval` at a cube point** is the equality weight of its index. -/
theorem eqEvalF_bitsF [CharP F 2] : ∀ (u : List F) (y : ℕ), eqEvalF u (bitsF y u.length) = eqAtF u y
  | [], _ => by rw [eqEvalF_nil_left, eqAtF_nil]
  | r :: rs, y => by
    rw [List.length_cons, bitsF, eqEvalF_cons', eqEvalF_bitsF rs, eqAtF_succ]
    congr 1
    split_ifs
    · rw [add_assoc, add_comm r 1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · rw [add_zero]

/-! ### `noslot-a1`: equality rounds sent as plain rounds -/

/-- `eq_eval(τ, [])` is one. -/
theorem eqEvalF_nil_right' (x : List F) : eqEvalF x ([] : List F) = 1 := eqEvalF_nil_right x

/-- An equality family at `r` is one at every prefix of `r`. -/
theorem _root_.Lvm.E2V.EqFamilyF.takeN (hF : EqFamilyF Fm r d) (k : ℕ) : EqFamilyF Fm (r.take k) d :=
  fun q acc h ↦ by
    have h' : acc.length < r.length := by rw [List.length_take] at h; omega
    have := hF q acc h'
    simpa [List.getElem_take] using this

/-- `eq_eval(r, acc ‖ x)` grows by the factor of the next coordinate. -/
theorem eqEvalF_snoc : ∀ (r acc : List F) (x : F), acc.length < r.length →
    eqEvalF r (acc ++ [x]) = eqEvalF r acc * (1 + r.getD acc.length 0 + x)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | t :: ts, [], x, _ => by
    rw [List.nil_append, eqEvalF_cons', eqEvalF_nil_right, eqEvalF_nil_right]
    simp
  | t :: ts, a :: as, x, h => by
    have h' : as.length < ts.length := by simp only [List.length_cons] at h; omega
    rw [List.cons_append, eqEvalF_cons', eqEvalF_cons', eqEvalF_snoc ts as x h', List.length_cons,
      List.getD_cons_succ, mul_assoc]

/-- **An equality family after the challenges `pre`** is one at the rest of its point. -/
theorem _root_.Lvm.E2V.EqFamilyF.drop (hF : EqFamilyF Fm r d) (pre : List F) :
    EqFamilyF (fun q acc ↦ Fm q (pre ++ acc)) (r.drop pre.length) d := fun q acc h ↦ by
  have hl : (pre ++ acc).length < r.length := by
    rw [List.length_drop] at h; rw [List.length_append]; omega
  obtain ⟨h1, h2⟩ := hF q (pre ++ acc) hl
  have hidx : r[(pre ++ acc).length] = (r.drop pre.length)[acc.length] := by
    simp [List.getElem_drop, List.length_append]
  refine ⟨h1.congr fun x ↦ by rw [List.append_assoc], ?_⟩
  show Fm q (pre ++ acc) = (1 + (r.drop pre.length)[acc.length]) * Fm q (pre ++ (acc ++ [0])) +
    (r.drop pre.length)[acc.length] * Fm q (pre ++ (acc ++ [1]))
  rw [h2, ← List.append_assoc, ← List.append_assoc, hidx]

/-- **An equality family as plain rounds**: with the equality weight of the bound coordinates multiplied in,
`eq_eval(r, acc)·Fm(acc)` is a plain family of one degree more (characteristic two: `(1 + r + 1) = r`). -/
theorem _root_.Lvm.E2V.EqFamilyF.toPlain [CharP F 2] (hF : EqFamilyF Fm r d) :
    PlainFamilyF (fun q acc ↦ eqEvalF r acc * Fm q acc) (d + 1) r.length := fun q acc h ↦ by
  obtain ⟨h1, h2⟩ := hF q acc h
  have hr : r.getD acc.length 0 = r[acc.length] := by simp [List.getD_eq_getElem?_getD, h]
  refine ⟨?_, ?_⟩
  · have hm := PolyLEF.mul (PolyLEF.affine (eqEvalF r acc * (1 + r.getD acc.length 0)) (eqEvalF r acc)) h1
    rw [show d + 1 = 1 + d from Nat.add_comm d 1]
    exact hm.congr fun x ↦ by dsimp only; rw [eqEvalF_snoc r acc x h]; ring
  · show eqEvalF r acc * Fm q acc = eqEvalF r (acc ++ [0]) * Fm q (acc ++ [0]) +
      eqEvalF r (acc ++ [1]) * Fm q (acc ++ [1])
    have h1 : (1 : F) + r[acc.length] + 1 = r[acc.length] := by
      rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    rw [eqEvalF_snoc r acc 0 h, eqEvalF_snoc r acc 1 h, h2, hr, add_zero, h1]
    ring

end Families

/-- In characteristic two a part split off a sum is put back by adding it again: from `c = a + b`, `a = c + b`. -/
theorem split_add {a b c : E2} (h : c = a + b) : a = c + b := by
  rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-! ## Escapes -/

/-- **The joining draw's escape**: a pair of claims of which one is false stays false under a fresh scalar except
at one value. -/
theorem join_escape {g : ℕ} (hg : g ≤ 64) {β : Type} (a b : E2) (Fa Fb : β → E2) (R : β → Prop) (q : β)
    (hq : ¬ (a = Fa q ∧ b = Fb q ∧ R q)) :
    avgE (fun c ↦ indE (powOK g c ∧ (a + e2OfE c * b = Fa q + e2OfE c * Fb q ∧ R q))) ≤ errG g 1 := by
  by_cases hR : R q
  · have hne : (C a + C b * X : E2[X]) ≠ C (Fa q) + C (Fb q) * X := by
      intro h
      have h0 : a = Fa q := by simpa using congrArg (eval 0) h
      have h1 : a + b = Fa q + Fb q := by simpa using congrArg (eval 1) h
      refine hq ⟨h0, ?_, hR⟩
      rw [h0] at h1
      exact add_left_cancel h1
    have hdeg : ∀ u v : E2, (C u + C v * X : E2[X]).natDegree ≤ 1 := fun u v ↦
      natDegree_add_le_of_degree_le ((natDegree_C _).trans_le (by norm_num))
        ((natDegree_C_mul_le _ _).trans (by simp))
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
      (sampleG_escape hg hne (hdeg _ _) (hdeg _ _))
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [mul_comm b, mul_comm (Fb q)]
    exact hc.2.1
  · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)

/-- **The zero test as a side predicate that moves with the challenges** (the instance of `packGNSpecDyn`'s
`hRz`): a nonzero part-way extension becomes zero at an accepted challenge with probability at most `errG g d`,
for every `d ≥ 1`. -/
theorem zeroOn_dyn_escape {g : ℕ} (hg : g ≤ 64) {β : Type} (δ : β → ℕ → E2) (n : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (acc : List E2) (q : β) (hacc : acc.length < n) (hne : ¬ ZeroOnF (δ q) acc n) :
    avgE (fun c ↦ indE (powOK g c ∧ ZeroOnF (δ q) (acc ++ [e2OfE c]) n)) ≤ errG g d :=
  (zeroOnG_escape hg (δ q) hacc hne).trans (Lvm6.Ty.errG_mono_cE g hd)

/-- The escape of a normalized equality round whose side predicate `Rz` moves with the challenges: a dead
candidate fails the message, or `Rz`, or `R`; each escapes within `errG g d`. -/
theorem dyn_escape {g : ℕ} (hg : g ≤ 64) {β : Type} {Fm : β → List E2 → E2} {r : List E2} {d : ℕ}
    (hF : EqFamilyF Fm r d) (R : β → Prop) (Rz : List E2 → β → Prop)
    (hRz : ∀ acc q, acc.length < r.length → ¬ Rz acc q →
      avgE (fun c ↦ indE (powOK g c ∧ Rz (acc ++ [e2OfE c]) q)) ≤ errG g d)
    {acc msg : List E2} (hacc : acc.length < r.length) (hd : msg.length - 1 ≤ d) (q : β)
    (hq : ¬ ((∀ x, polyEvalF msg x = Fm q (acc ++ [x])) ∧ Rz acc q ∧ R q)) :
    avgE (fun c ↦ indE (powOK g c ∧ (polyEvalF msg (e2OfE c) = Fm q (acc ++ [e2OfE c]) ∧
      Rz (acc ++ [e2OfE c]) q ∧ R q))) ≤ errG g d := by
  by_cases hz : Rz acc q
  · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.1, hc.2.2.2⟩).trans
      (eqfG_escape hg hF R hacc hd q fun h ↦ hq ⟨h.1, hz, h.2⟩)
  · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.2.1⟩).trans (hRz acc q hacc hz)

/-! ## Draws -/

section Doom

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **A rider joins** with a fresh scalar `ρ` (`e2Sample g`): from doom of "`a` and `b` are both true" to doom of
"`a + ρ·b` is the combined true value". Lead `0`; the group is `L₀ · errG g 1 + T ≤ εmax`. -/
noncomputable def joinSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g : ℕ} (hg : g ≤ 64)
    (a b : E2) (Fa Fb : β → E2) (R : β → Prop) (he : (L₀ : ℝ≥0∞) * errG g 1 + T ≤ εmax) :
    Spec (e2Sample g) (Doomed C (fun q ↦ a = Fa q ∧ b = Fb q ∧ R q))
      (fun ρ h ↦ Doomed C (fun q ↦ a + ρ * b = Fa q + ρ * Fb q ∧ R q) h) εmax 0 T :=
  doomE2SampleSpec hst hcard (fun q ↦ a = Fa q ∧ b = Fb q ∧ R q)
    (fun ρ q ↦ a + ρ * b = Fa q + ρ * Fb q ∧ R q) (errG g 1)
    (fun q hq ↦ join_escape hg a b Fa Fb R q hq) he

/-- **The wiring's batching draw `γ`** on three sent values `v` against the candidate's `Vq q`: from doom of
"`v` is true" to doom of "the batch of `v` is the batch of the true values". Lead `0`; group `L₀ · errG g 2 + T`. -/
noncomputable def batch3Spec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g : ℕ} (hg : g ≤ 64)
    (v : List E2) (hv : v.length = 3) (Vq : β → List E2) (hV : ∀ q, (Vq q).length = 3) (R : β → Prop)
    (he : (L₀ : ℝ≥0∞) * errG g 2 + T ≤ εmax) :
    Spec (e2Sample g) (Doomed C (fun q ↦ v = Vq q ∧ R q))
      (fun γ h ↦ Doomed C (fun q ↦ wBatchE γ v = wBatchE γ (Vq q) ∧ R q) h) εmax 0 T :=
  doomE2SampleSpec hst hcard (fun q ↦ v = Vq q ∧ R q)
    (fun γ q ↦ wBatchE γ v = wBatchE γ (Vq q) ∧ R q) (errG g 2)
    (fun q hq ↦ by
      by_cases hR : R q
      · exact (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, h.2.1⟩).trans
          (gamma_escapeE hg hv (hV q) fun h ↦ hq ⟨h, hR⟩)
      · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
          ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) he

/-- **`m + 1` more zero-test coordinates after `acc`** (`zeroSpecE2` from a part-way point): from doom of
`ZeroOnF δ acc n ∧ R` to doom of `ZeroOnF δ (acc ++ pt) n ∧ R`. Lead `0`; each group `L₀ · errG g 1 + T ≤ εmax`. -/
noncomputable def zeroMoreSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g : ℕ} (hg : g ≤ 64)
    (δ : β → ℕ → E2) (R : β → Prop) {n m : ℕ} (acc : List E2) (hm : acc.length + m + 1 ≤ n)
    (he : (L₀ : ℝ≥0∞) * errG g 1 + T ≤ εmax) :
    Spec (e2Samples g (m + 1)) (Doomed C (fun q ↦ ZeroOnF (δ q) acc n ∧ R q))
      (fun pt hist ↦ pt.length = m + 1 ∧ Doomed C (fun q ↦ ZeroOnF (δ q) (acc ++ pt) n ∧ R q) hist)
      εmax 0 T :=
  (coordGSpec hst hcard (ZeroAliveF δ R n) (errG g 1)
      (fun acc q hq ↦ zeroAliveG_escape hg δ R n acc q hq) he m acc).mono
    (fun _ hd ↦ Doomed.mono hd fun _ ⟨_, hz, hR⟩ ↦ ⟨hz, hR⟩)
    (fun pt _ ⟨hl, hd⟩ ↦ ⟨hl, Doomed.mono hd fun _ ⟨hz, hR⟩ ↦
      ⟨by rw [List.length_append, hl]; omega, hz, hR⟩⟩)
    le_rfl le_rfl le_rfl

/-- **The normalized equality rounds with a moving side predicate** (`packGNSpec` with `Rz acc q` beside `R q`):
at the point `r` with `rs = r.drop acc.length` left, from doom of `value = Fm q acc ∧ Rz acc q ∧ R q` to doom of
`value' = Fm q (acc ++ point) ∧ Rz (acc ++ point) q ∧ R q`. A candidate that fails `Rz` must escape `Rz` at the
round's challenge (`hRz`), within the round's own unit `errG g d`: the budget is `packGNSpec`'s. Lead `T`. -/
noncomputable def packGNSpecDyn (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (Rz : List E2 → β → Prop) {Fm : β → List E2 → E2} {r : List E2} {d : ℕ} (hF : EqFamilyF Fm r d)
    (hd : 2 ≤ d) {g : ℕ} (hg : g ≤ 64)
    (hRz : ∀ acc q, acc.length < r.length → ¬ Rz acc q →
      avgE (fun c ↦ indE (powOK g c ∧ Rz (acc ++ [e2OfE c]) q)) ≤ errG g d)
    (he : (L₀ : ℝ≥0∞) * errG g d + T ≤ εmax) :
    (rs acc : List E2) → (value : E2) → rs = r.drop acc.length →
      Spec (packRoundsN g rs value)
        (Doomed C (fun q ↦ value = Fm q acc ∧ Rz acc q ∧ R q))
        (fun res h ↦ res.2.length = rs.length ∧
          Doomed C (fun q ↦ res.1 = Fm q (acc ++ res.2) ∧ Rz (acc ++ res.2) q ∧ R q) h) εmax T T
  | [], acc, value, _ =>
    (Spec.ret (Post := fun (res : E2 × List E2) h ↦ res.2.length = 0 ∧
        Doomed C (fun q ↦ res.1 = Fm q (acc ++ res.2) ∧ Rz (acc ++ res.2) q ∧ R q) h) (value, [])).mono
      (fun _ h ↦ ⟨rfl, by simpa using h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | rk :: rs, acc, value, hrs => by
    have hlt : acc.length < r.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hrs
      exact List.cons_ne_nil _ _ hrs
    have hrk : r[acc.length] = rk := by
      have := congrArg List.head? hrs
      rw [List.head?_drop, List.getElem?_eq_getElem hlt] at this
      simpa using this.symm
    refine ((roundSpecE2 (T := 0) hst _ zero_le 3 (by norm_num) value (some rk)).mono
      (fun _ h ↦ h) (fun msg h (hm : msg.length = 3 ∧ _ ∧ _) ↦ hm) le_rfl zero_le
      le_rfl).bind' fun msg ↦ ?_
    by_cases hm : msg.length = 3
    · refine ((doomE2SampleSpec (εmax := εmax) (T := T) hst hcard
        (fun q ↦ (∀ x, polyEvalF msg x = Fm q (acc ++ [x])) ∧ Rz acc q ∧ R q)
        (fun y q ↦ polyEvalF msg y = Fm q (acc ++ [y]) ∧ Rz (acc ++ [y]) q ∧ R q) (errG g d)
        (fun q hq ↦ dyn_escape hg hF R Rz hRz hlt (by omega) q hq) he).mono
          (fun h (hh : msg.length = 3 ∧
              RoundSplitF (some rk) value (polyEvalF msg 0) (polyEvalF msg 1) ∧
              Doomed C (fun q ↦ value = Fm q acc ∧ Rz acc q ∧ R q) h) ↦
            Doomed.mono hh.2.2 fun q ⟨hall, hz, hR⟩ ↦ ⟨by
              have hs := hh.2.1
              rw [RoundSplitF, hall, hall, ← hrk] at hs
              rw [← hs, (hF q acc hlt).2], hz, hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
      refine (packGNSpecDyn hst hcard R Rz hF hd hg hRz he rs (acc ++ [c]) (polyEvalF msg c) ?_).bind'
        fun res ↦ ?_
      · rw [List.length_append, List.length_singleton, ← List.drop_drop, ← hrs]
        rfl
      · exact (Spec.ret (res.1, c :: res.2)).mono
          (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h ↦ hm h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Doom

/-! ## The rider's families -/

namespace Rider

variable {β : Type} (Rd : Rider β)

/-- **The zero test's equality family** at `τ` (21 coordinates): `Σ_u eq(τ_{≥|acc|}, u)·G (acc ++ bits u)`. -/
def zEq (τ : List E2) (q : β) (acc : List E2) : E2 := eqCubeSumF τ 21 (Rd.G q) acc

theorem zEq_eqFamily (τ : List E2) (hτ : τ.length = 21) : EqFamilyF (fun q acc ↦ Rd.zEq τ q acc) τ 2 :=
  eqCubeSumF_eqFamily τ 21 2 hτ Rd.G Rd.hG

/-- The zero test's first `|p|` rounds are an equality family at `p` (the host's point). -/
theorem zEq_eqFamily_take (p τ' : List E2) (hτ : (p ++ τ').length = 21) :
    EqFamilyF (fun q acc ↦ Rd.zEq (p ++ τ') q acc) p 2 :=
  (Rd.zEq_eqFamily (p ++ τ') hτ).take

/-- **The zero test's start**: its claim is `0` exactly when the table's extension vanishes at `τ`. -/
theorem zEq_nil_iff (τ : List E2) (hτ : τ.length = 21) (q : β) :
    Rd.zEq τ q [] = 0 ↔ ZeroOnF (Rd.δ q) τ 21 := by
  show eqCubeSumF τ 21 (Rd.G q) [] = 0 ↔ _
  rw [Rd.cube q τ hτ]
  unfold ZeroOnF
  rw [hτ, Nat.sub_self, pow_zero]
  constructor
  · intro h v hv
    obtain rfl : v = 0 := by omega
    exact h
  · intro h
    exact h 0 (by norm_num)

theorem zEq_nil_of_zeroOn {τ : List E2} (hτ : τ.length = 21) {q : β} (h : ZeroOnF (Rd.δ q) τ 21) :
    Rd.zEq τ q [] = 0 := (Rd.zEq_nil_iff τ hτ q).2 h

/-- **The zero test's last five rounds as plain rounds**, after the 16 challenges `x16`, with the weights
`eq_eval(τ', ·)` multiplied in: `Σ_u eq_eval(τ', acc ++ bits u)·G (x16 ++ acc ++ bits u)`. -/
def zPl (τ' x16 : List E2) (q : β) (acc : List E2) : E2 :=
  tCubeSumF 5 (fun pt ↦ eqEvalF τ' pt * Rd.G q (x16 ++ pt)) acc

theorem zPl_plainFamily (τ' x16 : List E2) (_hτ' : τ'.length = 5) :
    PlainFamilyF (fun q acc ↦ Rd.zPl τ' x16 q acc) 3 5 :=
  tCubeSumF_plainFamily 5 3 (fun q pt ↦ eqEvalF τ' pt * Rd.G q (x16 ++ pt)) fun q pre post ↦
    ((polyLEF_eqEvalF τ' pre post).mul ((Rd.hG q (x16 ++ pre) post).congr fun x ↦ by
      rw [List.append_assoc])).mono (by norm_num)

/-- **The bridge**: after 16 equality rounds at `p`, the zero test's claim is the start of its plain form. -/
theorem zEq_bridge (p τ' x16 : List E2) (hp : p.length = 16) (hτ' : τ'.length = 5) (hx : x16.length = 16)
    (q : β) : Rd.zEq (p ++ τ') q x16 = Rd.zPl τ' x16 q [] := by
  show eqCubeSumF (p ++ τ') 21 (Rd.G q) x16 = tCubeSumF 5 (fun pt ↦ eqEvalF τ' pt * Rd.G q (x16 ++ pt)) []
  unfold eqCubeSumF tCubeSumF
  have e1 : 21 - x16.length = 5 := by omega
  have e2 : (5 : ℕ) - ([] : List E2).length = 5 := rfl
  have e3 : List.drop x16.length (p ++ τ') = τ' := by rw [hx, ← hp, List.drop_left]
  rw [e1, e2, e3]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  show eqAtF τ' u * Rd.G q (x16 ++ bitsF u 5) = eqEvalF τ' ([] ++ bitsF u 5) * Rd.G q (x16 ++ ([] ++ bitsF u 5))
  rw [List.nil_append, ← eqEvalF_bitsF τ' u, hτ']

/-- **The zero test's end**: the weight of the last five challenges times `A·B + C` of the three values. -/
theorem zPl_full (τ' x16 x5 : List E2) (_hτ' : τ'.length = 5) (hx : x16.length = 16) (hx5 : x5.length = 5)
    (q : β) : Rd.zPl τ' x16 q x5 = eqEvalF τ' x5 * zfinE (Rd.vals q (x16 ++ x5)) := by
  show tCubeSumF 5 (fun pt ↦ eqEvalF τ' pt * Rd.G q (x16 ++ pt)) x5 = _
  rw [tCubeSumF_full 5 _ hx5, Rd.fin q _ (by rw [List.length_append, hx, hx5])]

/-- **The wiring's plain family** at `(γ, x*)`: `Σ_u W q γ x* (acc ++ bits u)`. -/
def wPl (γ : E2) (xs : List E2) (q : β) (acc : List E2) : E2 := tCubeSumF 21 (Rd.W q γ xs) acc

theorem wPl_plainFamily (γ : E2) (xs : List E2) : PlainFamilyF (fun q acc ↦ Rd.wPl γ xs q acc) 2 21 :=
  tCubeSumF_plainFamily 21 2 (fun q ↦ Rd.W q γ xs) fun q pre post ↦ Rd.hW q γ xs pre post

/-- The wiring after the challenges `pre` (it has run `|pre|` rounds on earlier hosts). -/
theorem wPl_shift (γ : E2) (xs pre : List E2) :
    PlainFamilyF (fun q acc ↦ Rd.wPl γ xs q (pre ++ acc)) 2 (21 - pre.length) :=
  (Rd.wPl_plainFamily γ xs).shift pre

/-- **The wiring's start**: the batch of the three values. -/
theorem wPl_nil (γ : E2) (xs : List E2) (hxs : xs.length = 21) (q : β) :
    Rd.wPl γ xs q [] = wBatchE γ (Rd.vals q xs) := Rd.wnil q γ xs hxs

/-- **The wiring's end**: the summand at the 21 challenges. -/
theorem wPl_full (γ : E2) (xs acc : List E2) (h : acc.length = 21) (q : β) :
    Rd.wPl γ xs q acc = Rd.W q γ xs acc := tCubeSumF_full 21 _ h

end Rider

end Lvm6.Ride
