-- New for RF7 (hunt 29): a second sumcheck riding the rounds of a first one. The generic side: what the riders
-- hand on (`RideOut`), the typed phase as the sponge specs see it (`Rider`), closure of the round families under
-- sums, constants and shifts, the joining draw, equality rounds with a side predicate that moves with the
-- challenges, and the rider's own families.
import Lvm6KPack
import LvmE2VZero
import Lvm6TySpecP
import Lvm6KGroup
import Lvm6QKFollow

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
open Lvm6.K (gPoint gPointSpec)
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

/-! ## RF8: a rider whose host mode is chosen round by round, and a product tree -/

/-- **What the accumulator rider hands to the typed end**: the batching scalar, the 41 host weights of its
equality-hosted rounds, its 43 challenges, and the leaf claim `(z*, ℓ)` of the product tree. -/
structure AccOut where
  /-- `λ`, the scalar that batches the two evaluations. -/
  lam : E2
  /-- The 41 host weights of rider rounds `0 … 40`. -/
  hosts : List E2
  /-- The 43 round challenges (rider order). -/
  pt : List E2
  /-- The leaf point `z*` (7 coordinates). -/
  zs : List E2
  /-- The leaf value `ℓ`. -/
  leafV : E2

/-- No element of `l` is `0` or `1` (an equality-hosted rider divides by `τ` and `1 + τ`). -/
def ne01 (l : List E2) : Prop := ∀ τ ∈ l, τ ≠ 0 ∧ τ ≠ 1

instance (l : List E2) : Decidable (ne01 l) := List.decidableBAll (fun τ ↦ τ ≠ 0 ∧ τ ≠ 1) l

theorem ne01_append {a b : List E2} : ne01 (a ++ b) ↔ ne01 a ∧ ne01 b := by
  simp only [ne01, List.mem_append]
  exact ⟨fun h ↦ ⟨fun τ hτ ↦ h τ (Or.inl hτ), fun τ hτ ↦ h τ (Or.inr hτ)⟩,
    fun h τ hτ ↦ hτ.elim (h.1 τ) (h.2 τ)⟩

/-- `mle8 n z = Σ_{j<8} eq(z, j)·n_j`: the multilinear extension of eight sent values at `z`. -/
def mle8 (n z : List E2) : E2 := ∑ j ∈ range 8, eqAtF z j * n.getD j 0

/-- **A sumcheck of `n` rounds whose host mode is chosen round by round.** `P q ms acc` is the candidate's claim
after binding `acc` under the modes `ms` (`some τ`: an equality host of weight `τ`; `none`: a plain host),
`|ms| = |acc|`. -/
structure MixRider (β : Type) (n : ℕ) where
  /-- The claim after binding `acc` under the modes `ms`. -/
  P : β → List (Option E2) → List E2 → E2
  deg : ∀ q ms acc m, ms.length = acc.length → acc.length < n →
    PolyLEF 2 fun x ↦ P q (ms ++ [m]) (acc ++ [x])
  splitEq : ∀ q ms acc τ, ms.length = acc.length → acc.length < n → τ ≠ 0 → τ ≠ 1 →
    P q ms acc = (1 + τ) * P q (ms ++ [some τ]) (acc ++ [0]) + τ * P q (ms ++ [some τ]) (acc ++ [1])
  splitPl : ∀ q ms acc, ms.length = acc.length → acc.length < n →
    P q ms acc = P q (ms ++ [none]) (acc ++ [0]) + P q (ms ++ [none]) (acc ++ [1])

namespace MixRider

variable {β : Type} {n : ℕ} (M : MixRider β n)

/-- **A segment on equality rounds at `r`** (no coordinate of `r` is `0` or `1`), after `pre` bound under `ms`:
a re-indexing of `P`. -/
theorem eqFamily (ms : List (Option E2)) (pre r : List E2) (hms : ms.length = pre.length)
    (hn : pre.length + r.length ≤ n) (hr : ne01 r) :
    EqFamilyF (fun q acc ↦ M.P q (ms ++ (r.take acc.length).map some) (pre ++ acc)) r 2 := by
  intro q acc h
  have hl : (ms ++ (r.take acc.length).map some).length = (pre ++ acc).length := by
    simp [hms, Nat.min_eq_left h.le]
  have hlt : (pre ++ acc).length < n := by rw [List.length_append]; omega
  have hm : ∀ x : E2, ms ++ (r.take (acc ++ [x]).length).map some =
      (ms ++ (r.take acc.length).map some) ++ [some r[acc.length]] := by
    intro x
    rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem h, List.map_append,
      List.append_assoc]
    rfl
  refine ⟨?_, ?_⟩
  · exact (M.deg q _ (pre ++ acc) (some r[acc.length]) hl hlt).congr fun x ↦ by
      dsimp only
      rw [hm x, List.append_assoc pre acc [x]]
  · show M.P q _ _ = (1 + r[acc.length]) * M.P q _ _ + r[acc.length] * M.P q _ _
    rw [hm 0, hm 1, ← List.append_assoc pre acc [0], ← List.append_assoc pre acc [1]]
    exact M.splitEq q _ _ _ hl hlt (hr _ (List.getElem_mem h)).1 (hr _ (List.getElem_mem h)).2

/-- **A segment on plain rounds**, after `pre` bound under `ms`: a re-indexing of `P`. -/
theorem plainFamily (ms : List (Option E2)) (pre : List E2) (N : ℕ) (hms : ms.length = pre.length)
    (hn : pre.length + N ≤ n) :
    PlainFamilyF (fun q acc ↦ M.P q (ms ++ List.replicate acc.length none) (pre ++ acc)) 2 N := by
  intro q acc h
  have hl : (ms ++ List.replicate acc.length (none : Option E2)).length = (pre ++ acc).length := by
    simp [hms]
  have hlt : (pre ++ acc).length < n := by rw [List.length_append]; omega
  have hm : ∀ x : E2, ms ++ List.replicate (acc ++ [x]).length (none : Option E2) =
      (ms ++ List.replicate acc.length none) ++ [none] := by
    intro x
    rw [List.length_append, List.length_singleton, List.replicate_succ', List.append_assoc]
  refine ⟨?_, ?_⟩
  · exact (M.deg q _ (pre ++ acc) none hl hlt).congr fun x ↦ by
      dsimp only
      rw [hm x, List.append_assoc pre acc [x]]
  · show M.P q _ _ = M.P q _ _ + M.P q _ _
    rw [hm 0, hm 1, ← List.append_assoc pre acc [0], ← List.append_assoc pre acc [1]]
    exact M.splitPl q _ _ hl hlt

/-- The start of an equality segment is the claim it continues. -/
theorem eq_nil (ms : List (Option E2)) (pre r : List E2) (q : β) :
    M.P q (ms ++ (r.take ([] : List E2).length).map some) (pre ++ []) = M.P q ms pre := by
  simp

/-- The end of an equality segment: all of `r` joins the modes. -/
theorem eq_full (ms : List (Option E2)) (pre r : List E2) (q : β) {acc : List E2} (h : acc.length = r.length) :
    M.P q (ms ++ (r.take acc.length).map some) (pre ++ acc) = M.P q (ms ++ r.map some) (pre ++ acc) := by
  rw [h, List.take_length]

/-- The start of a plain segment is the claim it continues. -/
theorem pl_nil (ms : List (Option E2)) (pre : List E2) (q : β) :
    M.P q (ms ++ List.replicate ([] : List E2).length none) (pre ++ []) = M.P q ms pre := by
  simp

end MixRider

/-- **The accumulator rider for one `λ`**: 43 rounds; its end is `phi acc` times the two products of the 64
leaves of each copy (leaf index `2k + c`, `c` the copy). -/
structure AccRider (β : Type) extends MixRider β 43 where
  /-- The batching scalar. -/
  lam : E2
  /-- The public factor at the challenges (the same for every candidate). -/
  phi : List E2 → E2
  /-- The 128 leaves, index `2k + c`. -/
  leaf : β → List (Option E2) → List E2 → ℕ → E2
  fin : ∀ q ms acc, ms.length = 43 → acc.length = 43 →
    P q ms acc = phi acc * (∏ k ∈ range 64, leaf q ms acc (2 * k) + lam * ∏ k ∈ range 64, leaf q ms acc (2 * k + 1))

/-! ### The product tree over 128 leaves -/

namespace Tree

/-- **A node of the product tree**: `node leaf k j` is the product of the `2^(7-k)` leaves `L ≡ j (mod 2^k)`
(depth `k`, `j < 2^k`; the child bit is appended last: the children of `j` are `j` and `j + 2^k`). -/
def node (leaf : ℕ → E2) (k j : ℕ) : E2 := ∏ i ∈ range (2 ^ (7 - k)), leaf (j + 2 ^ k * i)

theorem node_seven (leaf : ℕ → E2) (j : ℕ) : node leaf 7 j = leaf j := by
  simp [node]

private theorem prod_range_two_mul (G : ℕ → E2) : ∀ N : ℕ,
    ∏ w ∈ range (2 * N), G w = ∏ w ∈ range N, (G (2 * w) * G (2 * w + 1))
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      prod_range_two_mul G N, Finset.prod_range_succ, mul_assoc]

theorem node_succ (leaf : ℕ → E2) {k : ℕ} (hk : k < 7) (j : ℕ) :
    node leaf k j = node leaf (k + 1) j * node leaf (k + 1) (j + 2 ^ k) := by
  have e : 2 ^ (7 - k) = 2 * 2 ^ (7 - (k + 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  unfold node
  rw [e, prod_range_two_mul, Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ ↦ ?_) (Finset.prod_congr rfl fun w _ ↦ ?_)
  · congr 1
    rw [pow_succ]
    ring
  · congr 1
    rw [pow_succ]
    ring

/-- Copy A's 64 leaves are the four even nodes of depth 3. -/
theorem prodA (leaf : ℕ → E2) :
    ∏ k ∈ range 64, leaf (2 * k) = node leaf 3 0 * node leaf 3 2 * node leaf 3 4 * node leaf 3 6 := by
  have h1 : ∏ k ∈ range 64, leaf (2 * k) = node leaf 1 0 := by
    show _ = ∏ i ∈ range 64, leaf (0 + 2 * i)
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.zero_add]
  have e1 : node leaf 1 0 = node leaf 2 0 * node leaf 2 2 := node_succ leaf (k := 1) (by norm_num) 0
  have e2 : node leaf 2 0 = node leaf 3 0 * node leaf 3 4 := node_succ leaf (k := 2) (by norm_num) 0
  have e3 : node leaf 2 2 = node leaf 3 2 * node leaf 3 6 := node_succ leaf (k := 2) (by norm_num) 2
  rw [h1, e1, e2, e3]
  ring

/-- Copy B's 64 leaves are the four odd nodes of depth 3. -/
theorem prodB (leaf : ℕ → E2) :
    ∏ k ∈ range 64, leaf (2 * k + 1) = node leaf 3 1 * node leaf 3 3 * node leaf 3 5 * node leaf 3 7 := by
  have h1 : ∏ k ∈ range 64, leaf (2 * k + 1) = node leaf 1 1 := by
    show _ = ∏ i ∈ range 64, leaf (1 + 2 * i)
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.add_comm]
  have e1 : node leaf 1 1 = node leaf 2 1 * node leaf 2 3 := node_succ leaf (k := 1) (by norm_num) 1
  have e2 : node leaf 2 1 = node leaf 3 1 * node leaf 3 5 := node_succ leaf (k := 2) (by norm_num) 1
  have e3 : node leaf 2 3 = node leaf 3 3 * node leaf 3 7 := node_succ leaf (k := 2) (by norm_num) 3
  rw [h1, e1, e2, e3]
  ring

/-- **The multilinear extension of the depth-`k` nodes** at `pt` (on `|pt|` bits; `|pt| = k` in every use). -/
def mle (leaf : ℕ → E2) (k : ℕ) (pt : List E2) : E2 := foldTF (node leaf k) pt 0

theorem mle_eq_sum (leaf : ℕ → E2) (k : ℕ) (pt : List E2) :
    mle leaf k pt = ∑ j ∈ range (2 ^ pt.length), eqAtF pt j * node leaf k j := by
  simp [mle, foldTF]

theorem mle_snoc_zero (leaf : ℕ → E2) (k : ℕ) (s : List E2) :
    mle leaf k (s ++ [0]) = foldTF (node leaf k) s 0 := by
  rw [mle, foldTF_snoc, add_zero, one_mul, zero_mul, add_zero]

theorem mle_snoc_one (leaf : ℕ → E2) (k : ℕ) (s : List E2) :
    mle leaf k (s ++ [1]) = foldTF (node leaf k) s 1 := by
  rw [mle, foldTF_snoc, CharTwo.add_self_eq_zero, zero_mul, zero_add, one_mul]

/-- The last coordinate is a line: `T(s, ρ) = (1 + ρ)·T(s, 0) + ρ·T(s, 1)`. -/
theorem mle_snoc (leaf : ℕ → E2) (k : ℕ) (s : List E2) (ρ : E2) :
    mle leaf k (s ++ [ρ]) = (1 + ρ) * mle leaf k (s ++ [0]) + ρ * mle leaf k (s ++ [1]) := by
  rw [mle_snoc_zero, mle_snoc_one, mle, foldTF_snoc]

/-- The extension at a cube point is the node. -/
theorem foldTF_bitsF (δ : ℕ → E2) {m u : ℕ} (hu : u < 2 ^ m) (v : ℕ) :
    foldTF δ (bitsF u m) v = δ (u + 2 ^ m * v) := by
  unfold foldTF
  rw [bitsF_length]
  exact sum_eqAtF_bitsF hu _

/-- The depth-7 extension is the leaf claim's sum. -/
theorem mle_seven (leaf : ℕ → E2) {z : List E2} (hz : z.length = 7) :
    mle leaf 7 z = ∑ L ∈ range 128, eqAtF z L * leaf L := by
  unfold mle foldTF
  rw [hz]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [Nat.mul_zero, Nat.add_zero, node_seven]

/-- The zero-test table `n_j + node_3(j)` at a point of three coordinates. -/
theorem foldTF_nodes (leaf : ℕ → E2) {n z : List E2} (hz : z.length = 3) :
    foldTF (fun j ↦ n.getD j 0 + node leaf 3 j) z 0 = mle8 n z + mle leaf 3 z := by
  have e8 : (2 : ℕ) ^ 3 = 8 := rfl
  unfold mle mle8 foldTF
  rw [hz, e8, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [Nat.mul_zero, Nat.add_zero, mul_add]

/-- The eight sent nodes against the depth-3 nodes: a zero test on three bits of `n_j + node_3(j)` at `z`
says the two extensions agree at `z`. -/
theorem mle8_eq_of_zeroOn (leaf : ℕ → E2) {n z : List E2} (hz : z.length = 3)
    (h : ZeroOnF (fun j ↦ n.getD j 0 + node leaf 3 j) z 3) : mle8 n z = mle leaf 3 z := by
  have h0 : foldTF (fun j ↦ n.getD j 0 + node leaf 3 j) z 0 = 0 := h 0 (by rw [hz]; norm_num)
  rw [foldTF_nodes leaf hz] at h0
  have := split_add h0.symm
  rwa [zero_add] at this

/-- The converse: equal extensions at `z` pass the zero test at `z`. -/
theorem zeroOn_of_mle8_eq (leaf : ℕ → E2) {n z : List E2} (hz : z.length = 3)
    (h : mle8 n z = mle leaf 3 z) : ZeroOnF (fun j ↦ n.getD j 0 + node leaf 3 j) z 3 := by
  intro v hv
  rw [hz, Nat.sub_self, pow_zero] at hv
  obtain rfl : v = 0 := by omega
  rw [foldTF_nodes leaf hz, h, CharTwo.add_self_eq_zero]

/-- The zero test before the node point: every sent node is the tree's node. -/
theorem node_of_zeroOn_nil (leaf : ℕ → E2) {n : List E2}
    (h : ZeroOnF (fun j ↦ n.getD j 0 + node leaf 3 j) [] 3) {j : ℕ} (hj : j < 8) :
    n.getD j 0 = node leaf 3 j := by
  have h0 := h j (by simpa using hj)
  rw [foldTF_nil] at h0
  have := split_add h0.symm
  rwa [zero_add] at this

/-- **The split after round 43 is deterministic**: with the eight sent nodes true and the split value equal to
the rest, the value before the split was the rest plus `m` times the rider's end. -/
theorem acc_split (leaf : ℕ → E2) {n : List E2} {P lam m V rest : E2}
    (hzr : ZeroOnF (fun j ↦ n.getD j 0 + node leaf 3 j) [] 3)
    (hV : V + m * (P * (n.getD 0 0 * n.getD 2 0 * n.getD 4 0 * n.getD 6 0 +
      lam * (n.getD 1 0 * n.getD 3 0 * n.getD 5 0 * n.getD 7 0))) = rest) :
    V = rest + m * (P * (∏ k ∈ range 64, leaf (2 * k) + lam * ∏ k ∈ range 64, leaf (2 * k + 1))) := by
  rw [prodA, prodB, ← node_of_zeroOn_nil leaf hzr (j := 0) (by norm_num),
    ← node_of_zeroOn_nil leaf hzr (j := 1) (by norm_num), ← node_of_zeroOn_nil leaf hzr (j := 2) (by norm_num),
    ← node_of_zeroOn_nil leaf hzr (j := 3) (by norm_num), ← node_of_zeroOn_nil leaf hzr (j := 4) (by norm_num),
    ← node_of_zeroOn_nil leaf hzr (j := 5) (by norm_num), ← node_of_zeroOn_nil leaf hzr (j := 6) (by norm_num),
    ← node_of_zeroOn_nil leaf hzr (j := 7) (by norm_num)]
  exact split_add hV.symm

/-- The extension is affine in each coordinate. -/
theorem mle_affine (leaf : ℕ → E2) (k : ℕ) (pre post : List E2) :
    PolyLEF 1 fun x ↦ mle leaf k (pre ++ x :: post) :=
  (Lvm.E2V.polyLEF_mle pre post (2 ^ (pre.length + (post.length + 1))) (node leaf k)).congr fun x ↦ by
    rw [mle_eq_sum, List.length_append, List.length_cons]

variable {β : Type}

/-- **A tree layer's plain family**, from depth `k` to `k + 1` at the point `z` (`k` coordinates):
`Σ_u eq(z, acc ++ u)·T_{k+1}(acc ++ u, 0)·T_{k+1}(acc ++ u, 1)`. -/
def pl (leaf : β → ℕ → E2) (k : ℕ) (z : List E2) (q : β) (acc : List E2) : E2 :=
  tCubeSumF k (fun pt ↦ eqEvalF z pt * (mle (leaf q) (k + 1) (pt ++ [0]) * mle (leaf q) (k + 1) (pt ++ [1]))) acc

theorem pl_plainFamily (leaf : β → ℕ → E2) (k : ℕ) (z : List E2) :
    PlainFamilyF (fun q acc ↦ pl leaf k z q acc) 3 k :=
  tCubeSumF_plainFamily k 3
    (fun q pt ↦ eqEvalF z pt * (mle (leaf q) (k + 1) (pt ++ [0]) * mle (leaf q) (k + 1) (pt ++ [1])))
    fun q pre post ↦ ((polyLEF_eqEvalF z pre post).mul
      (((mle_affine (leaf q) (k + 1) pre (post ++ [0])).mul
        (mle_affine (leaf q) (k + 1) pre (post ++ [1]))).congr fun x ↦ by
          simp only [List.append_assoc, List.cons_append])).mono (by norm_num)

/-- **A layer's start**: the claim `T_k(z)`. -/
theorem pl_nil (leaf : β → ℕ → E2) {k : ℕ} (hk : k < 7) {z : List E2} (hz : z.length = k) (q : β) :
    pl leaf k z q [] = mle (leaf q) k z := by
  subst hz
  unfold pl
  rw [tCubeSumF_nil, mle_eq_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [eqEvalF_bitsF z u, mle_snoc_zero, mle_snoc_one, foldTF_bitsF _ hu', foldTF_bitsF _ hu', Nat.mul_zero,
    Nat.add_zero u, Nat.mul_one, ← node_succ (leaf q) hk u]

/-- **A layer's end**: `eq(z, s)·T_{k+1}(s, 0)·T_{k+1}(s, 1)`. -/
theorem pl_full (leaf : β → ℕ → E2) (k : ℕ) (z : List E2) (q : β) {s : List E2} (hs : s.length = k) :
    pl leaf k z q s = eqEvalF z s * (mle (leaf q) (k + 1) (s ++ [0]) * mle (leaf q) (k + 1) (s ++ [1])) :=
  tCubeSumF_full k _ hs

/-- **A layer's split is deterministic**: with both end values true and the split value equal to the rest, the
value before the split was the rest plus `m` times the layer's end. -/
theorem end_split (leaf : β → ℕ → E2) (k : ℕ) (z : List E2) (q : β) {s : List E2} (hs : s.length = k)
    {t0 t1 m V rest : E2} (h0 : t0 = mle (leaf q) (k + 1) (s ++ [0]))
    (h1 : t0 + t1 = mle (leaf q) (k + 1) (s ++ [0]) + mle (leaf q) (k + 1) (s ++ [1]))
    (hV : V + m * (eqEvalF z s * (t0 * t1)) = rest) : V = rest + m * pl leaf k z q s := by
  have ht1 : t1 = mle (leaf q) (k + 1) (s ++ [1]) := by
    rw [← h0] at h1
    exact add_left_cancel h1
  rw [pl_full leaf k z q hs, ← h0, ← ht1]
  exact split_add hV.symm

/-- The line through the two end values at `ρ` against the next claim, in the joined form. -/
theorem line_join (leaf : ℕ → E2) (k : ℕ) (s : List E2) {t0 t1 ρ : E2}
    (h : (1 + ρ) * t0 + ρ * t1 = mle leaf k (s ++ [ρ])) :
    t0 + ρ * (t0 + t1) = mle leaf k (s ++ [0]) + ρ * (mle leaf k (s ++ [0]) + mle leaf k (s ++ [1])) := by
  rw [mle_snoc] at h
  linear_combination h

end Tree

/-! ### The boundary programs -/

/-- **After the accumulator rider's round 43**: eight node values, the node point (`G(2) D(2)`: three coordinates
in one ground group), a fresh join `σ`. Returns the combined value with the rider's end split off and the node
claim joined, the node point and `σ`. -/
def accEnd (phi : List E2 → E2) (lam m : E2) (pt : List E2) (V : E2) : VerifierProgram (E2 × List E2 × E2) :=
  e2Reads 8 >>= fun n ↦ gPoint gC2 2 >>= fun z ↦ e2Sample gC1 >>= fun σ ↦
  pure (V + m * (phi pt * (n.getD 0 0 * n.getD 2 0 * n.getD 4 0 * n.getD 6 0 +
      lam * (n.getD 1 0 * n.getD 3 0 * n.getD 5 0 * n.getD 7 0))) + σ * mle8 n z, z, σ)

/-- **A tree boundary**: the layer's two end values, the line point `ρ'`, a fresh join `σ`. Returns the combined
value with the layer's end split off and the next claim joined, the next point `s ++ [ρ']` and `σ`. -/
def treeEnd (m : E2) (z s : List E2) (V : E2) : VerifierProgram (E2 × List E2 × E2) :=
  e2Reads 2 >>= fun t ↦ e2Sample gC1 >>= fun ρ' ↦ e2Sample gC1 >>= fun σ ↦
  pure (V + m * (eqEvalF z s * (t.getD 0 0 * t.getD 1 0)) + σ * ((1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0),
    s ++ [ρ'], σ)

/-- **The last tree boundary**: the layer's two end values and the line point `ρ'`; the leaf claim is returned
(no join). Returns the combined value with the layer's end split off, the leaf point and the leaf value. -/
def treeLast (m : E2) (z s : List E2) (V : E2) : VerifierProgram (E2 × List E2 × E2) :=
  e2Reads 2 >>= fun t ↦ e2Sample gC1 >>= fun ρ' ↦
  pure (V + m * (eqEvalF z s * (t.getD 0 0 * t.getD 1 0)), s ++ [ρ'],
    (1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0)

section TreeSpec

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **`accEnd`** for a per-candidate leaf table `leaf` and an arbitrary per-candidate rest `Rest` (the host and
the other riders): from doom of "`V` is the rest plus `m` times the rider's end value" to doom of "the new value
is the rest plus `σ` times the depth-3 claim at the node point". The split is deterministic; the node point is a
zero test of `n_j + node_3(j)` on three bits (group `2^-gC2·3·errG 0 1`); `σ` is a join (`errG gC1 1`). -/
noncomputable def accEndSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (phi : List E2 → E2)
    (lam m : E2) (pt : List E2) (V : E2) (leaf : β → ℕ → E2) (Rest : β → E2) (R : β → Prop) (hε : εmax < 1)
    (hz : (2 : ℝ≥0∞)⁻¹ ^ gC2 * (((3 : ℕ) : ℝ≥0∞) * errG 0 1) + 0 ≤ εmax)
    (he : ((1 : ℕ) : ℝ≥0∞) * errG gC1 1 + T ≤ εmax) :
    Spec (accEnd phi lam m pt V)
      (Doomed C (fun q ↦ V = Rest q + m * (phi pt * (∏ k ∈ range 64, leaf q (2 * k) +
        lam * ∏ k ∈ range 64, leaf q (2 * k + 1))) ∧ R q))
      (fun res h ↦ res.2.1.length = 3 ∧
        Doomed C (fun q ↦ res.1 = Rest q + res.2.2 * Tree.mle (leaf q) 3 res.2.1 ∧ R q) h) εmax 0 T := by
  unfold accEnd
  refine (e2ReadsSpec (T := 0) hst _ zero_le 7).bind' fun n ↦ ?_
  -- the node point: a zero test of `n_j + node_3(j)` on three bits; the split value rides in the side predicate
  refine ((gPointSpec (T := 0) hst hcard (g := gC2) (by norm_num) 2
      (ZeroAliveF (fun q j ↦ n.getD j 0 + Tree.node (leaf q) 3 j)
        (fun q ↦ V + m * (phi pt * (n.getD 0 0 * n.getD 2 0 * n.getD 4 0 * n.getD 6 0 +
          lam * (n.getD 1 0 * n.getD 3 0 * n.getD 5 0 * n.getD 7 0))) = Rest q ∧ R q) 3) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) _ _ 3 acc q hq) hε hz).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨_, hzr, hV, hR⟩ ↦ ⟨Tree.acc_split (leaf q) hzr hV, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun z ↦ ?_
  by_cases hz3 : z.length = 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hz3 hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  -- `σ` joins the node claim
  refine ((joinSpec (T := T) hst hcard (g := gC1) (by norm_num)
      (V + m * (phi pt * (n.getD 0 0 * n.getD 2 0 * n.getD 4 0 * n.getD 6 0 +
        lam * (n.getD 1 0 * n.getD 3 0 * n.getD 5 0 * n.getD 7 0)))) (mle8 n z)
      Rest (fun q ↦ Tree.mle (leaf q) 3 z) R he).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨ha, hb, hR⟩ ↦
      ⟨hz3.le, Tree.zeroOn_of_mle8_eq (leaf q) hz3 hb, ha, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun σ ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hz3, hd⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

/-- **`accEnd` for an `AccRider`** after its 43 rounds (`fin`). -/
noncomputable def accEndSpecA (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (Ar : AccRider β)
    {phi : List E2 → E2} {lam : E2} (hphi : Ar.phi = phi) (hlam : Ar.lam = lam) (m : E2)
    (ms : List (Option E2)) (pt : List E2) (hms : ms.length = 43) (hpt : pt.length = 43) (V : E2)
    (Rest : β → E2) (R : β → Prop) (hε : εmax < 1)
    (hz : (2 : ℝ≥0∞)⁻¹ ^ gC2 * (((3 : ℕ) : ℝ≥0∞) * errG 0 1) + 0 ≤ εmax)
    (he : ((1 : ℕ) : ℝ≥0∞) * errG gC1 1 + T ≤ εmax) :
    Spec (accEnd phi lam m pt V)
      (Doomed C (fun q ↦ V = Rest q + m * Ar.P q ms pt ∧ R q))
      (fun res h ↦ res.2.1.length = 3 ∧
        Doomed C (fun q ↦ res.1 = Rest q + res.2.2 * Tree.mle (Ar.leaf q ms pt) 3 res.2.1 ∧ R q) h) εmax 0 T :=
  (accEndSpec hst hcard phi lam m pt V (fun q ↦ Ar.leaf q ms pt) Rest R hε hz he).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hV, hR⟩ ↦ ⟨by rw [Ar.fin q ms pt hms hpt, hphi, hlam]; exact hV, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

/-- **`treeEnd`** after the `k` rounds of a tree layer (`s`, `k` challenges): from doom of "`V` is the rest plus
`m` times the layer's end" to doom of "the new value is the rest plus `σ` times the next claim `T_{k+1}(s ++ [ρ'])`".
Two draws: the line point `ρ'` (the split value rides in the side predicate), then the fresh join `σ`. -/
noncomputable def treeEndSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (m : E2) (z s : List E2)
    (V : E2) (leaf : β → ℕ → E2) (k : ℕ) (hs : s.length = k) (Rest : β → E2) (R : β → Prop)
    (he : (L₀ : ℝ≥0∞) * errG gC1 1 + T ≤ εmax) :
    Spec (treeEnd m z s V)
      (Doomed C (fun q ↦ V = Rest q + m * Tree.pl leaf k z q s ∧ R q))
      (fun res h ↦ res.2.1.length = k + 1 ∧
        Doomed C (fun q ↦ res.1 = Rest q + res.2.2 * Tree.mle (leaf q) (k + 1) res.2.1 ∧ R q) h) εmax 0 T := by
  have he0 : (L₀ : ℝ≥0∞) * errG gC1 1 + 0 ≤ εmax := (add_le_add le_rfl zero_le).trans he
  unfold treeEnd
  refine (e2ReadsSpec (T := 0) hst _ zero_le 1).bind' fun t ↦ ?_
  -- the line point `ρ'`: the two end values become one claim; the split value rides in the side predicate
  refine ((joinSpec (T := 0) hst hcard (g := gC1) (by norm_num) (t.getD 0 0) (t.getD 0 0 + t.getD 1 0)
      (fun q ↦ Tree.mle (leaf q) (k + 1) (s ++ [0]))
      (fun q ↦ Tree.mle (leaf q) (k + 1) (s ++ [0]) + Tree.mle (leaf q) (k + 1) (s ++ [1]))
      (fun q ↦ V + m * (eqEvalF z s * (t.getD 0 0 * t.getD 1 0)) = Rest q ∧ R q) he0).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨h0, h1, hV, hR⟩ ↦ ⟨Tree.end_split leaf k z q hs h0 h1 hV, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun ρ' ↦ ?_
  -- the fresh join `σ`
  refine ((joinSpec (T := T) hst hcard (g := gC1) (by norm_num)
      (V + m * (eqEvalF z s * (t.getD 0 0 * t.getD 1 0))) ((1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0)
      Rest (fun q ↦ Tree.mle (leaf q) (k + 1) (s ++ [ρ'])) R he).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨ha, hb, hR⟩ ↦ ⟨Tree.line_join (leaf q) (k + 1) s hb, ha, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun σ ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨by simp [hs], hd⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

/-- **`treeLast`** after the last tree layer: from doom of "`V` is the rest plus `m` times the layer's end" to
doom of "the new value is the rest and the returned value is the claim `T_{k+1}` at the returned point". -/
noncomputable def treeLastSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (m : E2) (z s : List E2)
    (V : E2) (leaf : β → ℕ → E2) (k : ℕ) (hs : s.length = k) (Rest : β → E2) (R : β → Prop)
    (he : (L₀ : ℝ≥0∞) * errG gC1 1 + T ≤ εmax) :
    Spec (treeLast m z s V)
      (Doomed C (fun q ↦ V = Rest q + m * Tree.pl leaf k z q s ∧ R q))
      (fun res h ↦ res.2.1.length = k + 1 ∧
        Doomed C (fun q ↦ res.1 = Rest q ∧ res.2.2 = Tree.mle (leaf q) (k + 1) res.2.1 ∧ R q) h) εmax 0 T := by
  unfold treeLast
  refine (e2ReadsSpec (T := 0) hst _ zero_le 1).bind' fun t ↦ ?_
  refine ((joinSpec (T := T) hst hcard (g := gC1) (by norm_num) (t.getD 0 0) (t.getD 0 0 + t.getD 1 0)
      (fun q ↦ Tree.mle (leaf q) (k + 1) (s ++ [0]))
      (fun q ↦ Tree.mle (leaf q) (k + 1) (s ++ [0]) + Tree.mle (leaf q) (k + 1) (s ++ [1]))
      (fun q ↦ V + m * (eqEvalF z s * (t.getD 0 0 * t.getD 1 0)) = Rest q ∧ R q) he).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨h0, h1, hV, hR⟩ ↦ ⟨Tree.end_split leaf k z q hs h0 h1 hV, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun ρ' ↦ ?_
  exact (Spec.ret _).mono
    (fun _ hd ↦ ⟨by simp [hs], Doomed.mono hd fun q ⟨hV, hl, hR⟩ ↦
      ⟨Tree.line_join (leaf q) (k + 1) s hl, hV, hR⟩⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

end TreeSpec

/-! ### The boundary programs against the schedule -/

section Follow

open Lvm6 (Item Op opsOf opsOf_append)
open Lvm6.QK (FollowsQ AllS)

/-- `accEnd`'s items: `E(8)` (nodes), `G(2) D(2)` (node point), `G(1)` (`σ`). -/
def accEndItems : List Item := [.E 8] ++ ([.G 2, .D 2] ++ [.G 1])

/-- `treeEnd`'s items: `E(2)`, `G(1)` (`ρ'`), `G(1)` (`σ`). -/
def treeEndItems : List Item := [.E 2] ++ ([.G 1] ++ [.G 1])

/-- `treeLast`'s items: `E(2)`, `G(1)` (`ρ'`). -/
def treeLastItems : List Item := [.E 2] ++ [.G 1]

variable (L : List V.Lev)

theorem fq_accEnd (phi : List E2 → E2) (lam m : E2) (pt : List E2) (V : E2) :
    FollowsQ (fun r : E2 × List E2 × E2 ↦ r.2.1.length = 3) (accEnd phi lam m pt V) (opsOf L accEndItems) := by
  unfold accEndItems accEnd
  simp only [opsOf_append]
  exact FollowsQ.bind (Lvm6.QK.fq_e2Reads L 8) fun n _ ↦ FollowsQ.bind (Lvm6.QK.fq_gPoint L _ 2 2) fun z hz ↦
    (Lvm6.QK.fq_e2Sample L _ 1).bind_ret fun σ _ ↦ hz

theorem fq_treeEnd (m : E2) (z s : List E2) (V : E2) :
    FollowsQ (fun r : E2 × List E2 × E2 ↦ r.2.1.length = s.length + 1) (treeEnd m z s V)
      (opsOf L treeEndItems) := by
  unfold treeEndItems treeEnd
  simp only [opsOf_append]
  exact FollowsQ.bind (Lvm6.QK.fq_e2Reads L 2) fun t _ ↦ FollowsQ.bind (Lvm6.QK.fq_e2Sample L _ 1) fun ρ' _ ↦
    (Lvm6.QK.fq_e2Sample L _ 1).bind_ret fun σ _ ↦ by simp

theorem fq_treeLast (m : E2) (z s : List E2) (V : E2) :
    FollowsQ (fun r : E2 × List E2 × E2 ↦ r.2.1.length = s.length + 1) (treeLast m z s V)
      (opsOf L treeLastItems) := by
  unfold treeLastItems treeLast
  simp only [opsOf_append]
  exact FollowsQ.bind (Lvm6.QK.fq_e2Reads L 2) fun t _ ↦
    (Lvm6.QK.fq_e2Sample L _ 1).bind_ret fun ρ' _ ↦ by simp

theorem allS_accEndItems : AllS accEndItems := by simp [AllS, accEndItems, Lvm6.QK.simpleB]

theorem allS_treeEndItems : AllS treeEndItems := by simp [AllS, treeEndItems, Lvm6.QK.simpleB]

theorem allS_treeLastItems : AllS treeLastItems := by simp [AllS, treeLastItems, Lvm6.QK.simpleB]

end Follow

end Lvm6.Ride
