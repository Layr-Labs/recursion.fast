-- New for lvm2 S1 (E2-F, E2F-V): the multilinear zero test at `E2` (`LvmKeccakCandidate`'s `foldT`/`ZeroOn`
-- and `LvmKeccakCallerRing`'s `zeroSpec`), generic in the field where the algebra allows, its coordinates
-- ground challenges (`coordG`) at `errG g 1` each.
import LvmE2VSample
import LvmE2VWireAlg

/-!
# The zero test at `E2`

* `foldTF δ acc v`: the table `δ` with its first `|acc|` coordinates bound to `acc` (`foldT`);
  `ZeroOnF δ acc n`: its extension on `n` bits is zero part-way (`ZeroOn`); `foldTF_snoc`,
  `zeroOnF_nil`, `zeroOnF_full` (any field `F`);
* `zeroOnF_affine`: a part-way extension that is not zero gives a nonzero affine polynomial vanishing
  at every coordinate that makes the next one zero (any field `F`);
* `zeroOnG_escape`: at `E2`, an accepted ground challenge makes it zero with probability `≤ errG g 1`;
* **`zeroSpecE2`** (the twin of `zeroSpec`): `m + 1 ≤ n` ground coordinates (`e2Samples g (m + 1)`),
  from doom of `ZeroOnF δ [] n ∧ R` to doom of `ZeroOnF δ pt n ∧ R`; lead `0`, each group
  `L₀ · errG g 1 + T ≤ εmax`.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Polynomial Finset
open scoped ENNReal

section Field

variable {F : Type} [Field F]

/-- The table `δ` with its first `|acc|` coordinates bound to `acc`, at the remaining index `v`. -/
def foldTF (δ : ℕ → F) (acc : List F) (v : ℕ) : F :=
  ∑ w ∈ range (2 ^ acc.length), eqAtF acc w * δ (w + 2 ^ acc.length * v)

/-- The multilinear extension of `δ` on `n` bits, its first coordinates bound to `acc`, is
identically zero. -/
def ZeroOnF (δ : ℕ → F) (acc : List F) (n : ℕ) : Prop :=
  ∀ v < 2 ^ (n - acc.length), foldTF δ acc v = 0

theorem foldTF_nil (δ : ℕ → F) (v : ℕ) : foldTF δ [] v = δ v := by simp [foldTF]

theorem foldTF_snoc (δ : ℕ → F) (acc : List F) (c : F) (v : ℕ) :
    foldTF δ (acc ++ [c]) v = (1 + c) * foldTF δ acc (2 * v) + c * foldTF δ acc (2 * v + 1) := by
  unfold foldTF
  rw [List.length_append, List.length_singleton, pow_succ, sum_range_mulW (2 ^ acc.length) 2,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.mul_sum,
    Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := Finset.mem_range.1 hw
    rw [show w + 2 ^ acc.length * 0 + 2 ^ acc.length * 2 * v = w + 2 ^ acc.length * (2 * v) by ring,
      Nat.mul_zero, Nat.add_zero, eqAtF_append, Nat.div_eq_of_lt hw', eqAtF_succ, eqAtF_nil]
    norm_num
    ring
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := Finset.mem_range.1 hw
    have hd : (w + 2 ^ acc.length * 1) / 2 ^ acc.length = 1 := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hw', zero_add]
    rw [show w + 2 ^ acc.length * 1 + 2 ^ acc.length * 2 * v =
      w + 2 ^ acc.length * (2 * v + 1) by ring, eqAtF_append, hd,
      eqAtF_mod acc (w + 2 ^ acc.length * 1), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw',
      eqAtF_succ, eqAtF_nil]
    norm_num
    ring

theorem zeroOnF_nil (δ : ℕ → F) (n : ℕ) : ZeroOnF δ [] n ↔ ∀ v < 2 ^ n, δ v = 0 := by
  simp [ZeroOnF, foldTF_nil]

theorem zeroOnF_full (δ : ℕ → F) {acc : List F} {n : ℕ} (h : acc.length = n) :
    ZeroOnF δ acc n ↔ ∑ w ∈ range (2 ^ n), eqAtF acc w * δ w = 0 := by
  rw [ZeroOnF, h, Nat.sub_self]
  simp [foldTF, h]

/-- **A nonzero part-way extension**: a nonzero polynomial of degree `≤ 1` vanishes at every
coordinate `c` that makes the next part-way extension zero. -/
theorem zeroOnF_affine (δ : ℕ → F) {n : ℕ} {acc : List F} (hacc : acc.length < n)
    (hne : ¬ ZeroOnF δ acc n) :
    ∃ p : F[X], p ≠ 0 ∧ p.natDegree ≤ 1 ∧ ∀ c, ZeroOnF δ (acc ++ [c]) n → p.eval c = 0 := by
  obtain ⟨v, hv, hfv⟩ : ∃ v < 2 ^ (n - acc.length), foldTF δ acc v ≠ 0 := by
    by_contra hall
    exact hne fun v hv ↦ by_contra fun h0 ↦ hall ⟨v, hv, h0⟩
  have hm : n - acc.length = (n - (acc.length + 1)) + 1 := by (clear * - n F acc hacc v; omega)
  have hv2 : v / 2 < 2 ^ (n - (acc.length + 1)) := by
    rw [hm, pow_succ] at hv; (clear * - v n F acc hv; omega)
  set a0 := foldTF δ acc (2 * (v / 2))
  set a1 := foldTF δ acc (2 * (v / 2) + 1)
  have hpair : ¬ (a0 = 0 ∧ a1 = 0) := by
    rintro ⟨h0, h1⟩
    rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv0
    · exact hfv (by rw [show v = 2 * (v / 2) by (clear * - v F n acc hv0; omega)]; exact h0)
    · exact hfv (by rw [show v = 2 * (v / 2) + 1 by (clear * - v F n acc hv0; omega)]; exact h1)
  refine ⟨C a0 + C (a0 + a1) * X, ?_, ?_, fun c hc ↦ ?_⟩
  · intro he
    refine hpair ⟨?_, ?_⟩
    · have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa using this
    · have h0 : a0 = 0 := by have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa using this
      have := congrArg (AddMonoidAlgebra.coeff · 1) he
      simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, ite_false,
        coeff_zero] at this
      rw [h0] at this
      simpa using this
  · exact natDegree_add_le_of_degree_le ((natDegree_C _).trans_le (by norm_num))
      ((natDegree_C_mul_le _ _).trans (by simp))
  · have := hc (v / 2) (by rw [List.length_append, List.length_singleton]; exact hv2)
    rw [foldTF_snoc] at this
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [← this]
    ring

end Field

/-! ## At `E2` -/

/-- **The zero test's escape at `E2`**: an accepted ground challenge makes a nonzero part-way
extension zero with probability `≤ errG g 1`. -/
theorem zeroOnG_escape {g : ℕ} (hg : g ≤ 64) (δ : ℕ → E2) {n : ℕ} {acc : List E2}
    (hacc : acc.length < n) (hne : ¬ ZeroOnF δ acc n) :
    avgE (fun c ↦ indE (powOK g c ∧ ZeroOnF δ (acc ++ [e2OfE c]) n)) ≤ errG g 1 := by
  obtain ⟨p, hp0, hp1, hp⟩ := zeroOnF_affine δ hacc hne
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
    (sampleG_escape hg hp0 (q := 0) hp1 (by simp))
  rw [eval_zero]
  exact hp _ hc.2

/-- The zero test's alive predicate: at most `n` coordinates, the part-way extension zero, and `R`. -/
def ZeroAliveF {β : Type} (δ : β → ℕ → E2) (R : β → Prop) (n : ℕ) (acc : List E2) (q : β) : Prop :=
  acc.length ≤ n ∧ ZeroOnF (δ q) acc n ∧ R q

/-- **A zero-test coordinate's escape at `E2`**, carrying `R`. -/
theorem zeroAliveG_escape {g : ℕ} (hg : g ≤ 64) {β : Type} (δ : β → ℕ → E2) (R : β → Prop)
    (n : ℕ) (acc : List E2) (q : β) (hq : ¬ ZeroAliveF δ R n acc q) :
    avgE (fun c ↦ indE (powOK g c ∧ ZeroAliveF δ R n (acc ++ [e2OfE c]) q)) ≤ errG g 1 := by
  by_cases hl : acc.length < n
  · by_cases hR : R q
    · refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.2.1⟩).trans
        (zeroOnG_escape hg (δ q) hl fun hz ↦ hq ⟨hl.le, hz, hR⟩)
    · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2.2).trans
        ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ ?_).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
    have := h.2.1
    rw [List.length_append, List.length_singleton] at this
    (clear * - g n acc hl this; omega)

/-- K1z: the zero test's alive predicate read on the first `n` coordinates only. A group may draw more
coordinates than the test uses; the later ones are drawn and ignored. -/
def ZeroAliveTakeF {β : Type} (δ : β → ℕ → E2) (R : β → Prop) (n : ℕ) (acc : List E2) (q : β) : Prop :=
  ZeroAliveF δ R n (acc.take n) q

/-- **A coordinate's escape when only the first `n` are used**: below `n` coordinates it is
`zeroAliveG_escape`; from the `n`-th on, an extra coordinate leaves the predicate unchanged, so a candidate
that is not alive stays not alive (probability `0`). -/
theorem zeroAliveTakeG_escape {g : ℕ} (hg : g ≤ 64) {β : Type} (δ : β → ℕ → E2) (R : β → Prop)
    (n : ℕ) (acc : List E2) (q : β) (hq : ¬ ZeroAliveTakeF δ R n acc q) :
    avgE (fun c ↦ indE (powOK g c ∧ ZeroAliveTakeF δ R n (acc ++ [e2OfE c]) q)) ≤ errG g 1 := by
  by_cases hl : acc.length < n
  · have ht : ∀ c : E2, (acc ++ [c]).take n = acc.take n ++ [c] := fun c ↦ by
      rw [List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega),
        List.take_of_length_le hl.le]
    simp only [ZeroAliveTakeF, ht]
    exact zeroAliveG_escape hg δ R n (acc.take n) q hq
  · have ht : ∀ c : E2, (acc ++ [c]).take n = acc.take n := fun c ↦
      List.take_append_of_le_length (by omega)
    simp only [ZeroAliveTakeF, ht]
    exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hq h.2).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **`m + 1 ≤ n` zero-test coordinates at `E2`** (the twin of `zeroSpec`), carrying `R`: from doom of
`ZeroOnF δ [] n ∧ R` to doom of `ZeroOnF δ pt n ∧ R` at the `m + 1` ground challenges `pt`. Lead `0`
(every challenge follows its nonce); each group `L₀ · errG g 1 + T ≤ εmax`. -/
noncomputable def zeroSpecE2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g : ℕ}
    (hg : g ≤ 64) (δ : β → ℕ → E2) (R : β → Prop) {n m : ℕ} (hm : m + 1 ≤ n)
    (he : (L₀ : ℝ≥0∞) * errG g 1 + T ≤ εmax) :
    Spec (e2Samples g (m + 1)) (Doomed C (fun q ↦ ZeroOnF (δ q) [] n ∧ R q))
      (fun pt hist ↦ pt.length = m + 1 ∧ Doomed C (fun q ↦ ZeroOnF (δ q) pt n ∧ R q) hist)
      εmax 0 T :=
  (coordGSpec hst hcard (ZeroAliveF δ R n) (errG g 1)
      (fun acc q hq ↦ zeroAliveG_escape hg δ R n acc q hq) he m []).mono
    (fun _ hd ↦ Doomed.mono hd fun _ ⟨_, hz, hR⟩ ↦ ⟨hz, hR⟩)
    (fun pt _ ⟨hl, hd⟩ ↦ ⟨hl, Doomed.mono hd fun _ ⟨hz, hR⟩ ↦
      ⟨by rw [List.nil_append, hl]; exact hm, by rwa [List.nil_append], hR⟩⟩)
    le_rfl le_rfl le_rfl

/-- **`zeroSpecE2`** as a statement. -/
theorem zeroE2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g : ℕ} (hg : g ≤ 64)
    (δ : β → ℕ → E2) (R : β → Prop) {n m : ℕ} (hm : m + 1 ≤ n)
    (he : (L₀ : ℝ≥0∞) * errG g 1 + T ≤ εmax) :
    Nonempty (Spec (e2Samples g (m + 1)) (Doomed C (fun q ↦ ZeroOnF (δ q) [] n ∧ R q))
      (fun pt hist ↦ pt.length = m + 1 ∧ Doomed C (fun q ↦ ZeroOnF (δ q) pt n ∧ R q) hist)
      εmax 0 T) :=
  ⟨zeroSpecE2 hst hcard hg δ R hm he⟩

/-! ## K1b: vacuous rounds

A plain round whose half at `1` is identically zero (`Fm q (acc ++ [1]) = 0`, e.g. layer 0's position bits
`b₂ … b₄` under K1z's lane point `(r₀, r₁, 0, 0, 0)`) keeps the claim: `Fm q acc = Fm q (acc ++ [0])`. The
verifier still reads the round's message and draws its ground challenge (the transcript rows are unchanged) but
ignores both: the next claim is the previous claim and the coordinate passed on is `0`. -/

/-- **The vacuous round** (`Σ_b W·F = (W·F)|_{b=0}` when the half at `b = 1` is zero): a plain family's
claim is its half at `0`. -/
theorem PlainFamilyF.vacuous {F : Type} [Field F] {β : Type} {Fm : β → List F → F} {d N : ℕ}
    (hF : PlainFamilyF Fm d N) (q : β) {acc : List F} (hacc : acc.length < N)
    (h1 : Fm q (acc ++ [1]) = 0) : Fm q acc = Fm q (acc ++ [0]) := by
  rw [(hF q acc hacc).2, h1, add_zero]

/-- `m` vacuous rounds in a row: the claim at `acc` is the claim at `acc` followed by `m` zeros. -/
theorem PlainFamilyF.vacuous_replicate {F : Type} [Field F] {β : Type} {Fm : β → List F → F}
    {d N : ℕ} (hF : PlainFamilyF Fm d N) (q : β) :
    ∀ (m : ℕ) (acc : List F), acc.length + m ≤ N →
      (∀ b : List F, acc.length ≤ b.length → b.length < N → Fm q (b ++ [1]) = 0) →
      Fm q acc = Fm q (acc ++ List.replicate m 0)
  | 0, acc, _, _ => by simp
  | m + 1, acc, hN, hv => by
    rw [hF.vacuous q (by omega) (hv acc le_rfl (by omega)),
      PlainFamilyF.vacuous_replicate hF q m (acc ++ [0]) (by simp; omega)
        (fun b hb hbN ↦ hv b (by simp at hb; omega) hbN),
      List.replicate_succ, List.append_assoc, List.singleton_append]

/-- **K1b: `n` vacuous rounds at `E2`**: each reads a plain round's message (`roundPolyE2 count claim none`)
and draws a ground challenge (`g` bits), then ignores both; the claim is kept and each coordinate is `0`. -/
def vacRoundsE2 (g : ℕ) (claim : E2) (count : ℕ) : ℕ → VerifierProgram (List E2 × E2)
  | 0 => pure ([], claim)
  | n + 1 => roundPolyE2 count claim none >>= fun _ ↦ e2Sample g >>= fun _ ↦
      vacRoundsE2 g claim count n >>= fun res ↦ pure (0 :: res.1, res.2)

/-- **K1b: the vacuous rounds keep doom** of any predicate and return `n` zero coordinates with the claim.
Lead `T`; each challenge escapes at `0` (group `T ≤ εmax`). -/
noncomputable def vacRoundsSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (A : β → Prop)
    {count : ℕ} (hc : 2 ≤ count) {g : ℕ} (hT : T ≤ εmax) :
    (n : ℕ) → (claim : E2) →
      Spec (vacRoundsE2 g claim count n) (Doomed C A)
        (fun res h ↦ res = (List.replicate n 0, claim) ∧ Doomed C A h) εmax T T
  | 0, claim =>
    (Spec.ret (Post := fun (res : List E2 × E2) h ↦ res = (List.replicate 0 0, claim) ∧ Doomed C A h)
      ([], claim)).mono (fun _ h ↦ ⟨rfl, h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, claim =>
    ((roundSpecE2 (T := 0) hst A zero_le count hc claim none).mono (Post' := fun _ h ↦ Doomed C A h)
      (fun _ h ↦ h) (fun _ _ hm ↦ hm.2.2) le_rfl zero_le le_rfl).bind' fun _ ↦
    (doomE2SampleSpec (εmax := εmax) (T := T) hst hcard A (fun _ ↦ A) 0
      (fun q hq ↦ (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hq h.2).trans
        (avgE_le_of_le fun c ↦ (indE_of_not not_false).le)) (by simpa using hT)).bind' fun _ ↦
    (vacRoundsSpec hst hcard A hc hT n claim).bind' fun res ↦
    (Spec.ret (0 :: res.1, res.2)).mono (fun _ h ↦ ⟨by obtain ⟨rfl, -⟩ := h; rfl, h.2⟩) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl

/-- **K1b: `k` plain rounds, then `m` vacuous ones** (layer 0's position rounds: `k = 8`, `m = 3`). -/
def sumcheckVacE2 (g : ℕ) (claim : E2) (count k m : ℕ) : VerifierProgram (List E2 × E2) :=
  sumcheckE2 g claim count (List.replicate k none) >>= fun r ↦
    vacRoundsE2 g r.2 count m >>= fun v ↦ pure (r.1 ++ v.1, v.2)

/-- **K1b: the position rounds with vacuous tail rounds**: from doom of `claim = Fm q acc` to doom of
`final = Fm q (acc ++ point)`, the point's last `m` coordinates `0`, when every half at `1` past the first `k`
rounds is zero. Same groups as `sumcheckGSpec` (the vacuous challenges escape at `0`). Lead `T`. -/
noncomputable def sumcheckVacSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    {Fm : β → List E2 → E2} {d N : ℕ} (hF : PlainFamilyF Fm d N) {count : ℕ} (hc : 2 ≤ count)
    (hcd : count - 1 ≤ d) {g : ℕ} (hg : g ≤ 64) (hT : T ≤ εmax)
    (he : (L₀ : ℝ≥0∞) * errG g d + T ≤ εmax) (k m : ℕ) (acc : List E2) (claim : E2)
    (hN : acc.length + k + m ≤ N)
    (hvac : ∀ q (b : List E2), acc.length + k ≤ b.length → b.length < N → Fm q (b ++ [1]) = 0) :
    Spec (sumcheckVacE2 g claim count k m)
      (Doomed C (fun q ↦ claim = Fm q acc ∧ R q))
      (fun res h ↦ res.1.length = k + m ∧ res.1.drop k = List.replicate m 0 ∧
        Doomed C (fun q ↦ res.2 = Fm q (acc ++ res.1) ∧ R q) h) εmax T T :=
  (sumcheckGSpec hst hcard R hF hc hcd hg he k acc claim (by omega)).bind' fun r ↦
  if hr : r.1.length = k then
    ((vacRoundsSpec hst hcard (fun q ↦ r.2 = Fm q (acc ++ r.1) ∧ R q) hc hT m r.2).mono
      (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun v ↦
    (Spec.ret (r.1 ++ v.1, v.2)).mono (fun _ h ↦ by
        obtain ⟨rfl, hd⟩ := h
        dsimp only
        refine ⟨by simp only [List.length_append, List.length_replicate, hr],
          by rw [← hr]; simp, Doomed.mono hd fun q ⟨hq, hR⟩ ↦ ⟨?_, hR⟩⟩
        rw [hq, ← List.append_assoc]
        exact (hF.vacuous_replicate q m (acc ++ r.1) (by simp only [List.length_append, hr]; omega)
          (fun b hb hbN ↦ hvac q b (by simp only [List.length_append, hr] at hb; omega) hbN)).symm)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h ↦ hr h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm.E2V
