import LvmWhirPathR

import LvmXLayout
import LvmWhirWeights
import PackedBundle0144Part1
import PackedBundle0112

section ScopeLvmE2VSample
-- New for lvm2 S1 (E2-F, E2F-V), E2AC-DES §6 statements 4 and 5: the `E2` front's reads and ground challenges
-- (`e2Read`, `e2Sample`), their doom rules (`doomE2Sample`, `coordG`) and the grinding twins of the
-- sumcheck-round rules (`sumcheckRoundG`, `packRoundG`).

/-!
# Reads and ground challenges at `E2`

The verifier language reads and samples `E` (24 B) values. The `E2` front (frozen transcript S2GF):
* **`e2Read`**: a 16-B scalar; in the language a read whose lanes 0–1 are the value (`e2OfE`);
* **`e2Sample g`** (statement 4): the challenge's own 8-B nonce (a read, so every ground challenge
  is its own group), the answer `c`, the proof of work `powOK g c` (lane 2 `< 2^(64−g)`), the value
  `e2OfE c`;
* `e2Sep`: the separator (one sample, value discarded), before the first `E2` nonce and after `U`.

**Escapes.** `errG g d = 2^-g · d / 2^128` (`grpEpsE L₀ d g = L₀ · errG g d`):
* **`sampleG_escape`**: two distinct `E2` polynomials of degree `≤ d` agree at an accepted
  challenge with probability `≤ errG g d` (from `sz_escape_grind`);
* **`doomE2Sample`**: the doom rule of one ground challenge, lead `0` (the nonce is a move), the
  group's escape `L₀ · e + T ≤ εmax`;
* **`coordG`** (statement 5): `n + 1` ground coordinates in a row (`r`, lanes, instance, `ρ`, `λ`);
* **`sumcheckRoundG`**, **`packRoundG`** (statement 5): plain and equality-mode rounds at `E2`, each
  challenge at `L₀ · errG g d` (`L₀ · errG g (d + 1)`), the twins of `sumcheckSpec`/`packSpec`.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Polynomial
open scoped ENNReal

/-! ## The programs -/

/-- **An `E2` scalar** (16 B): lanes 0–1 of a read. -/
def e2Read : VerifierProgram E2 := VerifierProgram.readScalar >>= fun x ↦ pure (e2OfE x)

/-- `n` `E2` scalars. -/
def e2Reads : ℕ → VerifierProgram (List E2)
  | 0 => pure []
  | n + 1 => e2Read >>= fun x ↦ e2Reads n >>= fun xs ↦ pure (x :: xs)

/-- **Statement 4: a ground `E2` challenge** with `g` bits of proof of work: its nonce (one read),
the answer `c`, `powOK g c`, the value `e2OfE c`. -/
def e2Sample (g : ℕ) : VerifierProgram E2 :=
  VerifierProgram.readScalar >>= fun _ ↦ VerifierProgram.sampleChallenge >>= fun c ↦
    VerifierProgram.require (powOK g c) >>= fun _ ↦ pure (e2OfE c)

/-- `n` ground challenges in a row, each with its own nonce (S2GF: consecutive challenges such as the
coordinates of `r` each take a nonce, E2-G0 §1.2). -/
def e2Samples (g : ℕ) : ℕ → VerifierProgram (List E2)
  | 0 => pure []
  | n + 1 => e2Sample g >>= fun x ↦ e2Samples g n >>= fun xs ↦ pure (x :: xs)

/-- **The separator**: one sample, its value discarded (S2GF: before the first `E2` nonce, after `U`). -/
def e2Sep : VerifierProgram Unit := VerifierProgram.sampleChallenge >>= fun _ ↦ pure ()

/-- A round's message at `E2` (`sumcheckRoundPoly`): plain mode reads `c₀` and `count − 2` more, the
linear coefficient derived; equality mode reads `count − 1`, the constant derived. -/
def roundPolyE2 (count : ℕ) (claim : E2) : Option E2 → VerifierProgram (List E2)
  | none => e2Read >>= fun c0 ↦ e2Reads (count - 2) >>= fun tail ↦
      pure (c0 :: (claim + sumF tail) :: tail)
  | some r => e2Reads (count - 1) >>= fun tail ↦ pure ((claim + r * sumF tail) :: tail)

/-- **The sumcheck at `E2`** (`sumcheck`): per round the message, then a ground challenge (`g` bits). -/
def sumcheckE2 (g : ℕ) (claim : E2) (count : ℕ) : List (Option E2) → VerifierProgram (List E2 × E2)
  | [] => pure ([], claim)
  | mode :: modes =>
    roundPolyE2 count claim mode >>= fun msg ↦ e2Sample g >>= fun c ↦
      sumcheckE2 g (polyEvalF msg c) count modes >>= fun res ↦ pure (c :: res.1, res.2)

/-! ## Escapes -/

/-- **A ground group's per-candidate unit**: `2^-g · d / 2^128`. -/
noncomputable def errG (g d : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ g * (d * ((2 : ℝ≥0∞) ^ 128)⁻¹)

/-- `L₀ · errG g c` is E2-S's table entry `grpEpsE L₀ c g`. -/
theorem errG_grpEpsE (L₀ g c : ℕ) : (L₀ : ℝ≥0∞) * errG g c = grpEpsE L₀ c g := rfl

/-- **Statement 4 (`sampleG_escape`)**: two distinct `E2` polynomials of degree `≤ d` agree at an
accepted challenge with probability `≤ 2^-g · d / 2^128` (the joint probability over `E`). -/
theorem sampleG_escape {g : ℕ} (hg : g ≤ 64) {p q : E2[X]} (hne : p ≠ q) {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    avgE (fun c ↦ indE (powOK g c ∧ p.eval (e2OfE c) = q.eval (e2OfE c))) ≤ errG g d := by
  have hsub : p - q ≠ 0 := sub_ne_zero.2 hne
  have hdeg : (p - q).natDegree ≤ d := (natDegree_sub_le p q).trans (max_le hp hq)
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans (sz_escape_grind hg hsub hdeg)
  rw [eval_sub, sub_eq_zero]
  exact hc.2

/-- A message that agrees with a polynomial function of degree `≤ d` everywhere, and the escape of
its ground challenge when it does not (the twin of `msg_escape`): `w · msg` against `w · f`. -/
theorem msgG_escape {g : ℕ} (hg : g ≤ 64) {msg : List E2} {d : ℕ} (hd : msg.length - 1 ≤ d)
    {f : E2 → E2} (hf : PolyLEF d f) (hne : ¬ ∀ x, polyEvalF msg x = f x) (w : E2 → E2) {k : ℕ}
    (hw : PolyLEF k w) (hw0 : ∃ x, w x ≠ 0) :
    avgE (fun c ↦ indE (powOK g c ∧
      w (e2OfE c) * polyEvalF msg (e2OfE c) = w (e2OfE c) * f (e2OfE c))) ≤ errG g (d + k) := by
  obtain ⟨P, hP, hfP⟩ := hf
  obtain ⟨Q, hQ, hwQ⟩ := hw
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hw0
    exact hx (by simp [hwQ])
  have hne' : listPolyF msg ≠ P := by
    rintro h
    exact hne fun x ↦ by rw [← eval_listPolyF, h, hfP]
  have hne'' : Q * listPolyF msg ≠ Q * P := fun h ↦ hne' (mul_left_cancel₀ hQ0 h)
  have h1 : (Q * listPolyF msg).natDegree ≤ d + k :=
    natDegree_mul_le.trans (by have := natDegree_listPolyF msg; (clear * - Q msg d k g hd P hQ this; omega))
  have h2 : (Q * P).natDegree ≤ d + k := natDegree_mul_le.trans (by (clear * - Q P d k g msg hP hQ; omega))
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans (sampleG_escape hg hne'' h1 h2)
  rw [eval_mul, eval_mul, eval_listPolyF, ← hwQ, ← hfP]; exact hc.2

/-- The escape of a plain round's ground challenge (the twin of `plain_escape`). -/
theorem plainG_escape {g : ℕ} (hg : g ≤ 64) {β : Type} {Fm : β → List E2 → E2} {d N : ℕ}
    (hF : PlainFamilyF Fm d N) (R : β → Prop) {acc msg : List E2} (hacc : acc.length < N)
    (hd : msg.length - 1 ≤ d) (q : β) (hq : ¬ ((∀ x, polyEvalF msg x = Fm q (acc ++ [x])) ∧ R q)) :
    avgE (fun c ↦ indE (powOK g c ∧
      (polyEvalF msg (e2OfE c) = Fm q (acc ++ [e2OfE c]) ∧ R q))) ≤ errG g d := by
  by_cases hR : R q
  · have hne : ¬ ∀ x, polyEvalF msg x = Fm q (acc ++ [x]) := fun h ↦ hq ⟨h, hR⟩
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
      (msgG_escape hg hd (hF q acc hacc).1 hne (fun _ ↦ 1) (PolyLEF.const 0 1) ⟨0, one_ne_zero⟩)
    simp only [one_mul]
    exact hc.2.1
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans ?_
    exact (avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le

section Reads

variable {β : Type} {C : List Ev → Set β} {εmax T : ℝ≥0∞}

/-- An `E2` scalar keeps doom. -/
noncomputable def e2ReadSpec (hst : Stable C) (A : β → Prop) (hT : T ≤ εmax) :
    Spec e2Read (Doomed C A) (fun _ h ↦ Doomed C A h) εmax 0 T :=
  (doomRead hst A hT).bind' fun x ↦ Spec.ret (Post := fun _ h ↦ Doomed C A h) (e2OfE x)

/-- `n + 1` `E2` scalars keep doom; lead `0`. -/
noncomputable def e2ReadsSpec (hst : Stable C) (A : β → Prop) (hT : T ≤ εmax) :
    (n : ℕ) → Spec (e2Reads (n + 1)) (Doomed C A)
      (fun xs h ↦ xs.length = n + 1 ∧ Doomed C A h) εmax 0 T
  | 0 => (e2ReadSpec hst A hT).bind' fun x ↦
      (Spec.ret (Post := fun xs h ↦ xs = [] ∧ Doomed C A h) []).mono
        (fun _ hd ↦ ⟨rfl, hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind' fun xs ↦
          (Spec.ret (x :: xs)).mono (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl
            le_rfl le_rfl
  | n + 1 => (e2ReadSpec (T := 0) hst A zero_le).bind' fun x ↦
        (e2ReadsSpec hst A hT n).bind' fun xs ↦
          (Spec.ret (x :: xs)).mono (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl
            le_rfl le_rfl

/-- `n` `E2` scalars keep doom; lead `T`. -/
noncomputable def e2ReadsSpecT (hst : Stable C) (A : β → Prop) (hT : T ≤ εmax) :
    (n : ℕ) → Spec (e2Reads n) (Doomed C A) (fun xs h ↦ xs.length = n ∧ Doomed C A h) εmax T T
  | 0 => (Spec.ret (Post := fun xs h ↦ xs.length = 0 ∧ Doomed C A h) []).mono
      (fun _ h ↦ ⟨rfl, h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1 => (e2ReadsSpec hst A hT n).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

/-- **A round's message at `E2`** (the twin of `roundSpec`): the reads keep doom and the message
passes the round's check. Lead `0`. -/
noncomputable def roundSpecE2 (hst : Stable C) (A : β → Prop) (hT : T ≤ εmax) (count : ℕ)
    (hc : 2 ≤ count) (claim : E2) (mode : Option E2) :
    Spec (roundPolyE2 count claim mode) (Doomed C A)
      (fun msg h ↦ msg.length = count ∧
        RoundSplitF mode claim (polyEvalF msg 0) (polyEvalF msg 1) ∧ Doomed C A h) εmax 0 T :=
  match mode with
  | none =>
    (e2ReadSpec hst A hT).bind' fun c0 ↦ (e2ReadsSpecT hst A hT (count - 2)).bind' fun tail ↦
      (Spec.ret (c0 :: (claim + sumF tail) :: tail)).mono
        (fun _ h ↦ ⟨by simp [h.1]; omega, split_noneF c0 claim tail, h.2⟩) (fun _ _ h ↦ h)
        le_rfl le_rfl le_rfl
  | some r =>
    Spec.congr (p := e2Reads (count - 2 + 1) >>= fun tail ↦
        pure ((claim + r * sumF tail) :: tail)) (by
          rw [show count - 2 + 1 = count - 1 by omega]; rfl) <|
      (e2ReadsSpec hst A hT (count - 2)).bind' fun tail ↦
        (Spec.ret ((claim + r * sumF tail) :: tail)).mono
          (fun _ h ↦ ⟨by simp [h.1]; omega, split_someF r claim tail, h.2⟩) (fun _ _ h ↦ h)
          le_rfl le_rfl le_rfl

end Reads

section Doom

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- The witness of `doomE2Sample`: the nonce (`doomRead`, follower `L₀ · e + T`), the answer
(`doomSample` on "accepted and alive"), the proof of work (`Spec.require`), the value. -/
noncomputable def doomE2SampleSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g : ℕ}
    (A : β → Prop) (A' : E2 → β → Prop) (e : ℝ≥0∞)
    (hesc : ∀ q, ¬ A q → avgE (fun c ↦ indE (powOK g c ∧ A' (e2OfE c) q)) ≤ e)
    (he : (L₀ : ℝ≥0∞) * e + T ≤ εmax) :
    Spec (e2Sample g) (Doomed C A) (fun y h ↦ Doomed C (A' y) h) εmax 0 T :=
  (doomRead hst A he).bind' fun _ ↦
    (doomSample (εmax := εmax) (T := T) hst hcard A (fun c q ↦ powOK g c ∧ A' (e2OfE c) q) e
      hesc).bind' fun c ↦
      (Spec.require (Post := fun _ h ↦ Doomed C (A' (e2OfE c)) h)
        (fun _ hd hp q hq ha ↦ hd q hq ⟨hp, ha⟩)).bind' fun _ ↦
        Spec.ret (Post := fun y h ↦ Doomed C (A' y) h) (e2OfE c)

/-- The witness of `coordG`, by recursion on `n` (the twin of `doomSampleN`). -/
noncomputable def coordGSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g : ℕ}
    (A : List E2 → β → Prop) (e : ℝ≥0∞)
    (hesc : ∀ acc q, ¬ A acc q → avgE (fun c ↦ indE (powOK g c ∧ A (acc ++ [e2OfE c]) q)) ≤ e)
    (he : (L₀ : ℝ≥0∞) * e + T ≤ εmax) :
    (n : ℕ) → (acc : List E2) →
      Spec (e2Samples g (n + 1)) (Doomed C (A acc))
        (fun l h ↦ l.length = n + 1 ∧ Doomed C (A (acc ++ l)) h) εmax 0 T
  | 0, acc => (doomE2SampleSpec hst hcard (A acc) (fun y ↦ A (acc ++ [y])) e (hesc acc) he).bind'
      fun x ↦ (Spec.ret (Post := fun xs h ↦ xs = [] ∧ Doomed C (A (acc ++ [x])) h) []).mono
        (fun _ hd ↦ ⟨rfl, hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind' fun xs ↦
          (Spec.ret (x :: xs)).mono (fun _ h ↦ ⟨by simp [h.1], by simpa [h.1] using h.2⟩)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, acc => (doomE2SampleSpec hst hcard (A acc) (fun y ↦ A (acc ++ [y])) e (hesc acc)
      he).bind' fun x ↦
        ((coordGSpec hst hcard A e hesc he n (acc ++ [x])).mono (fun _ h ↦ h) (fun _ _ h ↦ h)
          le_rfl zero_le le_rfl).bind' fun xs ↦
          (Spec.ret (x :: xs)).mono (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- The witness of `sumcheckRoundG` (the twin of `sumcheckSpec`). -/
noncomputable def sumcheckGSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    {Fm : β → List E2 → E2} {d N : ℕ} (hF : PlainFamilyF Fm d N) {count : ℕ} (hc : 2 ≤ count)
    (hcd : count - 1 ≤ d) {g : ℕ} (hg : g ≤ 64) (he : (L₀ : ℝ≥0∞) * errG g d + T ≤ εmax) :
    (n : ℕ) → (acc : List E2) → (claim : E2) → acc.length + n ≤ N →
      Spec (sumcheckE2 g claim count (List.replicate n none))
        (Doomed C (fun q ↦ claim = Fm q acc ∧ R q))
        (fun res h ↦ res.1.length = n ∧ Doomed C (fun q ↦ res.2 = Fm q (acc ++ res.1) ∧ R q) h)
        εmax T T
  | 0, acc, claim, _ =>
    (Spec.ret (Post := fun (res : List E2 × E2) h ↦ res.1.length = 0 ∧
        Doomed C (fun q ↦ res.2 = Fm q (acc ++ res.1) ∧ R q) h) ([], claim)).mono
      (fun _ h ↦ ⟨rfl, by simpa using h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, acc, claim, hN => by
    refine ((roundSpecE2 (T := 0) hst _ zero_le count hc claim none).mono
      (fun _ h ↦ h) (fun msg h (hm : msg.length = count ∧ _ ∧ _) ↦ hm) le_rfl zero_le
      le_rfl).bind' fun msg ↦ ?_
    by_cases hm : msg.length = count
    · refine ((doomE2SampleSpec (εmax := εmax) (T := T) hst hcard
        (fun q ↦ (∀ x, polyEvalF msg x = Fm q (acc ++ [x])) ∧ R q)
        (fun y q ↦ polyEvalF msg y = Fm q (acc ++ [y]) ∧ R q) (errG g d)
        (fun q hq ↦ plainG_escape hg hF R (by omega) (by omega) q hq) he).mono
          (fun h (hh : msg.length = count ∧
              RoundSplitF none claim (polyEvalF msg 0) (polyEvalF msg 1) ∧
              Doomed C (fun q ↦ claim = Fm q acc ∧ R q) h) ↦
            Doomed.mono hh.2.2 fun q ⟨hall, hR⟩ ↦ ⟨by
              have hs := hh.2.1
              rw [RoundSplitF, hall, hall] at hs
              rw [← hs]
              exact (hF q acc (by omega)).2.symm, hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
      refine (sumcheckGSpec hst hcard R hF hc hcd hg he n (acc ++ [c]) (polyEvalF msg c)
        (by simp; omega)).bind' fun res ↦ ?_
      exact (Spec.ret (c :: res.1, res.2)).mono
        (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h ↦ hm h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Doom

end Lvm.E2V

end ScopeLvmE2VSample

section ScopeLvmE2VWireAlg
-- New for lvm2 S1 (E2-F, E2F-V): the multilinear algebra of the wiring and slot phases over a field `F`
-- (`LvmKeccakMultilinear`'s `eqAt`/`bitsE` lemmas, `LvmKeccakOpenOut`'s `cubeSum`/`col_split`, `LvmWireSpec`'s
-- slot family), generic in `F` for the `E2` front.

/-!
# Equality weights, cube sums and slot families over `F`

* `eqAtF_mod`, `eqAtF_append`, `bitsF`, `sum_eqAtF_bitsF` (characteristic two);
* `cubeSumF`, `cube_plainFamilyF`, `polyLEF_eqAtF`, `polyLEF_mle`, `col_splitF`;
* the slot family `slotFF` (`slotFF_plain`, `slotFF_nil`, `slotFF_end`) and `slices_slotF`.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters Polynomial Finset

section

variable {F : Type} [Field F]

/-! ## Lists and sums -/

theorem sumF_map_range (f : ℕ → F) (n : ℕ) : sumF ((List.range n).map f) = ∑ i ∈ range n, f i := by
  rw [sumF_eq_sum]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- Finite sums of polynomial functions. -/
theorem PolyLEF.sum {d : ℕ} {ι : Type} (s : Finset ι) {G : ι → F → F}
    (h : ∀ i ∈ s, PolyLEF d (G i)) : PolyLEF d fun x ↦ ∑ i ∈ s, G i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (PolyLEF.const d 0).congr fun x ↦ by simp
  | insert a s ha ih =>
    refine (PolyLEF.add (h a (by simp)) (ih fun i hi ↦ h i (by simp [hi]))).congr fun x ↦ ?_
    rw [Finset.sum_insert ha]

/-- Sums over `2N` indices pair them. -/
theorem sum_range_two_mulW {M : Type*} [AddCommMonoid M] (G : ℕ → M) : ∀ N : ℕ,
    ∑ w ∈ range (2 * N), G w = ∑ w ∈ range N, (G (2 * w) + G (2 * w + 1))
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mulW G N, Finset.sum_range_succ, add_assoc]

theorem sum_cube_succW {M : Type*} [AddCommMonoid M] (m : ℕ) (G : ℕ → M) :
    ∑ w ∈ range (2 ^ (m + 1)), G w = ∑ w ∈ range (2 ^ m), (G (2 * w) + G (2 * w + 1)) := by
  rw [pow_succ, mul_comm, sum_range_two_mulW]

/-- A sum over `a·b` indices, the low `a` first. -/
theorem sum_range_mulW {M : Type*} [AddCommMonoid M] (a b : ℕ) (G : ℕ → M) :
    ∑ n ∈ range (a * b), G n = ∑ o ∈ range b, ∑ x ∈ range a, G (x + a * o) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    exact congrArg _ (Finset.sum_congr rfl fun x _ ↦ by rw [add_comm])

/-! ## Equality weights -/

@[simp] theorem eqAtF_nil (w : ℕ) : eqAtF ([] : List F) w = 1 := rfl

theorem eqAtF_succ (r : F) (rs : List F) (w : ℕ) :
    eqAtF (r :: rs) w = (if w % 2 = 1 then r else 1 + r) * eqAtF rs (w / 2) := rfl

/-- Only the low `|pt|` bits matter. -/
theorem eqAtF_mod : ∀ (pt : List F) (w : ℕ), eqAtF pt w = eqAtF pt (w % 2 ^ pt.length)
  | [], _ => rfl
  | r :: rs, w => by
    rw [eqAtF_succ, eqAtF_succ, List.length_cons, pow_succ, mul_comm (2 ^ rs.length) 2,
      Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ← eqAtF_mod rs]

/-- A point split in two. -/
theorem eqAtF_append : ∀ (a b : List F) (w : ℕ),
    eqAtF (a ++ b) w = eqAtF a w * eqAtF b (w / 2 ^ a.length)
  | [], b, w => by simp
  | r :: a, b, w => by
    rw [List.cons_append, eqAtF_succ, eqAtF_succ, eqAtF_append a b, List.length_cons, pow_succ,
      Nat.div_div_eq_div_mul, mul_comm (2 ^ a.length) 2, mul_assoc]

/-- The cube point of index `z`, `m` coordinates, the lowest bit first. -/
def bitsF : ℕ → ℕ → List F
  | _, 0 => []
  | z, m + 1 => (if z % 2 = 1 then 1 else 0) :: bitsF (z / 2) m

@[simp] theorem bitsF_length : ∀ (z m : ℕ), (bitsF z m : List F).length = m
  | _, 0 => rfl
  | z, m + 1 => by simp [bitsF, bitsF_length (z / 2) m]

theorem bitsF_two_mul (z m : ℕ) : (bitsF (2 * z) (m + 1) : List F) = 0 :: bitsF z m := by
  simp [bitsF, Nat.mul_mod_right, Nat.mul_div_cancel_left z (by norm_num : 0 < 2)]

theorem bitsF_two_mul_add_one (z m : ℕ) : (bitsF (2 * z + 1) (m + 1) : List F) = 1 :: bitsF z m := by
  have h1 : (2 * z + 1) % 2 = 1 := by (clear * - z; omega)
  have h2 : (2 * z + 1) / 2 = z := by (clear * - z h1; omega)
  simp [bitsF, h1, h2]

/-- An equality weight is affine in each coordinate. -/
theorem polyLEF_eqAtF (pre post : List F) (w : ℕ) :
    PolyLEF 1 fun x ↦ eqAtF (pre ++ x :: post) w := by
  have h : ∀ x, eqAtF (pre ++ x :: post) w =
      eqAtF pre w * eqAtF post (w / 2 ^ pre.length / 2) *
        (if w / 2 ^ pre.length % 2 = 1 then x else 1 + x) := by
    intro x
    rw [eqAtF_append, eqAtF_succ]
    ring
  refine PolyLEF.congr ?_ fun x ↦ (h x).symm
  split_ifs
  · exact (PolyLEF.const_mul PolyLEF.id
      (eqAtF pre w * eqAtF post (w / 2 ^ pre.length / 2))).congr fun x ↦ rfl
  · exact (PolyLEF.const_mul (PolyLEF.affine 1 1)
      (eqAtF pre w * eqAtF post (w / 2 ^ pre.length / 2))).congr fun x ↦ by ring

/-- A multilinear extension is affine in each coordinate. -/
theorem polyLEF_mle (pre post : List F) (N : ℕ) (f : ℕ → F) :
    PolyLEF 1 fun x ↦ ∑ w ∈ range N, eqAtF (pre ++ x :: post) w * f w :=
  PolyLEF.sum _ fun w _ ↦ ((PolyLEF.mul (polyLEF_eqAtF pre post w) (PolyLEF.const 0 (f w))).mono
    (by (clear * -; omega))).congr fun _ ↦ rfl

/-- A product of two multilinear extensions has degree two in each coordinate. -/
theorem polyLEF_mle_mul (f g : ℕ → F) (N M : ℕ) (pre post : List F) :
    PolyLEF 2 fun x ↦ (∑ o ∈ range N, eqAtF (pre ++ x :: post) o * f o) *
      ∑ o ∈ range M, eqAtF (pre ++ x :: post) o * g o :=
  PolyLEF.mul (polyLEF_mle pre post N f) (polyLEF_mle pre post M g)

/-- **The column's multilinear extension**, low bits first. -/
theorem col_splitF {h : ℕ} {a s : List F} (ha : a.length = h) (G : ℕ → F) :
    ∑ n ∈ range (2 ^ (h + s.length)), eqAtF (a ++ s) n * G n =
      ∑ o ∈ range (2 ^ s.length), eqAtF s o * ∑ x ∈ range (2 ^ h), eqAtF a x * G (x + 2 ^ h * o) := by
  rw [pow_add, sum_range_mulW]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  have hd : (x + 2 ^ h * o) / 2 ^ h = o := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
  have hmod : (x + 2 ^ h * o) % 2 ^ h = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
  rw [eqAtF_append, ha, hd, eqAtF_mod a, ha, hmod]
  ring

/-! ## Sums over the cube -/

/-- The sum over the remaining cube of `φ`, the first coordinates bound to `acc`. -/
def cubeSumF (φ : List F → F) (n : ℕ) (acc : List F) : F :=
  ∑ u ∈ range (2 ^ (n - acc.length)), φ (acc ++ bitsF u (n - acc.length))

theorem cube_plainFamilyF {β : Type} (φ : β → List F → F) {d : ℕ} (n : ℕ)
    (hφ : ∀ q pre post, PolyLEF d fun x ↦ φ q (pre ++ x :: post)) :
    PlainFamilyF (fun q acc ↦ cubeSumF (φ q) n acc) d n := by
  intro q acc hacc
  have hm : n - acc.length = (n - (acc.length + 1)) + 1 := by (clear * - n F acc hacc; omega)
  refine ⟨?_, ?_⟩
  · have e : ∀ x, cubeSumF (φ q) n (acc ++ [x]) =
        ∑ u ∈ range (2 ^ (n - (acc.length + 1))), φ q (acc ++ x :: bitsF u (n - (acc.length + 1))) := by
      intro x
      simp only [cubeSumF, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    exact PolyLEF.congr (f := fun x ↦ ∑ u ∈ range (2 ^ (n - (acc.length + 1))),
      φ q (acc ++ x :: bitsF u (n - (acc.length + 1)))) (PolyLEF.sum _ fun u _ ↦ hφ q acc _)
      fun x ↦ (e x).symm
  · simp only [cubeSumF, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsF_two_mul, bitsF_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

theorem cubeSumF_nil (φ : List F → F) (n : ℕ) :
    cubeSumF φ n [] = ∑ u ∈ range (2 ^ n), φ (bitsF u n) := by
  simp [cubeSumF]

theorem cubeSumF_full (φ : List F → F) {n : ℕ} {acc : List F} (h : acc.length = n) :
    cubeSumF φ n acc = φ acc := by
  rw [cubeSumF, h, Nat.sub_self]
  simp [bitsF]

/-! ## Characteristic two: cube points -/

variable [CharP F 2]

/-- **Equality weights at a cube point** pick the index. -/
theorem eqAtF_bitsF_lt : ∀ {m z w : ℕ}, z < 2 ^ m → w < 2 ^ m →
    eqAtF (bitsF z m : List F) w = if w = z then 1 else 0
  | 0, z, w, hz, hw => by
    have : z = 0 := by simpa using hz
    have : w = 0 := by simpa using hw
    subst z; subst w; simp [bitsF]
  | m + 1, z, w, hz, hw => by
    rw [bitsF, eqAtF_succ, eqAtF_bitsF_lt (m := m) (by rw [pow_succ] at hz; (clear * - z m w hz; omega))
      (by rw [pow_succ] at hw; (clear * - w m z hw; omega))]
    have key : w = z ↔ (w % 2 = z % 2 ∧ w / 2 = z / 2) := by (clear * - w z m; omega)
    by_cases h : w / 2 = z / 2
    · rcases Nat.mod_two_eq_zero_or_one z with hz2 | hz2 <;>
        rcases Nat.mod_two_eq_zero_or_one w with hw2 | hw2 <;>
        simp [hz2, hw2, h, key, CharTwo.add_self_eq_zero]
    · simp [h, key]

/-- A sum weighted by equality weights at a cube point picks the index. -/
theorem sum_eqAtF_bitsF {m z : ℕ} (hz : z < 2 ^ m) (G : ℕ → F) :
    ∑ w ∈ range (2 ^ m), eqAtF (bitsF z m : List F) w * G w = G z := by
  rw [Finset.sum_eq_single z]
  · rw [eqAtF_bitsF_lt hz hz, ite_eq_left rfl, one_mul]
  · intro w hw hne
    rw [eqAtF_bitsF_lt hz (Finset.mem_range.1 hw), ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hz) h

end

end Lvm.E2V

end ScopeLvmE2VWireAlg
