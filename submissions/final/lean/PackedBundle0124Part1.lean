import PackedBundle0112
import LvmWhirWeights
import LvmKeccakRmfeLit
import PackedBundle0102
import PackedBundle0059
import PackedBundle0048Part1

section BroadPackedBundle0118
section ScopeLvmKeccakLayerSum
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/LayerSum.lean` (formal rev 40f877dc) as `LvmKeccakLayerSum` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.LayerSum

  The algebra of a layer's sumchecks: the pack and segment rounds and the position rounds as
  sumcheck families, the final check's terms, and the batched claim on the states before the
  round, through the transpose of the linear map.
-/




-- ===== merged from `LvmKeccakRmfe` (GOLF module merge: `LvmKeccakRmfe.lean` is now a stub importing `LvmKeccakLayerSum`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/Rmfe.lean` (formal rev 40f877dc) as `LvmKeccakRmfe` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.Rmfe

  The reverse multiplication-friendly embedding of `verifyKeccak`: the verifier's `RMFE_EMBED`
  and `RMFE_PROJECT` as literals, the product property checked by the kernel, and its reading
  over `E`: the projection of a product of two embeddings is the AND of what they embed.
-/

/-!
# The embedding

`RMFE_EMBED` and `RMFE_PROJECT` (`crates/verifier/src/keccak.rs:22-46`, `rmfe`) are sixteen binary
polynomials `emb_a` of degree at most `23` (`rmfeEmbed`) and sixteen masks over the `47`
coefficients of a product (`rmfeProject`); the lemma of `doc/leanvm` §`keccak:rmfe-proof` is that
the parity of `mask_i ∧ (emb(u)·emb(v))` is `u_i ∧ v_i`. By bilinearity it is enough on unit
vectors:

* `rmfeOk_lit` (kernel, in `LvmKeccakRmfeLit` with the literals): for all `a, b, i < 16`, the
  parity of the masked coefficients of the carry-less product `emb_a · emb_b` is `[i = a = b]`; `rmfe_carryless` states it with the
  verifier's own `carryless` and `bitParity`;
* `embP a`, the embedding as a polynomial over `E` with `0/1` coefficients, and `projE`, the
  projection of a polynomial with `E` coefficients (the masked sum of its coefficients);
* `projE_embP_mul`: `projE_i (embP a · embP b) = [i = a = b]` in `E` (characteristic two:
  a coefficient of the product over `E` is the parity of the carry-less one);
* `projE_bilin`: for `E`-combinations, `projE_i ((Σ_a u_a emb_a)(Σ_b v_b emb_b)) = u_i v_i`;
* `keccakInstanceWeights_getD`: the verifier's instance weights at `s` are `emb_a(s)`;
* `projected_eq`: the verifier's projected value `Σ_c (Σ_{i : mask_i ∋ c} μ_i) · G_c` is
  `Σ_i μ_i · projE_i(G)`.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Complete Finset Polynomial

section

/-! ## The kernel check (`LvmKeccakRmfeLit`), at the verifier's tables -/

theorem rmfeOk_at {a b i : ℕ} (ha : a < 16) (hb : b < 16) (hi : i < 16) :
    parityL (rmfeProject.getD i 0)
      (mulGF2 (bitsFrom (rmfeEmbed.getD a 0) 24) (bitsFrom (rmfeEmbed.getD b 0) 24)) =
        (i == a && a == b) := by
  rw [rmfeEmbed_eq, rmfeProject_eq]
  exact rmfeOk_lit_at ha hb hi

/-! ## Binary polynomials over `E` -/

/-- A binary polynomial, coefficient list lowest first, over `E`. -/
noncomputable def polyOfBits : List Bool → E[X]
  | [] => 0
  | b :: l => C (bitE b) + X * polyOfBits l

theorem coeff_polyOfBits : ∀ (l : List Bool) (c : ℕ),
    (polyOfBits l).coeff c = bitE (l.getD c false)
  | [], c => by simp [polyOfBits]
  | b :: l, 0 => by simp [polyOfBits]
  | b :: l, c + 1 => by simp [polyOfBits, coeff_polyOfBits l c]

theorem polyOfBits_xorL : ∀ A B : List Bool, polyOfBits (xorL A B) = polyOfBits A + polyOfBits B
  | [], l => by simp [xorL, polyOfBits]
  | x :: xs, [] => by simp [xorL, polyOfBits]
  | x :: xs, y :: ys => by
    simp only [xorL, polyOfBits, polyOfBits_xorL xs ys, bitE_xor, C_add]
    ring

theorem polyOfBits_mulGF2 : ∀ A B : List Bool,
    polyOfBits (mulGF2 A B) = polyOfBits A * polyOfBits B
  | [], B => by simp [mulGF2, polyOfBits]
  | a :: A, B => by
    rw [mulGF2, polyOfBits_xorL]
    cases a <;> simp [polyOfBits, polyOfBits_mulGF2 A B] <;> ring

/-! ## The embedding and the projection over `E` -/

/-- `emb_a`, the embedding of the unit vector `a`, a polynomial of degree at most `23`. -/
noncomputable def embP (a : ℕ) : E[X] := polyOfBits (bitsFrom (rmfeEmbed.getD a 0) 24)

theorem embP_coeff (a c : ℕ) :
    (embP a).coeff c = if c < 24 then bitE ((rmfeEmbed.getD a 0).testBit c) else 0 := by
  rw [embP, coeff_polyOfBits, bitsFrom_getD]
  by_cases h : c < 24 <;> simp [h]

theorem embP_natDegree (a : ℕ) : (embP a).natDegree ≤ 23 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro c hc
  rw [embP_coeff, ite_eq_right (by exact_mod_cast (show ¬ c < 24 by omega))]

/-- The projection to bit `mask`: the sum of the masked coefficients among the first `47`. -/
noncomputable def projE (mask : ℕ) (P : E[X]) : E :=
  ∑ c ∈ range 47, if mask.testBit c then P.coeff c else 0

theorem projE_add (mask : ℕ) (P Q : E[X]) : projE mask (P + Q) = projE mask P + projE mask Q := by
  simp only [projE, coeff_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> simp

theorem projE_C_mul (mask : ℕ) (a : E) (P : E[X]) : projE mask (C a * P) = a * projE mask P := by
  simp only [projE, coeff_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> simp

theorem projE_sum {ι : Type} (mask : ℕ) (s : Finset ι) (P : ι → E[X]) :
    projE mask (∑ i ∈ s, P i) = ∑ i ∈ s, projE mask (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [projE]
  | insert a s ha ih => rw [Finset.sum_insert ha, projE_add, ih, Finset.sum_insert ha]

theorem sum_bitE_xor (f : ℕ → Bool) (n : ℕ) :
    ∑ c ∈ range n, bitE (f c) = bitE ((List.range n).foldl (fun acc c ↦ acc ^^ f c) false) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.foldl_concat, bitE_xor]

/-- **The embedding lemma over `E`**: the projection to bit `i` of `emb_a · emb_b` is
`[i = a = b]`. -/
theorem projE_embP_mul {i a b : ℕ} (hi : i < 16) (ha : a < 16) (hb : b < 16) :
    projE (rmfeProject.getD i 0) (embP a * embP b) = if i = a ∧ a = b then 1 else 0 := by
  rw [embP, embP, ← polyOfBits_mulGF2]
  unfold projE
  simp_rw [coeff_polyOfBits]
  have h : ∀ c, (if (rmfeProject.getD i 0).testBit c then
      bitE ((mulGF2 (bitsFrom (rmfeEmbed.getD a 0) 24) (bitsFrom (rmfeEmbed.getD b 0) 24)).getD
        c false) else 0) =
      bitE ((rmfeProject.getD i 0).testBit c &&
        (mulGF2 (bitsFrom (rmfeEmbed.getD a 0) 24) (bitsFrom (rmfeEmbed.getD b 0) 24)).getD
          c false) := by
    intro c
    cases (rmfeProject.getD i 0).testBit c <;> simp
  simp_rw [h]
  rw [sum_bitE_xor]
  have := rmfeOk_at ha hb hi
  unfold parityL at this
  rw [this]
  by_cases h2 : a = b
  · subst h2
    by_cases h1 : i = a
    · subst h1; simp
    · have h3 : (i == a) = false := by simpa using h1
      simp [h3, h1]
  · have : (a == b) = false := by simpa using h2
    simp [this, h2]

/-- **Bilinearity**: the projection to bit `i` of a product of two combinations of the
embeddings is the product of their `i`-th weights. -/
theorem projE_bilin {i : ℕ} (hi : i < 16) (u v : ℕ → E) :
    projE (rmfeProject.getD i 0)
      ((∑ a ∈ range 16, C (u a) * embP a) * (∑ b ∈ range 16, C (v b) * embP b)) = u i * v i := by
  rw [Finset.sum_mul_sum, projE_sum]
  have h : ∀ a ∈ range 16, projE (rmfeProject.getD i 0)
      (∑ b ∈ range 16, C (u a) * embP a * (C (v b) * embP b)) =
        if a = i then u i * v i else 0 := by
    intro a ha
    rw [projE_sum]
    have h2 : ∀ b ∈ range 16, projE (rmfeProject.getD i 0) (C (u a) * embP a * (C (v b) * embP b)) =
        u a * v b * (if i = a ∧ a = b then 1 else 0) := by
      intro b hb
      rw [show C (u a) * embP a * (C (v b) * embP b) = C (u a * v b) * (embP a * embP b) by
        rw [C_mul]; ring, projE_C_mul, projE_embP_mul hi (Finset.mem_range.1 ha)
          (Finset.mem_range.1 hb)]
    rw [Finset.sum_congr rfl h2]
    by_cases hai : a = i
    · subst hai
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb]) (fun h ↦ absurd ha h)]
      simp
    · rw [ite_eq_right hai]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hai]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' (range 16) i, ite_eq_left (Finset.mem_range.2 hi)]

/-! ## The verifier's sums -/

theorem sumE_filterMap_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → E) :
    sumE ((List.range n).filterMap fun b ↦ if p b then some (f b) else none) =
      ∑ b ∈ range n, if p b then f b else 0 := by
  rw [sumE_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.sum_append, ih, Finset.sum_range_succ]
    by_cases h : p n <;> simp [h]

theorem powersFrom_getD (acc base : E) : ∀ (n b : ℕ), b < n →
    (powersFrom acc base n).getD b 0 = acc * base ^ b
  | n + 1, 0, _ => by simp [powersFrom]
  | n + 1, b + 1, h => by
    rw [powersFrom, List.getD_cons_succ, powersFrom_getD _ base n b (by omega), pow_succ]
    ring

theorem powers_getD (base : E) {n b : ℕ} (h : b < n) : (powers base n).getD b 0 = base ^ b := by
  rw [powers, powersFrom_getD 1 base n b h, one_mul]

theorem embP_eval (a : ℕ) (s : E) :
    (embP a).eval s = ∑ b ∈ range 24, if (rmfeEmbed.getD a 0).testBit b then s ^ b else 0 := by
  rw [eval_eq_sum_range' (n := 24) (by have := embP_natDegree a; omega)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [embP_coeff, ite_eq_left (Finset.mem_range.1 hb)]
  cases (rmfeEmbed.getD a 0).testBit b <;> simp

theorem keccakInstanceWeights_length (s : E) : (keccakInstanceWeights s).length = 16 := by
  simp [keccakInstanceWeights, rmfeEmbed_length]

/-- **The instance weights at `s`** are the embeddings' values there, `emb_a(s)`. -/
theorem keccakInstanceWeights_getD (s : E) {a : ℕ} (ha : a < 16) :
    (keccakInstanceWeights s).getD a 0 = (embP a).eval s := by
  have hl : a < rmfeEmbed.length := by rw [rmfeEmbed_length]; exact ha
  rw [embP_eval, keccakInstanceWeights, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hl, List.getD_eq_getElem _ 0 hl]
  simp only [Option.map_some, Option.getD_some]
  rw [sumE_filterMap_range, show embedBits = 24 from rfl]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [powers_getD s (Finset.mem_range.1 hb)]

theorem sumE_zip_filterMap (p : ℕ → Prop) [DecidablePred p] :
    ∀ (l₁ : List E) (l₂ : List ℕ), l₁.length = l₂.length →
      sumE ((List.zip l₁ l₂).filterMap fun x ↦ if p x.2 then some x.1 else none) =
        ∑ i ∈ range l₁.length, if p (l₂.getD i 0) then l₁.getD i 0 else 0
  | [], [], _ => by simp [sumE]
  | x :: l₁, y :: l₂, h => by
    rw [List.zip_cons_cons, List.length_cons, Finset.sum_range_succ']
    have ih := sumE_zip_filterMap p l₁ l₂ (by simpa using h)
    rw [sumE_eq_sum] at ih ⊢
    by_cases hp : p y
    · simp only [List.filterMap_cons, hp, ite_true, List.sum_cons, ih, List.getD_cons_succ,
        List.getD_cons_zero]
      ring
    · simp only [List.filterMap_cons, hp, ite_false, ih, List.getD_cons_succ, List.getD_cons_zero,
        add_zero]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **The verifier's projected value** (`keccak.rs:125-132`): `Σ_c (Σ_{i ∋ c} μ_i) · G_c` is
`Σ_i μ_i · projE_i(G)`, for coefficients `G_c = product[c]`. -/
theorem projected_eq (mu product : List E) (hmu : mu.length = 16) (G : E[X])
    (hG : ∀ c < 47, product.getD c 0 = G.coeff c) :
    sumE ((List.range productBits).map fun c ↦
      sumE ((List.zip mu rmfeProject).filterMap fun (m, mask) ↦
        if mask.testBit c then some m else none) * product.getD c 0) =
      ∑ i ∈ range 16, mu.getD i 0 * projE (rmfeProject.getD i 0) G := by
  rw [sumE_eq_sum, list_sum_range]
  have h : ∀ c ∈ range productBits, sumE ((List.zip mu rmfeProject).filterMap fun (m, mask) ↦
      if mask.testBit c then some m else none) * product.getD c 0 =
        ∑ i ∈ range 16, mu.getD i 0 * (if (rmfeProject.getD i 0).testBit c then G.coeff c else 0) := by
    intro c hc
    have e : (fun (x : E × ℕ) ↦ match x with | (m, mask) => if mask.testBit c then some m else none) =
        fun x ↦ if x.2.testBit c then some x.1 else none := by
      funext x; rfl
    rw [e, sumE_zip_filterMap (fun mask ↦ mask.testBit c) mu rmfeProject
      (by rw [hmu, rmfeProject_length]), hmu, Finset.sum_mul, hG c (Finset.mem_range.1 hc)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [projE, Finset.mul_sum]
  rfl

end
end LeanVM.Protocol.KeccakGkr
end
-- ===== end of `LvmKeccakRmfe` =====

-- ===== merged from `LvmKeccakLayerAlg` (GOLF module merge: `LvmKeccakLayerAlg.lean` is now a stub importing `LvmKeccakLayerSum`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/LayerAlg.lean` (formal rev 40f877dc) as `LvmKeccakLayerAlg` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.LayerAlg

  The algebra of a layer's first two steps: a claim on the states after a round, the honest
  product polynomial `G`, its projection (the round's χ and ι on the claim), and its value at
  the evaluation point.
-/

/-!
# A layer: the product polynomial

States are given by segment `m`, step `x` and position `j` (`States`). A claim
`(value, μ, point, w)` on states `st` (`ClaimTrue`, `doc/leanvm` eq. `keccak:eq:claim` with the
segment coordinate of §`keccak:segments`) is

  `value = Σ_{z < 2^(P+1)} eq(point, z) Σ_{i < 16} μ_i Σ_{j < 1600} w_j · st(m, x, j)`,

`z = y + 2^P·m` (pack `y`, segment `m`), step `x = i + 16y`. For a layer at `step`, the states
after the round are `roundB (layerRC step m)` of the states `T` before it (`afterRound`); with
`b = L(T)` the bits entering χ and `S_{z,j} = Σ_i b(z, i, j)·emb_i` the honest product polynomial
is (`Gpoly`, eq. `keccak:eq:product`)

  `G = Σ_z eq(point, z) Σ_j w_j (κ·S_{z,j} + (κ + S_{z,j+1})·S_{z,j+2})`,  `κ = Σ_i emb_i`.

* `claimSum_round`: the claim's sum on the states after the round is
  `Σ_i μ_i · projE_i(G) + (Σ_m eq(point_P, m)·ι_m(w)) · Σ_i μ_i` (eq. `keccak:eq:projection`);
* `iota_eq`: the verifier's `iota` is `Σ_m eq(point_P, m)·ι_m(w)`;
* `eval_Gpoly`: `G(s)` is the χ of the packs' states at `s` (eq. `keccak:eq:at-s`);
* `natDegree_Gpoly`: `G` has degree at most `46`.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Complete Finset Polynomial

section

/-! ## Claims -/

/-- States by segment, step and position. -/
abbrev States : Type := ℕ → ℕ → ℕ → Bool

/-- The state of the index `z` (pack `z mod 2^P`, segment `z / 2^P`) and instance `i`. -/
def stAt (st : States) (P z i : ℕ) : ℕ → Bool := st (z / 2 ^ P) (i + 16 * (z % 2 ^ P))

/-- A claim's sum on the states `st`. -/
def claimSum (st : States) (P : ℕ) (point mu w : List E) : E :=
  ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * ∑ i ∈ range 16, mu.getD i 0 *
    ∑ j ∈ range 1600, w.getD j 0 * bitE (stAt st P z i j)

/-- **A true claim** on the states `st`. -/
def ClaimTrue (st : States) (P : ℕ) (c : KeccakClaim) : Prop :=
  c.value = claimSum st P c.point c.mu c.weights

/-- A claim's sum reads the states at segments `0, 1` and positions below `1600` only. -/
theorem claimSum_congr {st st' : States} (P : ℕ)
    (h : ∀ m x j, m < 2 → j < 1600 → st m x j = st' m x j) (point mu w : List E) :
    claimSum st P point mu w = claimSum st' P point mu w := by
  unfold claimSum
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hm : z / 2 ^ P < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have := Finset.mem_range.1 hz
    rw [pow_succ] at this
    linarith
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun i _ ↦ congrArg (HMul.hMul _)
    (Finset.sum_congr rfl fun j hj ↦ ?_))
  rw [stAt, stAt, h _ _ _ hm (Finset.mem_range.1 hj)]

/-- The round constant of segment `m` at layer `step` (`crates/verifier/src/keccak.rs:137`): round
`12(m + 1) - step - 1`. -/
def layerRC (step m : ℕ) : UInt64 := keccakRC.getD (keccakDepth * (m + 1) - step - 1) 0

/-- The states after the layer's round. -/
def afterRound (T : States) (step : ℕ) : States := fun m x j ↦ roundB (layerRC step m) (T m x) j

/-! ## The product polynomial -/

/-- A pack's bits entering χ at position `j`, embedded: `Σ_i b(z, i, j)·emb_i`. -/
noncomputable def SP (T : States) (P z j : ℕ) : E[X] :=
  ∑ i ∈ range 16, C (bitE (Lb (stAt T P z i) j)) * embP i

/-- `κ = emb(1, …, 1)`. -/
noncomputable def kP : E[X] := ∑ i ∈ range 16, C 1 * embP i

/-- χ on the packs' embeddings at position `j`. -/
noncomputable def Gterm (T : States) (P z j : ℕ) : E[X] :=
  kP * SP T P z j + (kP + SP T P z (keccakAlong j 1)) * SP T P z (keccakAlong j 2)

/-- **The honest product polynomial**. -/
noncomputable def Gpoly (T : States) (P : ℕ) (point w : List E) : E[X] :=
  ∑ z ∈ range (2 ^ (P + 1)), C (eqAt point z) *
    ∑ j ∈ range 1600, C (w.getD j 0) * Gterm T P z j

theorem kP_add_SP (T : States) (P z j : ℕ) :
    kP + SP T P z j = ∑ i ∈ range 16, C (1 + bitE (Lb (stAt T P z i) j)) * embP i := by
  rw [kP, SP, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [C_add]; ring

/-- The projection of χ on the embeddings is χ on bits. -/
theorem projE_Gterm (T : States) (P z j : ℕ) {i : ℕ} (hi : i < 16) :
    projE (rmfeProject.getD i 0) (Gterm T P z j) = bitE (chiB (Lb (stAt T P z i)) j) := by
  rw [Gterm, projE_add, kP_add_SP, kP, SP, SP, projE_bilin hi, projE_bilin hi, chiB, bitE_xor,
    bitE_and, bitE_not, one_mul]

theorem projE_Gpoly (T : States) (P : ℕ) (point w : List E) {i : ℕ} (hi : i < 16) :
    projE (rmfeProject.getD i 0) (Gpoly T P point w) =
      ∑ z ∈ range (2 ^ (P + 1)), eqAt point z *
        ∑ j ∈ range 1600, w.getD j 0 * bitE (chiB (Lb (stAt T P z i)) j) := by
  rw [Gpoly, projE_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [projE_C_mul, projE_sum]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [projE_C_mul, projE_Gterm T P z j hi]

theorem natDegree_SP (T : States) (P z j : ℕ) : (SP T P z j).natDegree ≤ 23 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_le _ _).trans (embP_natDegree i)

theorem natDegree_kP : kP.natDegree ≤ 23 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_le _ _).trans (embP_natDegree i)

theorem natDegree_Gterm (T : States) (P z j : ℕ) : (Gterm T P z j).natDegree ≤ 46 := by
  unfold Gterm
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact natDegree_mul_le_of_le natDegree_kP (natDegree_SP T P z j)
  · exact natDegree_mul_le_of_le (natDegree_add_le_of_degree_le natDegree_kP (natDegree_SP _ _ _ _))
      (natDegree_SP T P z _)

theorem natDegree_Gpoly (T : States) (P : ℕ) (point w : List E) :
    (Gpoly T P point w).natDegree ≤ 46 :=
  natDegree_sum_le_of_forall_le _ _ fun z _ ↦ (natDegree_C_mul_le _ _).trans
    (natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_le _ _).trans
      (natDegree_Gterm T P z j))

/-! ## The projection check -/

/-- ι's weight: `Σ_{z < 64, RC bit z} w_z`. -/
def iotaW (rc : UInt64) (w : List E) : E :=
  ∑ z ∈ range 64, if rc.toNat.testBit z then w.getD z 0 else 0

theorem sum_iotaB (rc : UInt64) (w : List E) :
    ∑ j ∈ range 1600, w.getD j 0 * bitE (iotaB rc j) = iotaW rc w := by
  rw [show 1600 = 64 + 1536 from rfl, Finset.sum_range_add]
  have h2 : ∑ x ∈ range 1536, w.getD (64 + x) 0 * bitE (iotaB rc (64 + x)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [iotaB]
  rw [h2, add_zero, iotaW]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have e : rc.toNat.testBit z = rc.toBitVec.getLsbD z := rfl
  rw [iotaB, e]
  cases rc.toBitVec.getLsbD z <;> simp [hz']

/-- A sum over the (pack, segment) indices of a function of the segment. -/
theorem sum_segment {P : ℕ} {point : List E} (hpt : point.length = P + 1) (f : ℕ → E) :
    ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * f (z / 2 ^ P) =
      ∑ m ∈ range 2, eqAt (point.drop P) m * f m := by
  have hsplit : point = point.take P ++ point.drop P := (List.take_append_drop P point).symm
  have htl : (point.take P).length = P := by simp [hpt]
  rw [pow_succ, mul_comm, sum_range_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have h1 : ∀ y ∈ range (2 ^ P), eqAt point (2 ^ P * m + y) * f ((2 ^ P * m + y) / 2 ^ P) =
      eqAt (point.take P) y * (eqAt (point.drop P) m * f m) := by
    intro y hy
    have hy' := Finset.mem_range.1 hy
    have hd : (2 ^ P * m + y) / 2 ^ P = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy', zero_add]
    conv_lhs => rw [hsplit]
    rw [eqAt_append, htl, hd, eqAt_mod (point.take P), htl,
      Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy']
    ring
  have hs : ∑ y ∈ range (2 ^ P), eqAt (point.take P) y = 1 := by
    have := sum_eqAt (point.take P); rwa [htl] at this
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hs, one_mul]

/-- The claim's sum after the round: the projection of `G` and ι's known bits
(eq. `keccak:eq:projection`). -/
theorem claimSum_round (T : States) (step P : ℕ) (point mu w : List E)
    (hpt : point.length = P + 1) :
    claimSum (afterRound T step) P point mu w =
      ∑ i ∈ range 16, mu.getD i 0 * projE (rmfeProject.getD i 0) (Gpoly T P point w) +
        (∑ m ∈ range 2, eqAt (point.drop P) m * iotaW (layerRC step m) w) *
          ∑ i ∈ range 16, mu.getD i 0 := by
  have hb : ∀ z i j, bitE (stAt (afterRound T step) P z i j) =
      bitE (chiB (Lb (stAt T P z i)) j) + bitE (iotaB (layerRC step (z / 2 ^ P)) j) := by
    intro z i j
    rw [stAt, afterRound, roundB, bitE_xor]
    rfl
  have e1 : claimSum (afterRound T step) P point mu w =
      ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * ∑ i ∈ range 16, mu.getD i 0 *
        ∑ j ∈ range 1600, w.getD j 0 * bitE (chiB (Lb (stAt T P z i)) j) +
      ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * (∑ i ∈ range 16, mu.getD i 0) *
        iotaW (layerRC step (z / 2 ^ P)) w := by
    rw [claimSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have : ∑ i ∈ range 16, mu.getD i 0 * ∑ j ∈ range 1600, w.getD j 0 *
          bitE (stAt (afterRound T step) P z i j) =
        ∑ i ∈ range 16, mu.getD i 0 * ∑ j ∈ range 1600, w.getD j 0 *
          bitE (chiB (Lb (stAt T P z i)) j) +
        (∑ i ∈ range 16, mu.getD i 0) * iotaW (layerRC step (z / 2 ^ P)) w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hb, mul_add, Finset.sum_add_distrib, sum_iotaB]
    rw [this]
    ring
  have p1 : ∑ i ∈ range 16, mu.getD i 0 * projE (rmfeProject.getD i 0) (Gpoly T P point w) =
      ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * ∑ i ∈ range 16, mu.getD i 0 *
        ∑ j ∈ range 1600, w.getD j 0 * bitE (chiB (Lb (stAt T P z i)) j) := by
    have h : ∀ i ∈ range 16, mu.getD i 0 * projE (rmfeProject.getD i 0) (Gpoly T P point w) =
        mu.getD i 0 * ∑ z ∈ range (2 ^ (P + 1)), eqAt point z *
          ∑ j ∈ range 1600, w.getD j 0 * bitE (chiB (Lb (stAt T P z i)) j) :=
      fun i hi ↦ by rw [projE_Gpoly T P point w (Finset.mem_range.1 hi)]
    rw [Finset.sum_congr rfl h]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have p2 : ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * (∑ i ∈ range 16, mu.getD i 0) *
        iotaW (layerRC step (z / 2 ^ P)) w =
      (∑ m ∈ range 2, eqAt (point.drop P) m * iotaW (layerRC step m) w) *
        ∑ i ∈ range 16, mu.getD i 0 := by
    rw [← sum_segment hpt (fun m ↦ iotaW (layerRC step m) w), Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [e1, p1, p2]

/-- **The verifier's `iota`** (`keccak.rs:133-139`). -/
theorem iota_eq (step P : ℕ) (point w : List E) (hpt : point.length = P + 1) :
    sumE ((List.range keccakSegments).map fun segment ↦
      (eqKernel (point.drop P)).getD segment 0 *
        sumE ((List.range 64).filterMap fun z ↦
          if (keccakRC.getD (keccakDepth * (segment + 1) - step - 1) 0).toNat.testBit z then
            some (w.getD z 0) else none)) =
      ∑ m ∈ range 2, eqAt (point.drop P) m * iotaW (layerRC step m) w := by
  have hl : (point.drop P).length = 1 := by simp [hpt]
  rw [sumE_eq_sum, list_sum_range, show keccakSegments = 2 from rfl]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eqKernel_getD, hl, ite_eq_left (by simpa using hm), sumE_filterMap_range]
  rfl

/-! ## The value at the evaluation point -/

/-- A pack's state entering χ at `s`: `Σ_i emb_i(s)·b(z, i, j)`. -/
noncomputable def Shat0 (T : States) (P : ℕ) (s : E) (z j : ℕ) : E :=
  ∑ i ∈ range 16, (embP i).eval s * bitE (Lb (stAt T P z i) j)

/-- `κ(s) = Σ_i emb_i(s)`. -/
noncomputable def kappaAt (s : E) : E := ∑ i ∈ range 16, (embP i).eval s

/-- `eval_Gpoly` for any number `n` of bit positions (proved over a variable `n`: with the
literal `1600` the kernel took 25 s to check the same proof). -/
theorem eval_Gpoly_aux (T : States) (P : ℕ) (point w : List E) (s : E) (n : ℕ) :
    (∑ z ∈ range (2 ^ (P + 1)), C (eqAt point z) *
      ∑ j ∈ range n, C (w.getD j 0) * Gterm T P z j).eval s =
      ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * ∑ j ∈ range n, w.getD j 0 *
        (kappaAt s * Shat0 T P s z j + (kappaAt s + Shat0 T P s z (keccakAlong j 1)) *
          Shat0 T P s z (keccakAlong j 2)) := by
  have hS : ∀ z j, (SP T P z j).eval s = Shat0 T P s z j := fun z j ↦ by
    simp only [SP, Shat0, eval_finsetSum, eval_mul, eval_C]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hk : kP.eval s = kappaAt s := by
    simp only [kP, kappaAt, eval_finsetSum, eval_mul, eval_C, one_mul]
  simp only [Gterm, eval_finsetSum, eval_mul, eval_C, eval_add, hS, hk]

/-- **`G(s)`** is χ of the packs' states at `s` (eq. `keccak:eq:at-s`). -/
theorem eval_Gpoly (T : States) (P : ℕ) (point w : List E) (s : E) :
    (Gpoly T P point w).eval s =
      ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * ∑ j ∈ range 1600, w.getD j 0 *
        (kappaAt s * Shat0 T P s z j + (kappaAt s + Shat0 T P s z (keccakAlong j 1)) *
          Shat0 T P s z (keccakAlong j 2)) :=
  eval_Gpoly_aux T P point w s 1600

/-- The coefficients of `G`, as the honest prover sends them. -/
@[irreducible] noncomputable def gList (G : E[X]) : List E := (List.range 47).map G.coeff

theorem gList_length (G : E[X]) : (gList G).length = 47 := by simp [gList]

theorem gList_getD (G : E[X]) {c : ℕ} (hc : c < 47) : (gList G).getD c 0 = G.coeff c := by
  simp [gList, List.getD_eq_getElem?_getD, hc]

theorem polyEval_gList {G : E[X]} (hG : G.natDegree ≤ 46) (s : E) :
    polyEval (gList G) s = G.eval s := by
  rw [polyEval_eq_sum, gList_length, eval_eq_sum_range' (n := 47) (by omega)]
  exact Finset.sum_congr rfl fun c hc ↦ by rw [gList_getD G (Finset.mem_range.1 hc)]

end
end LeanVM.Protocol.KeccakGkr
end
-- ===== end of `LvmKeccakLayerAlg` =====

/-!
# A layer: the sumchecks and the next claim

After the evaluation point `s`, the packs' states at `s`, `Ŝ_j(z) = Σ_i emb_i(s)·b(z, i, j)`
(`Shat0`), are extended multilinearly in the (pack, segment) point (`Shat`), and

  `g(c) = Σ_j w_j (κ·Ŝ_j(c) + (κ + Ŝ_{j+1}(c))·Ŝ_{j+2}(c))`   (`gt`)

is the summand of the pack rounds (eq. `keccak:eq:after-packs`):

* `FP r acc = Σ_{z} eq(r_{≥|acc|}, z) · g(acc ++ z)` is an equality-mode family of degree two
  at `r` (`FP_eqFamily`), equal to `G(s)` before any challenge (`FP_nil`) and to `g(c)` after all
  (`FP_full`);
* with `c` bound, `FX acc = scale · Σ_u φ(acc ++ u)`,
  `φ(p) = W(p)·(κ·T_0(p) + (κ + T_1(p))·T_2(p))`, `W` and `T_k(p) = Σ_j eq(p, j)·Ŝ_{j+k}(c)` the
  multilinear extensions over the `11` position bits, is a plain family of degree three
  (`FX_plainFamily`), equal to `scale · g(c)` before any challenge (`FX_nil`); `dot_weights`: the
  verifier's `dot(eq[:1600], w)` is `W` (eq. `keccak:eq:terminal`);
* `batch_eq`: `T_0 + β(T_1 + βT_2)` at the position point is the claim's sum on the states before
  the round, with weights `keccakLinearTranspose` of the verifier's batched weights and instance
  weights `emb_i(s)` (eq. `keccak:eq:flat` and step 6).
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Complete Finset Polynomial

section

variable (T : States) (P : ℕ) (s : E) (w : List E)

/-! ## The pack and segment rounds -/

/-- The packs' states at `s`, extended multilinearly in the (pack, segment) point. -/
noncomputable def Shat (j : ℕ) (c : List E) : E :=
  ∑ z ∈ range (2 ^ (P + 1)), eqAt c z * Shat0 T P s z j

/-- χ of the packs' states at the point `c`. -/
noncomputable def gt (c : List E) : E :=
  ∑ j ∈ range 1600, w.getD j 0 * (kappaAt s * Shat T P s j c +
    (kappaAt s + Shat T P s (keccakAlong j 1) c) * Shat T P s (keccakAlong j 2) c)

/-- The pack and segment rounds' family at the claim's point `r`. -/
noncomputable def FP (r acc : List E) : E :=
  ∑ z ∈ range (2 ^ (P + 1 - acc.length)), eqAt (r.drop acc.length) z *
    gt T P s w (acc ++ bitsE z (P + 1 - acc.length))

theorem Shat_bitsE (j : ℕ) {z : ℕ} (hz : z < 2 ^ (P + 1)) :
    Shat T P s j (bitsE z (P + 1)) = Shat0 T P s z j :=
  sum_eqAt_bitsE hz _

/-- Before any challenge, the family is `G(s)`. -/
theorem FP_nil (r : List E) : FP T P s w r [] = (Gpoly T P r w).eval s := by
  rw [eval_Gpoly, FP]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, gt]
  have hz' := Finset.mem_range.1 hz
  simp only [Shat_bitsE T P s _ hz']

/-- After all the challenges, the family is `g(c)`. -/
theorem FP_full (r acc : List E) (hr : r.length = P + 1) (h : acc.length = P + 1) :
    FP T P s w r acc = gt T P s w acc := by
  rw [FP, h, Nat.sub_self, List.drop_eq_nil_of_le (by (clear * - hr; omega))]
  simp [bitsE]

theorem polyLE_Shat (pre post : List E) (j : ℕ) :
    PolyLE 1 fun x ↦ Shat T P s j (pre ++ x :: post) :=
  polyLE_mle pre post _ _

theorem polyLE_gt (pre post : List E) : PolyLE 2 fun x ↦ gt T P s w (pre ++ x :: post) := by
  refine PolyLE.sum _ fun j _ ↦ PolyLE.const_mul ?_ _
  refine PolyLE.add ((PolyLE.const_mul (polyLE_Shat T P s pre post j) _).mono (by norm_num)) ?_
  exact (PolyLE.mul ((PolyLE.add (PolyLE.const 1 _) (polyLE_Shat T P s pre post _)))
    (polyLE_Shat T P s pre post _))

/-- **The pack and segment rounds' family**: degree two, split by the equality weights. -/
theorem FP_eqFamily {β : Type} (Tq : β → States) (r : List E) (hr : r.length = P + 1) :
    EqFamily (fun q acc ↦ FP (Tq q) P s w r acc) r 2 := by
  intro q acc hacc
  have hm : P + 1 - acc.length = (P + 1 - (acc.length + 1)) + 1 := by omega
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FP (Tq q) P s w r (acc ++ [x]) =
        ∑ z ∈ range (2 ^ (P + 1 - (acc.length + 1))), eqAt (r.drop (acc.length + 1)) z *
          gt (Tq q) P s w (acc ++ x :: bitsE z (P + 1 - (acc.length + 1))) := by
      intro x
      simp only [FP, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLE.congr (f := fun x ↦ ∑ z ∈ range (2 ^ (P + 1 - (acc.length + 1))),
      eqAt (r.drop (acc.length + 1)) z *
        gt (Tq q) P s w (acc ++ x :: bitsE z (P + 1 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLE.sum _ fun z _ ↦ PolyLE.const_mul (polyLE_gt (Tq q) P s w acc _) _
  · simp only [FP, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succ, hdrop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [eqAt_cons, eqAt_cons, bitsE_two_mul, bitsE_two_mul_add_one]
    have h1 : 2 * z % 2 = 0 := by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
    have h2 : (2 * z + 1) % 2 = 1 := by (clear * - h1; omega)
    have h3 : 2 * z / 2 = z := by (clear * - h1; omega)
    have h4 : (2 * z + 1) / 2 = z := by (clear * - h1 h2; omega)
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false, List.append_assoc,
      List.singleton_append]
    ring

/-! ## The position rounds -/

/-- The packs' state at `c`, `k` columns along, extended over the position bits. -/
noncomputable def Tk (c : List E) (k : ℕ) (p : List E) : E :=
  ∑ j ∈ range 1600, eqAt p j * Shat T P s (keccakAlong j k) c

/-- The position weights, extended over the position bits. -/
noncomputable def Wt (p : List E) : E := ∑ j ∈ range 1600, eqAt p j * w.getD j 0

/-- The position rounds' summand. -/
noncomputable def phi (c p : List E) : E :=
  Wt w p * (kappaAt s * Tk T P s c 0 p + (kappaAt s + Tk T P s c 1 p) * Tk T P s c 2 p)

/-- The position rounds' family. -/
noncomputable def FX (c : List E) (scale : E) (acc : List E) : E :=
  scale * ∑ u ∈ range (2 ^ (11 - acc.length)), phi T P s w c (acc ++ bitsE u (11 - acc.length))

theorem sum1600_bitsE {u : ℕ} (hu : u < 2 ^ 11) (f : ℕ → E) :
    ∑ j ∈ range 1600, eqAt (bitsE u 11) j * f j = if u < 1600 then f u else 0 := by
  have h : ∀ j ∈ range 1600, eqAt (bitsE u 11) j * f j = if u = j then f j else 0 := by
    intro j hj
    rw [eqAt_bitsE_lt hu (by have := Finset.mem_range.1 hj; (clear * - this; omega))]
    by_cases h : j = u
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  simp

/-- Before any position challenge, the family is `scale · g(c)`. -/
theorem FX_nil (c : List E) (scale : E) : FX T P s w c scale [] = scale * gt T P s w c := by
  unfold FX
  refine congrArg (HMul.hMul _) ?_
  simp only [List.length_nil, Nat.sub_zero, List.nil_append]
  rw [show 2 ^ 11 = 1600 + 448 from rfl, Finset.sum_range_add]
  have hrest : ∑ x ∈ range 448, phi T P s w c (bitsE (1600 + x) 11) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [phi, Wt, sum1600_bitsE (by (clear * - hx'; omega)), ite_eq_right (by (clear * - hx'; omega)), zero_mul]
  rw [hrest, add_zero, gt]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [phi, Wt, Tk, Tk, Tk, sum1600_bitsE (by (clear * - hu'; omega)), sum1600_bitsE (by (clear * - hu'; omega)),
    sum1600_bitsE (by (clear * - hu'; omega)), sum1600_bitsE (by (clear * - hu'; omega)), ite_eq_left hu', ite_eq_left hu',
    ite_eq_left hu', ite_eq_left hu', keccakAlong_zero hu']

theorem FX_full (c : List E) (scale : E) (acc : List E) (h : acc.length = 11) :
    FX T P s w c scale acc = scale * phi T P s w c acc := by
  rw [FX, h, Nat.sub_self]
  simp [bitsE]

theorem polyLE_phi (c pre post : List E) : PolyLE 3 fun x ↦ phi T P s w c (pre ++ x :: post) := by
  unfold phi Wt Tk
  refine PolyLE.mul (d := 1) (d' := 2) (polyLE_mle pre post _ _) ?_
  refine PolyLE.add ((PolyLE.const_mul (polyLE_mle pre post _ _) _).mono (by norm_num)) ?_
  exact PolyLE.mul (PolyLE.add (PolyLE.const 1 _) (polyLE_mle pre post _ _))
    (polyLE_mle pre post _ _)

/-- **The position rounds' family**: degree three, plain. -/
theorem FX_plainFamily {β : Type} (Tq : β → States) (c : List E) (scale : E) :
    PlainFamily (fun q acc ↦ FX (Tq q) P s w c scale acc) 3 11 := by
  intro q acc hacc
  have hm : 11 - acc.length = (11 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FX (Tq q) P s w c scale (acc ++ [x]) =
        scale * ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
          phi (Tq q) P s w c (acc ++ x :: bitsE u (11 - (acc.length + 1))) := by
      intro x
      simp only [FX, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLE.congr (f := fun x ↦ scale * ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
      phi (Tq q) P s w c (acc ++ x :: bitsE u (11 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLE.const_mul (PolyLE.sum _ fun u _ ↦ polyLE_phi (Tq q) P s w c acc _) scale
  · simp only [FX, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succ, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [bitsE_two_mul, bitsE_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

/-- **The final check's weight**: the verifier's `dot(eq[:1600], w)` is `W`. -/
theorem dot_weights (p : List E) (hp : p.length = 11) (hw : w.length = 1600) :
    dot ((eqKernel p).take keccakBits) w = Wt w p := by
  rw [show keccakBits = w.length from hw.symm, dot_eqKernel p w (by rw [hp, hw]; norm_num), hw]
  rfl

/-! ## The batched claim -/

theorem list_sum_getD (l : List E) : l.sum = ∑ i ∈ range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']; simp [add_comm]

theorem kappa_eq (s : E) : sumE (keccakInstanceWeights s) = kappaAt s := by
  rw [sumE_eq_sum, list_sum_getD, keccakInstanceWeights_length, kappaAt]
  exact Finset.sum_congr rfl fun i hi ↦ keccakInstanceWeights_getD s (Finset.mem_range.1 hi)

/-- `T_k` with the shift moved onto the weights. -/
theorem Tk_shift (c p : List E) {k k' : ℕ} (hk : k + k' = 5) :
    Tk T P s c k p = ∑ j ∈ range 1600, eqAt p (keccakAlong j k') * Shat T P s j c := by
  unfold Tk
  calc ∑ j ∈ range 1600, eqAt p j * Shat T P s (keccakAlong j k) c
      = ∑ j ∈ range 1600, eqAt p (keccakAlong (keccakAlong j k) k') *
          Shat T P s (keccakAlong j k) c :=
        Finset.sum_congr rfl fun j _ ↦ by rw [keccakAlong_along hk]
    _ = _ := sum_perm 1600 (fun j ↦ keccakAlong j k) (fun j ↦ keccakAlong j k')
        (fun j hj ↦ keccakAlong_lt k hj) (fun j hj ↦ keccakAlong_lt k' hj)
        (fun j _ ↦ keccakAlong_along (by omega)) (fun j _ ↦ keccakAlong_along hk)
        (fun j ↦ eqAt p (keccakAlong j k') * Shat T P s j c)

/-- The verifier's batched weights (`crates/verifier/src/keccak.rs:184-189`). -/
def batchW (p : List E) (beta : E) : List E :=
  (List.range keccakBits).map fun j ↦ (eqKernel p).getD j 0 +
    beta * ((eqKernel p).getD (keccakAlong j 4) 0 + beta * (eqKernel p).getD (keccakAlong j 3) 0)

theorem batchW_getD (p : List E) (hp : p.length = 11) (beta : E) {j : ℕ} (hj : j < 1600) :
    (batchW p beta).getD j 0 =
      eqAt p j + beta * (eqAt p (keccakAlong j 4) + beta * eqAt p (keccakAlong j 3)) := by
  have hA : ∀ k, (eqKernel p).getD (keccakAlong j k) 0 = eqAt p (keccakAlong j k) :=
    fun k ↦ by rw [eqKernel_getD, hp, ite_eq_left (by have := keccakAlong_lt k hj; (clear * - this; omega))]
  rw [batchW, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simpa [keccakBits] using hj)]
  simp only [Option.map_some, Option.getD_some]
  rw [hA 4, hA 3, eqKernel_getD, hp, ite_eq_left (by (clear * - hj; omega))]

/-- **The batched claim** (eqs. `keccak:eq:flat` and step 6): `T_0 + β(T_1 + βT_2)` at the
position point is the claim's sum on the states before the round, at the pack point `c`, with
instance weights `emb_i(s)` and position weights `Lᵀ` of the batched weights. -/
theorem batch_eq (c p : List E) (hp : p.length = 11) (beta : E) :
    Tk T P s c 0 p + beta * (Tk T P s c 1 p + beta * Tk T P s c 2 p) =
      claimSum T P c (keccakInstanceWeights s) (keccakLinearTranspose (batchW p beta)) := by
  have h0 : Tk T P s c 0 p = ∑ j ∈ range 1600, eqAt p j * Shat T P s j c :=
    Finset.sum_congr rfl fun j hj ↦ by rw [keccakAlong_zero (Finset.mem_range.1 hj)]
  have hcomb : Tk T P s c 0 p + beta * (Tk T P s c 1 p + beta * Tk T P s c 2 p) =
      ∑ j ∈ range 1600, (batchW p beta).getD j 0 * Shat T P s j c := by
    rw [h0, Tk_shift T P s c p (show 1 + 4 = 5 from rfl),
      Tk_shift T P s c p (show 2 + 3 = 5 from rfl)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [batchW_getD p hp beta (Finset.mem_range.1 hj)]
    ring
  have step1 : ∑ j ∈ range 1600, (batchW p beta).getD j 0 * Shat T P s j c =
      ∑ z ∈ range (2 ^ (P + 1)), eqAt c z * ∑ i ∈ range 16, (embP i).eval s *
        ∑ j ∈ range 1600, (batchW p beta).getD j 0 * bitE (Lb (stAt T P z i) j) := by
    simp only [Shat, Shat0, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomb, step1, claimSum]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _)
    (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [transpose_bits, keccakInstanceWeights_getD s (Finset.mem_range.1 hi)]

end
end LeanVM.Protocol.KeccakGkr

end ScopeLvmKeccakLayerSum

section ScopeLvmWhirGroupEscape
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/GroupEscape.lean` (formal rev 40f877dc) as
-- `LvmWhirGroupEscape` for lvm (WP-7). Changed for the unique-decoding regime: the out-of-domain group
-- (`escRet_sampleN_le`) is cut; `escRet_queryFrag_le` becomes `escRet_queryFrag_le_ud` (the one candidate from the
-- list bound, escape `eQueryUd`); the final level's group starts from the residual's doom `FinViol`
-- (`escRet_queryFrag_le_finViol`); the positions are `samplePositions per` of commitment index `c`.
/-
  LeanVM.Protocol.Whir.Sound.GroupEscape

  The escape expectations of a WHIR level's query group (positions, `λ`, openings), in the form
  `Spec.ofNoMove` consumes, on a level with a next commitment and on the final level.
-/





-- ===== merged from `LvmWhirQueries` (GOLF module merge: `LvmWhirQueries.lean` is now a stub importing `LvmWhirGroupEscape`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Queries.lean` (formal rev 40f877dc) as `LvmWhirQueries`
-- for lvm (WP-7). Changed: the positions are lvm's `samplePositions per depth` (`per` positions per challenge, leanVM
-- `192 / depth`); the hypotheses `1 ≤ depth ≤ 192` become `1 ≤ per`, `per · depth ≤ 192`.
/-
  LeanVM.Protocol.Whir.Sound.Queries

  The query positions of the deployed WHIR verifier are i.i.d. uniform: `sample_queries` cuts each
  uniform 192-bit sample into disjoint chunks of `depth` bits, so all `t` positions land in a set
  of `a` columns with probability at most `(a / 2^depth)^t`.
-/

/-!
# Uniformity of the query positions

lvm's positions (`LeanVM.Protocol.Verifier.samplePositions per depth t`, leanVM's
`sample_queries`, `crates/verifier/src/whir.rs:75-90` at `40f877dc`, with `per` in place of
`192/depth`; BLUEPRINT §2.2: 8 positions per answer) draw samples `c ∈ E` and read `int(c)`
(`eToNat`, the three limbs as one 192-bit integer); the chunks `(int(c) >> (k·depth)) mod 2^depth`,
`k < min(per, remaining)`, are the positions.

* `eNatEquiv`: `eToNat` is a bijection `E ≃ [0, 2^192)` (three independent 64-bit limbs).
* `card_chunks`: of the `2^192` samples, exactly `2^(192 − n·depth)·a^n` have their first `n`
  chunks in a set `S` with `a` elements in `[0, 2^depth)`, for `n·depth ≤ 192`.
* `retExp_samplePositions_le`: the probability that all `t` positions land in `S` is at most
  `(a / 2^depth)^t`, for `1 ≤ per` and `per · depth ≤ 192`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram Finset
  LeanVM.Protocol.Whir

section

/-! ## `int(e)` is uniform on `[0, 2^192)` -/

/-- The limbs of a word as `64`-bit digits. -/
def limbDigits (e : E) : Fin 3 → Fin (2 ^ 64) := fun i ↦ (e.limb i).toBitVec.toFin

theorem limbDigits_injective : Function.Injective limbDigits := by
  intro e e' h
  refine E.ext fun i ↦ ?_
  have := congrFun h i
  simp only [limbDigits] at this
  exact BF64.toBitVec_injective (BitVec.toFin_inj.mp this)

/-- `int(e)` as a digit expansion. -/
theorem eToNat_eq (e : E) : eToNat e = (finFunctionFinEquiv (limbDigits e) : ℕ) := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_three]
  simp only [eToNat, kToNat, limbDigits, BitVec.val_toFin, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- **`int` is a bijection `E ≃ [0, 2^192)`.** -/
noncomputable def eNatEquiv : E ≃ Fin ((2 ^ 64) ^ 3) :=
  Equiv.ofBijective (fun e ↦ finFunctionFinEquiv (limbDigits e))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨finFunctionFinEquiv.injective.comp limbDigits_injective, by
        rw [card_E, Fintype.card_fin]; norm_num⟩)

theorem eNatEquiv_val (e : E) : (eNatEquiv e : ℕ) = eToNat e := by
  rw [eToNat_eq]; rfl

/-! ## Counting chunks -/

/-- Chunk `k` of `depth` bits of `x`. -/
def chunk (depth k x : ℕ) : ℕ := x / 2 ^ (k * depth) % 2 ^ depth

theorem chunk_eq_shiftRight (depth k x : ℕ) :
    (x >>> (k * depth)) % 2 ^ depth = chunk depth k x := by
  rw [Nat.shiftRight_eq_div_pow]; rfl

/-- The chunks of `x` below `n` digits are its base-`2^depth` digits. -/
theorem chunk_eq_digit (depth k x : ℕ) : chunk depth k x = x / (2 ^ depth) ^ k % 2 ^ depth := by
  rw [chunk, ← pow_mul, mul_comm]

/-- Adding a multiple of `(2^depth)^n` does not change the chunks below `n`. -/
theorem chunk_add_mul {depth n k : ℕ} (hk : k < n) (y u : ℕ) :
    chunk depth k (y + (2 ^ depth) ^ n * u) = chunk depth k y := by
  rw [chunk_eq_digit, chunk_eq_digit]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show (2 ^ depth) ^ (k + j + 1) * u = (2 ^ depth) ^ k * ((2 ^ depth) ^ (j + 1) * u) by ring,
    Nat.add_mul_div_left _ _ (by positivity), pow_succ, show
      (2 ^ depth) ^ j * 2 ^ depth * u = 2 ^ depth * ((2 ^ depth) ^ j * u) by ring,
    Nat.add_mul_mod_self_left]

/-- **The chunk count**: exactly `2^(192 − n·depth)·a^n` samples have their first `n` chunks in
`S`, with `a` the number of elements of `S` below `2^depth`, for `n·depth ≤ 192`. -/
theorem card_chunks (depth n : ℕ) (hn : n * depth ≤ 192) (S : ℕ → Prop) [DecidablePred S] :
    (univ.filter fun e : E ↦ ∀ k < n, S (chunk depth k (eToNat e))).card =
      2 ^ (192 - n * depth) * (univ.filter fun j : Fin (2 ^ depth) ↦ S j).card ^ n := by
  set M := 2 ^ depth
  set U := 2 ^ (192 - n * depth)
  have hUL : (2 ^ 64) ^ 3 = U * M ^ n := by
    simp only [U, M, ← pow_mul, ← pow_add]
    rw [Nat.mul_comm depth n, Nat.sub_add_cancel hn]
  let P : ℕ → Prop := fun x ↦ ∀ k < n, S (chunk depth k x)
  -- Transport to `Fin (U * M^n)`.
  have h1 : (univ.filter fun e : E ↦ P (eToNat e)).card =
      (univ.filter fun x : Fin (U * M ^ n) ↦ P x).card := by
    let eqv : E ≃ Fin (U * M ^ n) := eNatEquiv.trans (finCongr hUL)
    have hv : ∀ e, (eqv e : ℕ) = eToNat e := fun e ↦ by
      rw [Equiv.trans_apply, finCongr_apply, Fin.val_cast, eNatEquiv_val]
    rw [← Finset.card_map eqv.toEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hv, Equiv.apply_symm_apply]
  -- Split into the high part and the `n` digits.
  have h2 : (univ.filter fun x : Fin (U * M ^ n) ↦ P x).card =
      U * (univ.filter fun y : Fin (M ^ n) ↦ P y).card := by
    have : (univ.filter fun x : Fin (U * M ^ n) ↦ P x) =
        (univ ×ˢ (univ.filter fun y : Fin (M ^ n) ↦ P y)).map finProdFinEquiv.toEmbedding := by
      ext x
      rw [Finset.mem_map_equiv, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      conv_lhs => rw [← finProdFinEquiv.apply_symm_apply x, finProdFinEquiv_apply_val]
      exact forall₂_congr fun k hk ↦ by rw [chunk_add_mul hk]
    rw [this, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  -- The digits are a function `Fin n → Fin M`.
  have h3 : (univ.filter fun y : Fin (M ^ n) ↦ P y).card =
      (univ.filter fun j : Fin M ↦ S j).card ^ n := by
    have : (univ.filter fun y : Fin (M ^ n) ↦ P y) =
        (univ.filter fun f : Fin n → Fin M ↦ ∀ k, f k ∈ univ.filter fun j : Fin M ↦ S j).map
          finFunctionFinEquiv.toEmbedding := by
      ext y
      rw [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, finFunctionFinEquiv_symm_apply_val,
        P, chunk_eq_digit]
      exact ⟨fun h k ↦ h k k.isLt, fun h k hk ↦ h ⟨k, hk⟩⟩
    rw [this, Finset.card_map, card_forall_mem_fin]
  change (univ.filter fun e : E ↦ P (eToNat e)).card = _
  rw [h1, h2, h3]

/-! ## The positions -/

/-- The indicator that all positions land in `S`. -/
noncomputable def allIn (S : ℕ → Prop) [DecidablePred S] (qs : List ℕ) : ENNReal :=
  if ∀ q ∈ qs, S q then 1 else 0

theorem allIn_append (S : ℕ → Prop) [DecidablePred S] (a b : List ℕ) :
    allIn S (a ++ b) = allIn S a * allIn S b := by
  unfold allIn
  simp only [List.forall_mem_append]
  split_ifs <;> simp_all

/-- One sample: the probability that its `n` chunks land in `S`. -/
theorem avg_chunks (depth n : ℕ) (hn : n * depth ≤ 192) (S : ℕ → Prop) [DecidablePred S] :
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E,
        allIn S ((List.range n).map fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) =
      ((univ.filter fun j : Fin (2 ^ depth) ↦ S j).card / 2 ^ depth : ENNReal) ^ n := by
  have hall : ∀ c : E, allIn S ((List.range n).map fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth)
      = if ∀ k < n, S (chunk depth k (eToNat c)) then 1 else 0 := by
    intro c
    simp only [allIn, List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, chunk_eq_shiftRight]
  simp only [hall]
  rw [Finset.sum_boole, card_chunks depth n hn, card_E]
  set a := (univ.filter fun j : Fin (2 ^ depth) ↦ S j).card
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h192 : (2 : ENNReal) ^ 192 = 2 ^ (192 - n * depth) * (2 ^ depth) ^ n := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm depth n, Nat.sub_add_cancel hn]
  rw [h192, ENNReal.mul_inv (by simp) (by simp), ENNReal.div_eq_inv_mul, mul_pow]
  have hx : ((2 : ENNReal) ^ (192 - n * depth))⁻¹ * 2 ^ (192 - n * depth) = 1 :=
    ENNReal.inv_mul_cancel (by simp) (by simp)
  calc _ = (((2 : ENNReal) ^ (192 - n * depth))⁻¹ * 2 ^ (192 - n * depth)) *
        (((2 ^ depth) ^ n)⁻¹ * (a : ENNReal) ^ n) := by ring
    _ = _ := by rw [hx, one_mul, ENNReal.inv_pow]

/-- **The query positions are i.i.d. uniform.** With `1 ≤ per`, `per · depth ≤ 192` and
`rem ≤ fuel`, the probability that all positions of `samplePositionsAux per depth fuel rem` land
in `S` is at most `(a / 2^depth)^rem`. -/
theorem retExp_samplePositionsAux_le (per depth : ℕ) (hper : 1 ≤ per) (hpd : per * depth ≤ 192)
    (S : ℕ → Prop) [DecidablePred S] :
    ∀ (fuel rem : ℕ), rem ≤ fuel → ∀ h₀ l,
      retExp (fun qs _ ↦ allIn S qs) h₀ l (samplePositionsAux per depth fuel rem) ≤
        ((univ.filter fun j : Fin (2 ^ depth) ↦ S j).card / 2 ^ depth : ENNReal) ^ rem
  | 0, rem, hrem, h₀, l => by
    obtain rfl : rem = 0 := by (clear * - hrem; omega)
    simp [samplePositionsAux, retExp, allIn]
  | fuel + 1, rem, hrem, h₀, l => by
    set ρ := ((univ.filter fun j : Fin (2 ^ depth) ↦ S j).card / 2 ^ depth : ENNReal)
    by_cases h0 : rem = 0
    · subst h0
      simp [samplePositionsAux, retExp, allIn]
    set n := min per rem with hn
    have hn1 : 1 ≤ n := le_min hper (by (clear * - hper h0; omega))
    have hnd : n * depth ≤ 192 := (Nat.mul_le_mul_right _ (min_le_left _ _)).trans hpd
    have hnr : n ≤ rem := min_le_right _ _
    simp only [samplePositionsAux, h0, ite_false, bind_eq, pure_eq]
    rw [show sampleChallenge = (sample ret : VerifierProgram E) from rfl, VerifierProgram.bind]
    simp only [retExp, ret_bind]
    have hin : ∀ c : E,
        retExp (fun qs _ ↦ allIn S qs) h₀ (l ++ [Ev.sample c])
          ((samplePositionsAux per depth fuel (rem - n)).bind fun rest ↦
            ret ((List.range n).map (fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) ++ rest)) ≤
        allIn S ((List.range n).map fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) *
          ρ ^ (rem - n) := by
      intro c
      rw [retExp_bind]
      have : (fun a (h : List Ev) ↦ retExp (fun qs _ ↦ allIn S qs) h []
          (ret ((List.range n).map (fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) ++ a))) =
          fun a _ ↦ allIn S ((List.range n).map fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) *
            allIn S a := by
        funext a h; simp [retExp, allIn_append]
      rw [this, retExp_const_mul]
      gcongr
      exact retExp_samplePositionsAux_le per depth hper hpd S fuel (rem - n) (by (clear * - hrem hn1 hnr; omega)) _ _
    calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, _
        ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E,
          allIn S ((List.range n).map fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) *
            ρ ^ (rem - n) := by gcongr with c; exact hin c
      _ = ρ ^ n * ρ ^ (rem - n) := by
        rw [← Finset.sum_mul, ← mul_assoc, avg_chunks depth n hnd S]
      _ = ρ ^ rem := by rw [← pow_add]; congr 1; (clear * - hnr; omega)

/-- **The positions are i.i.d. uniform**: all `t` positions land in `S` with probability at most
`(a / 2^depth)^t`. -/
theorem retExp_samplePositions_le (per depth t : ℕ) (hper : 1 ≤ per) (hpd : per * depth ≤ 192)
    (S : ℕ → Prop) [DecidablePred S] (h₀ l : List Ev) :
    retExp (fun qs _ ↦ allIn S qs) h₀ l (samplePositions per depth t) ≤
      ((univ.filter fun j : Fin (2 ^ depth) ↦ S j).card / 2 ^ depth : ENNReal) ^ t :=
  retExp_samplePositionsAux_le per depth hper hpd S t t le_rfl h₀ l

end
end LeanVM.Protocol.Whir.Sound
end
-- ===== end of `LvmWhirQueries` =====

-- ===== merged from `LvmWhirGroup` (GOLF module merge: `LvmWhirGroup.lean` is now a stub importing `LvmWhirGroupEscape`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Group.lean` (formal rev 40f877dc) as `LvmWhirGroup` for
-- lvm (WP-7). Changed: the query group draws lvm's `samplePositions per depth` (hypotheses `1 ≤ per`,
-- `per · depth ≤ 192` for leanVM's `1 ≤ depth ≤ 192`); its opening is of a commitment index `c` (the level's
-- `cidx`); the out-of-domain group is gone with the step.
/-
  LeanVM.Protocol.Whir.Sound.Group

  The move-free fragments of a WHIR level as joint groups of challenges: the query group (positions, `λ`, openings), with their escape expectations.
-/

/-!
# Groups of challenges

The calculus bounds a move-free fragment jointly (`Spec.ofNoMove`). This module provides:

* `NoMoves`: a program whose every node is a sample, an opening, a return or a rejection, closed
  under `bind`; `NoMoves.not_isMove` discharges the hypothesis of `Spec.ofNoMove`.
* `retExp_samplePositionsAux_restrict_len`: the positions `samplePositions` returns are below
  `2^depth` (chunks are reduced modulo `2^depth`), so an expectation over them only sees such
  position lists.
* `queryFrag per depth t i`: the query group `samplePositions`, `λ`, opening of commitment `i`, as
  one fragment returning `(positions, λ, rows)`; `retExp_queryFrag_le`: if, for every in-range
  position list, the average over `λ` of a function of the opened rows is at most
  `allIn S qs + ε`, the expectation over the group is at most `(|S| / 2^depth)^t + ε`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram Finset

section

variable {α β : Type}

/-! ## Move-free programs -/

/-- Every node of the program is a sample, an opening, a return or a rejection. -/
inductive NoMoves : VerifierProgram α → Prop where
  | ret (a : α) : NoMoves (VerifierProgram.ret a)
  | fail : NoMoves VerifierProgram.fail
  | sample {k : E → VerifierProgram α} : (∀ c, NoMoves (k c)) → NoMoves (VerifierProgram.sample k)
  | query {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α} :
      (∀ rows, NoMoves (k rows)) → NoMoves (VerifierProgram.query i ps k)

theorem NoMoves.after {p q : VerifierProgram α} (hp : NoMoves p) :
    ∀ {l : List Ev}, p.after l = some q → NoMoves q := by
  intro l
  induction l generalizing p with
  | nil => intro h; simp [VerifierProgram.after] at h; exact h ▸ hp
  | cons e l ih =>
    intro h
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | fail => cases e <;> simp [VerifierProgram.after] at h
    | sample hk =>
      cases e <;> simp [VerifierProgram.after] at h
      exact ih (hk _) h
    | query hk =>
      cases e <;> simp [VerifierProgram.after] at h
      exact ih (hk _) h

theorem NoMoves.not_isMove {q : VerifierProgram α} (hq : NoMoves q) : ¬ q.IsMove := by
  cases hq <;> simp [VerifierProgram.IsMove]

/-- The hypothesis of `Spec.ofNoMove`. -/
theorem NoMoves.noMove {p : VerifierProgram α} (hp : NoMoves p) :
    ∀ {h₀ l : List Ev} {q : VerifierProgram α}, p.Reach h₀ l → p.after l = some q → ¬ q.IsMove :=
  fun _ ha ↦ (hp.after ha).not_isMove

theorem NoMoves.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : NoMoves p) (hf : ∀ a,
    NoMoves (f a)) :
    NoMoves (p.bind f) := by
  induction hp with
  | ret a => exact hf a
  | fail => exact NoMoves.fail
  | sample _ ih => exact NoMoves.sample ih
  | query _ ih => exact NoMoves.query ih

theorem noMoves_sampleE : NoMoves sampleChallenge := NoMoves.sample fun c ↦ NoMoves.ret c

theorem noMoves_queryP (i : ℕ) (ps : List ℕ) : NoMoves (queryOpenings i ps) :=
  NoMoves.query fun rows ↦ NoMoves.ret rows

theorem noMoves_sampleN : ∀ n, NoMoves (sampleChallenges n)
  | 0 => NoMoves.ret []
  | n + 1 => noMoves_sampleE.bind fun _ ↦ (noMoves_sampleN n).bind fun _ ↦ NoMoves.ret _

theorem noMoves_samplePositionsAux (per depth : ℕ) :
    ∀ fuel rem, NoMoves (samplePositionsAux per depth fuel rem)
  | 0, rem => NoMoves.ret []
  | fuel + 1, rem => by
    unfold samplePositionsAux
    split
    · exact NoMoves.ret []
    · exact noMoves_sampleE.bind fun _ ↦
        (noMoves_samplePositionsAux per depth fuel _).bind fun _ ↦ NoMoves.ret _

/-! ## The positions are in range -/

/-- An expectation over `samplePositions` only sees position lists of the requested length below
`2^depth`. -/
theorem retExp_samplePositionsAux_restrict_len (per depth : ℕ) (hper : 1 ≤ per)
    (g : List ℕ → List Ev → ENNReal) :
    ∀ fuel rem, rem ≤ fuel → ∀ h₀ l, retExp g h₀ l (samplePositionsAux per depth fuel rem) =
      retExp (fun qs h ↦ if (∀ q ∈ qs, q < 2 ^ depth) ∧ qs.length = rem then g qs h else 0) h₀ l
        (samplePositionsAux per depth fuel rem)
  | 0, rem, hrem, h₀, l => by
    obtain rfl : rem = 0 := by (clear * - hrem; omega)
    simp [samplePositionsAux, retExp]
  | fuel + 1, rem, hrem, h₀, l => by
    unfold samplePositionsAux
    split
    · rename_i h0
      subst h0
      simp [retExp]
    · rename_i h0
      have hn1 : 1 ≤ min per rem := le_min hper (by (clear * - h0; omega))
      have hnr : min per rem ≤ rem := min_le_right _ _
      simp only [bind_eq, pure_eq]
      rw [show sampleChallenge = (sample ret : VerifierProgram E) from rfl, VerifierProgram.bind]
      simp only [retExp, ret_bind]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [retExp_bind, retExp_bind]
      rw [retExp_samplePositionsAux_restrict_len per depth hper _ fuel _ (by (clear * - hrem hn1 hnr; omega)) h₀ _]
      conv_rhs => rw [retExp_samplePositionsAux_restrict_len per depth hper _ fuel _ (by (clear * - hrem hn1 hnr; omega)) h₀ _]
      congr 1
      funext rest h
      simp only [retExp]
      by_cases hr : (∀ q ∈ rest, q < 2 ^ depth) ∧ rest.length = rem - min per rem
      · have hall : (∀ q ∈ (List.range (min per rem)).map
            (fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) ++ rest, q < 2 ^ depth) ∧
            ((List.range (min per rem)).map
            (fun k ↦ (eToNat c >>> (k * depth)) % 2 ^ depth) ++ rest).length = rem := by
          refine ⟨fun q hq ↦ ?_, by
            simp only [List.length_append, List.length_map, List.length_range, hr.2]; (clear * - hnr; omega)⟩
          rcases List.mem_append.mp hq with hq | hq
          · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hq
            exact Nat.mod_lt _ (Nat.two_pow_pos _)
          · exact hr.1 q hq
        split_ifs
        simp_all
      · simp [hr]

/-! ## The query group -/

/-- The query group: positions, `λ`, the opening of commitment `i`. -/
def queryFrag (per depth t i : ℕ) : VerifierProgram (List ℕ × E × List (List K)) :=
  samplePositions per depth t >>= fun qs ↦ sampleChallenge >>= fun lam ↦ queryOpenings i qs >>= fun words ↦
    VerifierProgram.ret (qs, lam, words)

theorem noMoves_queryFrag (per depth t i : ℕ) : NoMoves (queryFrag per depth t i) :=
  (noMoves_samplePositionsAux per depth t t).bind fun _ ↦ noMoves_sampleE.bind fun _ ↦
    (noMoves_queryP i _).bind fun _ ↦ NoMoves.ret _

/-- **The query group's expectation.** For a function `F` of the group's values, if every
in-range position list has `avg_λ F(qs, λ, W(qs)) ≤ allIn S qs + ε` (the rows read from the
word `W` of commitment `i`), the expectation over the group is at most
`(|S ∩ [0, 2^depth)| / 2^depth)^t + ε`. -/
theorem retExp_queryFrag_le (per depth t i : ℕ) (hper : 1 ≤ per) (hpd : per * depth ≤ 192)
    (h₀ : List Ev) {wd : ℕ} {W : Word} (hc : (commits h₀)[i]? = some (depth, wd, W))
    (F : List ℕ × E × List (List K) → ENNReal) (S : ℕ → Prop) [DecidablePred S] (ε : ENNReal)
    (hF : ∀ qs : List ℕ, (∀ q ∈ qs, q < 2 ^ depth) → qs.length = t →
      (Fintype.card E : ENNReal)⁻¹ * ∑ lam : E, F (qs, lam, qs.map W) ≤ allIn S qs + ε) :
    retExp (fun a _ ↦ F a) h₀ [] (queryFrag per depth t i) ≤
      ((univ.filter fun j : Fin (2 ^ depth) ↦ S j).card / 2 ^ depth : ENNReal) ^ t + ε := by
  unfold queryFrag
  simp only [bind_eq]
  rw [retExp_bind]
  -- The inner expectation depends on the history only through its commitments.
  have hin : ∀ qs h, retExp (fun a _ ↦ F a) h []
      ((sampleChallenge.bind fun lam ↦ (queryOpenings i qs).bind fun words ↦ VerifierProgram.ret (qs, lam, words))) =
      (Fintype.card E : ENNReal)⁻¹ * ∑ lam : E,
        (match answer h i qs with
          | some rows => F (qs, lam, rows)
          | none => 0) := by
    intro qs h
    rw [retExp_bind, retExp_sampleE]
    congr 1
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [retExp_bind, retExp_queryP, List.append_nil, List.append_nil, answer_append_sample]
    cases answer h i qs <;> simp [retExp]
  simp only [hin]
  -- Its value along the run is that at `h₀`.
  have hcom := retExp_commits (fun qs cs ↦ (Fintype.card E : ENNReal)⁻¹ * ∑ lam : E,
      (match (cs[i]?.map fun c ↦ qs.map fun p ↦ c.2.2 (p % 2 ^ c.1)) with
        | some rows => F (qs, lam, rows)
        | none => 0)) (samplePositions per depth t) h₀ []
  simp only [answer] at hcom ⊢
  rw [hcom, List.append_nil, samplePositions,
    retExp_samplePositionsAux_restrict_len per depth hper _ t t le_rfl]
  calc _ ≤ retExp (fun qs _ ↦ allIn S qs + ε) h₀ [] (samplePositionsAux per depth t t) := by
        refine retExp_mono (fun qs _ ↦ ?_) _ _ _
        split_ifs with hr
        · simp only [hc, Option.map_some]
          have hmap : (qs.map fun p ↦ W (p % 2 ^ depth)) = qs.map W :=
            List.map_congr_left fun q hq ↦ by rw [Nat.mod_eq_of_lt (hr.1 q hq)]
          rw [hmap]
          exact hF qs hr.1 hr.2
        · exact zero_le
    _ ≤ retExp (fun qs _ ↦ allIn S qs) h₀ [] (samplePositionsAux per depth t t) + ε :=
        retExp_le_add (fun _ _ ↦ le_rfl) _ _ _
    _ ≤ _ := by
        gcongr
        exact retExp_samplePositions_le per depth t hper hpd S h₀ []

end
end LeanVM.Protocol.Whir.Sound
end
-- ===== end of `LvmWhirGroup` =====

-- ===== merged from `LvmWhirInterface` (GOLF module merge: `LvmWhirInterface.lean` is now a stub importing `LvmWhirGroupEscape`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Interface.lean` (formal rev 40f877dc) as
-- `LvmWhirInterface` for lvm (WP-7). Changed for the unique-decoding regime: a level with a next commitment glues
-- one claim (no out-of-domain claim), so `claimSum_glue2`/`card_lambda_bad_le` become `claimSum_glue1`/
-- `card_lambda_bad_le_ud` (degree `t`, `t·L'` values). The final level's step is leanVM's.
/-
  LeanVM.Protocol.Whir.Sound.Interface

  The batching challenge `λ` of a WHIR level against the program's glued claim: after positions
  that catch every member of the next list, at most `t·L'` values of `λ` let a member satisfy the
  claim the verifier glues (`t` values on the final level, for the residual).
-/

/-!
# The glued claim of a level

The verifier glues a level's claims into the running sumcheck (`glueT`, lvm `whirLevelsUd`;
leanVM `crates/verifier/src/whir.rs:213-232` at `40f877dc` without the out-of-domain claim): the
running claim keeps `λ⁰` and the batch of consistency claims
`(induced_weight(κ, qs, powers(λ, t), ·), enforcedSum)` gets `λ`, on every level. With the inner
products of `LeanVM.Protocol.Whir.Sound.Weights` (`sum_inducedWeight_mul`: the batch weight pairs
with a message to `Σ_q λ^q Enc(G)[x_q]`) the glued claim of a member is a polynomial in `λ` of
degree `t` whose coefficients are the discrepancies of the separate claims.

* `card_lambda_bad_le_ud`: under `QueryGoodUd`, at most `t·listMax'` values of `λ` break `Viol`
  for the glued claim.
* `card_lambda_bad_le_final`: under `QueryGoodFinal`, at most `t` values of `λ` let the residual
  satisfy the glued claim.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir Finset

section

/-! ## Linearity and bookkeeping -/

theorem claimSum_glue1 {m κ : ℕ} (Φ Ψ : List E → E) (a : E)
    (g : (Fin m → Bool) → (Fin κ → Bool) → E) :
    claimSum (fun r ↦ Φ r + a * Ψ r) g = claimSum Φ g + a * claimSum Ψ g := by
  simp only [claimSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- The program's rows of an opening are the lanes of its leaves. -/
theorem rows_eq (i : ℕ) (words : List (List K)) :
    (if i = 0 then words.map (fun row ↦ row.reverse.map ofK) else words.map extRow) =
      words.map (lanesOf i) := by
  by_cases h : i = 0 <;> simp [lanesOf, h]

theorem wordOf_append (cs : List (ℕ × ℕ × Word)) (x : ℕ × ℕ × Word) {i : ℕ}
    (h : i < cs.length) : wordOf (cs ++ [x]) i = wordOf cs i := by
  simp [wordOf, List.getElem?_append_left h]

theorem laneO_append (cs : List (ℕ × ℕ × Word)) (x : ℕ × ℕ × Word) {i : ℕ} (h : i < cs.length)
    (n : ℕ) : laneO i (cs ++ [x]) n = laneO i cs n := by
  funext j v
  simp [laneO, wordOf_append cs x h]

theorem rowsOf_zero {ι : Type*} (O : ℕ → ι → E) : rowsOf 0 O = fun _ ↦ O 0 := by
  funext u
  simp [rowsOf, bitsToNat]

/-! ## The batching challenge -/

/-- The inner product of the batch weight with a member's message: `Σ_k λ^k Enc(G)[x_k]`. -/
theorem claimSum_inducedWeight (P : LevelCode) {ℓ' κ' : ℕ} (hκ : P.κ = ℓ' + κ')
    (qs : List ℕ) (hqs : ∀ q ∈ qs, q < P.n) (lam : E)
    (g : (Fin ℓ' → Bool) → (Fin κ' → Bool) → E) :
    claimSum (fun r ↦ Verifier.inducedWeight P.κ qs (powers lam qs.length) r) g =
      ∑ k : Fin qs.length, lam ^ (k : ℕ) * encAt P.κ P.R (joinMsg hκ g) qs[k] := by
  rw [← sum_joinMsg hκ, sum_inducedWeight_mul P.R (by have := P.h64; (clear * - P ℓ' κ' hκ this; omega)) qs _
    (length_powers lam qs.length) hqs, sum_zip_powers]

open Classical in
/-- **The batching step of a level with a next commitment** (unique decoding: one glued claim). -/
theorem card_lambda_bad_le_ud (P P' : LevelCode) {ℓ' : ℕ} (hκ : P.κ = ℓ' + P'.κ)
    (Q' : (Fin ℓ' → Bool) → Fin P'.n → E) (C : Fin P.n → E) (Φ : List E → E) (σ : E)
    (qs : List ℕ) (hqs : ∀ q ∈ qs, q < P.n)
    (hgood : QueryGoodUd P P' hκ Q' C Φ σ qs) :
    (univ.filter fun lam : E ↦ ¬ Viol P' Q'
        (fun r ↦ Φ r + 1 * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length) r)
        (σ + 1 * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k])).card ≤
      qs.length * P'.listMax := by
  set L := iList P'.code P'.thr Q'
  refine (Finset.card_le_card fun lam hlam ↦ ?_).trans
    ((card_filter_exists_le L (fun V lam ↦
        claimSum Φ (decode P' V) + lam *
          ∑ k : Fin qs.length, lam ^ (k : ℕ) * encAt P.κ P.R (joinMsg hκ (decode P' V)) qs[k] =
        σ + lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k])
      (N := qs.length) fun V hV ↦ ?_).trans ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Viol, not_forall, not_not,
      exists_prop] at hlam ⊢
    obtain ⟨V, hV, heq⟩ := hlam
    refine ⟨V, hV, ?_⟩
    rw [claimSum_glue1, claimSum_inducedWeight P hκ qs hqs lam] at heq
    simpa only [one_mul] using heq
  · refine card_glue_bad_le_final _ σ _ _ ?_
    rcases hgood V hV with h | ⟨q, hq, hne⟩
    · exact Or.inl h
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      exact Or.inr ⟨⟨k, hk⟩, hne⟩
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ (P'.card_iList_le Q')

/-- The residual of the final level as a message (entry `⟨x⟩` of the table). -/
def resMsg {κ : ℕ} (res : List E) : (Fin κ → Bool) → E := fun x ↦ res.getD (bitsToNat x) 0

open Classical in
/-- **The batching step of the final level**: the residual alone, at most `t` values. -/
theorem card_lambda_bad_le_final (P : LevelCode) (C : Fin P.n → E) (Φ : List E → E) (σ : E)
    (G : (Fin P.κ → Bool) → E) (qs : List ℕ) (hqs : ∀ q ∈ qs, q < P.n)
    (hgood : QueryGoodFinal P C Φ σ G qs) :
    (univ.filter fun lam : E ↦
        ∑ x, (Φ (bitsL x) + 1 * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length)
          (bitsL x)) * G x =
          σ + 1 * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k]).card ≤
      qs.length := by
  have hsum : ∀ lam, ∑ x, (Φ (bitsL x) + 1 * lam *
      Verifier.inducedWeight P.κ qs (powers lam qs.length)
      (bitsL x)) * G x = ∑ x, Φ (bitsL x) * G x +
        lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * encAt P.κ P.R G qs[k] := by
    intro lam
    rw [← sum_zip_powers, ← sum_inducedWeight_mul P.R (by have := P.h64; (clear * - P this; omega)) qs _
      (length_powers lam qs.length) hqs G, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  simp only [hsum]
  simp only [one_mul]
  refine card_glue_bad_le_final _ σ _ _ ?_
  rcases hgood with h | ⟨q, hq, hne⟩
  · exact Or.inl h
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    exact Or.inr ⟨⟨k, hk⟩, hne⟩

end
end LeanVM.Protocol.Whir.Sound
end
-- ===== end of `LvmWhirInterface` =====

-- ===== merged from `LvmWhirDefs` (GOLF module merge: `LvmWhirDefs.lean` is now a stub importing `LvmWhirGroupEscape`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Defs.lean` (formal rev 40f877dc) as `LvmWhirDefs` for
-- lvm (WP-7). Changed for the unique-decoding regime: `eOod` is cut and `eQuery` becomes `eQueryUd`
-- (`((A − 1)/n)^t + t·L'/|E|`: no out-of-domain claim in the glue); no proof-of-work discount.
/-
  LeanVM.Protocol.Whir.Sound.Defs

  The shapes of the WHIR commitments, the doom at the start of a level, and the escape bounds of
  each group of challenges of a level.
-/

/-!
# Level doom and escape bounds

A level `i` of the opening (`LeanVM.Protocol.Verifier.whirLevelsUd`) opens the `i`-th commitment
of the opening's view (`viewC`), a matrix of `2^(κ_i + R_i)` rows of `wdOf i ℓ_i` words: `2^ℓ₀`
`K`-words at level `0` (the stack's lanes), `3·2^ℓ_i` words (the lanes in `E`) deeper. `ShapeOK`
records that the view has exactly the commitments `0..i` and that the `i`-th has this shape;
`LevelPre` is the doom at the start of a level: `A(i, 0)` and `ShapeOK`.

The escape bounds of a level's groups, each a probability over the group's challenges:

* `eFold P ℓ` (`LeanVM.Protocol.Whir.Sound.Folds`): `(2·L + 2^(ℓ−1)·E_mca) / |E|` per fold;
* `eQueryUd P P' t`: `((A − 1)/n)^t + t·L' / |E|` for the query positions and `λ`, `A` the
  threshold `thr` and `n` the block length of the current level;
* `eQueryFinal P t`: `((A − 1)/n)^t + t / |E|` on the final level;
* `eTail`: `2 / |E|` per tail round.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir Finset

section

/-- The width of commitment `i`: `2^ℓ` words at level `0`, `3·2^ℓ` deeper. -/
def wdOf (i ℓ : ℕ) : ℕ := if i = 0 then 2 ^ ℓ else 3 * 2 ^ ℓ

/-- The history has the commitments `0..i`, the `i`-th of `2^(κ+R)` rows of `wdOf i ℓ` words. -/
def ShapeOK (i : ℕ) (P : LevelCode) (ℓ : ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  cs.length = i + 1 ∧ ∃ W, cs[i]? = some (P.κ + P.R, wdOf i ℓ, W) ∧ WellShaped (wdOf i ℓ) W

/-- **The doom at the start of level `i`**: `A(i, 0)` and the commitments' shape. -/
def LevelPre (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P : LevelCode) (ℓ pre : ℕ) (s : WhirStateT)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  FoldInv μ ℓ₀ w i P ℓ pre s [] cs ∧ ShapeOK i P ℓ cs

/-- The query group's escape (unique decoding): `((A − 1)/n)^t + t·L' / |E|`. -/
noncomputable def eQueryUd (P P' : LevelCode) (t : ℕ) : ENNReal :=
  (((P.thr - 1 : ℕ) : ENNReal) / P.n) ^ t + ((t * P'.listMax : ℕ) : ENNReal) / Fintype.card E

/-- The final query group's escape: `((A − 1)/n)^t + t / |E|`. -/
noncomputable def eQueryFinal (P : LevelCode) (t : ℕ) : ENNReal :=
  (((P.thr - 1 : ℕ) : ENNReal) / P.n) ^ t + (t : ENNReal) / Fintype.card E

/-- A tail round's escape: `2 / |E|`. -/
noncomputable def eTail : ENNReal := (2 : ENNReal) / Fintype.card E

/-! ## Shape lemmas -/

theorem shapeOK_word {i : ℕ} {P : LevelCode} {ℓ : ℕ} {cs : List (ℕ × ℕ × Word)}
    (h : ShapeOK i P ℓ cs) : cs[i]? = some (P.κ + P.R, wdOf i ℓ, wordOf cs i) ∧
      WellShaped (wdOf i ℓ) (wordOf cs i) := by
  obtain ⟨-, W, hW, hws⟩ := h
  rw [wordOf_eq hW]
  exact ⟨hW, hws⟩

theorem shapeOK_append {i : ℕ} {P : LevelCode} {ℓ : ℕ} {cs : List (ℕ × ℕ × Word)}
    (h : ShapeOK i P ℓ cs) (x : ℕ × ℕ × Word) :
    (cs ++ [x])[i]? = some (P.κ + P.R, wdOf i ℓ, wordOf cs i) := by
  rw [List.getElem?_append_left (by rw [h.1]; (clear * - i; omega))]
  exact (shapeOK_word h).1

/-- The rows of a well-shaped leaf of commitment `i` give `2^ℓ` lanes. -/
theorem length_wordOf {i : ℕ} {P : LevelCode} {ℓ : ℕ} {cs : List (ℕ × ℕ × Word)}
    (h : ShapeOK i P ℓ cs) (q : ℕ) :
    (wordOf cs i q).length = if i = 0 then 2 ^ ℓ else 3 * 2 ^ ℓ :=
  (shapeOK_word h).2 q

end
end LeanVM.Protocol.Whir.Sound
end
-- ===== end of `LvmWhirDefs` =====

/-!
# Escapes of the query group

* `escRet_queryFrag_le_ud`: the query group escapes the glued claim's doom with probability at most
  `eQueryUd P P' t = ((A − 1)/n)^t + t·L'/|E|`: the positions avoid the agreement set of the one
  candidate except with probability `((A − 1)/n)^t` (`exists_agreeSet_ud`,
  `retExp_queryFrag_le`), and then `λ` escapes at at most `t·L'` values (`card_lambda_bad_le_ud`).
* `escRet_queryFrag_le_finViol`: the final level's `((A − 1)/n)^t + t/|E|`, from the residual's
  doom (`exists_agreeSet_finViol`).

The groups' posts are functions of the values and of the commitments, which a group does not
change (`retExp_commits`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset

section

/-- The average of an indicator is the fraction of its support. -/
theorem avg_ite_le (p : E → Prop) [DecidablePred p] :
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, (if p c then 0 else 1 : ENNReal) =
      (Fintype.card E : ENNReal)⁻¹ * ((univ.filter fun c ↦ ¬ p c).card : ENNReal) := by
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases h : p c <;> simp [h]

/-- The count of the positions in the agreement set. -/
theorem card_filter_mem {n : ℕ} (A : Finset (Fin n)) :
    (univ.filter fun j : Fin n ↦ ∀ h : (j : ℕ) < n, (⟨j, h⟩ : Fin n) ∈ A).card = A.card := by
  congr 1
  ext j
  simp

/-- `((|A|)/n)^t ≤ ((thr − 1)/n)^t` for `|A| + 1 ≤ thr`. -/
theorem pow_frac_le (P : LevelCode) (A : Finset (Fin P.n)) (hA : A.card + 1 ≤ P.thr) (t : ℕ) :
    ((A.card : ENNReal) / 2 ^ (P.κ + P.R)) ^ t ≤ (((P.thr - 1 : ℕ) : ENNReal) / P.n) ^ t := by
  have hn : ((P.n : ℕ) : ENNReal) = 2 ^ (P.κ + P.R) := by simp [LevelCode.n]
  rw [hn]
  gcongr
  exact_mod_cast (show A.card ≤ P.thr - 1 by (clear * - P A hA; omega))

open Classical in
/-- **The query group of a level with a next commitment** (unique decoding). -/
theorem escRet_queryFrag_le_ud (P P' : LevelCode) {ℓ' : ℕ} (hκ : P.κ = ℓ' + P'.κ) (per t c : ℕ)
    (hper : 1 ≤ per) (hpd : per * (P.κ + P.R) ≤ 192)
    (h₀ : List Ev) {wd : ℕ} {W : Word} (hW : (commits h₀)[c]? = some (P.κ + P.R, wd, W))
    (Q' : (Fin ℓ' → Bool) → Fin P'.n → E) (C : Fin P.n → E) (Φ : List E → E) (σ : E)
    (hviol : Viol P (fun _ : Fin 0 → Bool ↦ C) Φ σ)
    (hone : (iList P'.code P'.thr Q').card ≤ 1)
    (J : List ℕ × E × List (List K) → List (ℕ × ℕ × Word) → Prop)
    (hJ : ∀ (qs : List ℕ) (lam : E), (∀ q ∈ qs, q < P.n) → qs.length = t →
      Viol P' Q' (fun r ↦ Φ r + 1 * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length) r)
        (σ + 1 * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k]) →
      J (qs, lam, qs.map W) (commits h₀)) :
    escRet (fun g h ↦ J g (commits h)) h₀ [] (queryFrag per (P.κ + P.R) t c) ≤
      eQueryUd P P' t := by
  unfold escRet
  rw [retExp_commits (fun g cs ↦ if J g cs then 0 else 1), List.append_nil]
  obtain ⟨A, hA, hcatch⟩ := exists_agreeSet_ud P P' hκ Q' C Φ σ hviol hone
  refine (retExp_queryFrag_le per (P.κ + P.R) t c hper hpd h₀ hW _
    (fun q ↦ ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A)
    (((t * P'.listMax : ℕ) : ENNReal) / Fintype.card E) ?_).trans ?_
  · intro qs hr hlen
    by_cases hall : ∀ q ∈ qs, ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A
    · have : allIn (fun q ↦ ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A) qs = 1 := by
        unfold allIn
        split_ifs with h
        · rfl
        · exact absurd hall h
      rw [this]
      exact (avg_le_one _ fun _ ↦ by split_ifs <;> simp).trans le_self_add
    · have hgood : QueryGoodUd P P' hκ Q' C Φ σ qs := by
        by_contra hng; exact hall (hcatch qs hng)
      have hcard := card_lambda_bad_le_ud P P' hκ Q' C Φ σ qs hr hgood
      refine le_trans ?_ le_add_self
      rw [avg_ite_le, ENNReal.div_eq_inv_mul]
      gcongr
      have hsub := Finset.card_le_card (s := univ.filter fun lam ↦ ¬ J (qs, lam, qs.map W)
          (commits h₀)) (t := univ.filter fun lam : E ↦ ¬ Viol P' Q'
          (fun r ↦ Φ r + 1 * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length) r)
          (σ + 1 * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k])) fun lam hlam ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlam ⊢
        exact fun hv ↦ hlam (hJ qs lam hr hlen hv)
      rw [← hlen]
      exact_mod_cast hsub.trans hcard
  · rw [card_filter_mem, eQueryUd]
    exact add_le_add (pow_frac_le P A hA t) le_rfl

open Classical in
/-- **The query group of the final level**, from the residual's doom `FinViol`. -/
theorem escRet_queryFrag_le_finViol (P : LevelCode) (per t c : ℕ) (hper : 1 ≤ per)
    (hpd : per * (P.κ + P.R) ≤ 192)
    (h₀ : List Ev) {wd : ℕ} {W : Word} (hW : (commits h₀)[c]? = some (P.κ + P.R, wd, W))
    (C : Fin P.n → E) (Φ : List E → E) (σ : E)
    (G : (Fin P.κ → Bool) → E) (hD : FinViol P C Φ σ G)
    (J : List ℕ × E × List (List K) → List (ℕ × ℕ × Word) → Prop)
    (hJ : ∀ (qs : List ℕ) (lam : E), (∀ q ∈ qs, q < P.n) → qs.length = t →
      ∑ x, (Φ (bitsL x) + 1 * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length)
          (bitsL x)) * G x ≠
        σ + 1 * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k] →
      J (qs, lam, qs.map W) (commits h₀)) :
    escRet (fun g h ↦ J g (commits h)) h₀ [] (queryFrag per (P.κ + P.R) t c) ≤
      eQueryFinal P t := by
  unfold escRet
  rw [retExp_commits (fun g cs ↦ if J g cs then 0 else 1), List.append_nil]
  obtain ⟨A, hA, hcatch⟩ := exists_agreeSet_finViol P C Φ σ G hD
  refine (retExp_queryFrag_le per (P.κ + P.R) t c hper hpd h₀ hW _
    (fun q ↦ ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A) ((t : ENNReal) / Fintype.card E) ?_).trans ?_
  · intro qs hr hlen
    by_cases hall : ∀ q ∈ qs, ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A
    · have : allIn (fun q ↦ ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A) qs = 1 := by
        unfold allIn
        split_ifs with h
        · rfl
        · exact absurd hall h
      rw [this]
      exact (avg_le_one _ fun _ ↦ by split_ifs <;> simp).trans le_self_add
    · have hgood : QueryGoodFinal P C Φ σ G qs := by
        by_contra hng; exact hall (hcatch qs hng)
      have hcard := card_lambda_bad_le_final P C Φ σ G qs hr hgood
      refine le_trans ?_ le_add_self
      rw [avg_ite_le, ENNReal.div_eq_inv_mul]
      gcongr
      have hsub := Finset.card_le_card (s := univ.filter fun lam ↦ ¬ J (qs, lam, qs.map W)
          (commits h₀)) (t := univ.filter fun lam : E ↦
          ∑ x, (Φ (bitsL x) + 1 * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length)
            (bitsL x)) * G x =
          σ + 1 * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k]) fun lam hlam ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlam ⊢
        by_contra hne
        exact hlam (hJ qs lam hr hlen hne)
      rw [← hlen]
      exact_mod_cast hsub.trans hcard
  · rw [card_filter_mem, eQueryFinal]
    exact add_le_add (pow_frac_le P A hA t) le_rfl

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirGroupEscape
end BroadPackedBundle0118

section BroadPackedBundle0124Part1
section ScopeLvmKeccakCandidate
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/Candidate.lean` (formal rev 40f877dc) as `LvmKeccakCandidate` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.Candidate

  A candidate `q_keccak` column and what the reduction says of it: its states per segment and
  step, the claims the reduction starts from and ends with, `RegionValid`, and a generic
  multilinear zero test for the phase that draws the table point.
-/




-- ===== merged from `LvmKeccakWords` (GOLF module merge: `LvmKeccakWords.lean` is now a stub importing `LvmKeccakCandidate`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/Words.lean` (formal rev 40f877dc) as `LvmKeccakWords` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.Words

  A `K` word as the sum of its bits times the powers `x^z`: the reading of the first claim's
  weights `x^z` (`crates/verifier/src/keccak.rs:251`) and of the committed words' bit slices.
-/

/-!
# Words and their bits

`K = GF(2^64)` is CompPoly's `BF64`, a `BitVec 64` whose bit `z` is the coefficient of `x^z`,
and its addition is XOR. Hence a word is the sum of its bits times the powers of `x`, the powers
being the words `K.ofBits (2^z)` (`word_eq_sum`); lifted to `E`, the verifier's `E(1 << z)`
(`eOfNat (2^z)`) are those powers (`ofK_ofLane`).
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier Finset

section

theorem toBitVec_add (a b : K) : (a + b).toBitVec = a.toBitVec ^^^ b.toBitVec := rfl

theorem toBitVec_sum_getLsbD (bv : BitVec 64) :
    ∀ n, n ≤ 64 → ∀ i < 64,
      (∑ z ∈ range n, (if bv.getLsbD z then K.ofBits (2 ^ z) else 0)).toBitVec.getLsbD i =
        (decide (i < n) && bv.getLsbD i)
  | 0, _, i, _ => by simp
  | n + 1, hn, i, hi => by
    rw [Finset.sum_range_succ, toBitVec_add, BitVec.getLsbD_xor,
      toBitVec_sum_getLsbD bv n (by (clear * - n hn i; omega)) i hi]
    have hpow : (K.ofBits (2 ^ n)).toBitVec.getLsbD i = decide (n = i) := by
      rw [K.ofBits, BF64.toBitVec_ofBitVec, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
      simp [hi]
    by_cases hb : bv.getLsbD n
    · rw [ite_eq_left hb, hpow]
      by_cases hin : n = i
      · subst hin; simp [hb]
      · have : (i < n + 1) = (i < n) := by apply propext; (clear * - i n hin; omega)
        simp [hin, this]
    · rw [ite_eq_right hb]
      by_cases hin : n = i
      · subst hin; simp [hb]
      · have : (i < n + 1) = (i < n) := by apply propext; (clear * - i n hin; omega)
        simp [this]

/-- **A word is the sum of its bits times the powers of `x`.** -/
theorem word_eq_sum (bv : BitVec 64) :
    BF64.ofBitVec bv = ∑ z ∈ range 64, (if bv.getLsbD z then K.ofBits (2 ^ z) else 0) := by
  refine BF64.ext (BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_)
  rw [toBitVec_sum_getLsbD bv 64 le_rfl i hi]
  simp [hi]

/-- A 64-bit lane in `E`: its bits times `K(1 << z)` (`keccak.rs:251`). -/
theorem ofK_ofLane (w : UInt64) :
    ofK (K.ofLane w) = ∑ z ∈ range 64, bitE (w.toBitVec.getLsbD z) * eOfNat (2 ^ z) := by
  rw [K.ofLane, word_eq_sum, show ofK = algebraMap K E from rfl, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  cases w.toBitVec.getLsbD z <;> simp [eOfNat, bitE]

theorem eOfNat_one : eOfNat 1 = 1 := by
  rw [eOfNat, show K.ofBits 1 = 1 from rfl, show ofK = algebraMap K E from rfl, map_one]

theorem ofLane_lane (a : K) : K.ofLane (K.lane a) = a := rfl

end
end LeanVM.Protocol.KeccakGkr
end
-- ===== end of `LvmKeccakWords` =====

-- ===== merged from `LvmKeccakLayer` (GOLF module merge: `LvmKeccakLayer.lean` is now a stub importing `LvmKeccakCandidate`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/Layer.lean` (formal rev 40f877dc) as `LvmKeccakLayer` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.Layer

  The round-by-round soundness of one layer, `verifyKeccakLayer`: a specification from doom of
  "the claim holds of the states after the round" to doom of "the next claim holds of the states
  before it", with the escape of each challenge.
-/

/-!
# One layer as a specification

`verifyKeccakLayer (P + 4) step claim` (`crates/verifier/src/keccak.rs:115-196`) is `layerProg`, by
`rfl`. A candidate `q` with states `Tq q` before the round (and `afterRound (Tq q) step` after it)
is *alive*:

| after | alive | escape of the next challenge |
| --- | --- | --- |
| the start | the claim holds after the round (`ClaimTrue`) | |
| `product`, check | `product` is `G`'s coefficient list | `s`: `46/|E|` (`G` has degree `46`) |
| `s` | `product(s) = G(s)` | |
| pack rounds | `value = scale · FP acc` | each: `3/|E|` |
| position rounds | `value = FX acc` | each: `3/|E|` |
| `t`, check | `t_k = T_k` | `β`: `2/|E|` |
| `β` | the next claim holds before the round | |

The reads keep doom with the alive predicate unchanged; a check replaces it by one that, with the
check, implies it (`product_check`, `final_check`). The carried predicate `R` rides along.

`layerSpec`: lead `0`; the groups' leads are `L₀·46/|E|` (`s`), `L₀·3/|E|` (each round) and
`L₀·2/|E| + T` (`β`, then the follower's lead `T`).
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset Polynomial
open scoped ENNReal

section

/-! ## The program -/

/-- The verifier's projected value (`keccak.rs:125-132`). -/
def projectedOf (claim : KeccakClaim) (product : List E) : E :=
  sumE ((List.range productBits).map fun c ↦
    sumE ((List.zip claim.mu rmfeProject).filterMap fun (m, mask) ↦
      if mask.testBit c then some m else none) * product.getD c 0)

/-- The verifier's `iota` (`keccak.rs:133-139`). -/
def iotaOf (P step : ℕ) (claim : KeccakClaim) : E :=
  sumE ((List.range keccakSegments).map fun segment ↦
    let constant := keccakRC.getD (keccakDepth * (segment + 1) - step - 1) 0
    (eqKernel (claim.point.drop P)).getD segment 0 * sumE ((List.range 64).filterMap fun z ↦
      if constant.toNat.testBit z then some (claim.weights.getD z 0) else none))

/-- Steps 4 (after the sumcheck) and 5 of a layer. -/
def layerTail (claim : KeccakClaim) (s : E) (res : E × E × List E) (res2 : List E × E) :
    VerifierProgram KeccakClaim :=
  VerifierProgram.readScalars 3 >>= fun t ↦
  VerifierProgram.require (res.2.1 * dot ((eqKernel res2.1).take keccakBits) claim.weights *
    (sumE (keccakInstanceWeights s) * t.getD 0 0 +
      (sumE (keccakInstanceWeights s) + t.getD 1 0) * t.getD 2 0) = res2.2) >>= fun _ ↦
  VerifierProgram.sampleChallenge >>= fun beta ↦
  VerifierProgram.ret ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0),
      keccakInstanceWeights s,
    res.2.2, keccakLinearTranspose (batchW res2.1 beta)⟩

/-- A layer, with the tuples of the `do` block as projections. -/
def layerProg (P step : ℕ) (claim : KeccakClaim) : VerifierProgram KeccakClaim :=
  VerifierProgram.readScalars productBits >>= fun product ↦
  VerifierProgram.require (projectedOf claim product + iotaOf P step claim * sumE claim.mu =
      claim.value) >>=
    fun _ ↦
  VerifierProgram.sampleChallenge >>= fun s ↦
  keccakPackRounds claim.point (polyEval product s) 1 >>= fun res ↦
  sumcheck res.1 4 (List.replicate keccakLocalBits none) >>= fun res2 ↦
  layerTail claim s res res2

theorem verifyKeccakLayer_eq (P step : ℕ) (claim : KeccakClaim) :
    verifyKeccakLayer (P + 4) step claim = layerProg P step claim := rfl

/-! ## The checks -/

/-- A claim's shape: sixteen instance weights, a (pack, segment) point, `1600` position
weights. -/
def ClaimShape (P : ℕ) (c : KeccakClaim) : Prop :=
  c.mu.length = 16 ∧ c.point.length = P + 1 ∧ c.weights.length = 1600

theorem sumE_mu {mu : List E} (h : mu.length = 16) : sumE mu = ∑ i ∈ range 16, mu.getD i 0 := by
  rw [sumE_eq_sum, list_sum_getD, h]

/-- **The product check** (eq. `keccak:eq:projection`): if `product` is `G`'s coefficient list
and the check passes, the claim holds after the round. -/
theorem product_check (T : States) (step P : ℕ) (claim : KeccakClaim) (hshape : ClaimShape P claim)
    (product : List E)
    (hG : ∀ c < 47, product.getD c 0 = (Gpoly T P claim.point claim.weights).coeff c)
    (hc : projectedOf claim product + iotaOf P step claim * sumE claim.mu = claim.value) :
    ClaimTrue (afterRound T step) P claim := by
  rw [ClaimTrue, claimSum_round T step P _ _ _ hshape.2.1, ← hc, projectedOf,
    projected_eq claim.mu product hshape.1 _ hG, iotaOf, iota_eq step P _ _ hshape.2.1,
    sumE_mu hshape.1]

/-- **The evaluation point's escape**: a product list other than `G`'s coefficients agrees with
`G` at `46` points at most. -/
theorem s_escape {product : List E} (hlen : product.length = 47) {G : E[X]} (hG : G.natDegree ≤ 46)
    (h : ¬ ∀ c < 47, product.getD c 0 = G.coeff c) :
    avgE (fun s ↦ indE (polyEval product s = G.eval s)) ≤ errE 46 := by
  have hne : listPoly product ≠ G := by
    intro he
    refine h fun c hc ↦ ?_
    rw [← he, listPoly, finsetSum_coeff, Finset.sum_eq_single c]
    · simp
    · intro b _ hb; simp [coeff_C_mul, coeff_X_pow, Ne.symm hb]
    · intro hn; exact absurd (Finset.mem_range.2 (by (clear * - c product hlen G hc; omega))) hn
  refine (avgE_mono fun s ↦ indE_mono fun hs ↦ ?_).trans
    (sz_escape hne ((natDegree_listPoly product).trans (by (clear * - product hlen G; omega))) hG)
  rw [eval_listPoly]; exact hs

/-- **β's escape**: distinct triples give distinct quadratics in `β`. -/
theorem quad_escape {t0 t1 t2 a0 a1 a2 : E} (h : ¬ (t0 = a0 ∧ t1 = a1 ∧ t2 = a2)) :
    avgE (fun b ↦ indE (t0 + b * (t1 + b * t2) = a0 + b * (a1 + b * a2))) ≤ errE 2 := by
  let p : E[X] := C t0 + C t1 * X + C t2 * X ^ 2
  let q : E[X] := C a0 + C a1 * X + C a2 * X ^ 2
  have hdeg : ∀ x y z : E, (C x + C y * X + C z * X ^ 2 : E[X]).natDegree ≤ 2 := fun x y z ↦
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      ((natDegree_C _).trans_le (by norm_num)) ((natDegree_C_mul_le _ _).trans (by simp)))
      ((natDegree_C_mul_le _ _).trans (by simp))
  have hne : p ≠ q := by
    intro he
    refine h ⟨?_, ?_, ?_⟩
    · have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa [p, q] using this
    · have := congrArg (AddMonoidAlgebra.coeff · 1) he; simpa [p, q, coeff_X] using this
    · have := congrArg (AddMonoidAlgebra.coeff · 2) he; simpa [p, q, coeff_X] using this
  refine (avgE_mono fun b ↦ indE_mono fun hb ↦ ?_).trans (sz_escape hne (hdeg _ _ _) (hdeg _ _ _))
  simp only [p, q, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  linear_combination hb

/-- **The final check** (eq. `keccak:eq:terminal`): with `t_k = T_k`, the check gives the
position rounds' last claim. -/
theorem final_check (T : States) (P : ℕ) (s : E) (w c L : List E) (scale value : E) (t : List E)
    (hL : L.length = 11) (hw : w.length = 1600)
    (ht : t.getD 0 0 = Tk T P s c 0 L ∧ t.getD 1 0 = Tk T P s c 1 L ∧ t.getD 2 0 = Tk T P s c 2 L)
    (hc : scale * dot ((eqKernel L).take keccakBits) w *
      (sumE (keccakInstanceWeights s) * t.getD 0 0 +
        (sumE (keccakInstanceWeights s) + t.getD 1 0) * t.getD 2 0) = value) :
    value = scale * phi T P s w c L := by
  rw [← hc, dot_weights w L hL hw, kappa_eq, ht.1, ht.2.1, ht.2.2, phi]
  ring

/-! ## The specification -/

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- The tail of a layer: `t`, the final check, `β`, the next claim. -/
noncomputable def tailSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (Tq : β → States) (P : ℕ) (claim : KeccakClaim) (hshape : ClaimShape P claim) (s : E)
    (res : E × E × List E) (hres : res.2.2.length = P + 1) (res2 : List E × E)
    (hres2 : res2.1.length = 11)
    (hβ : (L₀ : ℝ≥0∞) * errE 2 + T ≤ εmax) :
    Spec (layerTail claim s res res2)
      (Doomed C (fun q ↦ res2.2 = res.2.1 * phi (Tq q) P s claim.weights res.2.2 res2.1 ∧ R q))
      (fun c h ↦ ClaimShape P c ∧ Doomed C (fun q ↦ ClaimTrue (Tq q) P c ∧ R q) h) εmax 0 T :=
  (doomReadN (T := (L₀ : ℝ≥0∞) * errE 2 + T) hst _ hβ 2).bind' fun t ↦
    (Spec.require (Pre := fun h ↦ t.length = 2 + 1 ∧ Doomed C (fun q ↦ res2.2 =
        res.2.1 * phi (Tq q) P s claim.weights res.2.2 res2.1 ∧ R q) h)
      (Post := fun _ h ↦ Doomed C (fun q ↦ (t.getD 0 0 = Tk (Tq q) P s res.2.2 0 res2.1 ∧
        t.getD 1 0 = Tk (Tq q) P s res.2.2 1 res2.1 ∧
        t.getD 2 0 = Tk (Tq q) P s res.2.2 2 res2.1) ∧ R q) h)
      fun _ hpre hc ↦ Doomed.mono hpre.2 fun q ⟨ht, hR⟩ ↦
        ⟨final_check (Tq q) P s claim.weights res.2.2 res2.1 res.2.1 res2.2 t hres2
          hshape.2.2 ht hc, hR⟩).bind' fun _ ↦
      (doomSample (εmax := εmax) (T := T) hst hcard _
        (fun b q ↦ t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
          Tk (Tq q) P s res.2.2 0 res2.1 + b * (Tk (Tq q) P s res.2.2 1 res2.1 +
            b * Tk (Tq q) P s res.2.2 2 res2.1) ∧ R q) (errE 2)
        fun q hq ↦ by
          by_cases hR : R q
          · exact (avgE_mono fun b ↦ indE_mono fun hb ↦ hb.1).trans
              (quad_escape fun h ↦ hq ⟨h, hR⟩)
          · exact (avgE_mono fun b ↦ indE_mono (q := False) fun h ↦ hR h.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)).bind' fun b ↦
        (Spec.ret _).mono (fun h hd ↦ ⟨⟨keccakInstanceWeights_length s, hres,
            keccakLinearTranspose_length _⟩,
          Doomed.mono hd fun q ⟨htrue, hR⟩ ↦
            ⟨htrue.trans (batch_eq (Tq q) P s res.2.2 res2.1 hres2 b).symm, hR⟩⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **One layer** (`verify_layer`, `keccak.rs:115-196`): from doom of "the claim
holds of the states after the round" to doom of "the next claim holds of the states before it",
a claim of the same shape. Lead `0`; the evaluation point's group `L₀·46/|E|`, each sumcheck
round's `L₀·3/|E|`, `β`'s `L₀·2/|E|` plus the follower's lead `T`. -/
noncomputable def layerSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (Tq : β → States) (step P : ℕ) (claim : KeccakClaim) (hshape : ClaimShape P claim)
    (h46 : (L₀ : ℝ≥0∞) * errE 46 ≤ εmax)
    (hβ : (L₀ : ℝ≥0∞) * errE 2 + T ≤ εmax) :
    Spec (verifyKeccakLayer (P + 4) step claim)
      (Doomed C (fun q ↦ ClaimTrue (afterRound (Tq q) step) P claim ∧ R q))
      (fun c h ↦ ClaimShape P c ∧ Doomed C (fun q ↦ ClaimTrue (Tq q) P c ∧ R q) h) εmax 0 T :=
  have h3 : (L₀ : ℝ≥0∞) * errE 3 + 0 ≤ εmax := by
    rw [add_zero]; exact le_trans (by gcongr; exact errE_mono (by norm_num)) h46
  have h0 : (0 : ℝ≥0∞) ≤ εmax := zero_le
  Spec.congr (verifyKeccakLayer_eq P step claim).symm <|
  (doomReadN (T := (L₀ : ℝ≥0∞) * errE 46 + 0) hst _ (by rw [add_zero]; exact h46) 46).bind'
    fun product ↦
  (Spec.require
    (Pre := fun h ↦ product.length = 46 + 1 ∧
      Doomed C (fun q ↦ ClaimTrue (afterRound (Tq q) step) P claim ∧ R q) h)
    (Post := fun _ h ↦ product.length = 47 ∧ Doomed C (fun q ↦ (∀ c < 47, product.getD c 0 =
      (Gpoly (Tq q) P claim.point claim.weights).coeff c) ∧ R q) h)
    fun _ hpre hc ↦ ⟨hpre.1, Doomed.mono hpre.2 fun q ⟨hG, hR⟩ ↦
      ⟨product_check (Tq q) step P claim hshape product hG hc, hR⟩⟩).bind' fun _ ↦
  if hlen : product.length = 47 then
    ((doomSample (εmax := εmax) (T := 0) hst hcard _
      (fun s q ↦ polyEval product s = (Gpoly (Tq q) P claim.point claim.weights).eval s ∧ R q)
      (errE 46) fun q hq ↦ by
        by_cases hR : R q
        · exact (avgE_mono fun s ↦ indE_mono fun hs ↦ hs.1).trans
            (s_escape hlen (natDegree_Gpoly _ _ _ _) fun h ↦ hq ⟨h, hR⟩)
        · exact (avgE_mono fun s ↦ indE_mono (q := False) fun h ↦ hR h.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)).mono
      (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun s ↦
    ((packSpec (T := 0) hst hcard R (FP_eqFamily P s claim.weights Tq claim.point hshape.2.1)
      le_rfl h0 h3 claim.point [] (polyEval product s) 1 rfl).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨by
        rw [hv, one_mul, FP_nil], hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦
    if hres : res.2.2.length = P + 1 then
      ((sumcheckSpec (T := 0) hst hcard R
        (FX_plainFamily P s claim.weights Tq res.2.2 res.2.1) (count := 4) (by norm_num)
        (by norm_num) h0 h3 11 [] res.1 (by simp)).mono
        (fun _ (hd : res.2.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hR⟩ ↦ ⟨by
            rw [hv, FX_nil, List.nil_append, FP_full _ _ _ _ _ _ hshape.2.1 hres], hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res2 ↦
      if hres2 : res2.1.length = 11 then
        (tailSpec hst hcard R Tq P claim hshape s res hres res2 hres2 hβ).mono
          (fun _ (hd : res2.1.length = 11 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
            ⟨by rw [hv, List.nil_append, FX_full _ _ _ _ _ _ _ hres2], hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hres2 h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hshape.2.1)) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  else Spec.dead.mono (fun _ h ↦ hlen h.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end
end LeanVM.Protocol.KeccakGkr
end
-- ===== end of `LvmKeccakLayer` =====

/-!
# Candidates

A candidate's `q_keccak` column is read as `col : ℕ → K` (word `n`, `0` past the end): word
`x + 2^h·slot` is lane `slot` of step `x`'s input state (slots `0..24`), or for slot `25 + ℓ`
lane `ℓ` of the committed state after twelve rounds (`doc/leanvm` §`keccak:segments`).

* `inState col m x`: segment `m`'s committed input at step `x` (slots `25m .. 25m + 24`);
  `statesAt col d`: the states `12 - d` rounds into each segment, as bits (depth `d`);
  `statesAt_round`: depth `d` is the round `12(m + 1) - d - 1` of depth `d + 1`
  (`afterRound`), so a layer's specification applies (`claimTrue_round`).
* The statements: `outClaimsTrue` (the table's `25` output-lane claims at `inst`, against
  `keccakF` of the inputs), `outClaimsTrueMid` (against the second segment from the committed
  middle state), `midAgree` (the first segment's output and the committed middle state agree at
  `inst`, lane by lane), `RegionValid` (they agree at every step); `colTrue`, `slicesTrue`: the
  claims the reduction leaves on `q_keccak`. `outClaims_of_regionValid`: a valid region with
  true output claims has true middle-state claims.
* `ZeroOn δ acc n`: the multilinear extension of the table `δ` on `n` bits, with its first
  `|acc|` coordinates bound to `acc`, is identically zero; `zeroOn_escape`: a coordinate drawn
  uniformly makes a nonzero part-way extension zero with probability at most `1/|E|`.
  `midAgree_iff`, `regionValid_iff`: `midAgree` at `inst` and `RegionValid` are `ZeroOn` of the
  `25` tables `midDelta` at `inst` and at `[]`. This is the escape the phase drawing `inst`
  (the table sumcheck) charges, `h/|E|` per candidate, to turn `RegionValid` into `midAgree`.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Finset
open scoped ENNReal

section

variable (h : ℕ)

/-! ## States -/

/-- Segment `m`'s committed input at step `x`: slots `25m .. 25m + 24`. -/
def inState (col : ℕ → K) (m x : ℕ) : KeccakState :=
  Vector.ofFn fun l : Fin 25 ↦ K.lane (col (x + 2 ^ h * (25 * m + l)))

/-- The state `e` rounds into segment `m` at step `x`. -/
def segState (col : ℕ → K) (m e x : ℕ) : KeccakState := roundsFrom (12 * m) e (inState h col m x)

/-- The states at depth `d` (`12 - d` rounds into each segment), as bits. -/
def statesAt (col : ℕ → K) (d : ℕ) : States := fun m x j ↦ sbit (segState h col m (12 - d) x) j

theorem statesAt_round (col : ℕ → K) {d : ℕ} (hd : d < 12) (m x j : ℕ) (hm : m < 2)
    (hj : j < 1600) : statesAt h col d m x j = afterRound (statesAt h col (d + 1)) d m x j := by
  have e : 12 - d = (12 - (d + 1)) + 1 := by (clear * - hd; omega)
  rw [statesAt, segState, e, roundsFrom_succ (by (clear * - hd hm; omega)), sbit_round _ _ hj, afterRound, layerRC]
  have e2 : keccakDepth * (m + 1) - d - 1 = 12 * m + (12 - (d + 1)) := by
    rw [show keccakDepth = 12 from rfl]; (clear * - hd hm; omega)
  rw [e2]
  rfl

theorem claimTrue_round (col : ℕ → K) {d : ℕ} (hd : d < 12) (P : ℕ) (c : KeccakClaim) :
    ClaimTrue (statesAt h col d) P c ↔ ClaimTrue (afterRound (statesAt h col (d + 1)) d) P c := by
  unfold ClaimTrue
  rw [claimSum_congr P (fun m x j hm hj ↦ statesAt_round h col hd m x j hm hj)]

/-! ## The statements -/

/-- The multilinear extension over the steps of a `K`-valued function, at `pt`. -/
def stepMle (pt : List E) (f : ℕ → K) : E := ∑ x ∈ range (2 ^ h), eqAt pt x * ofK (f x)

/-- Lane `l` of a state as a word. -/
def laneWord (a : KeccakState) (l : ℕ) : K := K.ofLane (Keccak.lane a l)

/-- **The table's output-lane claims** at `inst`: lane `l` of `keccakF` of each step's input. -/
def outClaimsTrue (col : ℕ → K) (inst output : List E) : Prop :=
  ∀ l < 25, stepMle h inst (fun x ↦ laneWord (keccakF1600 (inState h col 0 x)) l) = output.getD l 0

/-- The output-lane claims against the second segment, from the committed middle state. -/
def outClaimsTrueMid (col : ℕ → K) (inst output : List E) : Prop :=
  ∀ l < 25, stepMle h inst (fun x ↦ laneWord (roundsFrom 12 12 (inState h col 1 x)) l) =
    output.getD l 0

/-- The first segment's output and the committed middle state agree at `inst`, lane by lane. -/
def midAgree (col : ℕ → K) (inst : List E) : Prop :=
  ∀ l < 25, stepMle h inst (fun x ↦ laneWord (roundsFrom 0 12 (inState h col 0 x)) l) =
    stepMle h inst (fun x ↦ col (x + 2 ^ h * (25 + l)))

/-- **The committed middle state is twelve rounds of the input**, at every step. -/
def RegionValid (col : ℕ → K) : Prop :=
  ∀ x < 2 ^ h, inState h col 1 x = roundsFrom 0 12 (inState h col 0 x)

/-- A column claim on `q_keccak` holds: the column's multilinear extension (step bits low, the
six slot bits high) at the claim's point. -/
def colTrue (col : ℕ → K) (c : ColumnClaim) : Prop :=
  c.column = qkeccak ∧ c.point.length = h + 6 ∧
    c.value = ∑ n ∈ range (2 ^ (h + 6)), eqAt c.point n * ofK (col n)

/-- The `64` bit-slice claims hold: slice `i`'s multilinear extension at `point` is
`slices[i]`. -/
def slicesTrue (col : ℕ → K) (point slices : List E) : Prop :=
  point.length = h + 6 ∧ slices.length = 64 ∧ ∀ i < 64,
    slices.getD i 0 = ∑ n ∈ range (2 ^ (h + 6)), eqAt point n * bitE ((col n).toBitVec.getLsbD i)

theorem lane_inState (col : ℕ → K) (m x : ℕ) {l : ℕ} (hl : l < 25) :
    Keccak.lane (inState h col m x) l = K.lane (col (x + 2 ^ h * (25 * m + l))) := by
  rw [lane_eq _ hl, inState, Vector.getElem_ofFn]

/-! ## A multilinear zero test -/

/-- The table `δ` with its first `|acc|` coordinates bound to `acc`, at the remaining index `v`. -/
def foldT (δ : ℕ → E) (acc : List E) (v : ℕ) : E :=
  ∑ w ∈ range (2 ^ acc.length), eqAt acc w * δ (w + 2 ^ acc.length * v)

/-- The multilinear extension of `δ` on `n` bits, its first coordinates bound to `acc`, is
identically zero. -/
def ZeroOn (δ : ℕ → E) (acc : List E) (n : ℕ) : Prop :=
  ∀ v < 2 ^ (n - acc.length), foldT δ acc v = 0

theorem foldT_nil (δ : ℕ → E) (v : ℕ) : foldT δ [] v = δ v := by simp [foldT]

theorem foldT_snoc (δ : ℕ → E) (acc : List E) (c : E) (v : ℕ) :
    foldT δ (acc ++ [c]) v = (1 + c) * foldT δ acc (2 * v) + c * foldT δ acc (2 * v + 1) := by
  unfold foldT
  rw [List.length_append, List.length_singleton, pow_succ, mul_comm (2 ^ acc.length) 2,
    sum_range_mul 2 (2 ^ acc.length), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := Finset.mem_range.1 hw
    rw [eqAt_append, Nat.mul_zero, Nat.zero_add, Nat.div_eq_of_lt hw']
    simp only [eqAt_cons, eqAt_nil, Nat.zero_mod, zero_ne_one, ite_false, mul_one]
    rw [show w + 2 * 2 ^ acc.length * v = w + 2 ^ acc.length * (2 * v) by ring]
    ring
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := Finset.mem_range.1 hw
    have hd : (2 ^ acc.length * 1 + w) / 2 ^ acc.length = 1 := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hw']
    rw [eqAt_append, hd, eqAt_mod acc (2 ^ acc.length * 1 + w), Nat.add_comm,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw']
    simp only [eqAt_cons, eqAt_nil, Nat.one_mod, ite_true, mul_one]
    rw [show w + 2 ^ acc.length + 2 * 2 ^ acc.length * v =
      w + 2 ^ acc.length * (2 * v + 1) by ring]
    ring

theorem zeroOn_nil (δ : ℕ → E) (n : ℕ) : ZeroOn δ [] n ↔ ∀ v < 2 ^ n, δ v = 0 := by
  simp [ZeroOn, foldT_nil]

theorem zeroOn_full (δ : ℕ → E) {acc : List E} {n : ℕ} (h : acc.length = n) :
    ZeroOn δ acc n ↔ ∑ w ∈ range (2 ^ n), eqAt acc w * δ w = 0 := by
  rw [ZeroOn, h, Nat.sub_self]
  simp [foldT, h]

/-- **The zero test's escape**: a coordinate drawn uniformly makes a nonzero part-way extension
zero at one value at most. -/
theorem zeroOn_escape (δ : ℕ → E) {n : ℕ} {acc : List E} (hacc : acc.length < n)
    (hne : ¬ ZeroOn δ acc n) :
    avgE (fun c ↦ indE (ZeroOn δ (acc ++ [c]) n)) ≤ errE 1 := by
  obtain ⟨v, hv, hfv⟩ : ∃ v < 2 ^ (n - acc.length), foldT δ acc v ≠ 0 := by
    by_contra hall
    exact hne fun v hv ↦ by_contra fun h0 ↦ hall ⟨v, hv, h0⟩
  have hm : n - acc.length = (n - (acc.length + 1)) + 1 := by (clear * - hacc; omega)
  have hv2 : v / 2 < 2 ^ (n - (acc.length + 1)) := by
    rw [hm, pow_succ] at hv; (clear * - hv; omega)
  -- the pair at `v / 2` is not zero, so its fold is a nonzero affine function of `c`
  let a0 := foldT δ acc (2 * (v / 2))
  let a1 := foldT δ acc (2 * (v / 2) + 1)
  have hpair : ¬ (a0 = 0 ∧ a1 = 0) := by
    rintro ⟨h0, h1⟩
    rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv0
    · exact hfv (by rw [show v = 2 * (v / 2) by (clear * - hv0; omega)]; exact h0)
    · exact hfv (by rw [show v = 2 * (v / 2) + 1 by (clear * - hv0; omega)]; exact h1)
  open Polynomial in
  have hne' : (C a0 + C (a0 + a1) * X : E[X]) ≠ 0 := by
    intro he
    refine hpair ⟨?_, ?_⟩
    · have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa using this
    · have h0 : a0 = 0 := by have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa using this
      have := congrArg (AddMonoidAlgebra.coeff · 1) he
      simp at this
      rw [h0, zero_add] at this; exact this
  open Polynomial in
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
    (sz_escape hne' (q := 0) (d := 1) (natDegree_add_le_of_degree_le
      ((natDegree_C _).trans_le (by norm_num)) ((natDegree_C_mul_le _ _).trans (by simp)))
      (by simp))
  have := hc (v / 2) (by rw [List.length_append, List.length_singleton]; exact hv2)
  rw [foldT_snoc] at this
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_zero]
  rw [← this]
  ring

/-- The `25` tables of the middle state's mismatch: lane `l` of the first segment's output
minus (plus, in characteristic two) the committed middle state's, at each step. -/
def midDelta (col : ℕ → K) (l x : ℕ) : E :=
  ofK (laneWord (roundsFrom 0 12 (inState h col 0 x)) l) + ofK (col (x + 2 ^ h * (25 + l)))


open LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Complete

/-! ## Shapes (lvm2 T-G)

leanVM's `KeccakShape` (`keccak.rs:50-67`): the reduction runs `depth` layers per segment over
`segments` segments of one Keccak-f. v1's tables use `12 × 2` (`Shape.v1`, the constants of
`LvmVCore`), lvm2's tape `24 × 1` (`Shape.tape`). The generic statements cover one or two
segments (`Shape.Ok`).

A claim's point has `P + 1` coordinates. With two segments the top one is the segment and
`logSteps = P + 4`; with one segment it is the pack's top bit and `logSteps = P + 5`. The layer
theory of `LvmKeccakLayer*` sums over `(m, x)` with `m < 2`: `Shape.seg` and `Shape.step` read
such a pair as a segment and a step, and `layerRCS` gives its round constant. -/

/-- A GKR shape: `depth` layers per segment, `segments` segments. -/
structure Shape where
  /-- Layers per segment (`KECCAK_DEPTH`). -/
  depth : ℕ
  /-- Segments, `24 / depth`. -/
  segments : ℕ

namespace Shape

/-- v1's shape, `12 × 2` (`keccakDepth`, `keccakSegments`). -/
def v1 : Shape := ⟨keccakDepth, keccakSegments⟩

/-- The tape's shape, `24 × 1`. -/
def tape : Shape := ⟨24, 1⟩

/-- The bits of a segment index, `log2_ceil(segments)` (`keccak.rs:247`). -/
def segBits (sh : Shape) : ℕ := log2Ceil sh.segments

/-- The shapes the generic statements cover. -/
def Ok (sh : Shape) : Prop := (sh.segments = 1 ∨ sh.segments = 2) ∧ sh.depth * sh.segments = 24

/-- The segment of a claim's top coordinate `m`. -/
def seg (sh : Shape) (m : ℕ) : ℕ := if sh.segments = 1 then 0 else m

/-- The step of the pair `(m, x)`: `x`, plus `2^(P+4)·m` with one segment. -/
def step (sh : Shape) (P m x : ℕ) : ℕ := if sh.segments = 1 then x + 2 ^ (P + 4) * m else x

/-- The log of the number of steps for claims with `P + 1` point coordinates. -/
def logSteps (sh : Shape) (P : ℕ) : ℕ := if sh.segments = 1 then P + 5 else P + 4

theorem v1_ok : v1.Ok := ⟨Or.inr rfl, rfl⟩

theorem tape_ok : tape.Ok := ⟨Or.inl rfl, rfl⟩

theorem v1_segBits : v1.segBits = 1 := by decide

theorem tape_segBits : tape.segBits = 0 := by decide

theorem v1_logSteps (P : ℕ) : v1.logSteps P = P + 4 := rfl

theorem tape_logSteps (P : ℕ) : tape.logSteps P = P + 5 := rfl

theorem segBits_of_ok {sh : Shape} (hsh : sh.Ok) : sh.segBits = sh.segments - 1 := by
  rcases hsh.1 with h | h <;> rw [segBits, h] <;> decide

theorem seg_lt {sh : Shape} (hsh : sh.Ok) {m : ℕ} (hm : m < 2) : sh.seg m < sh.segments := by
  unfold seg; rcases hsh.1 with h | h <;> simp [h] <;> (clear * - hm; omega)

end Shape

/-! ### The programs at a shape (VCore's, with `sh.depth` and `sh.segments`) -/

/-- `verify_layer` at the shape `sh` (VCore's `verifyKeccakLayer`, `keccak.rs:115-196`). -/
def verifyKeccakLayerS (sh : Shape) (logSteps step : ℕ) (claim : KeccakClaim) :
    VerifierProgram KeccakClaim := do
  let packBits := logSteps - 4
  let product ← VerifierProgram.readScalars productBits
  let projected := sumE ((List.range productBits).map fun c ↦
    sumE ((List.zip claim.mu rmfeProject).filterMap fun (m, mask) ↦
      if mask.testBit c then some m else none) * product.getD c 0)
  let segments := eqKernel (claim.point.drop packBits)
  let iota := sumE ((List.range sh.segments).map fun segment ↦
    let constant := keccakRC.getD (sh.depth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * sumE ((List.range 64).filterMap fun z ↦
      if constant.toNat.testBit z then some (claim.weights.getD z 0) else none))
  VerifierProgram.require (projected + iota * sumE claim.mu = claim.value)
  let s ← VerifierProgram.sampleChallenge
  let mu := keccakInstanceWeights s
  let kappa := sumE mu
  let (value, scale, point) ← keccakPackRounds claim.point (polyEval product s) 1
  let (localPoint, value) ← sumcheck value 4 (List.replicate keccakLocalBits none)
  let t ← VerifierProgram.readScalars 3
  let eq := eqKernel localPoint
  let t0 := t.getD 0 0
  let t1 := t.getD 1 0
  let t2 := t.getD 2 0
  VerifierProgram.require
    (scale * dot (eq.take keccakBits) claim.weights * (kappa * t0 + (kappa + t1) * t2) = value)
  let beta ← VerifierProgram.sampleChallenge
  let weights := (List.range keccakBits).map fun j ↦
    eq.getD j 0 + beta * (eq.getD (keccakAlong j 4) 0 + beta * eq.getD (keccakAlong j 3) 0)
  return ⟨t0 + beta * (t1 + beta * t2), mu, point, keccakLinearTranspose weights⟩

/-- The layers at the shape `sh` (`keccak.rs:264-267`). -/
def keccakLayersS (sh : Shape) (logSteps : ℕ) : List ℕ → KeccakClaim → VerifierProgram KeccakClaim
  | [], claim => return claim
  | step :: steps, claim => do
    let claim ← verifyKeccakLayerS sh logSteps step claim
    keccakLayersS sh logSteps steps claim

theorem verifyKeccakLayer_v1 (logSteps step : ℕ) (claim : KeccakClaim) :
    verifyKeccakLayer logSteps step claim = verifyKeccakLayerS Shape.v1 logSteps step claim := rfl

theorem keccakLayers_v1 (logSteps : ℕ) :
    ∀ (steps : List ℕ) (claim : KeccakClaim),
      keccakLayers logSteps steps claim = keccakLayersS Shape.v1 logSteps steps claim
  | [], _ => rfl
  | step :: steps, claim => by
    rw [keccakLayers, keccakLayersS, verifyKeccakLayer_v1]
    exact congrArg _ (funext fun c ↦ keccakLayers_v1 logSteps steps c)

/-! ### A layer at a shape -/

/-- The round constant of the pair's segment at layer `step`: round
`depth·(seg m + 1) - step - 1`. -/
def layerRCS (sh : Shape) (step m : ℕ) : UInt64 :=
  keccakRC.getD (sh.depth * (sh.seg m + 1) - step - 1) 0

/-- The states after the layer's round, at the shape `sh`. -/
def afterRoundS (sh : Shape) (T : States) (step : ℕ) : States :=
  fun m x j ↦ roundB (layerRCS sh step m) (T m x) j

theorem afterRound_v1 (T : States) (step : ℕ) : afterRound T step = afterRoundS Shape.v1 T step := rfl

/-- The verifier's `iota` at the shape `sh`. -/
def iotaOfS (sh : Shape) (logSteps step : ℕ) (claim : KeccakClaim) : E :=
  sumE ((List.range sh.segments).map fun segment ↦
    let constant := keccakRC.getD (sh.depth * (segment + 1) - step - 1) 0
    (eqKernel (claim.point.drop (logSteps - 4))).getD segment 0 *
      sumE ((List.range 64).filterMap fun z ↦
        if constant.toNat.testBit z then some (claim.weights.getD z 0) else none))

/-- A layer at the shape `sh`, with the tuples of the `do` block as projections. -/
def layerProgS (sh : Shape) (logSteps step : ℕ) (claim : KeccakClaim) :
    VerifierProgram KeccakClaim :=
  VerifierProgram.readScalars productBits >>= fun product ↦
  VerifierProgram.require (projectedOf claim product + iotaOfS sh logSteps step claim *
      sumE claim.mu = claim.value) >>= fun _ ↦
  VerifierProgram.sampleChallenge >>= fun s ↦
  keccakPackRounds claim.point (polyEval product s) 1 >>= fun res ↦
  sumcheck res.1 4 (List.replicate keccakLocalBits none) >>= fun res2 ↦
  layerTail claim s res res2

theorem verifyKeccakLayerS_eq (sh : Shape) (logSteps step : ℕ) (claim : KeccakClaim) :
    verifyKeccakLayerS sh logSteps step claim = layerProgS sh logSteps step claim := rfl

/-- The claim's sum after the round at a shape (`claimSum_round` with `layerRCS`). -/
theorem claimSum_roundS (sh : Shape) (T : States) (step P : ℕ) (point mu w : List E)
    (hpt : point.length = P + 1) :
    claimSum (afterRoundS sh T step) P point mu w =
      ∑ i ∈ range 16, mu.getD i 0 * projE (rmfeProject.getD i 0) (Gpoly T P point w) +
        (∑ m ∈ range 2, eqAt (point.drop P) m * iotaW (layerRCS sh step m) w) *
          ∑ i ∈ range 16, mu.getD i 0 := by

  have hb : ∀ z i j, bitE (stAt (afterRoundS sh T step) P z i j) =
      bitE (chiB (Lb (stAt T P z i)) j) + bitE (iotaB (layerRCS sh step (z / 2 ^ P)) j) := by
    intro z i j
    rw [stAt, afterRoundS, roundB, bitE_xor]
    rfl
  have e1 : claimSum (afterRoundS sh T step) P point mu w =
      ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * ∑ i ∈ range 16, mu.getD i 0 *
        ∑ j ∈ range 1600, w.getD j 0 * bitE (chiB (Lb (stAt T P z i)) j) +
      ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * (∑ i ∈ range 16, mu.getD i 0) *
        iotaW (layerRCS sh step (z / 2 ^ P)) w := by
    rw [claimSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have : ∑ i ∈ range 16, mu.getD i 0 * ∑ j ∈ range 1600, w.getD j 0 *
          bitE (stAt (afterRoundS sh T step) P z i j) =
        ∑ i ∈ range 16, mu.getD i 0 * ∑ j ∈ range 1600, w.getD j 0 *
          bitE (chiB (Lb (stAt T P z i)) j) +
        (∑ i ∈ range 16, mu.getD i 0) * iotaW (layerRCS sh step (z / 2 ^ P)) w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hb, mul_add, Finset.sum_add_distrib, sum_iotaB]
    rw [this]
    ring
  have p1 : ∑ i ∈ range 16, mu.getD i 0 * projE (rmfeProject.getD i 0) (Gpoly T P point w) =
      ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * ∑ i ∈ range 16, mu.getD i 0 *
        ∑ j ∈ range 1600, w.getD j 0 * bitE (chiB (Lb (stAt T P z i)) j) := by
    have h : ∀ i ∈ range 16, mu.getD i 0 * projE (rmfeProject.getD i 0) (Gpoly T P point w) =
        mu.getD i 0 * ∑ z ∈ range (2 ^ (P + 1)), eqAt point z *
          ∑ j ∈ range 1600, w.getD j 0 * bitE (chiB (Lb (stAt T P z i)) j) :=
      fun i hi ↦ by rw [projE_Gpoly T P point w (Finset.mem_range.1 hi)]
    rw [Finset.sum_congr rfl h]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have p2 : ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * (∑ i ∈ range 16, mu.getD i 0) *
        iotaW (layerRCS sh step (z / 2 ^ P)) w =
      (∑ m ∈ range 2, eqAt (point.drop P) m * iotaW (layerRCS sh step m) w) *
        ∑ i ∈ range 16, mu.getD i 0 := by
    rw [← sum_segment hpt (fun m ↦ iotaW (layerRCS sh step m) w), Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [e1, p1, p2]
/-- **The verifier's `iota` at a shape** (`keccak.rs:133-139`). -/
theorem iota_eqS {sh : Shape} (hsh : sh.Ok) (step P : ℕ) (claim : KeccakClaim)
    (hpt : claim.point.length = P + 1) :
    iotaOfS sh (sh.logSteps P) step claim =
      ∑ m ∈ range 2, eqAt (claim.point.drop P) m * iotaW (layerRCS sh step m) claim.weights := by
  have hsum : ∀ c : UInt64, sumE ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none) = iotaW c claim.weights :=
    fun c ↦ by rw [sumE_filterMap_range]; rfl
  have hl : (claim.point.drop P).length = 1 := by simp [hpt]
  unfold iotaOfS
  simp only []
  rw [sumE_eq_sum, list_sum_range]
  rcases hsh.1 with h1 | h2
  · have hd : claim.point.drop (sh.logSteps P - 4) = [] := by
      rw [Shape.logSteps, if_pos h1]; exact List.drop_eq_nil_of_le (by rw [hpt]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - P; omega)))
    have hseg : ∀ m, layerRCS sh step m = keccakRC.getD (sh.depth * (0 + 1) - step - 1) 0 :=
      fun m ↦ by rw [layerRCS, Shape.seg, if_pos h1]
    have h2 : ∑ m ∈ range 2, eqAt (claim.point.drop P) m = 1 := by
      simpa [hl] using sum_eqAt (claim.point.drop P)
    simp only [hseg]
    rw [← Finset.sum_mul, h2, one_mul, h1, Finset.sum_range_one, hd, eqKernel_getD, hsum]
    simp
  · have hlog : sh.logSteps P - 4 = P := by rw [Shape.logSteps, if_neg (by (clear * - h2; omega))]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - P; omega))
    rw [hlog, h2]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.1 hm
    rw [eqKernel_getD, hl, ite_eq_left (by simpa using hm'), hsum, layerRCS, Shape.seg,
      if_neg (by (clear * - h2; omega))]

/-- **The product check** at a shape. -/
theorem product_checkS {sh : Shape} (hsh : sh.Ok) (T : States) (step P : ℕ) (claim : KeccakClaim)
    (hshape : ClaimShape P claim) (product : List E)
    (hG : ∀ c < 47, product.getD c 0 = (Gpoly T P claim.point claim.weights).coeff c)
    (hc : projectedOf claim product + iotaOfS sh (sh.logSteps P) step claim * sumE claim.mu =
      claim.value) :
    ClaimTrue (afterRoundS sh T step) P claim := by
  rw [ClaimTrue, claimSum_roundS sh T step P _ _ _ hshape.2.1, ← hc, projectedOf,
    projected_eq claim.mu product hshape.1 _ hG, iota_eqS hsh step P claim hshape.2.1,
    sumE_mu hshape.1]

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **One layer at a shape** (`layerSpec` with `layerRCS`): from doom of "the claim holds of the
states after the round" to doom of "the next claim holds of the states before it". -/
noncomputable def layerSpecS {sh : Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (Tq : β → States) (step P : ℕ) (claim : KeccakClaim) (hshape : ClaimShape P claim)
    (h46 : (L₀ : ℝ≥0∞) * errE 46 ≤ εmax)
    (hβ : (L₀ : ℝ≥0∞) * errE 2 + T ≤ εmax) :
    Spec (verifyKeccakLayerS sh (sh.logSteps P) step claim)
      (Doomed C (fun q ↦ ClaimTrue (afterRoundS sh (Tq q) step) P claim ∧ R q))
      (fun c h ↦ ClaimShape P c ∧ Doomed C (fun q ↦ ClaimTrue (Tq q) P c ∧ R q) h) εmax 0 T :=
  have h3 : (L₀ : ℝ≥0∞) * errE 3 + 0 ≤ εmax := by
    rw [add_zero]; exact le_trans (by gcongr; exact errE_mono (by norm_num)) h46
  have h0 : (0 : ℝ≥0∞) ≤ εmax := zero_le
  Spec.congr (verifyKeccakLayerS_eq sh (sh.logSteps P) step claim).symm <|
  (doomReadN (T := (L₀ : ℝ≥0∞) * errE 46 + 0) hst _ (by rw [add_zero]; exact h46) 46).bind'
    fun product ↦
  (Spec.require
    (Pre := fun h ↦ product.length = 46 + 1 ∧
      Doomed C (fun q ↦ ClaimTrue (afterRoundS sh (Tq q) step) P claim ∧ R q) h)
    (Post := fun _ h ↦ product.length = 47 ∧ Doomed C (fun q ↦ (∀ c < 47, product.getD c 0 =
      (Gpoly (Tq q) P claim.point claim.weights).coeff c) ∧ R q) h)
    fun _ hpre hc ↦ ⟨hpre.1, Doomed.mono hpre.2 fun q ⟨hG, hR⟩ ↦
      ⟨product_checkS hsh (Tq q) step P claim hshape product hG hc, hR⟩⟩).bind' fun _ ↦
  if hlen : product.length = 47 then
    ((doomSample (εmax := εmax) (T := 0) hst hcard _
      (fun s q ↦ polyEval product s = (Gpoly (Tq q) P claim.point claim.weights).eval s ∧ R q)
      (errE 46) fun q hq ↦ by
        by_cases hR : R q
        · exact (avgE_mono fun s ↦ indE_mono fun hs ↦ hs.1).trans
            (s_escape hlen (natDegree_Gpoly _ _ _ _) fun h ↦ hq ⟨h, hR⟩)
        · exact (avgE_mono fun s ↦ indE_mono (q := False) fun h ↦ hR h.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)).mono
      (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun s ↦
    ((packSpec (T := 0) hst hcard R (FP_eqFamily P s claim.weights Tq claim.point hshape.2.1)
      le_rfl h0 h3 claim.point [] (polyEval product s) 1 rfl).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨by
        rw [hv, one_mul, FP_nil], hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦
    if hres : res.2.2.length = P + 1 then
      ((sumcheckSpec (T := 0) hst hcard R
        (FX_plainFamily P s claim.weights Tq res.2.2 res.2.1) (count := 4) (by norm_num)
        (by norm_num) h0 h3 11 [] res.1 (by simp)).mono
        (fun _ (hd : res.2.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hR⟩ ↦ ⟨by
            rw [hv, FX_nil, List.nil_append, FP_full _ _ _ _ _ _ hshape.2.1 hres], hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res2 ↦
      if hres2 : res2.1.length = 11 then
        (tailSpec hst hcard R Tq P claim hshape s res hres res2 hres2 hβ).mono
          (fun _ (hd : res2.1.length = 11 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
            ⟨by rw [hv, List.nil_append, FX_full _ _ _ _ _ _ _ hres2], hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hres2 h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hshape.2.1)) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  else Spec.dead.mono (fun _ h ↦ hlen h.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
/-! ### States at a shape

A candidate gives each segment's input at each step, `I m x` (v1: `inState h col`, the
committed column; the tape: the virtual inputs). -/

/-- The state `e` rounds into segment `m` at step `x`. -/
def segStateS (sh : Shape) (I : ℕ → ℕ → KeccakState) (m e x : ℕ) : KeccakState :=
  roundsFrom (sh.depth * m) e (I m x)

/-- The states at depth `d` (`depth - d` rounds into each segment), as bits, indexed as the
layer theory reads them (`Shape.seg`, `Shape.step`). -/
def statesOfS (sh : Shape) (P : ℕ) (I : ℕ → ℕ → KeccakState) (d : ℕ) : States :=
  fun m x j ↦ sbit (segStateS sh I (sh.seg m) (sh.depth - d) (sh.step P m x)) j

theorem statesAt_v1 (h P : ℕ) (col : ℕ → K) (d : ℕ) :
    statesAt h col d = statesOfS Shape.v1 P (inState h col) d := rfl

theorem statesOfS_round {sh : Shape} (hsh : sh.Ok) (P : ℕ) (I : ℕ → ℕ → KeccakState) {d : ℕ}
    (hd : d < sh.depth) (m x j : ℕ) (hm : m < 2) (hj : j < 1600) :
    statesOfS sh P I d m x j = afterRoundS sh (statesOfS sh P I (d + 1)) d m x j := by
  have hs := Shape.seg_lt hsh hm
  have hD := hsh.2
  generalize hsm : sh.seg m = sm at hs
  have hle : sh.depth * (sm + 1) ≤ sh.depth * sh.segments := Nat.mul_le_mul_left _ hs
  rw [mul_add, mul_one] at hle
  generalize hA : sh.depth * sm = A at hle
  have e : sh.depth - d = (sh.depth - (d + 1)) + 1 := by (clear * - hd; omega)
  have hlt : A + (sh.depth - (d + 1)) < 24 := by (clear * - hd hD hle; omega)
  have e2 : sh.depth * (sm + 1) - d - 1 = A + (sh.depth - (d + 1)) := by
    rw [mul_add, mul_one, hA]; (clear * - hd hA; omega)
  rw [statesOfS, segStateS, hsm, hA, e, roundsFrom_succ hlt, sbit_round _ _ hj, afterRoundS,
    layerRCS, hsm, e2]
  show _ = roundB _ (fun j ↦ sbit (roundsFrom (sh.depth * sh.seg m) (sh.depth - (d + 1))
    (I (sh.seg m) (sh.step P m x))) j) j
  rw [hsm, hA]

theorem claimTrue_roundS {sh : Shape} (hsh : sh.Ok) (P : ℕ) (I : ℕ → ℕ → KeccakState) {d : ℕ}
    (hd : d < sh.depth) (c : KeccakClaim) :
    ClaimTrue (statesOfS sh P I d) P c ↔
      ClaimTrue (afterRoundS sh (statesOfS sh P I (d + 1)) d) P c := by
  unfold ClaimTrue
  rw [claimSum_congr P (fun m x j hm hj ↦ statesOfS_round hsh P I hd m x j hm hj)]

/-- The states at the inputs' depth on one segment: the inputs themselves, at step `i + 16·z`. -/
theorem claimTrue_inputs_tape (P : ℕ) (I : ℕ → ℕ → KeccakState) (c : KeccakClaim) :
    ClaimTrue (statesOfS Shape.tape P I 24) P c ↔
      c.value = ∑ z ∈ range (2 ^ (P + 1)), eqAt c.point z * ∑ i ∈ range 16, c.mu.getD i 0 *
        ∑ j ∈ range 1600, c.weights.getD j 0 * bitE (sbit (I 0 (i + 16 * z)) j) := by
  unfold ClaimTrue claimSum
  have e : ∀ z i j, stAt (statesOfS Shape.tape P I 24) P z i j = sbit (I 0 (i + 16 * z)) j := by
    intro z i j
    have h := Nat.mod_add_div z (2 ^ P)
    have : i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P) = i + 16 * z := by
      calc i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P)
          = i + 16 * (z % 2 ^ P + 2 ^ P * (z / 2 ^ P)) := by rw [pow_add]; ring
        _ = i + 16 * z := by rw [h]
    show sbit (roundsFrom (24 * 0) (24 - 24)
      (I 0 (i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P)))) j = _
    rw [this]; rfl
  simp only [e]

end
end LeanVM.Protocol.KeccakGkr

end ScopeLvmKeccakCandidate

section ScopeLvmWhirLevelMidSpec
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/LevelMidSpec.lean` (formal rev 40f877dc) as
-- `LvmWhirLevelMidSpec` for lvm (WP-7). Changed for the unique-decoding regime: no out-of-domain group and no proof
-- of work (`hεO`, `hOlt`, `hεQ`'s `2^-17` go); the query group's escape is `eQueryUd`, its one candidate from the
-- next code's list bound `P'.listMax ≤ 1` (`MidHyp.hL'`); the predicates are read on the opening's view
-- `viewC c₀ n₀ (commits h)` and the opening is of commitment `cidx c₀ n₀ i`.
/-
  LeanVM.Protocol.Whir.Sound.LevelMidSpec

  The doom-calculus specification of a WHIR level with a next commitment, unique decoding.
-/



-- (GOLF2: 7 declarations that `certified` does not use moved verbatim to `LvmWhirSuffixROff`, outside its import closure.)

-- ===== merged from `LvmWhirGrind` (GOLF module merge: `LvmWhirGrind.lean` is now a stub importing `LvmWhirLevelMidSpec`) =====
section
-- New for lvm2 (WP PI-GRIND). The escape of a WHIR query group with in-answer grinding.
/-
  LeanVM.Protocol.Whir.Sound.Grind

  The proof of work before a level's positions (`powCheck g`, `LvmWhirProg`) divides the query
  group's escape probability by `2^g`.
-/

/-!
# The query group with a proof of work

With `g > 0` a WHIR level reads the nonce (a prover move, so the query group starts at the
boundary it ends) and then draws the PoW challenge `c`, rejecting unless its top `g` bits are zero
(`powOK g c`: `int(c) < 2^(192 − g)`). The PoW challenge, the positions, `λ` and the openings are
one group (no prover move between them), so the Fiat–Shamir compiler charges them as one event at
the nonce query (`LvmPotential`), and the group's escape is the joint one:

* `card_powOK`: exactly `2^(192 − g)` challenges pass (`int` is a bijection onto `[0, 2^192)`);
* `escRet_powCheck_le`: if the rest of the group escapes with probability at most `e` from every
  history with the same commitments, the group with the proof of work escapes with probability
  at most `2^-g · e` (the rest of the group does not read the PoW challenge);
* `escRet_queryFragG_le_ud`, `escRet_queryFragG_le_finViol`: the query groups of
  `LvmWhirGroupEscape` with the proof of work, at `2^-g · eQueryUd` and `2^-g · eQueryFinal`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram Finset

section

/-- **The passing challenges**: `2^(192 − g)` of the `2^192`, for `g ≤ 192`. -/
theorem card_powOK (g : ℕ) (hg : g ≤ 192) :
    (univ.filter fun c : E ↦ powOK g c).card = 2 ^ (192 - g) := by
  have h1 : (univ.filter fun c : E ↦ powOK g c).card =
      (univ.filter fun x : Fin ((2 ^ 64) ^ 3) ↦ (x : ℕ) < 2 ^ (192 - g)).card := by
    rw [← Finset.card_map eNatEquiv.toEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [powOK, ← eNatEquiv_val, Equiv.apply_symm_apply]
  rw [h1, Fin.card_filter_val_lt]
  refine min_eq_right ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The fraction of passing challenges is `2^-g`. -/
theorem frac_powOK (g : ℕ) (hg : g ≤ 192) :
    (Fintype.card E : ENNReal)⁻¹ * ((univ.filter fun c : E ↦ powOK g c).card : ENNReal) =
      (2 : ENNReal)⁻¹ ^ g := by
  rw [card_powOK g hg, card_E]
  have h : (2 : ENNReal) ^ 192 = 2 ^ g * 2 ^ (192 - g) := by
    rw [← pow_add, Nat.add_sub_cancel' hg]
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, h, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one, ENNReal.inv_pow]

open Classical in
/-- **The proof of work divides a group's escape by `2^g`.** -/
theorem escRet_powCheck_le {α : Type} (g : ℕ) (hg : g ≤ 192) (Post : α → List Ev → Prop)
    (h₀ : List Ev) (q : VerifierProgram α) (e : ENNReal)
    (hq : ∀ h, commits h = commits h₀ → escRet Post h [] q ≤ e) :
    escRet Post h₀ [] ((powCheck g).bind fun _ ↦ q) ≤ (2 : ENNReal)⁻¹ ^ g * e := by
  by_cases g0 : g = 0
  · subst g0
    simpa [powCheck] using hq h₀ rfl
  simp only [powCheck, g0, ↓reduceIte]
  rw [VerifierProgram.bind_assoc]
  change retExp _ h₀ [] (VerifierProgram.sample fun c ↦
    ((VerifierProgram.require (powOK g c)).bind fun _ ↦ q)) ≤ _
  simp only [retExp, List.nil_append]
  have hc : ∀ c : E, retExp (fun a h ↦ if Post a h then 0 else 1) h₀ [Ev.sample c]
      ((VerifierProgram.require (powOK g c)).bind fun _ ↦ q) ≤ if powOK g c then e else 0 := by
    intro c
    by_cases hp : powOK g c
    · simp only [VerifierProgram.require, hp, ↓reduceIte, VerifierProgram.ret_bind]
      rw [show [Ev.sample c] = [Ev.sample c] ++ [] from rfl, retExp_shift]
      exact hq _ (commits_append_sample h₀ c)
    · simp [VerifierProgram.require, hp, VerifierProgram.bind, retExp]
  calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, _
      ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, (if powOK g c then e else 0) := by
        gcongr with c; exact hc c
    _ = (Fintype.card E : ENNReal)⁻¹ * ((univ.filter fun c : E ↦ powOK g c).card : ENNReal) * e := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_assoc]
    _ = (2 : ENNReal)⁻¹ ^ g * e := by rw [frac_powOK g hg]

/-! ## The query groups -/

/-- The query group with the proof of work. -/
def queryFragG (g per depth t i : ℕ) : VerifierProgram (List ℕ × E × List (List K)) :=
  (powCheck g).bind fun _ ↦ queryFrag per depth t i

theorem noMoves_powCheck (g : ℕ) : NoMoves (powCheck g) := by
  unfold powCheck
  split
  · exact NoMoves.ret ()
  · refine noMoves_sampleE.bind fun c ↦ ?_
    unfold VerifierProgram.require
    split
    · exact NoMoves.ret ()
    · exact NoMoves.fail

theorem noMoves_queryFragG (g per depth t i : ℕ) : NoMoves (queryFragG g per depth t i) :=
  (noMoves_powCheck g).bind fun _ ↦ noMoves_queryFrag per depth t i

open Classical in
/-- **The query group of the final level, with the proof of work.** -/
theorem escRet_queryFragG_le_finViol (g : ℕ) (hg : g ≤ 192) (P : LevelCode) (per t c : ℕ)
    (hper : 1 ≤ per) (hpd : per * (P.κ + P.R) ≤ 192)
    (h₀ : List Ev) {wd : ℕ} {W : Word} (hW : (commits h₀)[c]? = some (P.κ + P.R, wd, W))
    (C : Fin P.n → E) (Φ : List E → E) (σ : E)
    (G : (Fin P.κ → Bool) → E) (hD : FinViol P C Φ σ G)
    (J : List ℕ × E × List (List K) → List (ℕ × ℕ × Word) → Prop)
    (hJ : ∀ (qs : List ℕ) (lam : E), (∀ q ∈ qs, q < P.n) → qs.length = t →
      ∑ x, (Φ (bitsL x) + 1 * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length)
          (bitsL x)) * G x ≠
        σ + 1 * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k] →
      J (qs, lam, qs.map W) (commits h₀)) :
    escRet (fun g h ↦ J g (commits h)) h₀ [] (queryFragG g per (P.κ + P.R) t c) ≤
      (2 : ENNReal)⁻¹ ^ g * eQueryFinal P t := by
  refine escRet_powCheck_le g hg _ h₀ _ _ fun h hh ↦ ?_
  rw [← hh] at hW
  refine escRet_queryFrag_le_finViol P per t c hper hpd h hW C Φ σ G hD
    (fun g cs ↦ J g cs) fun qs lam hr hlen hv ↦ ?_
  rw [hh]
  exact hJ qs lam hr hlen hv

/-! ## The moves before the proof of work, and the discount -/

/-- The discount `2^-g` only lowers an escape. -/
theorem grind_disc_le (g : ℕ) (x : ENNReal) : (2 : ENNReal)⁻¹ ^ g * x ≤ x :=
  mul_le_of_le_one_left' (pow_le_one₀ zero_le (by norm_num))

/-- **The separating challenge and the nonce keep a commitment invariant** (lead and follower's
allowance `T`; at `g = 0` there is nothing). -/
noncomputable def grindPreInv (I : CInv) (g : ℕ) {εmax T : ENNReal} (hT : T ≤ εmax) :
    Spec (grindPre g) (fun h ↦ I (commits h)) (fun _ h ↦ I (commits h)) εmax T T :=
  Spec.ite (fun _ ↦ (Spec.ret (Post := fun _ h ↦ I (commits h)) ()).congr
      (VerifierProgram.pure_eq ()).symm)
    (fun _ ↦ ((Spec.sampleE (Pre := fun h ↦ I (commits h)) (Post := fun _ h ↦ I (commits h))
        (T := 0) 0 fun h₀ hI ↦ by simp [hI]).bind' fun _ ↦
      (readInv I (T := T) hT).bind' fun _ ↦
        (Spec.ret (Post := fun _ h ↦ I (commits h)) ()).congr
          (VerifierProgram.pure_eq ()).symm).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
          (by simp) le_rfl)

end
end LeanVM.Protocol.Whir.Sound
end
-- ===== end of `LvmWhirGrind` =====

-- ===== merged from `LvmWhirLevelMid` (GOLF module merge: `LvmWhirLevelMid.lean` is now a stub importing `LvmWhirLevelMidSpec`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/LevelMid.lean` (formal rev 40f877dc) as
-- `LvmWhirLevelMid` for lvm (WP-7). Changed for the unique-decoding regime: the level is lvm's (`whirLevelsUd`: no
-- out-of-domain step, no proof of work, positions `per` per challenge, the opening of commitment `cidx c₀ n₀ i`),
-- so `OodC` is cut, the glue `glueLv` has one claim (leanVM's final-level `glueFin`, here for every level) and
-- `GlueC` follows `MidC` directly. The doom predicates are leanVM's, read on the opening's view of the commitments.
/-
  LeanVM.Protocol.Whir.Sound.LevelMid

  A WHIR level with a next commitment in the unique-decoding regime: the fold rounds, the
  commitment of the next oracle, the query group with `λ`, and the glued claim handed to the next
  level.
-/

/-!
# A level with a next commitment

`whirLevelsUd μ ℓ₀ per c₀ n₀ g dir w i (level :: next :: rest) s` (lvm's loop body) is, definitionally,
`midProg`: the fold rounds, then `midTail` (commitment, the moves before the proof of work and the
proof of work (`grindPre g`, `powCheck g`; nothing at `g = 0`), positions, `λ`, opening, query intro
polynomial, glue, next level).

Doom along the level (all functions of the opening's view `cs` of the commitments and of the
values in scope):

* `AfterFold r cs`: `A(i, ℓ)` for the state and challenges `r` returned by the fold rounds;
* `MidC r cs`: after the commitment of the next oracle (`cs = cs₀ ++ [next word]`);
* `GlueC r g cs`: after the query group `g = (positions, λ, rows)`: every member of the next list
  violates the glued claim; with the query intro polynomial this is `LevelPre` of the next level
  (`levelPre_next`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset

section

/-! ## The program -/

section Program

variable (μ ℓ₀ per c₀ n₀ g : ℕ) (dir : Bool) (w : List E → E) (i : ℕ) (level next : Whir.Level)
  (rest : List Whir.Level)

/-- The enforced sum of a level's opened rows. -/
def enfOf (lf : List E) (qs : List ℕ) (lam : E) (words : List (List K)) : E :=
  enforcedSum (if i = 0 then words.map fun row ↦ row.reverse.map ofK else words.map extRow) lf
    (powers lam qs.length)

/-- The state glued at the end of a level: the batched consistency claims with `λ` (leanVM's
final-level glue; lvm glues it on every level). -/
def glueLv (r : WhirStateT × List E) (qs : List ℕ) (lam : E) (words : List (List K))
    (hq : List E) : WhirStateT :=
  glueT lam r.1 [(enfOf i r.2 qs lam words, hq,
    fun x ↦ Verifier.inducedWeight (μ - r.1.folds.length) qs (powers lam qs.length) x)]

/-- After the query group: the query intro polynomial, then the next level. -/
def midFinish (r : WhirStateT × List E) (qs : List ℕ) (lam : E) (words : List (List K)) :
    VerifierProgram Unit :=
  (sumcheckRoundPoly 3 (enfOf i r.2 qs lam words) none).bind fun hq ↦
    whirLevelsUd μ ℓ₀ per c₀ n₀ g dir w (i + 1) (next :: rest) (glueLv μ i r qs lam words hq)

/-- After the fold rounds. -/
def midTail (r : WhirStateT × List E) : VerifierProgram Unit :=
  (readCommitment (μ - r.1.folds.length - next.fold + next.logInvRate) (3 * 2 ^ next.fold)).bind
    fun _ ↦
  (grindPre g).bind fun _ ↦ (powCheck g).bind fun _ ↦
  (samplePositions per (μ - r.1.folds.length + level.logInvRate) level.queries).bind fun qs ↦
  sampleChallenge.bind fun lam ↦ (queryOpenings (cidx c₀ n₀ i) qs).bind fun words ↦
    midFinish μ ℓ₀ per c₀ n₀ g dir w i next rest r qs lam words

/-- The level, unfolded. -/
def midProg (s : WhirStateT) : VerifierProgram Unit :=
  (foldRoundsT level.fold s []).bind fun r ↦ midTail μ ℓ₀ per c₀ n₀ g dir w i level next rest r

/-- **`whirLevelsUd` on a level with a next commitment is `midProg`.** -/
theorem whirLevels_mid (s : WhirStateT) :
    whirLevelsUd μ ℓ₀ per c₀ n₀ g dir w i (level :: next :: rest) s =
      midProg μ ℓ₀ per c₀ n₀ g dir w i level next rest s := rfl

/-- The query group with the proof of work as one fragment. -/
theorem query_bindG (c d t : ℕ) (K : List ℕ → E → List (List K) → VerifierProgram Unit) :
    ((powCheck g).bind fun _ ↦ (samplePositions per d t).bind fun qs ↦
      sampleChallenge.bind fun lam ↦ (queryOpenings c qs).bind fun words ↦ K qs lam words) =
      (queryFragG g per d t c).bind fun gg ↦ K gg.1 gg.2.1 gg.2.2 := by
  simp only [queryFragG, queryFrag, bind_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

end Program

/-! ## Doom along the level -/

section Doom

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P P' : LevelCode) (ℓ ℓ' pre : ℕ)

/-- After the fold rounds. -/
def AfterFold (r : WhirStateT × List E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  (FoldInv μ ℓ₀ w i P ℓ pre r.1 r.2 cs ∧ ShapeOK i P ℓ cs) ∧ r.2.length = ℓ

/-- After the commitment of the next oracle. -/
def MidC (r : WhirStateT × List E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∃ cs₀ W', cs = cs₀ ++ [(P'.κ + P'.R, 3 * 2 ^ ℓ', W')] ∧ WellShaped (3 * 2 ^ ℓ') W' ∧
    AfterFold μ ℓ₀ w i P ℓ pre r cs₀

end Doom

/-! ## Bookkeeping lemmas -/

section Lemmas

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {ℓ ℓ' pre : ℕ}

theorem afterFold_len {r : WhirStateT × List E} {cs : List (ℕ × ℕ × Word)}
    (h : AfterFold μ ℓ₀ w i P ℓ pre r cs) : r.1.folds.length = pre + ℓ := by
  obtain ⟨⟨⟨hl, -⟩, -⟩, hr⟩ := h
  omega

theorem afterFold_κ {r : WhirStateT × List E} {cs : List (ℕ × ℕ × Word)}
    (h : AfterFold μ ℓ₀ w i P ℓ pre r cs) : μ - r.1.folds.length = P.κ := by
  have := afterFold_len h
  obtain ⟨⟨⟨-, -, hκ, -⟩, -⟩, -⟩ := h
  omega

/-- The glued state's weight. -/
theorem glueLv_runW (r : WhirStateT × List E) (qs : List ℕ) (lam : E) (words : List (List K))
    (hq : List E) :
    runW w ℓ₀ (glueLv μ i r qs lam words hq) = fun x ↦ runW w ℓ₀ r.1 x +
      1 * lam * Verifier.inducedWeight (μ - r.1.folds.length) qs (powers lam qs.length) x := by
  funext x
  rw [glueLv, glue_one]
  have := runW_glue w ℓ₀ r.1 [⟨1 * lam, r.1.folds.length, fun x ↦ Verifier.inducedWeight
    (μ - r.1.folds.length) qs (powers lam qs.length) x⟩] (by simp) x
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
  exact this

/-- The glued state's target. -/
theorem glueLv_target (r : WhirStateT × List E) (qs : List ℕ) (lam : E) (words : List (List K))
    (hq : List E) :
    (glueLv μ i r qs lam words hq).target = r.1.target + 1 * lam * enfOf i r.2 qs lam words := by
  rw [glueLv, glue_one]

/-- The glue keeps the folds. -/
theorem glueLv_folds (r : WhirStateT × List E) (qs : List ℕ) (lam : E) (words : List (List K))
    (hq : List E) : (glueLv μ i r qs lam words hq).folds = r.1.folds := by
  rw [glueLv, glue_one]

/-- The glued claims are well formed after the glue. -/
theorem gluedOK_glueLv {r : WhirStateT × List E} (hg : GluedOK μ r.1) (qs : List ℕ) (lam : E)
    (words : List (List K)) (hq : List E) : GluedOK μ (glueLv μ i r qs lam words hq) := by
  intro c hc
  rw [glueLv, glue_one] at hc ⊢
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with hc | rfl
  · exact hg c hc
  · exact ⟨le_rfl, isMultiaffine_inducedWeight _ _ _ (length_powers _ _)⟩

/-- The enforced sum of the rows of commitment `i` at in-range positions. -/
theorem enfOf_eq {cs : List (ℕ × ℕ × Word)} (hshape : ShapeOK i P ℓ cs) (lf : List E)
    (hlf : lf.length = ℓ) (qs : List ℕ) (hqs : ∀ q ∈ qs, q < P.n) (lam : E) :
    enfOf i lf qs lam (qs.map (wordOf cs i)) =
      ∑ k : Fin qs.length, lam ^ (k : ℕ) *
        wordAt (fun v : Fin P.n ↦ foldsN lf (laneO i cs P.n) 0 v) qs[k] := by
  rw [enfOf, rows_eq]
  exact enforcedSum_eq i cs lf hlf qs hqs lam fun q _ ↦ length_wordOf hshape q

/-- After the commitment: the next oracle's word is appended. -/
theorem midC_of_commit {r : WhirStateT × List E} {cs : List (ℕ × ℕ × Word)} {W : Word}
    (next : Whir.Level) (hℓ' : next.fold = ℓ') (hP' : P'.κ + (pre + ℓ) + ℓ' = μ)
    (hR' : P'.R = next.logInvRate) (h : AfterFold μ ℓ₀ w i P ℓ pre r cs)
    (hW : WellShaped (3 * 2 ^ next.fold) W) :
    MidC μ ℓ₀ w i P P' ℓ ℓ' pre r
      (cs ++ [(μ - r.1.folds.length - next.fold + next.logInvRate, 3 * 2 ^ next.fold, W)]) := by
  have hlen := afterFold_len h
  subst hℓ'
  refine ⟨cs, W, ?_, hW, h⟩
  congr 3
  omega

/-- The commitments after the next commitment, at index `i`. -/
theorem midC_word {r : WhirStateT × List E} {cs : List (ℕ × ℕ × Word)}
    (h : MidC μ ℓ₀ w i P P' ℓ ℓ' pre r cs) :
    ∃ cs₀, cs[i]? = some (P.κ + P.R, wdOf i ℓ, wordOf cs₀ i) ∧ wordOf cs i = wordOf cs₀ i ∧
      laneO i cs P.n = laneO i cs₀ P.n ∧ AfterFold μ ℓ₀ w i P ℓ pre r cs₀ := by
  obtain ⟨cs₀, W', rfl, -, haf⟩ := h
  have hsh := haf.1.2
  have hi : i < cs₀.length := by rw [hsh.1]; omega
  exact ⟨cs₀, shapeOK_append hsh _, wordOf_append _ _ hi, laneO_append _ _ hi _, haf⟩

/-- A level's word read through the view is the word of the commitment the level opens. -/
theorem commits_cidx {c₀ n₀ : ℕ} (hc : c₀ < n₀) {cs : List (ℕ × ℕ × Word)} {j ht wd : ℕ}
    {W : Word} (h : (viewC c₀ n₀ cs)[j]? = some (ht, wd, W)) :
    cs[cidx c₀ n₀ j]? = some (ht, wd, W) :=
  getElem?_viewC hc h

end Lemmas

end
end LeanVM.Protocol.Whir.Sound
end
-- ===== end of `LvmWhirLevelMid` =====

/-!
# The specification of a level with a next commitment

`midSpec`: from `LevelPre` of level `i` (`A(i, 0)` for the running claim against the list of the
level's oracle, on the opening's view of the commitments), the level's groups escape with
probability at most

* `eFold P ℓ` at each fold challenge,
* `eQueryUd P P' t` at the query group (positions, `λ`, openings),

and the level hands `LevelPre` of level `i + 1` to the next level's specification `K`. The
hypotheses `MidHyp` are the arithmetic of the levels (the level's code has the message variables
left after its folds, the next code those after the next level's), the positions' width
(`1 ≤ per`, `per · (κ + R) ≤ 192`), the root's index (`c₀ < n₀`) and the next code's list bound
`listMax ≤ 1` (unique decoding: the query step's one candidate).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset

section

/-- The arithmetic of a level with a next level. -/
structure MidHyp (μ ℓ₀ per c₀ n₀ : ℕ) (w : List E → E) (P P' : LevelCode)
    (level next : Whir.Level) (pre : ℕ) : Prop where
  hw : IsMultiaffine μ w
  hℓ₀ : ℓ₀ ≤ μ
  hP : P.κ + pre + level.fold = μ
  hP' : P'.κ + (pre + level.fold) + next.fold = μ
  hR : P.R = level.logInvRate
  hR' : P'.R = next.logInvRate
  hc : c₀ < n₀
  hper : 1 ≤ per
  hpd : per * (P.κ + P.R) ≤ 192
  hL' : P'.listMax ≤ 1

/-- A view in shape has a commitment. -/
theorem ne_nil_of_shapeOK {i ℓ : ℕ} {P : LevelCode} {cs : List (ℕ × ℕ × Word)}
    (h : ShapeOK i P ℓ cs) : cs ≠ [] := by
  intro hc; have := h.1; rw [hc] at this; simp at this

variable {μ ℓ₀ per c₀ n₀ g : ℕ} {dir : Bool} {w : List E → E} {i : ℕ} {P P' : LevelCode}
  {level next : Whir.Level} {rest : List Whir.Level} {pre : ℕ} {εmax : ENNReal}

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirLevelMidSpec
end BroadPackedBundle0124Part1
