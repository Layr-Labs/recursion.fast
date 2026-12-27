import PackedBundle0048Part1
import PackedBundle0059Part1
import LvmKeccakRmfeLit
import PackedBundle0059
import LvmNovelBasis
import PackedBundle0046
import Lvm6VSched
import LvmLog
import LvmXLayout
import PackedBundle0041
import LvmCpAmbientStacking

section BroadPackedBundle0078Part1
section ScopeLvmKeccakMultilinear
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/Multilinear.lean` (formal rev 40f877dc) as `LvmKeccakMultilinear` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.Multilinear

  Equality weights at a point, the verifier's `eq_kernel`, `multilinear_eval` and `dot` read as
  sums over the hypercube, and the polynomial dependence of such sums on one coordinate.
-/





/-!
# Multilinear sums

The verifier's points are lists, the first coordinate the lowest bit of an index
(`eq_kernel`, `crates/verifier/src/multilinear.rs:6-19`). Here:

* `eqAt pt w = Π_k eq(pt_k, bit k of w)`, defined coordinate by coordinate from the first;
  `eqKernel_getD`: the verifier's `eqKernel pt` lists `eqAt pt w` for `w < 2^|pt|`;
  `sum_eqAt`: the weights sum to one; `eqAt_append`: a point split in two;
* `bitsE z m`: the hypercube point of index `z`, `eqAt_bitsE`: equality weights at a cube point
  are an indicator;
* `multilinearEval_eq`, `dot_eqKernel`: the verifier's evaluation and inner product as sums;
* `polyLE_eqAt`: `eqAt` is affine in each coordinate, so a sum of products of `k` multilinear
  extensions is a polynomial of degree `k` in any one coordinate (`PolyLE`).
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Complete Finset

section

/-! ## Equality weights -/

/-- The equality weight of index `w` at the point `pt`, the first coordinate on the lowest bit. -/
def eqAt : List E → ℕ → E
  | [], _ => 1
  | r :: rs, w => (if w % 2 = 1 then r else 1 + r) * eqAt rs (w / 2)

@[simp] theorem eqAt_nil (w : ℕ) : eqAt [] w = 1 := rfl

theorem eqAt_cons (r : E) (rs : List E) (w : ℕ) :
    eqAt (r :: rs) w = (if w % 2 = 1 then r else 1 + r) * eqAt rs (w / 2) := rfl

/-- Only the low `|pt|` bits matter. -/
theorem eqAt_mod : ∀ (pt : List E) (w : ℕ), eqAt pt w = eqAt pt (w % 2 ^ pt.length)
  | [], _ => rfl
  | r :: rs, w => by
    rw [eqAt_cons, eqAt_cons, List.length_cons, pow_succ, mul_comm (2 ^ rs.length) 2,
      Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ← eqAt_mod rs]

/-- A point split in two. -/
theorem eqAt_append : ∀ (a b : List E) (w : ℕ), eqAt (a ++ b) w = eqAt a w * eqAt b (w / 2 ^ a.length)
  | [], b, w => by simp
  | r :: a, b, w => by
    rw [List.cons_append, eqAt_cons, eqAt_cons, eqAt_append a b, List.length_cons, pow_succ,
      Nat.div_div_eq_div_mul, mul_comm (2 ^ a.length) 2, mul_assoc]

/-- Sums over `2N` indices pair them. -/
theorem sum_range_two_mul (N : ℕ) (F : ℕ → E) :
    ∑ w ∈ range (2 * N), F w = ∑ w ∈ range N, (F (2 * w) + F (2 * w + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- Sums over the cube of `m + 1` coordinates split on the first. -/
theorem sum_cube_succ (m : ℕ) (F : ℕ → E) :
    ∑ w ∈ range (2 ^ (m + 1)), F w = ∑ w ∈ range (2 ^ m), (F (2 * w) + F (2 * w + 1)) := by
  rw [pow_succ, mul_comm, sum_range_two_mul]

/-- The equality weights sum to one. -/
theorem sum_eqAt : ∀ pt : List E, ∑ w ∈ range (2 ^ pt.length), eqAt pt w = 1
  | [] => by simp
  | r :: rs => by
    rw [List.length_cons, sum_cube_succ, ← sum_eqAt rs, Finset.sum_congr rfl fun w _ ↦ ?_]
    rw [eqAt_cons, eqAt_cons]
    have h1 : 2 * w % 2 = 0 := by (clear * - w; omega)
    have h2 : (2 * w + 1) % 2 = 1 := by (clear * - w h1; omega)
    have h3 : 2 * w / 2 = w := by (clear * - h1; omega)
    have h4 : (2 * w + 1) / 2 = w := by (clear * - h1 h2; omega)
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false]
    rw [← add_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero, one_mul]

/-! ## `eq_kernel` -/

theorem eqKernel_append (pt : List E) (r : E) :
    eqKernel (pt ++ [r]) = (eqKernel pt).map (· * (1 + r)) ++ (eqKernel pt).map (· * r) := by
  unfold eqKernel
  rw [List.foldl_concat]

theorem eqKernel_length : ∀ pt : List E, (eqKernel pt).length = 2 ^ pt.length := by
  intro pt
  induction pt using List.reverseRecOn with
  | nil => rfl
  | append_singleton pt r ih =>
    rw [eqKernel_append, List.length_append, List.length_map, List.length_map, ih,
      List.length_append, List.length_singleton, pow_succ]
    ring

theorem getD_map_mul (l : List E) (c : E) (w : ℕ) :
    (l.map (· * c)).getD w 0 = l.getD w 0 * c := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[w]? <;> simp

/-- **`eq_kernel` lists the equality weights.** -/
theorem eqKernel_getD : ∀ (pt : List E) (w : ℕ),
    (eqKernel pt).getD w 0 = if w < 2 ^ pt.length then eqAt pt w else 0 := by
  intro pt
  induction pt using List.reverseRecOn with
  | nil =>
    intro w
    rcases w with _ | w
    · rfl
    · simp [eqKernel, List.getD_eq_getElem?_getD]
  | append_singleton pt r ih =>
    intro w
    have hlen := eqKernel_length pt
    have hp : 2 ^ (pt.length + 1) = 2 ^ pt.length + 2 ^ pt.length := by rw [pow_succ]; ring
    rw [eqKernel_append, List.length_append, List.length_singleton, eqAt_append]
    by_cases hw : w < 2 ^ pt.length
    · rw [List.getD_append _ _ _ _ (by simpa [hlen] using hw), getD_map_mul, ih,
        ite_eq_left hw, ite_eq_left (by (clear * - hw; omega)), Nat.div_eq_of_lt hw]
      simp [eqAt]
    · rw [List.getD_append_right _ _ _ _ (by simp [hlen]; (clear * - hw; omega)), List.length_map, hlen,
        getD_map_mul, ih]
      by_cases hw2 : w < 2 ^ (pt.length + 1)
      · have hq : w / 2 ^ pt.length = 1 := Nat.div_eq_of_lt_le (by (clear * - hw; omega)) (by (clear * - hw2; omega))
        rw [ite_eq_left hw2, hq, ite_eq_left (by (clear * - hw hw2; omega)), eqAt_mod pt w,
          eqAt_mod pt (w - 2 ^ pt.length), ← Nat.mod_eq_sub_mod (by (clear * - hw; omega))]
        simp [eqAt]
      · rw [ite_eq_right hw2, ite_eq_right (by (clear * - hw hw2; omega)), zero_mul]

/-! ## Cube points -/

/-- The cube point of index `z`, `m` coordinates, the lowest bit first. -/
def bitsE : ℕ → ℕ → List E
  | _, 0 => []
  | z, m + 1 => (if z % 2 = 1 then 1 else 0) :: bitsE (z / 2) m

@[simp] theorem bitsE_length : ∀ (z m : ℕ), (bitsE z m).length = m
  | _, 0 => rfl
  | z, m + 1 => by simp [bitsE, bitsE_length (z / 2) m]

theorem bitsE_two_mul (z m : ℕ) : bitsE (2 * z) (m + 1) = 0 :: bitsE z m := by
  simp [bitsE, Nat.mul_mod_right, Nat.mul_div_cancel_left z (by norm_num : 0 < 2)]

theorem bitsE_two_mul_add_one (z m : ℕ) : bitsE (2 * z + 1) (m + 1) = 1 :: bitsE z m := by
  have h1 : (2 * z + 1) % 2 = 1 := by (clear * - z; omega)
  have h2 : (2 * z + 1) / 2 = z := by (clear * - z h1; omega)
  simp [bitsE, h1, h2]

/-- **Equality weights at a cube point** pick the index. -/
theorem eqAt_bitsE_lt : ∀ {m z w : ℕ}, z < 2 ^ m → w < 2 ^ m →
    eqAt (bitsE z m) w = if w = z then 1 else 0
  | 0, z, w, hz, hw => by
    have : z = 0 := by simpa using hz
    have : w = 0 := by simpa using hw
    subst z; subst w; simp [bitsE]
  | m + 1, z, w, hz, hw => by
    rw [bitsE, eqAt_cons, eqAt_bitsE_lt (m := m) (by rw [pow_succ] at hz; (clear * - hz; omega))
      (by rw [pow_succ] at hw; (clear * - hw; omega))]
    have key : w = z ↔ (w % 2 = z % 2 ∧ w / 2 = z / 2) := by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - w z; omega))
    by_cases h : w / 2 = z / 2
    · rcases Nat.mod_two_eq_zero_or_one z with hz2 | hz2 <;>
        rcases Nat.mod_two_eq_zero_or_one w with hw2 | hw2 <;>
        simp [hz2, hw2, h, key, CharTwo.add_self_eq_zero]
    · simp [h, key]

/-- A sum weighted by equality weights at a cube point picks the index. -/
theorem sum_eqAt_bitsE {m z : ℕ} (hz : z < 2 ^ m) (F : ℕ → E) :
    ∑ w ∈ range (2 ^ m), eqAt (bitsE z m) w * F w = F z := by
  rw [Finset.sum_eq_single z]
  · rw [eqAt_bitsE_lt hz hz, ite_eq_left rfl, one_mul]
  · intro w hw hne
    rw [eqAt_bitsE_lt hz (Finset.mem_range.1 hw), ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hz) h

/-! ## The verifier's evaluations -/

theorem foldPairs_getD (r : E) : ∀ (l : List E) (w : ℕ), 2 * w + 1 < l.length →
    (foldPairs r l).getD w 0 = l.getD (2 * w) 0 * (1 + r) + l.getD (2 * w + 1) 0 * r
  | a :: b :: rest, 0, _ => by simp [foldPairs]
  | a :: b :: rest, w + 1, h => by
    have e1 : 2 * (w + 1) = 2 * w + 1 + 1 := by ring
    rw [e1]
    simp only [foldPairs, List.getD_cons_succ]
    exact foldPairs_getD r rest w (by simp at h; (clear * - h; omega))
  | [], _, h => by simp at h
  | [_], _, h => by simp at h

theorem foldPairs_length (r : E) : ∀ l : List E, (foldPairs r l).length = l.length / 2
  | a :: b :: rest => by
    simp only [foldPairs, List.length_cons, foldPairs_length r rest]; (clear * - rest; omega)
  | [] => rfl
  | [_] => by simp [foldPairs]

/-- **`multilinear_eval`** of a table of `2^|pt|` entries is its equality-weighted sum. -/
theorem multilinearEval_eq : ∀ (pt mle : List E), mle.length = 2 ^ pt.length →
    multilinearEval mle pt = ∑ w ∈ range (2 ^ pt.length), eqAt pt w * mle.getD w 0
  | [], mle, h => by
    rcases mle with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at h
    · simp [multilinearEval]
    · simp at h
  | r :: rs, mle, h => by
    have hl : (foldPairs r mle).length = 2 ^ rs.length := by
      rw [foldPairs_length, h, List.length_cons, pow_succ]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - rs; omega))
    have step : multilinearEval mle (r :: rs) = multilinearEval (foldPairs r mle) rs := rfl
    rw [step, multilinearEval_eq rs _ hl, List.length_cons, sum_cube_succ]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := Finset.mem_range.1 hw
    rw [foldPairs_getD r mle w (by rw [h, List.length_cons, pow_succ]; (clear * - hw'; omega)), eqAt_cons,
      eqAt_cons]
    have h1 : 2 * w % 2 = 0 := by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - w; omega))
    have h2 : (2 * w + 1) % 2 = 1 := by (clear * - h1; omega)
    have h3 : 2 * w / 2 = w := by (clear * - h1; omega)
    have h4 : (2 * w + 1) / 2 = w := by (clear * - h1 h2; omega)
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false]
    ring

/-- `dot` of two lists of the same length is the sum of the products. -/
theorem dot_eq : ∀ (a b : List E), a.length = b.length →
    dot a b = ∑ j ∈ range a.length, a.getD j 0 * b.getD j 0 := by
  intro a b h
  unfold dot
  rw [← sumE, sumE_eq_sum]
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    rcases b with _ | ⟨y, b⟩
    · simp at h
    · simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
      rw [ih b (by simpa using h)]
      simp [add_comm]

/-- **The verifier's `dot(eq[:n], w)`**: the equality-weighted sum of `w`. -/
theorem dot_eqKernel (pt w : List E) (hn : w.length ≤ 2 ^ pt.length) :
    dot ((eqKernel pt).take w.length) w = ∑ j ∈ range w.length, eqAt pt j * w.getD j 0 := by
  rw [dot_eq _ _ (by simp [eqKernel_length, hn]), List.length_take, eqKernel_length,
    min_eq_left hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj', ← List.getD_eq_getElem?_getD,
    eqKernel_getD, ite_eq_left (by (clear * - hn hj'; omega))]

/-! ## Degrees in one coordinate -/

/-- An equality weight is affine in each coordinate. -/
theorem polyLE_eqAt (pre post : List E) (w : ℕ) :
    PolyLE 1 fun x ↦ eqAt (pre ++ x :: post) w := by
  have h : ∀ x, eqAt (pre ++ x :: post) w =
      eqAt pre w * eqAt post (w / 2 ^ pre.length / 2) *
        (if w / 2 ^ pre.length % 2 = 1 then x else 1 + x) := by
    intro x
    rw [eqAt_append, eqAt_cons]
    ring
  refine PolyLE.congr ?_ fun x ↦ (h x).symm
  split_ifs
  · exact (PolyLE.const_mul PolyLE.id
      (eqAt pre w * eqAt post (w / 2 ^ pre.length / 2))).congr fun x ↦ rfl
  · exact (PolyLE.const_mul (PolyLE.affine 1 1)
      (eqAt pre w * eqAt post (w / 2 ^ pre.length / 2))).congr fun x ↦ by ring

/-- A multilinear extension is affine in each coordinate. -/
theorem polyLE_mle (pre post : List E) (N : ℕ) (f : ℕ → E) :
    PolyLE 1 fun x ↦ ∑ w ∈ range N, eqAt (pre ++ x :: post) w * f w :=
  PolyLE.sum _ fun w _ ↦ ((PolyLE.mul (polyLE_eqAt pre post w) (PolyLE.const 0 (f w))).mono
    (by (clear * -; omega))).congr fun _ ↦ rfl

end
end LeanVM.Protocol.KeccakGkr

end ScopeLvmKeccakMultilinear

section ScopeLvmWhirProg
-- New for lvm (WP-7). The threaded state and loops (`WhirStateT`, `foldRoundsT`, `tailRoundsT`, `glueT`) are ported
-- verbatim from leanVM `formal/lean_vm/LeanVM/Protocol/Verifier/WhirTarget.lean` (formal rev 40f877dc); the level
-- loop `whirLevelsUd` is leanVM's `whirLevelsT` without the out-of-domain step and the proof of work, with the
-- levels as a parameter, `per` positions per challenge, and per-level commitment indices.
/-
  LeanVM.Protocol.Verifier (lvm: WHIR in the unique-decoding regime)

  The WHIR opening of the lvm verifier as a program of the verifier language: leanVM's level loop
  with the running claim threaded through every level, in the unique-decoding regime.
-/






/-!
# The unique-decoding WHIR opening

leanVM's `verify_whir` (`crates/verifier/src/whir.rs:141-265`, the threaded form of
`Verifier/WhirTarget.lean`) runs, per level: the fold rounds; the next commitment and its
out-of-domain sample, answer and intro polynomial (or, on the final level, the residual); a proof
of work; the query positions, the batching challenge `λ`, the openings and the query intro
polynomial; the glue; and, after the final level, the tail rounds and the terminal check.

lvm's opening (BLUEPRINT §3, A11, A13; `docs/lvm/ref/params.py`, `Sched.whir`) is the same loop with:

* **no out-of-domain step** (list size `1` makes it useless): a level with a next commitment
  glues one claim (the batched queries, with `λ¹`), as leanVM's final level does;
* **the proof of work as a read nonce** (PI-GRIND, `UdConfig.grind = g`): with `g > 0`, a
  separating challenge, the nonce (a prover scalar) and a PoW challenge with its top `g` bits
  zero before the positions; no `grind` node (the compiler needs `NoGrind`); `g = 0` is v1's level;
* the levels given as a list (`UdConfig.levels`), not derived by `Whir.ladder`;
* query positions drawn `per` at a time from a challenge (`samplePositions`: bit fields of
  `depth` bits, low first, `min per remaining` per challenge; lvm: `per = 8`);
* with `direct` (lvm's `C_rec`, BLUEPRINT A10; WP-11a `LvmDecideWhir.directFinal`), the final level
  also checks every opened position against the residual's encoding, `fold_q = Enc(f)(x_q)`,
  before the tail rounds (a `require`: it only rejects more);
* level `j` opens commitment `cidx c₀ n₀ j`: `c₀` for level `0` (a root committed before the
  opening, one of the `n₀` commitments present when it starts), `n₀ + j − 1` for the commitment
  level `j − 1` added. Two openings share a history this way (lvm: `C_main`'s root is commitment
  `0`, `C_rec`'s `1`, `n₀ = 2`; `C_rec`'s one-level opening adds no commitment).

`verifyStackedUd` batches the stack claims with powers of one challenge into one opening (leanVM
`verify_stacked_opening`). `viewC c₀ n₀ cs` is the opening's view of the commitments: its level-0
word, then the words it added; the soundness proofs reason on the view with leanVM's level
indices (`getElem?_viewC`).
-/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters
open LeanVM.Semantics LeanVM.Protocol.Compile Claims

section

/-! ## The threaded state (leanVM `WhirTarget`) -/

/-- `WhirState` with the running claim. -/
structure WhirStateT where
  target : E
  quad : List E
  folds : List E
  glued : List GluedClaim

/-- `foldRounds`, folding the running claim. -/
def foldRoundsT : ℕ → WhirStateT → List E → VerifierProgram (WhirStateT × List E)
  | 0, s, levelFolds => return (s, levelFolds)
  | n + 1, s, levelFolds => do
    let challenge ← VerifierProgram.sampleChallenge
    let target := polyEval s.quad challenge
    let quad ← sumcheckRoundPoly 3 target none
    foldRoundsT n { s with target, quad, folds := s.folds ++ [challenge] }
      (levelFolds ++ [challenge])

/-- `tailRounds` from a running claim, which it returns when there is no round. -/
def tailRoundsT : ℕ → E → List E → VerifierProgram (List E × E)
  | 0, target, _ => return ([], target)
  | n + 1, _, quad => do
    let challenge ← VerifierProgram.sampleChallenge
    let target := polyEval quad challenge
    if n = 0 then return ([challenge], target)
    else do
      let quad ← sumcheckRoundPoly 3 target none
      let (rest, target) ← tailRoundsT n target quad
      return (challenge :: rest, target)

/-- `glue`, adding the pending claims' values to the running claim. -/
def glueT (lam : E) (s : WhirStateT) (pending : List (E × List E × (List E → E))) : WhirStateT :=
  (pending.foldl (fun (acc : WhirStateT × E) (value, intro, weightAt) ↦
    let scalar := acc.2 * lam
    let s := acc.1
    ({ s with quad := List.zipWith (fun q i ↦ q + scalar * i) s.quad intro,
              target := s.target + scalar * value,
              glued := s.glued ++ [⟨scalar, s.folds.length, weightAt⟩] }, scalar)) (s, 1)).1

/-! ## Positions and commitment indices -/

/-- The loop of the positions: each challenge yields up to `per` positions of `depth` bits, low
bits first (leanVM `sampleQueriesAux` with `per` in place of `192 / depth`). -/
def samplePositionsAux (per depth : ℕ) : ℕ → ℕ → VerifierProgram (List ℕ)
  | 0, _ => return []
  | fuel + 1, remaining =>
    if remaining = 0 then return []
    else do
      let bits := eToNat (← VerifierProgram.sampleChallenge)
      let n := min per remaining
      let chunk := (List.range n).map fun c ↦ (bits >>> (c * depth)) % 2 ^ depth
      let rest ← samplePositionsAux per depth fuel (remaining - n)
      return chunk ++ rest

/-- `count` positions below `2^depth`, `per` per challenge. -/
def samplePositions (per depth count : ℕ) : VerifierProgram (List ℕ) :=
  samplePositionsAux per depth count count

/-- The commitment level `j` opens: `c₀` for level `0`, then the ones the opening added. -/
def cidx (c₀ n₀ : ℕ) : ℕ → ℕ
  | 0 => c₀
  | j + 1 => n₀ + j

/-- The encoding of the residual (its table on `κ` variables) at position `q` (`0` off the
domain). -/
def encRes (κ R : ℕ) (residual : List E) (q : ℕ) : E :=
  if h : q < 2 ^ (κ + R) then
    Whir.enc κ R (fun x ↦ residual.getD (Whir.bitsToNat x) 0) ⟨q, h⟩
  else 0

/-- **The direct final check**: every opened position's lane fold is the residual's encoding
there. -/
def directOK (κ R : ℕ) (residual : List E) (queries : List ℕ) (rows : List (List E))
    (levelFolds : List E) : Prop :=
  ∀ p ∈ List.zip queries rows, encRes κ R residual p.1 = dot p.2 (eqKernel levelFolds)

instance (κ R : ℕ) (residual : List E) (queries : List ℕ) (rows : List (List E))
    (levelFolds : List E) : Decidable (directOK κ R residual queries rows levelFolds) := by
  unfold directOK; infer_instance

/-! ## The configuration and the program -/

/-- **The configuration of a unique-decoding WHIR opening**: the stack's variables `μ`, the levels
(fold, rate exponent, positions), the positions per challenge, the index of the level-0
commitment and the number of commitments present when the opening starts. -/
structure UdConfig where
  /-- The stack's variables. -/
  μ : ℕ
  /-- The levels, first first. -/
  levels : List Whir.Level
  /-- Positions per challenge. -/
  per : ℕ
  /-- The level-0 commitment. -/
  c₀ : ℕ
  /-- The commitments present at the start. -/
  n₀ : ℕ
  /-- The direct final check (A10). -/
  direct : Bool
  /-- The proof-of-work bits on every level's query group (PI-GRIND; `0`: none, v1's program). -/
  grind : ℕ

/-! ## In-answer grinding (PI-GRIND)

With `g > 0`, a level's query group starts with a proof of work: after the cap (or the final
scalars) the verifier draws a **separating challenge** (its query absorbs the cap or the final, so
that a nonce attempt is one short query `st ‖ nonce`), reads the **nonce** (a prover scalar, so
the query group starts at the boundary it ends), then draws the **PoW challenge**, whose top `g`
bits must be zero (`powOK`: `int(c) < 2^(192 − g)`), before the positions. The PoW challenge and
the positions are one group: its escape is `2^-g` times the positions' (`LvmWhirGrind`:
`escRet_powCheck_le`, `escRet_queryFragG_le_ud`, `escRet_queryFragG_le_finViol`). -/

/-- The proof of work holds on the challenge `c`: its top `g` bits (of `192`) are zero. -/
def powOK (g : ℕ) (c : E) : Prop := eToNat c < 2 ^ (192 - g)

instance (g : ℕ) (c : E) : Decidable (powOK g c) := by unfold powOK; infer_instance

/-- Before the proof of work: the separating challenge and the nonce (nothing at `g = 0`). -/
def grindPre (g : ℕ) : VerifierProgram Unit :=
  if g = 0 then pure () else
    VerifierProgram.sampleChallenge.bind fun _ ↦ VerifierProgram.readScalar.bind fun _ ↦ pure ()

/-- The proof of work: the PoW challenge, its top `g` bits zero (nothing at `g = 0`). -/
def powCheck (g : ℕ) : VerifierProgram Unit :=
  if g = 0 then pure () else
    VerifierProgram.sampleChallenge.bind fun c ↦ VerifierProgram.require (powOK g c)

/-- **The level loop** (leanVM `whirLevelsT` without the out-of-domain step; the proof of work of `g`
bits as `grindPre g`, `powCheck g`): level `index` of the levels, from the state `s`. -/
def whirLevelsUd (logN laneFolds per c₀ n₀ g : ℕ) (direct : Bool) (evaluateBasis : List E → E) :
    ℕ → List Whir.Level → WhirStateT → VerifierProgram Unit
  | _, [], _ => VerifierProgram.fail
  | index, level :: rest, s => do
    let (s, levelFolds) ← foldRoundsT level.fold s []
    let messageLog := logN - s.folds.length
    let residual ← match rest with
      | [] => VerifierProgram.readScalars (2 ^ messageLog)
      | next :: _ => do
        VerifierProgram.readCommitment (messageLog - next.fold + next.logInvRate)
          (3 * 2 ^ next.fold)
        pure []
    grindPre g
    powCheck g
    let queries ← samplePositions per (messageLog + level.logInvRate) level.queries
    let lam ← VerifierProgram.sampleChallenge
    let queryWeights := powers lam queries.length
    let words ← VerifierProgram.queryOpenings (cidx c₀ n₀ index) queries
    let rows : List (List E) :=
      if index = 0 then words.map fun row ↦ row.reverse.map ofK else words.map extRow
    let enforced := enforcedSum rows levelFolds queryWeights
    let intro ← sumcheckRoundPoly 3 enforced none
    let s := glueT lam s [(enforced, intro, fun x ↦ inducedWeight messageLog queries queryWeights x)]
    match rest with
    | [] =>
      (if direct then VerifierProgram.require
          (directOK messageLog level.logInvRate residual queries rows levelFolds)
        else pure ()).bind fun _ ↦ do
      let (tailFolds, target) ← tailRoundsT messageLog s.target s.quad
      let point := s.folds ++ tailFolds
      let weight := s.glued.foldl
        (fun weight claim ↦
          weight + claim.scalar * claim.weightAt (s.folds.drop claim.foldStart ++ tailFolds))
        (evaluateBasis (point.drop laneFolds ++ point.take laneFolds))
      let terminal := weight * multilinearEval residual tailFolds
      VerifierProgram.require (terminal = target)
    | _ :: _ => whirLevelsUd logN laneFolds per c₀ n₀ g direct evaluateBasis (index + 1) rest s

/-- **The unique-decoding WHIR opening** of the claim `(evaluateBasis, target)` on the stack whose
root is commitment `cfg.c₀`. -/
def verifyWhirUd (cfg : UdConfig) (target : E) (evaluateBasis : List E → E) :
    VerifierProgram Unit := do
  let quad ← sumcheckRoundPoly 3 target none
  whirLevelsUd cfg.μ ((cfg.levels.head?.map (·.fold)).getD 0) cfg.per cfg.c₀ cfg.n₀ cfg.grind cfg.direct
    evaluateBasis 0 cfg.levels ⟨target, quad, [], []⟩

/-- **The stacked opening**: the claims batched with powers of one challenge (leanVM
`verify_stacked_opening`, `lib.rs:122-139`). -/
def verifyStackedUd (cfg : UdConfig) (claims : List StackClaim) : VerifierProgram Unit := do
  let scales := powers (← VerifierProgram.sampleChallenge) claims.length
  verifyWhirUd cfg (dot scales (claims.map (·.2))) fun point ↦ dot scales (claims.map fun c ↦ c.1 point)

/-- The root commitment of a configuration: `2^(μ − ℓ₀ + R₀)` leaves of `2^ℓ₀` words (leanVM
`commitStack`). -/
def commitRootUd (cfg : UdConfig) : VerifierProgram Unit :=
  match cfg.levels with
  | [] => VerifierProgram.fail
  | level :: _ => VerifierProgram.readCommitment (cfg.μ - level.fold + level.logInvRate)
      (2 ^ level.fold)

/-! ## The opening's view of the commitments -/

/-- The empty commitment (height `0`), the view's filler when the root is missing. -/
def noCommit : ℕ × ℕ × Word := (0, 0, fun _ ↦ [])

/-- **The opening's view** of the commitments `cs`: its root `cs[c₀]`, then the commitments after
the first `n₀` (empty if fewer than `n₀`). Level `j` of the opening reads entry `j` of the view. -/
def viewC (c₀ n₀ : ℕ) (cs : List (ℕ × ℕ × Word)) : List (ℕ × ℕ × Word) :=
  if n₀ ≤ cs.length then ((cs.take n₀)[c₀]?.getD noCommit) :: cs.drop n₀ else []

theorem viewC_append {c₀ n₀ : ℕ} {cs : List (ℕ × ℕ × Word)} (h : n₀ ≤ cs.length)
    (l : List (ℕ × ℕ × Word)) : viewC c₀ n₀ (cs ++ l) = viewC c₀ n₀ cs ++ l := by
  have h' : n₀ ≤ (cs ++ l).length := by simp; omega
  simp only [viewC, h, h', ↓reduceIte, List.cons_append, List.take_append_of_le_length h,
    List.drop_append_of_le_length h]

/-- The view's level-0 word is the root's, once the `n₀` commitments are present. -/
theorem wordOf_viewC_zero {c₀ n₀ : ℕ} {cs : List (ℕ × ℕ × Word)} (hc : c₀ < n₀)
    (hn : n₀ ≤ cs.length) :
    ((viewC c₀ n₀ cs)[0]?.map fun c ↦ c.2.2) = (cs[c₀]?.map fun c ↦ c.2.2) := by
  have hlt : c₀ < (cs.take n₀).length := by simp; omega
  simp only [viewC, hn, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_eq_getElem hlt,
    Option.getD_some, Option.map_some, List.getElem_take, List.getElem?_eq_getElem (show c₀ < cs.length by omega)]

theorem le_length_of_viewC {c₀ n₀ : ℕ} {cs : List (ℕ × ℕ × Word)}
    (h : (viewC c₀ n₀ cs) ≠ []) : n₀ ≤ cs.length := by
  by_contra hn
  exact h (by simp [viewC, hn])

theorem length_viewC {c₀ n₀ : ℕ} {cs : List (ℕ × ℕ × Word)} (h : n₀ ≤ cs.length) :
    (viewC c₀ n₀ cs).length = cs.length - n₀ + 1 := by
  simp [viewC, h]

/-- **The view reads the commitment level `j` opens.** -/
theorem getElem?_viewC {c₀ n₀ j : ℕ} {cs : List (ℕ × ℕ × Word)} {x : ℕ × ℕ × Word}
    (hc : c₀ < n₀) (h : (viewC c₀ n₀ cs)[j]? = some x) :
    cs[cidx c₀ n₀ j]? = some x := by
  have hne : viewC c₀ n₀ cs ≠ [] := by
    intro he; rw [he] at h; simp at h
  have hn := le_length_of_viewC hne
  cases j with
  | zero =>
    simp only [viewC, hn, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at h
    have hlt : c₀ < (cs.take n₀).length := by simp; omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some] at h
    simp only [cidx]
    rw [← h, List.getElem?_eq_getElem (by omega)]
    simp
  | succ j =>
    simp only [viewC, hn, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_drop] at h
    simpa [cidx] using h

end

end LeanVM.Protocol.Verifier

end ScopeLvmWhirProg

section ScopeLvmWhirCode
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Code.lean` (formal rev 40f877dc) as `LvmWhirCode` for
-- lvm (WP-7). Edited by hand: `LevelCode` (leanVM lines 58-97) no longer fixes ArkLib's Johnson radius; it carries the
-- threshold `thr`, the list bound `listMax`, the MCA count `mcaMax` and their proofs as one field
-- `facts : CodeFacts …` (WP-6, `LvmMcaUd`). `card_iList_le`, `card_foldBad_le`, `two_pow_le_thr` keep their
-- statements (for row types in `Type`) and are projections of `facts`. `LevelCode.ud` is the unique-decoding
-- instance (WP-6 `codeFacts_udLevel`). `η`, `hagr` and the Johnson computations are gone. Everything after
-- `LevelCode` is leanVM's (`ReedSolomon.code` is LvmRS's `rsCode`). The same generalisation is leanerVM's per-level
-- `ListBound`/`McaBound` (`LeanerVM/Protocol/Whir/Lanes.lean`, `listBound_unique` in `Exact.lean`); not reused: its words
-- and messages are other types (`LW`, `Msgs`) and its `McaBound` instance is at exact agreement only, while WP-6's
-- `codeFacts_udLevel` gives both bounds at the unique-decoding threshold on leanVM's `iList`/`foldBad`.
/-
  LeanVM.Protocol.Whir.Sound.Code

  The code of a WHIR level at an agreement threshold with a list bound and an MCA count, its lists,
  the decoding of list members to messages, lane oracles indexed by integers, and the fold step of
  the round-by-round soundness: a fold challenge keeps every list member violating the running
  claim except at `2·L + 2^m·E_mca` challenges.
-/






-- (GOLF2: 4 declarations that `certified` does not use moved verbatim to `LvmWhirSuffixROff`, outside its import closure.)

/-!
# The code of a level and the fold step

Annex B of the leanVM specification (leanVM `127510d14c98ade4e8a97646c44fa7f1ff5e752d`,
`doc/leanvm/body/b-polynomial-commitment-scheme.tex`), proof of Theorem `thm:rbr`, "Fold
challenge": level `i` uses the novel-basis Reed-Solomon code `C_i = RS[E, D_{κ,R}, 2^κ]`
(`enc κ R`, `range_enc`) on `n = 2^(κ+R)` points. leanVM runs the analysis at ArkLib's Johnson
radius; here the radius is a parameter of the level, with its facts.

* `LevelCode`: the parameters `κ, R` (`1 ≤ κ`, `1 ≤ R`, `κ + R ≤ 64`), an agreement threshold
  `thr`, a list bound `listMax`, a per-row-pair MCA count `mcaMax`, and `facts : CodeFacts …`
  (`LvmMcaUd`): codewords agreeing on `2^κ` points are equal, `2^κ ≤ thr`, every list at `thr`
  has at most `listMax` members, every word on `Bool × ρ` rows has at most `|ρ|·mcaMax` fold-bad
  challenges. `LevelCode.card_iList_le`, `LevelCode.card_foldBad_le`, `LevelCode.two_pow_le_thr`
  are its projections.
* `LevelCode.ud`: **the unique-decoding level** (lvm BLUEPRINT §3.2, A13): `thr = udThr κ R =
  2^(κ+R−1) + 2^(κ−1)`, `listMax = 1`, `mcaMax = udMca κ R = 2^κ (n − thr) + n`.
* `decode`: the message of a codeword row (`enc` is injective), `Viol`: every member of the list
  of a word violates a claim, the invariant `A(i, j)` of the design note.
* Lane oracles are indexed by integers, `O : ℕ → Fin n → E` (lane `j` of column `v`), read on `m`
  lane bits by `rowsOf m O`. One fold binds the low lane bit: `foldN s O j = (1 − s) O(2j) +
  s O(2j+1)`, the order of the verifier's `eq_kernel` (first challenge, low bit).
* `card_foldStep_bad_le`: **the fold step.** If every member of the list of `rowsOf (m+1) O`
  violates `(Φ, σ)` and the prover's quadratic has `h(0) + h(1) = σ`, at most
  `2·listMax + 2^m·mcaMax` challenges `s` leave a member of the list of `rowsOf m (foldN s O)`
  satisfying `(Φ(s, ·), h(s))`. The two terms are the bad events `B₁` (sumcheck, two points per
  member) and `B₂` (the fold-list count `card_foldBad_le`, one pair of rows per lane of the folded
  word) of the Annex.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir Finset

section

/-! ## The code of a level -/

/-- The code of a level: message variables `κ`, rate `2^-R`, an agreement threshold `thr`, a list
bound `listMax` and an MCA count `mcaMax` with their proofs (leanVM: ArkLib's Johnson bounds at a
slack `η`). -/
structure LevelCode where
  /-- The message variables. -/
  κ : ℕ
  /-- The log inverse rate. -/
  R : ℕ
  /-- The domain fits in `K`. -/
  h64 : κ + R ≤ 64
  /-- At least one message variable. -/
  hκ : 1 ≤ κ
  /-- Rate at most `1/2`. -/
  hR : 1 ≤ R
  /-- The agreement threshold `A`. -/
  thr : ℕ
  /-- The list bound `L`. -/
  listMax : ℕ
  /-- The MCA count per pair of rows. -/
  mcaMax : ℕ
  /-- The code facts at `thr` (`LvmMcaUd.CodeFacts`). -/
  facts : CodeFacts (rsCode (domain κ R h64) (2 ^ κ)) (2 ^ κ) thr listMax mcaMax

namespace LevelCode

variable (P : LevelCode)

/-- The block length `n = 2^(κ+R)`. -/
abbrev n : ℕ := 2 ^ (P.κ + P.R)

/-- The degree bound `D = 2^κ − 1`. -/
abbrev D : ℕ := 2 ^ P.κ - 1

/-- The code `RS[E, D_{κ,R}, 2^κ]`, the range of `enc κ R`. -/
noncomputable abbrev code : Submodule E (Fin P.n → E) :=
  rsCode (domain P.κ P.R P.h64) (2 ^ P.κ)

/-- **The list bound** (projection of `facts`). -/
theorem card_iList_le {ρ : Type} [Fintype ρ] (O : ρ → Fin P.n → E) :
    (iList P.code P.thr O).card ≤ P.listMax :=
  P.facts.card_iList_le ρ O

/-- **The fold-list count**: at most `|ρ|·mcaMax` challenges create new list members (projection
of `facts`). -/
theorem card_foldBad_le {ρ : Type} [Fintype ρ] (O : Bool × ρ → Fin P.n → E) :
    (foldBad P.code P.thr O).card ≤ Fintype.card ρ * P.mcaMax :=
  P.facts.card_foldBad_le ρ O

/-- The threshold is at least the dimension: `2^κ ≤ thr` (projection of `facts`). -/
theorem two_pow_le_thr : 2 ^ P.κ ≤ P.thr := P.facts.k_le_thr

/-- **The unique-decoding level** (WP-6 `codeFacts_udLevel`): threshold `udThr κ R`, list bound
`1`, MCA count `udMca κ R`. -/
noncomputable def ud (κ R : ℕ) (h64 : κ + R ≤ 64) (hκ : 1 ≤ κ) (hR : 1 ≤ R) : LevelCode where
  κ := κ
  R := R
  h64 := h64
  hκ := hκ
  hR := hR
  thr := udThr κ R
  listMax := 1
  mcaMax := udMca κ R
  facts := codeFacts_udLevel hκ (domain κ R h64)

@[simp] theorem ud_κ (κ R h64 hκ hR) : (ud κ R h64 hκ hR).κ = κ := rfl
@[simp] theorem ud_R (κ R h64 hκ hR) : (ud κ R h64 hκ hR).R = R := rfl
@[simp] theorem ud_thr (κ R h64 hκ hR) : (ud κ R h64 hκ hR).thr = udThr κ R := rfl
@[simp] theorem ud_listMax (κ R h64 hκ hR) : (ud κ R h64 hκ hR).listMax = 1 := rfl
@[simp] theorem ud_mcaMax (κ R h64 hκ hR) : (ud κ R h64 hκ hR).mcaMax = udMca κ R := rfl

end LevelCode

/-! ## Decoding -/

variable (P : LevelCode)

open Classical in
/-- The message of a codeword row: the unique `g` with `enc g = V u` (zero off the code). -/
noncomputable def decode {ρ : Type*} (V : ρ → Fin P.n → E) : ρ → (Fin P.κ → Bool) → E :=
  fun u ↦ if h : ∃ g, enc P.κ P.R g = V u then h.choose else 0

theorem enc_decode {ρ : Type*} {V : ρ → Fin P.n → E} (hV : IsInterleavedCodeword P.code V)
    (u : ρ) : enc P.κ P.R (decode P V u) = V u := by
  have hex : ∃ g, enc P.κ P.R g = V u := by
    have : V u ∈ rsCode (domain P.κ P.R P.h64) (2 ^ P.κ) := hV u
    rw [← range_enc P.h64] at this
    exact this
  simp only [decode, hex, dite_true]
  exact hex.choose_spec

/-- Decoding an encoded word gives the messages back. -/
theorem decode_enc {ρ : Type*} (g : ρ → (Fin P.κ → Bool) → E) :
    decode P (fun u ↦ enc P.κ P.R (g u)) = g := by
  funext u
  have hcw : IsInterleavedCodeword P.code fun u ↦ enc P.κ P.R (g u) := fun u ↦ by
    show _ ∈ rsCode (domain P.κ P.R P.h64) (2 ^ P.κ)
    rw [← range_enc P.h64]; exact LinearMap.mem_range_self _ _
  exact enc_injective P.h64 (enc_decode P hcw u)

/-- Every member of the list of `O` violates the claim `(Φ, σ)`. -/
def Viol {m : ℕ} (O : (Fin m → Bool) → Fin P.n → E) (Φ : List E → E) (σ : E) : Prop :=
  ∀ V ∈ iList P.code P.thr O, claimSum Φ (decode P V) ≠ σ

/-! ## Lane oracles -/

/-- An integer-indexed lane oracle on `m` lane bits: lane `⟨u⟩` (bit `0` low). -/
def rowsOf (m : ℕ) {ι : Type*} (O : ℕ → ι → E) : (Fin m → Bool) → ι → E :=
  fun u ↦ O (bitsToNat u)

/-- One fold of an integer-indexed lane oracle on the low lane bit. -/
def foldN {ι : Type*} (s : E) (O : ℕ → ι → E) : ℕ → ι → E :=
  fun j x ↦ (1 - s) * O (2 * j) x + s * O (2 * j + 1) x

/-- The folds of a level, first challenge first. -/
def foldsN {ι : Type*} (s : List E) (O : ℕ → ι → E) : ℕ → ι → E :=
  s.foldl (fun O c ↦ foldN c O) O

theorem bitsToNat_cons {m : ℕ} (b : Bool) (u : Fin m → Bool) :
    bitsToNat (Fin.cons b u : Fin (m + 1) → Bool) = b.toNat + 2 * bitsToNat u := by
  simp only [bitsToNat, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The rows of an interleaved word on `m + 1` lane bits, split on the low bit. -/
def consRows {m : ℕ} {ι M : Type*} (Q : (Fin (m + 1) → Bool) → ι → M) :
    Bool × (Fin m → Bool) → ι → M :=
  fun r ↦ Q (Fin.cons r.1 r.2)

/-- Rejoin split rows. -/
def unconsRows {m : ℕ} {ι M : Type*} (Q : Bool × (Fin m → Bool) → ι → M) :
    (Fin (m + 1) → Bool) → ι → M :=
  fun u ↦ Q (u 0, Fin.tail u)

theorem consRows_unconsRows {m : ℕ} {ι M : Type*} (Q : Bool × (Fin m → Bool) → ι → M) :
    consRows (unconsRows Q) = Q := by
  funext r
  simp [consRows, unconsRows]

/-- Folding the integer-indexed oracle is folding its split rows. -/
theorem rowsOf_foldN {m : ℕ} {ι : Type*} (s : E) (O : ℕ → ι → E) :
    rowsOf m (foldN s O) = fold s (consRows (rowsOf (m + 1) O)) := by
  funext u x
  simp [rowsOf, foldN, fold, consRows, bitsToNat_cons, add_comm]

/-- Lists are invariant under splitting the rows. -/
theorem consRows_mem_iList {m : ℕ} {ι : Type*} [Fintype ι] (C : Submodule E (ι → E)) (A : ℕ)
    {Q V : (Fin (m + 1) → Bool) → ι → E} :
    consRows V ∈ iList C A (consRows Q) ↔ V ∈ iList C A Q := by
  simp only [mem_iList, IsInterleavedCodeword, IsClose, AgreeOn, consRows]
  constructor
  · rintro ⟨hcw, S, hS, hag⟩
    refine ⟨fun u ↦ by simpa using hcw (u 0, Fin.tail u), S, hS, fun u x hx ↦ ?_⟩
    simpa using hag (u 0, Fin.tail u) x hx
  · rintro ⟨hcw, S, hS, hag⟩
    exact ⟨fun r ↦ hcw _, S, hS, fun r x hx ↦ hag _ x hx⟩

/-- The decoded fold of a codeword is the fold of its messages. -/
theorem decode_fold {m : ℕ} {V : (Fin (m + 1) → Bool) → Fin P.n → E}
    (hV : IsInterleavedCodeword P.code V) (s : E) :
    decode P (fold s (consRows V)) = foldRows s (decode P V) := by
  have hcw : IsInterleavedCodeword P.code (fold s (consRows V)) :=
    isInterleavedCodeword_fold _ (fun r ↦ hV _) s
  funext u
  apply enc_injective P.h64
  have hf : foldRows s (decode P V) u =
      (1 - s) • decode P V (Fin.cons false u) + s • decode P V (Fin.cons true u) := by
    funext x; simp [foldRows]
  rw [enc_decode P hcw u, hf, map_add, map_smul, map_smul, enc_decode P hV, enc_decode P hV,
    fold_apply_eq_smul]
  rfl

/-! ## The fold step -/

open Classical in
/-- **The fold step** (Annex B, proof of `thm:rbr`, "Fold challenge"): if every member of the list
of `rowsOf (m+1) O` violates `(Φ, σ)` and the prover's quadratic `[c₀, c₁, c₂]` has
`h(0) + h(1) = σ`, at most `2·listMax + 2^m·mcaMax` challenges `s` leave a member of the list of
`rowsOf m (foldN s O)` satisfying `(Φ(s, ·), h(s))`. -/
theorem card_foldStep_bad_le {m : ℕ} (Φ : List E → E) (hΦ : IsMultiaffine (m + 1 + P.κ) Φ)
    (O : ℕ → Fin P.n → E) (σ c₀ c₁ c₂ : E)
    (hσ : polyEval [c₀, c₁, c₂] 0 + polyEval [c₀, c₁, c₂] 1 = σ)
    (hviol : Viol P (rowsOf (m + 1) O) Φ σ) :
    (univ.filter fun s ↦
        ¬ Viol P (rowsOf m (foldN s O)) (fun r ↦ Φ (s :: r)) (polyEval [c₀, c₁, c₂] s)).card ≤
      2 * P.listMax + 2 ^ m * P.mcaMax := by
  classical
  set Q := rowsOf (m + 1) O
  set L := iList P.code P.thr Q
  let B₁ : Finset E := univ.filter fun s ↦
    ∃ V ∈ L, polyEval [c₀, c₁, c₂] s = claimSum (fun r ↦ Φ (s :: r)) (foldRows s (decode P V))
  have hB₁ : B₁.card ≤ 2 * P.listMax := by
    refine (card_filter_exists_le L _ (N := 2) fun V hV ↦
      card_sumcheck_bad_le Φ hΦ (decode P V) σ c₀ c₁ c₂ hσ (hviol V hV)).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (P.card_iList_le Q)
  have hB₂ : (foldBad P.code P.thr (consRows Q)).card ≤ 2 ^ m * P.mcaMax := by
    have := P.card_foldBad_le (consRows Q)
    simpa using this
  refine (Finset.card_le_card fun s hs ↦ ?_).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hB₁ hB₂))
  rw [Finset.mem_union]
  by_contra hgood
  push Not at hgood
  obtain ⟨hs₁, hs₂⟩ := hgood
  refine (Finset.mem_filter.mp hs).2 fun V' hV' ↦ ?_
  rw [rowsOf_foldN] at hV'
  have hlist := not_not.mp ((not_congr (mem_foldBad _ _ _ s)).mp hs₂)
  rw [hlist] at hV'
  obtain ⟨W', hW', rfl⟩ := Finset.mem_image.mp hV'
  rw [← consRows_unconsRows W', consRows_mem_iList] at hW'
  rw [← consRows_unconsRows W', decode_fold P ((mem_iList _ _ _ _).mp hW').1]
  intro heq
  exact hs₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hW', heq.symm⟩)

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirCode

section ScopeLvmWhirProgJ


-- The packed certificate uses the affine combiner. Keep the original module dependencies.

end ScopeLvmWhirProgJ

section ScopeLvm6VSpec
-- New for lvm6 (WP-V1, part 1): the specified verifier of FORMAT6 §1–§6 as a compiled scheme
-- (`Lvm.FS.Scheme`, season 1's FS compiler): the header and statement check, the seed, and the
-- program that walks the schedule (reads, draws with their proof of work and positions, caps,
-- openings) and hands its transcript to a decision.





/-!
# The specified `V_S`: FORMAT6 as a compiled scheme

**The walk** (`Prims.walk`). The schedule is read through seven primitives (`Prims`): `skip`, `seq`,
`rd w` (one read of `w` bytes, absorbed), `draw chk upd` (one draw; reject unless `chk N`, then update the
positions with `upd ps N`, where `N` is the 192-bit number of the answer's lanes 0–2), `cap ht w`
(a cap, absorbed), `reset` (forget the positions) and `opn i` (open commitment `i` at the positions).
`Prims.item` expands one `Item`: `E k` is `k` reads of 16 bytes, `K k` is `k` reads of 8, `G g` is an 8-byte
read (the nonce)
and a draw with `pw g` (`N < 2^(192−g)`: lane 2 `< 2^(64−g)`, FORMAT6 §4), `D k` is `k` plain draws, `B` one plain draw (its value goes to the transcript; no decision reads it),
`pos i g` is a reset, the nonce and `draws` draws whose `N mod 2^128` gives `⌊128/ht⌋` positions each
(`posList`, FORMAT6 §5), the first with `pw g`. The same expansion serves the specification (`PS`,
programs of the verifier language) and the executable driver (`Lvm6VDrive`), so they agree by
construction on the order of items.

**The specification** `PS`: a read is `read` (the scheme's width of the `n`-th read is `rwOf sched n`, as
season 1's `rw`: an `E` scalar is one 16-byte read, `decE` puts `c₀, c₁` in limbs 0–1, the phase programs'
`e2Read`), a draw is `sample` (the compiled verifier asks `st ‖ buf`), a cap is `commit`, an opening is
`query`. The transcript (`Val`: reads, challenges, cap shapes, openings with their index and positions,
newest first) goes to a decision `dec x tr` at the end, `x` the header bytes.

**The scheme** `scheme6V sh vk dec`: the statement is the header `HDR` (`hdrLen = 136 + 16 v` bytes,
FORMAT6 v2.2 §2); `ok c x` checks the magic, `b ∈ {0, 1}`, `n = N★`, `b = 0 ⟹ c' = 0`, `HDR.vk = vk` and the
statement (`c = leafStmt h n` or `nodeStmt c' (leafStmt h n)`); the seed is `a₀ ‖ HDR` (v2.5, `enc = id`); `q₀ =
"lvm6/1\0"`; caps and occupied words by height and width (`capOfL`, `occL`); read widths `rwOf sched`.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## Draws: proof of work and positions -/

/-- The proof of work of `g` bits on the 192-bit number `N` of an answer's lanes 0–2: lane 2 has its top
`g` bits zero. -/
def pw (g N : Nat) : Bool := decide (N < 2 ^ (192 - g))

/-- `cnt` positions of `ht` bits from `N`, low bits first (FORMAT6 §5). -/
def posList (ht cnt N : Nat) : List Nat := (List.range cnt).map fun j => (N >>> (j * ht)) % 2 ^ ht

/-- Accept every answer. -/
def tt : Nat → Bool := fun _ => true

/-- Keep the positions. -/
def keepPs : List Nat → Nat → List Nat := fun ps _ => ps

/-- Append `cnt` positions of `ht` bits from lanes 0–1 of the answer. -/
def addPs (ht cnt : Nat) : List Nat → Nat → List Nat := fun ps N => ps ++ posList ht cnt (N % 2 ^ 128)

/-! ## The schedule through seven primitives -/

/-- The primitives a schedule is read through. -/
structure Prims (σ : Type) where
  skip : σ
  seq : σ → σ → σ
  rd : Nat → σ
  draw : (Nat → Bool) → (List Nat → Nat → List Nat) → σ
  cap : Nat → Nat → σ
  reset : σ
  opn : Nat → σ

namespace Prims

variable {σ : Type} (P : Prims σ) (L : List Lev)

/-- `m` times `f`. -/
def rep (f : σ) : Nat → σ
  | 0 => P.skip
  | m + 1 => P.seq f (rep f m)

/-- The further draws of a level's positions. -/
def posRest (ht : Nat) : List Nat → σ
  | [] => P.skip
  | c :: cs => P.seq (P.draw tt (addPs ht c)) (posRest ht cs)

/-- **One item.** -/
def item : Item → σ
  | .E k => P.rep (P.rd 16) k
  | .K k => P.rep (P.rd 8) k
  | .cap i => P.cap (L.getD i default).ht (L.getD i default).wd
  | .G g => P.seq (P.rd 8) (P.draw (pw g) keepPs)
  | .D k => P.rep (P.draw tt keepPs) k
  | .B => P.draw tt keepPs
  | .pos i g =>
    P.seq P.reset (P.seq (P.rd 8) (P.seq (P.draw (pw g) (addPs (L.getD i default).ht ((L.getD i default).cnts.headD 0)))
      (P.posRest (L.getD i default).ht (L.getD i default).cnts.tail)))
  | .open i => P.opn i

/-- **A schedule.** -/
def walk : List Item → σ
  | [] => P.skip
  | it :: r => P.seq (P.item L it) (walk r)

end Prims

/-! ## The specification: programs of the verifier language -/

/-- A value of the transcript. -/
inductive Val
  /-- One read (`decE` of its bytes: limbs 0–1 of a 16-byte scalar, limb 0 of an 8-byte word). -/
  | e (x : E)
  /-- One draw (`chalOf`: lanes 0–2 of the answer). -/
  | c (x : E)
  /-- A cap read for a commitment of `2^ht` rows of `w` words. -/
  | cap (ht w : Nat)
  /-- The rows of one opening of commitment `i` at the positions `ps`, in their order. -/
  | rows (i : Nat) (ps : List Nat) (r : List (List K))

/-- A continuation: positions and transcript (newest first) to a program. -/
abbrev Kt : Type := List Nat → List Val → VerifierProgram Bool

/-- A step of the specification. -/
abbrev St : Type := List Nat → List Val → Kt → VerifierProgram Bool

/-- **The specification's primitives.** -/
def PS : Prims St where
  skip := fun ps acc k => k ps acc
  seq := fun f g ps acc k => f ps acc fun ps' acc' => g ps' acc' k
  rd := fun _ ps acc k => .read fun x => k ps (.e x :: acc)
  draw := fun chk upd ps acc k => .sample fun c =>
    if chk (LeanVM.Protocol.Verifier.eToNat c) then k (upd ps (LeanVM.Protocol.Verifier.eToNat c)) (.c c :: acc)
    else .fail
  cap := fun ht w ps acc k => .commit ht w (k ps (.cap ht w :: acc))
  reset := fun _ acc k => k [] acc
  opn := fun i ps acc k => .query i ps fun rows => k ps (.rows i ps rows :: acc)

/-! ## The header (FORMAT6 §2) -/

/-- The shape `V_S` is generic in. -/
structure VShape where
  /-- The one leaf size `V_S` accepts. -/
  nStar : Nat
  /-- `v`: the accumulator point's coordinates. -/
  phiVars : Nat
  /-- The opened levels. -/
  levs : List Lev
  /-- The schedule of `BODY`. -/
  sched : List Item

/-- Bytes of the header (v2.2: `vk` at byte 88). -/
def hdrLen (sh : VShape) : Nat := 136 + 16 * sh.phiVars

/-- The magic `"Slvm6"`, 0, 0, version 1. -/
def magic6 : List UInt8 := [0x53, 0x6C, 0x76, 0x6D, 0x36, 0x00, 0x00, 0x01]

/-- The first query `"lvm6/1"`, 0. -/
def q06 : List UInt8 := [0x6C, 0x76, 0x6D, 0x36, 0x2F, 0x31, 0x00]

theorem q06_length : q06.length = 7 := rfl

/-- The statement a header proves: `leafStmt h n` (`b = 0`) or `nodeStmt c' (leafStmt h n)`, with the
hashes given. -/
def stmtWith (leafS : Digest → Nat → Digest) (nodeS : Digest → Digest → Digest) (x : ByteArray) : Digest :=
  if Lvm.u64At x 8 = 0 then leafS (Lvm.digestAt x 24) (Lvm.u64At x 16)
  else nodeS (Lvm.digestAt x 56) (leafS (Lvm.digestAt x 24) (Lvm.u64At x 16))

/-- **The header check** (FORMAT6 v2.2 §2): the magic, `b ∈ {0, 1}`, `n = N★`, `b = 0 ⟹ c' = 0^32`, the key
`vk` at byte 88, and the statement, with the hashes given. -/
def hdrOkWith (leafS : Digest → Nat → Digest) (nodeS : Digest → Digest → Digest) (nStar : Nat) (vk c : Digest)
    (x : ByteArray) : Bool :=
  (List.range 8).all (fun i => x.get! i == magic6.getD i 0) && decide (Lvm.digestAt x 88 = vk) &&
    (Lvm.u64At x 8 == 0 || Lvm.u64At x 8 == 1) && Lvm.u64At x 16 == nStar &&
    (Lvm.u64At x 8 != 0 || decide (Lvm.digestAt x 56 = Lvm.zeroDigest)) &&
    decide (c = stmtWith leafS nodeS x)

/-- The statement of header bytes (the contract's hashes). -/
def stmtOf (x : List UInt8) : Digest := stmtWith leafStmt nodeStmt ⟨x.toArray⟩

/-- The seed's bytes after `a₀` (v2.5): `HDR` itself (`c` is bound by the executable check `c = stmtOf HDR`). -/
def enc6 (x : List UInt8) : List UInt8 := x

theorem enc6_injective : Function.Injective enc6 := fun _ _ h => h

/-- The header and the body of a proof. -/
def hdr6 (sh : VShape) (π : Proof) : Option (List UInt8 × List UInt8) :=
  if hdrLen sh ≤ π.size then some (π.data.toList.take (hdrLen sh), π.data.toList.drop (hdrLen sh)) else none

/-! ## The scheme -/

/-- **The specified scheme** of `V_S` for the decision `dec` (header bytes, transcript newest first). -/
def scheme6V (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool) : Scheme where
  Stmt := List UInt8
  P := fun x => PS.walk sh.levs sh.sched [] [] fun _ acc => .ret (dec x acc)
  enc := enc6
  enc_inj := enc6_injective
  hdr := hdr6 sh
  ok := fun c x => hdrOkWith leafStmt nodeStmt sh.nStar vk c ⟨x.toArray⟩
  capOf := capOfL sh.levs
  q0 := q06
  q0_short := by decide
  decE := eOfBytes
  decK := kOfBytes
  chal := chalOf
  chal_sum := chalOf_sum
  occ := occL sh.levs
  rw := rwOf sh.sched
  rw_pos := rwOf_pos sh.sched

/-- H3: the specified scheme runs every statement at its own widths (`rwX` is the default). -/
theorem scheme6V_atS (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool) (x : List UInt8) :
    (scheme6V sh vk dec).atS x = scheme6V sh vk dec :=
  Scheme.atS_eq _ rfl x

end Lvm6.V

end ScopeLvm6VSpec

section ScopeLvm6VDrive
-- New for lvm6 (WP-V1, part 1): the executable `V_S` front: FORMAT6's header check, `q₀`, the seed and the
-- schedule driven over the proof bytes (offsets into `π`, byte-array queries, the Merkle climbs and the cap
-- comparison), handing a transcript of offsets and answers to a decision `F`.


/-!
# The executable driver of `V_S`

The driver's state `NS`: the next unread byte of `π` (`off`), the absorbed bytes not yet in a query
(`buf`), the chain state (`st`), the caps read so far (`π` offset, height, width), the positions, and
the transcript `acc` (`NV`, newest first): a read is its offset and width, a draw its answer, a cap its shape, an
opening its index, positions and leaf offsets. **`PN π L`** gives the seven primitives of `Lvm6VSpec` over `π`; `driveN` is `Prims.walk` at
`PN`, the same expansion of the schedule as the specification's.

* `rd w`: reject unless `w` bytes remain; append them to `buf`; count the read.
* `draw chk upd`: ask `st ‖ buf` (reject first if it exceeds `queryCap`); the answer `a` is the new
  state; `N = answerBits a` (lanes 0–2); reject unless `chk N`; positions `upd ps N`.
* `cap ht w`: the `32 · 2^capOfL ht w` cap bytes appended to `buf`; the offset recorded.
* `opn i`: for each position `p` the leaf query (the next `8 · min (occ) w` bytes), then `ht − lv` node
  queries `d ‖ s` (bit of `p` zero) or `s ‖ d`, `s` the next 32 bytes, and the top compared with cap
  entry `(p mod 2^ht) / 2^(ht − lv)` read from `π` at the cap's offset.

**`VS6 sh F vk c π`**: `|π| ≥ hdrLen`, the header check (with `HDR.vk = vk`) with the Library's fast hashes on the
header bytes, `q₀`, the seed `a₀ ‖ HDR` (v2.5), the schedule from byte `hdrLen`; at the end
`F π acc && |π| ≤ off`.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast

/-- A transcript entry of the driver. -/
inductive NV
  /-- A read of `w` bytes at this offset of `π`. -/
  | rd (o w : Nat)
  /-- A draw's answer. -/
  | draw (a : Digest)
  /-- A cap of a commitment of `2^ht` rows of `w` words. -/
  | cap (ht w : Nat)
  /-- An opening of commitment `i` at `ps`: rows of `wd` words carrying `oc`, leaves of `lb` bytes at these
  offsets. -/
  | rows (i : Nat) (ps : List Nat) (wd oc lb : Nat) (os : List Nat)

/-- The driver's state. -/
structure NS where
  off : Nat
  buf : ByteArray
  st : Digest
  caps : List (Nat × Nat × Nat)
  ps : List Nat
  acc : List NV
  /-- Reads so far (the index of the next read). -/
  nr : Nat

/-- A step of the driver. -/
abbrev NStep : Type := NS → (NS → OProg Bool) → OProg Bool

/-- Climb `n` levels from `d` at position `q`, one sibling (the next 32 bytes) a level. -/
def climbN (π : ByteArray) : Nat → Digest → Nat → Nat → (Digest → Nat → OProg Bool) → OProg Bool
  | 0, d, _, off, k => k d off
  | n + 1, d, q, off, k =>
    if π.size < off + 32 then .ret false else
    let cur := Lvm.digestBytes (Multiproof.TruncatedMerkle.trimDigest d)
    .query (if q % 2 = 0 then cur ++ π.extract off (off + 32)
      else π.extract off (off + 32) ++ cur)
      fun d' => climbN π n d' (q / 2) (off + 32) k

/-- The cap entry above position `p` is `top`. -/
def capHit (π : ByteArray) (co ht lv p : Nat) (top : Digest) : Bool :=
  let idx := p % 2 ^ ht / 2 ^ (ht - lv)
  decide (idx < 2 ^ lv) && decide (Lvm.digestAt π (co + 32 * idx) = top)

/-- Open the positions in order: leaf query, climb, cap comparison; the leaf offsets to `k`. -/
def openN (π : ByteArray) (co ht lv lb : Nat) : List Nat → Nat → (Nat → List Nat → OProg Bool) → OProg Bool
  | [], off, k => k off []
  | p :: ps, off, k =>
    if π.size - off < lb then .ret false else
    .query (π.extract off (off + lb)) fun d₀ =>
      climbN π (ht - lv) d₀ (p % 2 ^ ht) (off + lb) fun top off' =>
        if capHit π co ht lv p top then openN π co ht lv lb ps off' fun off'' os => k off'' (off :: os)
        else .ret false

/-- **The driver's primitives** over the proof `π`. -/
def PN (π : ByteArray) (L : List Lev) : Prims NStep where
  skip := fun ns k => k ns
  seq := fun f g ns k => f ns fun ns' => g ns' k
  rd := fun w ns k =>
    if π.size - ns.off < w then .ret false else
    k { ns with off := ns.off + w, buf := ns.buf ++ π.extract ns.off (ns.off + w), acc := .rd ns.off w :: ns.acc,
                nr := ns.nr + 1 }
  draw := fun chk upd ns k =>
    if 32 + ns.buf.size ≤ queryCap then
      .query (Lvm.digestBytes ns.st ++ ns.buf) fun a =>
        let N := Lvm.answerBits a
        if chk N then k { ns with st := a, buf := ByteArray.empty, ps := upd ns.ps N, acc := .draw a :: ns.acc }
        else .ret false
    else .ret false
  cap := fun ht w ns k =>
    if π.size < ns.off + 32 * 2 ^ capOfL L ht w then .ret false else
    k { ns with off := ns.off + 32 * 2 ^ capOfL L ht w,
                buf := ns.buf ++ π.extract ns.off (ns.off + 32 * 2 ^ capOfL L ht w),
                caps := ns.caps ++ [(ns.off, ht, w)], acc := .cap ht w :: ns.acc }
  reset := fun ns k => k { ns with ps := [] }
  opn := fun i ns k =>
    match ns.caps[i]? with
    | none => .ret false
    | some (co, ht, w) =>
      openN π co ht (capOfL L ht w) (8 * min (occL L ht w) w) ns.ps ns.off fun off' os =>
        k { ns with off := off', acc := .rows i ns.ps w (occL L ht w) (8 * min (occL L ht w) w) os :: ns.acc }

/-- **The driver** of a schedule. -/
def driveN (π : ByteArray) (L : List Lev) (s : List Item) : NStep := (PN π L).walk L s

/-- The first query. -/
def q0Q : ByteArray := ⟨q06.toArray⟩

/-- **The executable `V_S`** for the decision `F` on the proof and the driver's transcript. -/
def VS6 (sh : VShape) (F : ByteArray → List NV → Bool) (vk c : Digest) (π : Proof) : OProg Bool :=
  if hdrLen sh ≤ π.size then
    if hdrOkWith leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (hdrLen sh)) &&
        decide (32 + hdrLen sh ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (Lvm.digestBytes a₀ ++ π.extract 0 (hdrLen sh))
          fun st => driveN π sh.levs sh.sched ⟨hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩ fun ns =>
            .ret (F π ns.acc && decide (π.size ≤ ns.off))
    else .ret false
  else .ret false

end Lvm6.V

end ScopeLvm6VDrive
end BroadPackedBundle0078Part1

section BroadLvmWhirWeights
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Weights.lean` (formal rev 40f877dc) as `LvmWhirWeights` for lvm (WP-7).
/-
  LeanVM.Protocol.Whir.Sound.Weights

  The weights of the deployed WHIR verifier as multiaffine functions with known cube values: the
  out-of-domain weight `eq_eval(z, ·)`, the batched consistency weight `induced_weight`, the
  rotated opening weight, and the lane fold `dot(row, eq_kernel(folds))`.
-/







-- ===== merged from `LvmColumnWeight` (GOLF module merge: `LvmColumnWeight.lean` is now a stub importing `LvmWhirWeights`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/ColumnWeight.lean` (formal rev 40f877dc) as `LvmColumnWeight` for lvm
-- (WP-7). 4.34.1 drift fix: `subspaceRoots_eq` closed `[ofK (K.ofBits (2^0))] = [1]` by `decide +kernel`, which no longer
-- reduces (CompPoly 572f9973, S0-LVF §6); it is now `K.ofBits 1 = 1` (`rfl`) and `map_one`.
/-
  LeanVM.Protocol.Whir.ColumnWeight

  The column weights of leanVM's binary Reed-Solomon code: a codeword entry is the inner product
  of the message with a tensor weight, whose multilinear extension is a `κ`-factor product; and the
  verifier's batched query weight, transcribed and proved equal to the sum of those extensions.
-/

/-!
# Column weights

Two parts, both against leanVM pin `40f877dc2c858f013c5974ab71ca594b31a7aec9`.

**Annex D**, Lemma `lem:colweight` (`doc/leanvm/body/d-novel-basis.tex:99-117`; in
Annex B until `127510d1`): for `x ∈ D_{κ,R}` the weight
`W_x(u) = ∏_i Ŵ_i(x)^{u_i}` (`colWeight`) satisfies

* `Enc_{κ,R}(g)[x] = ⟨W_x, g⟩ = Σ_u W_x(u)·g(u)` (`enc_eq_sum_colWeight`, for `κ ≤ 64`), and
* `mle(W_x)(r) = ∏_{i<κ} ((1 + r_i) + r_i·Ŵ_i(x))` (`eval₂Mle_colWeightTable`), where
  `colWeightTable κ x` is `W_x` as CompPoly's value table (bit `i` of the index is `u_i`) and the
  extension is `CMlPolynomialEval.eval₂Mle` into `E`, the one `answer_eqWeight` speaks of.

`colWeightE κ x` packages the two as a `Weight E κ` of the inner-product interface
(`LeanVM.Protocol.ToArkLib.InnerProduct`), whose evaluator is the product; `enc_eq_pair` reads
a codeword entry as `Weight.pair` against the message table `msgTable g`.

**The verifier**, `crates/verifier/src/whir.rs:92-126`: `subspaceRoots` transcribes
`subspace_roots` and `inducedWeight` transcribes `induced_weight`, line by line: the roots
`W_i(e_i)` by the layer recurrence `value ← value² + root·value`, their inverses (zero kept as
zero), and per query the running product `product ← product·(1 + p_i·(1 + basis·inverse_i))` with
`basis ← basis² + root_i·basis` starting from `basis = K(query)`, i.e. `x_query`. The Rust's
`require` on the point's length is the `none` branch, and so is a length mismatch of the queries
and their weights, which the Rust's `zip` would truncate (it never sees one: the weights are
`powers(lam, queries.len())`, `whir.rs:191`).

* `subspaceRoots_eq`: `subspace_roots(n)` is `[W_0(e_0), …, W_n(e_n)]`;
* `inducedWeight_eq`: on well-formed input, `induced_weight(n, qs, ws, p)` is
  `Σ_q w_q·mle(W_{x_q})(p)`. In characteristic two the verifier's factor `1 + p(1 + Ŵ)` is the
  Annex's `(1 + p) + p·Ŵ`.

## Wrong readings excluded

* The Rust builds `K(1 << i)` and `K(query)` from 64-bit words; the Lean reads them with
  `K.ofBits`, which reduces modulo `2^64`. The verifier only calls these with `message_log ≤ 28`
  and queries below the block length, where the two agree. The Rust computes the roots in `K`, the
  Lean in `E` through `K`'s embedding, which commutes with the field operations.
* `Ŵ_i` is evaluated through the *unnormalized* recurrence and one inverse per coordinate; the
  recurrence is Annex Lemma `lem:subspace` (i) evaluated (`vanishingAt_succ`), the same update as
  the Rust `next_s` (`crates/pcs/src/ntt.rs`, `crates/pcs/src/whir_induce.rs`).
* `mle(W_x)` is the multilinear extension of the weight over the *message* cube `{0,1}^κ`, not
  over the domain.
-/

namespace LeanVM.Protocol.Whir

open LeanVM.Parameters LeanVM.Protocol CompPoly CMlPolynomialEval

section

/-! ## The column weight -/

/-- The column weight `W_x(u) = ∏_i Ŵ_i(x)^{u_i}`. -/
def colWeight {κ : ℕ} (x : K) (u : Fin κ → Bool) : K :=
  ∏ i : Fin κ, if u i then normVanishingAt i x else 1

/-- Lemma `lem:colweight`, first identity: `Enc_{κ,R}(g)[x_v] = Σ_u W_{x_v}(u)·g(u)`. -/
theorem enc_eq_sum_colWeight {κ : ℕ} (R : ℕ) (hκ : κ ≤ 64) (g : (Fin κ → Bool) → E)
    (v : Fin (2 ^ (κ + R))) :
    enc κ R g v = ∑ u, ofK (colWeight (K.ofBits v) u) * g u := by
  rw [enc_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [novelAt_bitsToNat hκ, colWeight, mul_comm]

/-- `W_x` as a value table on `κ` variables: entry `j` is `W_x` at the cube point with bits
`j`, bit `0` first. -/
def colWeightTable (κ : ℕ) (x : K) : CMlPolynomialEval K κ :=
  Vector.ofFn fun j ↦ colWeight x ((bitsEquiv κ).symm j)

/-- A message as a value table on `κ` variables. -/
def msgTable {κ : ℕ} (g : (Fin κ → Bool) → E) : CMlPolynomialEval E κ :=
  Vector.ofFn fun j ↦ g ((bitsEquiv κ).symm j)

/-- Lemma `lem:colweight`, second identity: `mle(W_x)(r) = ∏_{i<κ} ((1 + r_i) + r_i·Ŵ_i(x))`. -/
theorem eval₂Mle_colWeightTable (κ : ℕ) (x : K) (r : Vector E κ) :
    eval₂Mle (colWeightTable κ x) (algebraMap K E) r =
      ∏ i : Fin κ, ((1 + r[i]) + r[i] * ofK (normVanishingAt i x)) := by
  set f : Fin κ → Bool → E := fun i b ↦ if b then r[i] * ofK (normVanishingAt i x) else 1 + r[i]
  have hterm : ∀ j : Fin (2 ^ κ),
      (map (algebraMap K E) (colWeightTable κ x))[j] * (lagrangeBasis r)[j] =
        ∏ i : Fin κ, f i ((bitsEquiv κ).symm j i) := by
    intro j
    simp only [Fin.getElem_fin]
    rw [lagrangeBasis_getElem_nat r j.isLt]
    simp only [map, colWeightTable, colWeight, Vector.getElem_map, Vector.getElem_ofFn, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [bitsEquiv_symm_apply]
    simp only [f, CharTwo.sub_eq_add]
    split
    · rw [mul_comm]
      rfl
    · rw [map_one, one_mul]
  rw [eval₂Mle, evalMle_eq_sum, Finset.sum_congr rfl fun j _ ↦ hterm j,
    Equiv.sum_comp (bitsEquiv κ).symm (fun u ↦ ∏ i, f i (u i)), ← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [f, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- `W_x` as a weight of the inner-product interface: its cube values, and the product as the
evaluator of its extension. -/
def colWeightE (κ : ℕ) (x : K) : Weight E κ where
  onCube := map (algebraMap K E) (colWeightTable κ x)
  mle r := ∏ i : Fin κ, ((1 + r[i]) + r[i] * ofK (normVanishingAt i x))
  mle_eq r := (eval₂Mle_colWeightTable κ x r).symm

/-! ## The verifier's induced weight -/

/-- `subspace_roots(log_n)` (`whir.rs:92-104`):

```rust
let mut roots = vec![K(1)];
let mut layer: Vec<K> = (1..=log_n).map(|i| K(1 << i)).collect();
for _ in 0..log_n {
    let root = roots[roots.len() - 1];
    for value in &mut layer {
        *value = value.square() + root * *value;
    }
    roots.push(layer.remove(0));
}
roots
``` -/
def subspaceRoots (logN : ℕ) : List E :=
  loop logN [1] ((List.range' 1 logN).map fun i ↦ ofK (K.ofBits (2 ^ i)))
where
  /-- The `for` loop: `k` iterations remain. -/
  loop : ℕ → List E → List E → List E
    | 0, roots, _ => roots
    | k + 1, roots, layer =>
      let layer := layer.map fun value ↦ value ^ 2 + roots.getLastD 0 * value
      loop k (roots ++ [layer.headD 0]) layer.tail

/-- `induced_weight(message_log, queries, query_weights, point)` (`whir.rs:106-126`):

```rust
require(point.len() == message_log, VerifierError::InducedBasisDimensions)?;
let roots = subspace_roots(message_log);
let inverses: Vec<K> = roots.iter().map(|value| value.inv()).collect();
let mut total = ZERO;
for (&weight, &query) in query_weights.iter().zip(queries) {
    let mut basis = K(query);
    let mut product = weight;
    for (coordinate, &challenge) in point.iter().enumerate() {
        product *= ONE + challenge * (K(1) + basis * inverses[coordinate]);
        basis = basis.square() + roots[coordinate] * basis;
    }
    total += product;
}
Ok(total)
```

`K::inv` maps zero to zero. A failed `require`, or a length mismatch of the weights and the
queries (which the Rust's `zip` would truncate), is `none`. -/
def inducedWeight (messageLog : ℕ) (queries : List ℕ) (queryWeights : List E)
    (point : List E) : Option E :=
  if point.length = messageLog ∧ queryWeights.length = queries.length then
    let roots := subspaceRoots messageLog
    let inverses := roots.map fun value ↦ if value = 0 then 0 else value⁻¹
    some <| (queryWeights.zip queries).foldl (fun total wq ↦
      total + (point.zipIdx.foldl (fun pb cc ↦
          (pb.1 * (1 + cc.1 * (1 + pb.2 * inverses.getD cc.2 0)),
            pb.2 ^ 2 + roots.getD cc.2 0 * pb.2))
        (wq.1, ofK (K.ofBits wq.2))).1) 0
  else none

/-! ## Correctness of the transcription -/

/-- The root `W_i(e_i)`, in `E`. -/
private abbrev root (i : ℕ) : E := ofK (vanishingAt i (basisVec i))

/-- `ofK` preserves powers. -/
private theorem ofK_pow (a : K) (m : ℕ) : ofK (a ^ m) = ofK a ^ m := map_pow (algebraMap K E) a m

/-- `ofK` preserves inverses. -/
private theorem ofK_inv (a : K) : ofK a⁻¹ = (ofK a)⁻¹ := map_inv₀ (algebraMap K E) a

/-- `W_0` is the identity. -/
private theorem vanishingAt_zero_left (a : K) : vanishingAt 0 a = a := by
  simp [vanishingAt]

/-- The loop invariant of `subspace_roots`: after `j` iterations the roots are
`W_0(e_0), …, W_j(e_j)` and the layer is `W_j(e_{j+1}), …`. -/
private theorem subspaceRoots_loop (k j : ℕ) :
    subspaceRoots.loop k ((List.range (j + 1)).map root)
        ((List.range' (j + 1) k).map fun c ↦ ofK (vanishingAt j (basisVec c))) =
      (List.range (j + k + 1)).map root := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [subspaceRoots.loop, List.range'_succ]
    have hlast : ((List.range (j + 1)).map root).getLastD 0 = root j := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat]
    have hstep : ∀ c, ofK (vanishingAt j (basisVec c)) ^ 2 +
        root j * ofK (vanishingAt j (basisVec c)) = ofK (vanishingAt (j + 1) (basisVec c)) := by
      intro c
      rw [vanishingAt_succ, ofK_add, ofK_mul, ofK_pow]
    simp only [hlast, List.map_cons, List.map_map, Function.comp_def, hstep, List.headD_cons,
      List.tail_cons]
    have h := ih (j + 1)
    rw [show j + 1 + k + 1 = j + (k + 1) + 1 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)] at h
    rw [← h, List.range_succ (n := j + 1), List.map_append, List.map_singleton]

/-- `K.ofBits 1` is the unit of `K` (lvm WP-7: replaces leanVM's `decide +kernel` on
`[ofK (K.ofBits (2^0))] = [1]`, which no longer reduces at Lean 4.34.1 / CompPoly `572f9973`). -/
private theorem K_ofBits_one : K.ofBits 1 = 1 := rfl

/-- `subspace_roots(n) = [W_0(e_0), …, W_n(e_n)]`. -/
theorem subspaceRoots_eq (n : ℕ) :
    subspaceRoots n = (List.range (n + 1)).map fun i ↦ ofK (vanishingAt i (basisVec i)) := by
  have h := subspaceRoots_loop n 0
  simp only [Nat.zero_add] at h
  change _ = (List.range (n + 1)).map root
  rw [← h, subspaceRoots, show List.map root (List.range 1) = [1] by
    rw [List.range_one, List.map_singleton, root, vanishingAt_zero_left, basisVec, pow_zero,
      K_ofBits_one]; exact congrArg (· :: []) (map_one (algebraMap K E))]
  refine congrArg (subspaceRoots.loop n [1]) (List.map_congr_left fun c _ ↦ ?_)
  rw [vanishingAt_zero_left, basisVec]

/-- The inner loop of `induced_weight`: after the coordinates `l`, starting at coordinate `s`
with `basis = W_s(x)`, the product has gained `∏ (1 + p_c·(1 + W_c(x)·W_c(e_c)⁻¹))` and the
basis is `W_{s+|l|}(x)`. -/
private theorem inner_fold (roots inverses : List E) (x : K) (l : List E) (s : ℕ) (p : E)
    (hr : ∀ c, s ≤ c → c < s + l.length → roots.getD c 0 = root c)
    (hi : ∀ c, s ≤ c → c < s + l.length → inverses.getD c 0 = (root c)⁻¹) :
    (l.zipIdx s).foldl (fun pb cc ↦
        (pb.1 * (1 + cc.1 * (1 + pb.2 * inverses.getD cc.2 0)),
          pb.2 ^ 2 + roots.getD cc.2 0 * pb.2)) (p, ofK (vanishingAt s x)) =
      (p * ∏ i : Fin l.length, ((1 + l[i]) + l[i] * ofK (normVanishingAt (s + i) x)),
        ofK (vanishingAt (s + l.length) x)) := by
  induction l generalizing s p with
  | nil => simp
  | cons a l ih =>
    rw [List.zipIdx_cons, List.foldl_cons]
    have hs : s < s + (a :: l).length := by simp
    simp only [hr s le_rfl hs, hi s le_rfl hs]
    have hW : ofK (vanishingAt s x) ^ 2 + root s * ofK (vanishingAt s x) =
        ofK (vanishingAt (s + 1) x) := by
      rw [vanishingAt_succ, ofK_add, ofK_mul, ofK_pow]
    rw [hW, ih (s + 1) _ (fun c h1 h2 ↦ hr c (by (clear * - s c a l h1; omega)) (by simp; (clear * - c s l a h2; omega)))
      (fun c h1 h2 ↦ hi c (by (clear * - s c a l h1; omega)) (by simp; (clear * - c s l a h2; omega)))]
    have hn : ofK (vanishingAt s x) * (root s)⁻¹ = ofK (normVanishingAt s x) := by
      rw [normVanishingAt, ofK_mul, ofK_inv]
    refine Prod.ext ?_ ?_
    · change _ * _ * _ = p * ∏ i : Fin (l.length + 1), _
      rw [Fin.prod_univ_succ, hn]
      have hprod : ∏ i : Fin l.length, (1 + l[i] + l[i] * ofK (normVanishingAt (s + 1 + i) x)) =
          ∏ i : Fin l.length, (1 + (a :: l)[(i.succ : ℕ)] +
            (a :: l)[(i.succ : ℕ)] * ofK (normVanishingAt (s + (i.succ : ℕ)) x)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [Fin.val_succ, List.getElem_cons_succ, Fin.getElem_fin]
        rw [show s + 1 + (i : ℕ) = s + ((i : ℕ) + 1) by (clear * - s l i a; omega)]
      rw [hprod]
      simp only [Fin.val_zero, add_zero, List.getElem_cons_zero, Fin.getElem_fin]
      ring
    · change ofK (vanishingAt (s + 1 + l.length) x) = ofK (vanishingAt (s + (l.length + 1)) x)
      rw [show s + 1 + l.length = s + (l.length + 1) by (clear * - s l a; omega)]

/-- The outer loop of `induced_weight` is a sum. -/
private theorem foldl_add_eq_sum {α : Type*} (f : α → E) (t : E)
    (m : List α) : m.foldl (fun total a ↦ total + f a) t = t + (m.map f).sum := by
  induction m generalizing t with
  | nil => simp
  | cons a m ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

/-- The verifier's `induced_weight` computes `Σ_q w_q·mle(W_{x_q})(p)`: the batched
column weights of `lem:colweight` at the point. -/
theorem inducedWeight_eq (n : ℕ) (queries : List ℕ) (queryWeights : List E) (point : Vector E n)
    (h : queryWeights.length = queries.length) :
    inducedWeight n queries queryWeights point.toList =
      some ((queryWeights.zip queries).map fun wq ↦
        wq.1 * eval₂Mle (colWeightTable n (K.ofBits wq.2)) (algebraMap K E) point).sum := by
  simp only [inducedWeight, Vector.length_toList, h, and_self, ↓reduceIte]
  rw [foldl_add_eq_sum, zero_add]
  congr 2
  refine List.map_congr_left fun wq _ ↦ ?_
  have hroots : ∀ c, c < n + 1 → (subspaceRoots n).getD c 0 = root c := by
    intro c hc
    rw [List.getD_eq_getElem _ _ (by rw [subspaceRoots_eq]; simpa using hc)]
    simp [subspaceRoots_eq, root]
  have hb0 : ofK (K.ofBits wq.2) = ofK (vanishingAt 0 (K.ofBits wq.2)) := by
    rw [vanishingAt_zero_left]
  have hlen : point.toList.length = n := by simp
  rw [hb0, inner_fold _ _ _ _ 0 _ (fun c _ h2 ↦ hroots c (by (clear * - hlen h2; omega))) ?inv,
    eval₂Mle_colWeightTable]
  · dsimp only
    rw [← Fin.prod_congr' _ hlen]
    refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
    simp [Vector.getElem_toList]
  · intro c _ h2
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, subspaceRoots_eq]; simp; (clear * - hlen h2; omega))]
    rw [List.getElem_map]
    have := hroots c (by (clear * - hlen h2; omega))
    rw [List.getD_eq_getElem _ _ (by rw [subspaceRoots_eq]; simp; (clear * - hlen h2; omega))] at this
    rw [this]
    split
    · rename_i h0
      rw [h0, inv_zero]
    · rfl

end
end LeanVM.Protocol.Whir
end
-- ===== end of `LvmColumnWeight` =====

/-!
# The verifier's weights

The deployed verifier (`LeanVM.Protocol.Verifier`, transcribing `verify_whir` at leanVM
`40f877dc`, `crates/verifier/src/whir.rs:92-265`) evaluates
three kinds of weights at the terminal point and computes one kind of value from opened rows.
This module proves what the round-by-round analysis needs of each:

* **products of affine factors** are multiaffine (`isMultiaffine_prod`);
* `eqEval z` (the out-of-domain claim's weight) is multiaffine (`isMultiaffine_eqEval`), and its
  inner product with a message is the message's multilinear extension at `z`
  (`sum_eqEval_mul_eq_evalMle`);
* the verifier's `inducedWeight` (`induced_weight`) is the column-weight sum of Annex D
  `lem:colweight` (`inducedWeight_eq_sum`, through `LeanVM.Protocol.Whir.inducedWeight_eq`; the
  verifier's own `subspaceRoots` is the Annex's roots, `subspaceRoots_eq_closed`), hence
  multiaffine (`isMultiaffine_inducedWeight`), and its inner product with a message is the batched
  codeword entries, `Σ_q w_q Enc(G)[x_q]` (`sum_inducedWeight_mul`);
* the opening weight read at the rotated point, `w(p[ℓ₀:] ++ p[:ℓ₀])`, is multiaffine when `w` is
  the multilinear extension of its cube values (`IsMultilinearFn`,
  `isMultiaffine_of_isMultilinearFn`, `isMultiaffine_rotL`);
* `dot(row, eq_kernel(folds))`, the lane fold of an opened row (`enforcedSum`), is the row folded
  by `foldsN` (`dot_eqKernel`).

`joinMsg` regroups a message split into lanes and message bits into one message on the full
cube, `sum_joinMsg` relating the two inner products: the level interface, where the next
oracle's lanes are the first variables of the current level's message.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.EndToEnd Finset CompPoly CMlPolynomialEval

section

/-! ## Products of affine factors -/

/-- A function of one variable is affine. -/
def IsAffine1 (f : E → E) : Prop := ∀ X, f X = (1 - X) * f 0 + X * f 1

theorem getD_set (l : List E) {k : ℕ} (hk : k < l.length) (i : ℕ) (X : E) :
    (l.set k X).getD i 0 = if i = k then X else l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- **Products of affine factors are multiaffine.** -/
theorem isMultiaffine_prod (n : ℕ) (f : ℕ → E → E) (hf : ∀ i, IsAffine1 (f i)) :
    IsMultiaffine n fun l ↦ ∏ i : Fin n, f i (l.getD i 0) := by
  intro l hl k hk X
  have key : ∀ Y, ∏ i : Fin n, f i ((l.set k Y).getD i 0) =
      f k Y * ∏ i ∈ univ.erase (⟨k, hk⟩ : Fin n), f i (l.getD i 0) := by
    intro Y
    rw [← Finset.mul_prod_erase univ _ (mem_univ (⟨k, hk⟩ : Fin n))]
    congr 1
    · rw [getD_set l (hl ▸ hk)]; simp
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [getD_set l (hl ▸ hk)]
      have : (i : ℕ) ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [this]
  simp only [key]
  rw [hf k X]
  ring

/-- `foldl (*)` from `a` is `a` times the product. -/
theorem foldl_mul_eq (l : List E) (a : E) : l.foldl (· * ·) a = a * l.prod := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.prod_cons, mul_assoc]

/-- `foldl (+)` from `a` is `a` plus the sum. -/
theorem foldl_add_eq (l : List E) (a : E) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

/-! ## The out-of-domain weight -/

/-- `eq_eval(z, x)` is the product of its coordinate factors. -/
theorem eqEval_eq_prod (z x : List E) (h : x.length = z.length) :
    eqEval z x = ∏ i : Fin z.length, (1 + z.getD i 0 + x.getD i 0) := by
  rw [eqEval, foldl_mul_eq, one_mul]
  induction z generalizing x with
  | nil => simp
  | cons a z ih =>
    cases x with
    | nil => simp at h
    | cons b x =>
      simp only [List.zipWith_cons_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ,
        Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
      rw [ih x (by simpa using h)]

/-- `eq_eval(z, ·)` is multiaffine on `|z|` coordinates. -/
theorem isMultiaffine_eqEval (z : List E) : IsMultiaffine z.length (eqEval z) := by
  have hp := isMultiaffine_prod z.length (fun i X ↦ 1 + z.getD i 0 + X) fun i X ↦ by ring
  intro l hl k hk X
  rw [eqEval_eq_prod z _ (by simp [hl]), eqEval_eq_prod z _ (by simp [hl]),
    eqEval_eq_prod z _ (by simp [hl])]
  exact hp l hl k hk X

/-- At a cube point, `eq_eval(z, p)` is the Lagrange weight `Π (p_b ? z_b : 1 − z_b)`. -/
theorem eqEval_bitsL {n : ℕ} (z : List E) (hz : z.length = n) (p : Fin n → Bool) :
    eqEval z (bitsL p) = ∏ b : Fin n, if p b then z.getD b 0 else 1 - z.getD b 0 := by
  subst hz
  rw [eqEval_eq_prod z _ (by simp)]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  have : (bitsL p).getD b 0 = bitE (p b) := by simp [bitsL, List.getD_eq_getElem?_getD]
  rw [this]
  cases p b
  · simp [bitE, CharTwo.sub_eq_add]
  · simp only [bitE, ite_true]
    rw [add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The table of a message on the cube, in CompPoly's indexing. -/
def tableOf {n : ℕ} (G : (Fin n → Bool) → E) : CMlPolynomialEval E n :=
  Vector.ofFn fun j ↦ G ((bitsEquiv n).symm j)

/-- A point as a vector. -/
def vecOf (z : List E) : Vector E z.length := ⟨z.toArray, by simp⟩

/-! ## The rotated opening weight -/

/-- `p[j:] ++ p[:j]`, the verifier's rotation of the terminal point. -/
def rotL (j : ℕ) (l : List E) : List E := l.drop j ++ l.take j

theorem length_rotL (j : ℕ) (l : List E) : (rotL j l).length = l.length := by
  simp only [rotL, List.length_append, List.length_drop, List.length_take]
  (clear * - l j; omega)

theorem rotL_set (j : ℕ) (l : List E) (hj : j ≤ l.length) {k : ℕ} (hk : k < l.length) (X : E) :
    rotL j (l.set k X) = (rotL j l).set (if k < j then l.length - j + k else k - j) X := by
  simp only [rotL, List.drop_set, List.take_set]
  split_ifs with h
  · rw [List.set_append_right _ _ (by simp)]
    congr 2
    simp
  · rw [List.set_eq_of_length_le (l := l.take j) (by simp; (clear * - h; omega)),
      List.set_append_left _ _ (by simp; (clear * - k j l hj hk h; omega))]

/-- Rotating the point keeps a weight multiaffine. -/
theorem isMultiaffine_rotL {n j : ℕ} {w : List E → E} (hw : IsMultiaffine n w) (hj : j ≤ n) :
    IsMultiaffine n fun l ↦ w (rotL j l) := by
  intro l hl k hk X
  simp only [rotL_set j l (hl ▸ hj) (hl ▸ hk)]
  exact hw _ (by rw [length_rotL, hl]) _ (by split_ifs <;> (clear hw; omega)) X

/-- A multilinear extension of its cube values is multiaffine. -/
theorem isMultiaffine_of_isMultilinearFn {μ : ℕ} {w : List E → E} (hw : IsMultilinearFn μ w) :
    IsMultiaffine μ w := by
  have hb : ∀ x, (boolPoint μ x).length = μ := fun x ↦ by simp [boolPoint]
  have hsum : IsMultiaffine μ fun l ↦ ∑ x : Fin (2 ^ μ), w (boolPoint μ x) *
      eqEval (boolPoint μ x) l :=
    IsMultiaffine.sum _ _ fun x _ ↦ by
      have := (isMultiaffine_eqEval (boolPoint μ x)).const_mul (w (boolPoint μ x))
      rwa [hb] at this
  intro l hl k hk X
  have hlen : ∀ Y, (l.set k Y).length = μ := fun Y ↦ by simp [hl]
  rw [hw _ (hlen X), hw _ (hlen 0), hw _ (hlen 1)]
  exact hsum l hl k hk X

/-! ## The induced weight -/

/-- The root `W_i(e_i)`, in `E`. -/
abbrev rootE (i : ℕ) : E := ofK (vanishingAt i (basisVec i))

private theorem ofK_pow' (a : K) (m : ℕ) : ofK (a ^ m) = ofK a ^ m :=
  map_pow (algebraMap K E) a m

private theorem vanishingAt_zero' (a : K) : vanishingAt 0 a = a := by
  simp [vanishingAt]

private theorem subspaceRootsAux_eq (k j : ℕ) :
    subspaceRootsAux k (rootE j)
        ((List.range' (j + 1) k).map fun c ↦ ofK (vanishingAt j (basisVec c))) =
      (List.range' (j + 1) k).map rootE := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have hstep : ∀ c, ofK (vanishingAt j (basisVec c)) ^ 2 +
        rootE j * ofK (vanishingAt j (basisVec c)) = ofK (vanishingAt (j + 1) (basisVec c)) := by
      intro c
      rw [vanishingAt_succ, ofK_add, ofK_mul, ofK_pow']
    rw [List.range'_succ]
    simp only [subspaceRootsAux, List.map_cons, List.map_map, Function.comp_def, hstep]
    have := ih (j + 1)
    simp only [show j + 1 + 1 = j + 2 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)] at this ⊢
    rw [this]

/-- The verifier's `subspace_roots(n)` is `[W_0(e_0), …, W_n(e_n)]`. -/
theorem subspaceRoots_eq_closed (n : ℕ) :
    Verifier.subspaceRoots n = (List.range (n + 1)).map rootE := by
  have h1 : rootE 0 = 1 := by simp [rootE, vanishingAt_zero', basisVec_zero]
  have hl : (List.range n).map (fun i ↦ eOfNat (2 ^ (i + 1))) =
      (List.range' (0 + 1) n).map fun c ↦ ofK (vanishingAt 0 (basisVec c)) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
    simp [eOfNat, vanishingAt_zero', basisVec, add_comm]
  rw [Verifier.subspaceRoots, hl, ← h1, subspaceRootsAux_eq n 0, List.range_eq_range',
    List.range'_succ, List.map_cons]

/-- The verifier's `subspace_roots` is the Annex transcription's. -/
theorem subspaceRoots_eq_whir (n : ℕ) : Verifier.subspaceRoots n = Whir.subspaceRoots n := by
  rw [subspaceRoots_eq_closed, Whir.subspaceRoots_eq]

/-- The verifier's `induced_weight` is the Annex transcription's on well-formed input. -/
theorem inducedWeight_eq_whir (n : ℕ) (qs : List ℕ) (ws p : List E) (hp : p.length = n)
    (hw : ws.length = qs.length) :
    Verifier.inducedWeight n qs ws p = (Whir.inducedWeight n qs ws p).getD 0 := by
  simp only [Verifier.inducedWeight, Whir.inducedWeight, hp, hw, and_self, ite_true,
    Option.getD_some, subspaceRoots_eq_whir]
  rfl

/-- The per-query factor of the induced weight at coordinate `i`: `(1 + r) + r·Ŵ_i(x_q)`. -/
def colFactor (q i : ℕ) (r : E) : E := (1 + r) + r * ofK (normVanishingAt i (K.ofBits q))

/-- **The induced weight in closed form**: `Σ_q w_q Π_i ((1 + r_i) + r_i Ŵ_i(x_q))`. -/
theorem inducedWeight_eq_sum (n : ℕ) (qs : List ℕ) (ws l : List E) (hl : l.length = n)
    (hw : ws.length = qs.length) :
    Verifier.inducedWeight n qs ws l =
      ((ws.zip qs).map fun wq ↦ wq.1 * ∏ i : Fin n, colFactor wq.2 i (l.getD i 0)).sum := by
  rw [inducedWeight_eq_whir n qs ws l hl hw]
  have hv : (⟨l.toArray, by simp [hl]⟩ : Vector E n).toList = l := by simp
  have := Whir.inducedWeight_eq n qs ws ⟨l.toArray, by simp [hl]⟩ hw
  rw [hv] at this
  rw [this, Option.getD_some]
  refine congrArg List.sum (List.map_congr_left fun wq _ ↦ ?_)
  rw [eval₂Mle_colWeightTable]
  refine congrArg (wq.1 * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
  simp [colFactor, List.getD_eq_getElem?_getD, hl, Vector.getElem_mk]

/-- A list-indexed linear combination of multiaffine weights is multiaffine. -/
theorem isMultiaffine_listSum {n : ℕ} {α : Type*} (xs : List α) (c : α → E)
    (F : α → List E → E) (hF : ∀ a, IsMultiaffine n (F a)) :
    IsMultiaffine n fun l ↦ (xs.map fun a ↦ c a * F a l).sum := by
  induction xs with
  | nil => simpa using (IsMultiaffine.zero (n := n))
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((hF a).const_mul (c a)).add ih

/-- The verifier's induced weight is multiaffine on `n` coordinates. -/
theorem isMultiaffine_inducedWeight (n : ℕ) (qs : List ℕ) (ws : List E)
    (hw : ws.length = qs.length) : IsMultiaffine n (Verifier.inducedWeight n qs ws) := by
  have h := isMultiaffine_listSum (n := n) (ws.zip qs) (fun wq ↦ wq.1)
    (fun wq l ↦ ∏ i : Fin n, colFactor wq.2 i (l.getD i 0))
    fun wq ↦ isMultiaffine_prod n _ fun i X ↦ by simp only [colFactor]; ring
  intro l hl k hk X
  have hlen : ∀ Y, (l.set k Y).length = n := fun Y ↦ by simp [hl]
  rw [inducedWeight_eq_sum n qs ws _ (hlen X) hw, inducedWeight_eq_sum n qs ws _ (hlen 0) hw,
    inducedWeight_eq_sum n qs ws _ (hlen 1) hw]
  exact h l hl k hk X

/-- At a cube point the column factors multiply to the column weight. -/
theorem prod_colFactor_bitsL {n : ℕ} (q : ℕ) (p : Fin n → Bool) :
    ∏ i : Fin n, colFactor q i ((bitsL p).getD i 0) = ofK (colWeight (K.ofBits q) p) := by
  rw [colWeight]
  change _ = algebraMap K E _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have : (bitsL p).getD i 0 = bitE (p i) := by simp [bitsL, List.getD_eq_getElem?_getD]
  rw [this, colFactor]
  cases p i
  · simp [bitE]
  · simp only [bitE, ite_true, one_mul]
    rw [CharTwo.add_self_eq_zero, zero_add]
    rfl

/-- A codeword entry at an integer position (`0` outside the domain). -/
noncomputable def encAt (n R : ℕ) (G : (Fin n → Bool) → E) (q : ℕ) : E :=
  if h : q < 2 ^ (n + R) then enc n R G ⟨q, h⟩ else 0

/-- Exchange a cube sum with a list sum of scaled terms. -/
theorem sum_listSum_mul {n : ℕ} {α : Type*} (L : List α) (c : α → E)
    (F : α → (Fin n → Bool) → E) (G : (Fin n → Bool) → E) :
    ∑ p, (L.map fun a ↦ c a * F a p).sum * G p = (L.map fun a ↦ c a * ∑ p, F a p * G p).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ ↦ by ring) rfl

/-- **The consistency claims read the codeword.** The inner product of the verifier's induced
weight with a message is the batched codeword entries `Σ_q w_q Enc(G)[x_q]`, for queries in the
domain. -/
theorem sum_inducedWeight_mul {n : ℕ} (R : ℕ) (hn : n ≤ 64) (qs : List ℕ) (ws : List E)
    (hw : ws.length = qs.length) (hq : ∀ q ∈ qs, q < 2 ^ (n + R)) (G : (Fin n → Bool) → E) :
    ∑ p, Verifier.inducedWeight n qs ws (bitsL p) * G p =
      ((ws.zip qs).map fun wq ↦ wq.1 * encAt n R G wq.2).sum := by
  simp_rw [inducedWeight_eq_sum n qs ws _ (length_bitsL _) hw, prod_colFactor_bitsL]
  rw [sum_listSum_mul (ws.zip qs) (fun wq ↦ wq.1) (fun wq p ↦ ofK (colWeight (K.ofBits wq.2) p))]
  refine congrArg List.sum (List.map_congr_left fun wq hwq ↦ ?_)
  have hlt := hq wq.2 (List.of_mem_zip hwq).2
  simp only [encAt, hlt, ↓reduceDIte, enc_eq_sum_colWeight R hn G ⟨wq.2, hlt⟩]

end
end LeanVM.Protocol.Whir.Sound
end BroadLvmWhirWeights
