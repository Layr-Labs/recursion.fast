import LvmSpineInstance
import PackedBundle0037
import LvmBusILookup
import LvmFieldCorrect

section ScopeLvmSpineKeccakZero
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Spine/KeccakZero.lean` (formal rev 40f877dc) as `LvmSpineKeccakZero` for lvm (WP-2).
/-
  LeanVM.Protocol.Spine.KeccakZero

  The Keccak predicate along the table sumcheck's point: the multilinear zero test of the
  difference between the region's committed states after twelve rounds and the first twelve rounds
  of its input states, with the high coordinates bound first.
-/




/-!
# The Keccak predicate along a point

`M3Holds` asks of the Keccak region (`KeccakRegion.Holds`) that at every step `x` the state in
slots `25 … 49` is the first twelve rounds of the state in slots `0 … 24`. The protocol does not
check this with challenges of its own: the Keccak reduction's first claim compares the two at the
point `inst` of the `KECCAK` table's claims, which the table sumcheck draws. So the predicate is
carried through the table sumcheck as a zero test that the sumcheck's challenges evaluate one
coordinate at a time, and after the table sumcheck it is the predicate at `inst`
(`KeccakRegion.HoldsOn`): for every lane, the multilinear extension of the difference
(`KeccakRegion.delta`) over the steps vanishes at `inst`.

The table sumcheck binds the variables highest first (its point is its challenges reversed), so
the zero test binds the *high* coordinates first: `ZeroOnHi δ acc n` says the extension of `δ` on
`n` bits, its last `|acc|` coordinates bound to `acc`, vanishes on the whole remaining cube
(`foldHi`). With nothing bound it is `δ = 0` on the cube (`zeroOnHi_nil`), so `HoldsOn [] ↔ Holds`
(`holdsOn_nil`); with everything bound it is the extension at the point (`zeroOnHi_full`); and a
fresh coordinate keeps a failing test failing except at one value at most
(`card_zeroOnHi_cons_le`), the escape the table sumcheck's rounds absorb within their own
`3/|E|`.

Written from the specification (the Keccak reduction's first claim, `verify_keccak` in
`crates/verifier/src/keccak.rs:247-263` at leanVM `40f877dc`); nothing here transcribes Rust.
-/

namespace LeanVM.Protocol

open LeanVM.Parameters LeanVM.Semantics

section

namespace KeccakZero

/-- The equality weight of the bits of `w` against the point `acc`: bit `i` of `w` weighs
`acc[i]` when set and `1 - acc[i]` when not. -/
def eqAt : List E → ℕ → E
  | [], _ => 1
  | a :: acc, w => (if w % 2 = 1 then a else 1 - a) * eqAt acc (w / 2)

/-- The table `δ` on `n` bits with its high `|acc|` coordinates bound to `acc`, at the index `v`
of the low coordinates. -/
def foldHi (δ : ℕ → E) (n : ℕ) (acc : List E) (v : ℕ) : E :=
  ∑ w ∈ Finset.range (2 ^ acc.length), eqAt acc w * δ (v + 2 ^ (n - acc.length) * w)

/-- The multilinear extension of `δ` on `n` bits, its high coordinates bound to `acc`, vanishes on
the remaining cube. -/
def ZeroOnHi (δ : ℕ → E) (acc : List E) (n : ℕ) : Prop :=
  ∀ v < 2 ^ (n - acc.length), foldHi δ n acc v = 0

/-- A sum over `2 N` indices, by pairs. -/
theorem sum_range_two_mul (f : ℕ → E) (N : ℕ) :
    ∑ w ∈ Finset.range (2 * N), f w = ∑ w ∈ Finset.range N, (f (2 * w) + f (2 * w + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- Nothing bound: the table itself. -/
theorem foldHi_nil (δ : ℕ → E) (n v : ℕ) : foldHi δ n [] v = δ v := by
  simp [foldHi, eqAt]

/-- Binding one more coordinate, the next lower one. -/
theorem foldHi_cons (δ : ℕ → E) {n : ℕ} (c : E) {acc : List E} (h : acc.length < n) (v : ℕ) :
    foldHi δ n (c :: acc) v =
      (1 - c) * foldHi δ n acc v + c * foldHi δ n acc (v + 2 ^ (n - acc.length - 1)) := by
  obtain ⟨m, h1, h2, h3⟩ : ∃ m, n - (acc.length + 1) = m ∧ n - acc.length = m + 1 ∧
      n - acc.length - 1 = m := ⟨n - (acc.length + 1), rfl, by (clear * - n acc h; omega), by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - n acc; omega))⟩
  unfold foldHi
  rw [List.length_cons, h1, h2, Nat.add_sub_cancel, pow_succ, mul_comm _ 2, sum_range_two_mul,
    Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have e0 : eqAt (c :: acc) (2 * w) = (1 - c) * eqAt acc w := by
    simp [eqAt, Nat.mul_mod_right, Nat.mul_div_cancel_left w (by norm_num : 0 < 2)]
  have e1 : eqAt (c :: acc) (2 * w + 1) = c * eqAt acc w := by
    simp only [eqAt]
    rw [ite_eq_left (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - w; omega))), show (2 * w + 1) / 2 = w by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - w; omega))]
  have i0 : v + 2 ^ m * (2 * w) = v + 2 ^ (m + 1) * w := by
    rw [pow_succ]; ring
  have i1 : v + 2 ^ m * (2 * w + 1) = v + 2 ^ m + 2 ^ (m + 1) * w := by
    rw [pow_succ]; ring
  rw [e0, e1, i0, i1]
  ring

/-- Nothing bound: the table vanishes on the cube. -/
theorem zeroOnHi_nil (δ : ℕ → E) (n : ℕ) : ZeroOnHi δ [] n ↔ ∀ v < 2 ^ n, δ v = 0 := by
  simp [ZeroOnHi, foldHi_nil]

/-- Everything bound: the extension vanishes at the point. -/
theorem zeroOnHi_full (δ : ℕ → E) {acc : List E} {n : ℕ} (h : acc.length = n) :
    ZeroOnHi δ acc n ↔ ∑ w ∈ Finset.range (2 ^ n), eqAt acc w * δ w = 0 := by
  unfold ZeroOnHi foldHi
  rw [h, Nat.sub_self, pow_zero]
  constructor
  · intro hz
    simpa using hz 0 Nat.one_pos
  · intro hz v hv
    obtain rfl : v = 0 := by (clear * - hv; omega)
    simpa using hz

/-- A table that vanishes on the cube passes the test at every point. -/
theorem zeroOnHi_of_zero (δ : ℕ → E) {n : ℕ} (hδ : ∀ v < 2 ^ n, δ v = 0) (acc : List E)
    (hacc : acc.length ≤ n) : ZeroOnHi δ acc n := by
  intro v hv
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hw' := Finset.mem_range.1 hw
  have hlt : v + 2 ^ (n - acc.length) * w < 2 ^ n := by
    calc v + 2 ^ (n - acc.length) * w < 2 ^ (n - acc.length) + 2 ^ (n - acc.length) * w := by
          (clear * - hv; omega)
      _ = 2 ^ (n - acc.length) * (w + 1) := by ring
      _ ≤ 2 ^ (n - acc.length) * 2 ^ acc.length := Nat.mul_le_mul_left _ hw'
      _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hacc]
  rw [hδ _ hlt, mul_zero]

/-- **The escape**: a failing test passes after a fresh coordinate at one value at most. -/
theorem card_zeroOnHi_cons_le (δ : ℕ → E) {n : ℕ} {acc : List E} (hacc : acc.length < n)
    (hne : ¬ ZeroOnHi δ acc n) : Nat.card {c : E // ZeroOnHi δ (c :: acc) n} ≤ 1 := by
  obtain ⟨u, hu, hfu⟩ : ∃ u < 2 ^ (n - acc.length), foldHi δ n acc u ≠ 0 := by
    by_contra hall
    exact hne fun v hv ↦ by_contra fun h0 ↦ hall ⟨v, hv, h0⟩
  set m := n - acc.length - 1 with hm
  have hpow : 2 ^ (n - acc.length) = 2 * 2 ^ m := by
    rw [show n - acc.length = m + 1 by (clear * - hacc; omega), pow_succ, mul_comm]
  obtain ⟨v, hv, hAB⟩ : ∃ v < 2 ^ m,
      foldHi δ n acc v ≠ 0 ∨ foldHi δ n acc (v + 2 ^ m) ≠ 0 := by
    by_cases hum : u < 2 ^ m
    · exact ⟨u, hum, Or.inl hfu⟩
    · refine ⟨u - 2 ^ m, by (clear * - hu hpow hum; omega), Or.inr ?_⟩
      rwa [Nat.sub_add_cancel (by (clear * - hum; omega))]
  rw [Finite.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ Subtype.ext ?_⟩
  have hv' : v < 2 ^ (n - (c₁ :: acc).length) := by
    simp only [List.length_cons]; rw [show n - (acc.length + 1) = m by (clear * - hm; omega)]; exact hv
  have z₁ := h₁ v hv'
  have z₂ := h₂ v hv'
  rw [foldHi_cons δ c₁ hacc] at z₁
  rw [foldHi_cons δ c₂ hacc] at z₂
  set A := foldHi δ n acc v
  set B := foldHi δ n acc (v + 2 ^ m)
  have hdiff : (c₁ - c₂) * (B - A) = 0 := by linear_combination z₁ - z₂
  rcases mul_eq_zero.1 hdiff with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have hBA : B = A := sub_eq_zero.1 h
    rw [hBA] at z₁
    have hA : A = 0 := by linear_combination z₁
    rcases hAB with h' | h'
    · exact h' hA
    · exact h' (hBA.trans hA)

/-- The escape for a family of tests: if one fails, all pass after a fresh coordinate at one
value at most. -/
theorem card_forall_zeroOnHi_cons_le {ι : Type} (δ : ι → ℕ → E) {n : ℕ} {acc : List E}
    (hacc : acc.length < n) (hne : ¬ ∀ i, ZeroOnHi (δ i) acc n) :
    Nat.card {c : E // ∀ i, ZeroOnHi (δ i) (c :: acc) n} ≤ 1 := by
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  refine le_trans ?_ (card_zeroOnHi_cons_le (δ i) hacc hi)
  have := Fintype.ofFinite E
  refine Nat.card_mono (s := {c : E | ∀ j, ZeroOnHi (δ j) (c :: acc) n})
    (Set.toFinite {c : E | ZeroOnHi (δ i) (c :: acc) n}) ?_
  intro c hc
  exact hc i

end KeccakZero

open KeccakZero

/-! ## The Keccak region along a point -/

namespace KeccakRegion

variable {S : Shape} (r : KeccakRegion S)

/-- Lane `l` of the difference at step `x`: lane `l` of the first twelve rounds of the input
state, minus the committed word in slot `25 + l`; zero past the steps. -/
def delta (c : Column (r.logSteps + 6)) (l : Fin 25) (x : ℕ) : E :=
  if hx : x < 2 ^ r.logSteps then
    ofK (stateLanes (keccakSegment 0 (r.state c 0 ⟨x, hx⟩)) l) - ofK (r.word c (25 + l) ⟨x, hx⟩)
  else 0

/-- The Keccak predicate along the bound coordinates `acc` (high first): every lane's difference
passes the zero test. -/
def HoldsOn (c : Column (r.logSteps + 6)) (acc : List E) : Prop :=
  ∀ l : Fin 25, ZeroOnHi (r.delta c l) acc r.logSteps

/-- With nothing bound, the Keccak predicate along a point is the Keccak predicate. -/
theorem holdsOn_nil (c : Column (r.logSteps + 6)) : r.HoldsOn c [] ↔ r.Holds c := by
  unfold HoldsOn Holds
  simp only [zeroOnHi_nil, delta]
  constructor
  · intro h x
    have hl : ∀ l : Fin 25, r.word c (25 + l) x = stateLanes (keccakSegment 0 (r.state c 0 x)) l :=
      fun l ↦ by
        have := h l x.val x.isLt
        rw [dite_eq_left x.isLt, sub_eq_zero] at this
        exact (ofK_injective this).symm
    rw [← laneState_stateLanes (keccakSegment 0 (r.state c 0 x))]
    unfold state
    refine congrArg laneState ?_
    funext l
    exact hl l
  · intro h l x hx
    rw [dite_eq_left hx, sub_eq_zero]
    refine congrArg ofK ?_
    rw [← h ⟨x, hx⟩]
    simp only [state, stateLanes_laneState]

/-- The Keccak predicate passes the test at every point. -/
theorem holdsOn_of_holds {c : Column (r.logSteps + 6)} (h : r.Holds c) (acc : List E)
    (hacc : acc.length ≤ r.logSteps) : r.HoldsOn c acc := fun l ↦
  zeroOnHi_of_zero _ (((r.holdsOn_nil c).mpr h) l |> (zeroOnHi_nil _ _).mp) acc hacc

end KeccakRegion

/-! ## The instance's Keccak predicate along the table sumcheck -/

namespace M3Instance

variable (I : M3Instance)

/-- The Keccak predicate at a point of the table sumcheck, in coordinate order: along the region's
low `logSteps` coordinates (all of them when the region fits in the sumcheck), the point of the
`KECCAK` table's claims. -/
def auxAt (point : List E) (q : Column I.μ) : Prop :=
  ∀ r ∈ I.keccak, r.HoldsOn (I.keccakColumn r q) (point.take (min r.logSteps I.τmax))

/-- The Keccak predicate during the table sumcheck, after the challenges `ch` (in the order
drawn): the challenges past the first `τmax − logSteps` bind the region's coordinates, highest
first. -/
def auxStage (ch : List E) (q : Column I.μ) : Prop :=
  ∀ r ∈ I.keccak, r.HoldsOn (I.keccakColumn r q) ((ch.drop (I.τmax - r.logSteps)).reverse)

/-- Before the first challenge, the Keccak predicate. -/
theorem auxStage_nil (q : Column I.μ) : I.auxStage [] q ↔ I.aux q := by
  simp only [auxStage, aux, List.drop_nil, List.reverse_nil, KeccakRegion.holdsOn_nil]

/-- After the last challenge, the Keccak predicate at the point, the challenges reversed. -/
theorem auxStage_full (q : Column I.μ) {ch : List E} (hch : ch.length = I.τmax) :
    I.auxStage ch q ↔ I.auxAt ch.reverse q := by
  unfold auxStage auxAt
  refine forall₂_congr fun r _ ↦ ?_
  rw [List.reverse_drop, hch, show I.τmax - (I.τmax - r.logSteps) = min r.logSteps I.τmax by
    (clear * - I r ch hch; omega)]

/-- The Keccak predicate holds along every point. -/
theorem auxAt_of_aux {q : Column I.μ} (h : I.aux q) (point : List E) : I.auxAt point q :=
  fun r hr ↦ r.holdsOn_of_holds (h r hr) _ ((List.length_take_le _ _).trans (min_le_left _ _))

/-- **The escape at a round of the table sumcheck**: a failing Keccak predicate passes after a
fresh challenge at one value at most. -/
theorem card_auxStage_push_le (q : Column I.μ) {ch : List E} (hch : ch.length < I.τmax)
    (hne : ¬ I.auxStage ch q) : Nat.card {x : E // I.auxStage (ch ++ [x]) q} ≤ 1 := by
  unfold auxStage at hne ⊢
  rcases hk : I.keccak with _ | r
  · exact absurd (fun r hr ↦ by simp [hk] at hr) hne
  · simp only [hk, Option.mem_def, Option.some.injEq, forall_eq'] at hne ⊢
    by_cases hlt : ch.length < I.τmax - r.logSteps
    · have hd : ∀ x : E, (ch ++ [x]).drop (I.τmax - r.logSteps) = [] := fun x ↦
        List.drop_eq_nil_of_le (by simp only [List.length_append, List.length_singleton]; (clear * - hlt; omega))
      have hd' : ch.drop (I.τmax - r.logSteps) = [] := List.drop_eq_nil_of_le (by (clear * - hlt; omega))
      rw [hd'] at hne
      simp only [hd]
      have : IsEmpty {x : E // r.HoldsOn (I.keccakColumn r q) [].reverse} :=
        ⟨fun x ↦ hne x.2⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
    · have hd : ∀ x : E, ((ch ++ [x]).drop (I.τmax - r.logSteps)).reverse =
          x :: (ch.drop (I.τmax - r.logSteps)).reverse := fun x ↦ by
        rw [List.drop_append_of_le_length (by (clear * - hlt; omega)), List.reverse_append]
        rfl
      simp only [hd]
      exact KeccakZero.card_forall_zeroOnHi_cons_le _
        (by simp only [List.length_reverse, List.length_drop]; (clear * - hch hlt; omega)) hne

end M3Instance

end
end LeanVM.Protocol

end ScopeLvmSpineKeccakZero

section ScopeLvmSpineErrors
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Spine/Errors.lean` (formal rev 40f877dc) as `LvmSpineErrors` for lvm (WP-2).
/-
  LeanVM.Protocol.Spine.Errors

  Knowledge errors as fractions of the challenge field's size.
-/




-- (GOLF2: 4 declarations that `certified` does not use moved verbatim to `LvmM3MidOff`, outside its import closure.)

/-!
# Errors as fractions of `|E|`

Every knowledge error of the protocol is a count of bad challenges over the size of the challenge
field `E`: `overE c = c / |E|`, with the arithmetic the slots' bounds use. The slots, their
schedules and the errors charged to each challenge are in `LeanVM.Protocol.Spine.Slots`.
-/

namespace LeanVM.Protocol

open LeanVM.Parameters
open scoped NNReal

section

/-! ## Errors as fractions of `|E|` -/

/-- `c / |E|`. -/
noncomputable def overE (c : ℕ) : ℝ≥0 := (c : ℝ≥0) / (Fintype.card E : ℝ≥0)

end
end LeanVM.Protocol

end ScopeLvmSpineErrors

section ScopeLvmM3Inst
-- new for lvm (WP-9). Built on WP-2's port of leanVM `Protocol/Spine/Instance` (`M3Instance`,
-- `M3Holds`) and its stacking lemmas (`LvmCpMultilinear`: `slice`, `evalMle_append_boolVec`,
-- the proof pattern of leanVM `Protocol/Stack.lean`'s `readWith_slice`).





/-!
# The lvm M3 instance: tables of committed and fixed columns, memory flushes, two commitments

BLUEPRINT §4 (as WP-10 refined it) on WP-2's `M3Instance`:

* **Tables** (`Tab`): a log-height `τ`, columns (`ColSrc`), degree-2 constraints, and the
  table's *reads* and *seeds* of the two lookup memories. Every lvm table is one of these:
  a LoopIR piece (`LvmM3Loop`), an input array (stream lanes, digests, bit fields), `BITS`, or a
  column group with no constraint and no flush (`CH`, `KS`, which the Keccak GKRs own).
* **Columns.** A column is *committed* (an aligned block of `2^τ` words at offset `off` of `C_main`
  or `C_rec`) or *fixed* (verifier-known: cell `x` is `f x`; `ev` is its multilinear extension
  in closed form, for the executable verifier). A fixed column is a *derived* column of the
  `M3Instance` (`derived`, constant in the stack): its claims are never opened, the verifier
  evaluates them (leanVM's derived columns, there the Keccak output lanes).
* **Two commitments, one stack.** The instance's stack has `nuMain + 1` variables: `C_main` is
  its low half, `C_rec` sits at `2^nuMain` (zero above `2^nuRec`). A committed column is the
  slice of the stack at its aligned offset (`liftAt`): a claim on it is a claim on one of the
  two commitments, at the same point.
* **Polynomials** (`CPoly`): computable monomial lists over column indices (coefficients in
  `Lvm.FK`), mapped to Mathlib's `MvPolynomial (Fin w) K` (`toMv`) for the instance and
  evaluated natively over `FE` by the verifier. An index past the width reads `0`.
* **Messages** (`Key.vec`): sixteen coordinates `⟨sep, addr, cnt, value limbs, 0, …⟩`. A read with
  count column `c` pulls `⟨k, c⟩` and pushes `⟨k, g·c⟩`; a seed with finalize column `f` pushes
  `⟨k, 1⟩` and pulls `⟨k, f⟩` (leanVM §6.2; WP-10's seeds and finalizes of result cells). The
  read count columns are the instance's count columns. No boundary block, no padding row
  (`rows = 2^τ`), no public line, no Keccak region: the Keccak GKRs and links are their own
  phases (WP-8).
-/

namespace Lvm.M3

open LeanVM.Parameters LeanVM.Protocol CompPoly CMlPolynomialEval

/-! ## Polynomials over column indices -/

namespace CPoly

/-- A column variable of `MvPolynomial (Fin w) K`, `0` past the width. -/
noncomputable def xv (w i : ℕ) : MvPolynomial (Fin w) K :=
  if h : i < w then MvPolynomial.X ⟨i, h⟩ else 0

/-- The polynomial as a Mathlib polynomial in `w` variables. -/
noncomputable def toMv (w : ℕ) (P : CPoly) : MvPolynomial (Fin w) K :=
  (P.map fun m ↦ MvPolynomial.C (FK.toBF64 m.1) * (m.2.map (xv w)).prod).sum

/-- The value at a row of `K` values. -/
def evalB (v : ℕ → K) (P : CPoly) : K := (P.map fun m ↦ FK.toBF64 m.1 * (m.2.map v).prod).sum

/-- The row a `Fin w`-indexed row gives the indices, `0` past the width. -/
def ext {w : ℕ} (r : Fin w → K) (i : ℕ) : K := if h : i < w then r ⟨i, h⟩ else 0

theorem eval_xv {w : ℕ} (r : Fin w → K) (i : ℕ) : MvPolynomial.eval r (xv w i) = ext r i := by
  unfold xv ext; split <;> simp

theorem eval_toMv {w : ℕ} (r : Fin w → K) (P : CPoly) :
    MvPolynomial.eval r (toMv w P) = evalB (ext r) P := by
  unfold toMv evalB
  induction P with
  | nil => simp
  | cons m P ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, List.map_cons, List.sum_cons, map_mul,
      MvPolynomial.eval_C, map_list_prod, List.map_map]
    congr 2
    exact congrArg List.prod (List.map_congr_left fun i _ ↦ eval_xv r i)

theorem totalDegree_toMv {w : ℕ} {P : CPoly} {d : ℕ} (h : ∀ m ∈ P, m.2.length ≤ d) :
    (toMv w P).totalDegree ≤ d := by
  unfold toMv
  induction P with
  | nil => simp
  | cons m P ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (ih fun m' hm' ↦ h m'
      (List.mem_cons_of_mem _ hm')))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_list_prod _).trans ?_
    have hle : ∀ x ∈ m.2.map (xv w), x.totalDegree ≤ 1 := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      unfold xv; split
      · exact (MvPolynomial.totalDegree_X _).le
      · simp
    calc ((m.2.map (xv w)).map MvPolynomial.totalDegree).sum
        ≤ ((m.2.map (xv w)).map fun _ ↦ 1).sum := List.sum_le_sum fun x hx ↦ hle x hx
      _ = m.2.length := by
          rw [List.map_map, show ((fun _ ↦ 1) ∘ xv w) = fun _ ↦ (1 : ℕ) from rfl]; simp
      _ ≤ d := h m (List.mem_cons_self ..)

end CPoly

/-! ## Messages -/

/-- The sixteen coordinates of the message with key `k` and count `cnt`: separator, address,
count, value limbs, then zeros. -/
noncomputable def Key.vec (w : ℕ) (k : Key) (cnt : CPoly) : Vector (MvPolynomial (Fin w) K) 16 :=
  Vector.ofFn fun i ↦
    if i.val = 0 then MvPolynomial.C (FK.toBF64 k.sep)
    else if i.val = 1 then k.addr.toMv w
    else if i.val = 2 then cnt.toMv w
    else (k.val.getD (i.val - 3) []).toMv w

/-! ## Tables -/

namespace Tab

variable (t : Tab)

/-- The read's pull: count = the count column. -/
noncomputable def readVec (r : Key × ℕ) : Vector (MvPolynomial (Fin t.w) K) 16 :=
  r.1.vec t.w (CPoly.var r.2)

/-- The read's push: count = `g` times the count column. -/
noncomputable def bumpVec (r : Key × ℕ) : Vector (MvPolynomial (Fin t.w) K) 16 :=
  r.1.vec t.w [(FK.x, [r.2])]

/-- The seed's push: count `1`. -/
noncomputable def seedVec (s : Key × ℕ) : Vector (MvPolynomial (Fin t.w) K) 16 :=
  s.1.vec t.w (CPoly.const 1)

/-- The seed's finalize pull: count = the finalize column. -/
noncomputable def finVec (s : Key × ℕ) : Vector (MvPolynomial (Fin t.w) K) 16 :=
  s.1.vec t.w (CPoly.var s.2)

/-- The flushes, in order: the reads' pulls, their pushes, the seeds, the finalizes. -/
noncomputable def flushes : List (Side × Vector (MvPolynomial (Fin t.w) K) 16) :=
  t.reads.map (fun r ↦ (Side.pull, t.readVec r)) ++ t.reads.map (fun r ↦ (Side.push, t.bumpVec r)) ++
    t.seeds.map (fun s ↦ (Side.push, t.seedVec s)) ++ t.seeds.map (fun s ↦ (Side.pull, t.finVec s))

end Tab

/-! ## The stack: `C_main` and `C_rec` -/

/-- The commitment sizes: `C_main` has `2^nuMain` words, `C_rec` `2^nuRec ≤ 2^nuMain`. -/
structure Lay where
  /-- `log₂` of `C_main`'s words. -/
  nuMain : ℕ
  /-- `log₂` of `C_rec`'s words. -/
  nuRec : ℕ

/-- The stack's variables: `C_main`, then the bit that selects `C_rec`. -/
abbrev Lay.μ (L : Lay) : ℕ := L.nuMain + 1

/-- A column's cell offset on the stack (`0` for a fixed column, whose reading is unused). -/
def stackOff (L : Lay) (t : Tab) (i : ℕ) : ℕ :=
  match t.cols[i]? with
  | some (.com rec off) => off + if rec then 2 ^ L.nuMain else 0
  | _ => 0

/-- Whether a column's block is aligned inside its commitment. -/
def Aligned (L : Lay) (t : Tab) (i : ℕ) : Prop :=
  match t.cols[i]? with
  | some (.com rec off) => 2 ^ t.τ ∣ off ∧ off + 2 ^ t.τ ≤ 2 ^ (if rec then L.nuRec else L.nuMain) ∧
      L.nuRec ≤ L.nuMain
  | _ => True

/-- **The layout facts** (decidable): every committed column is an aligned block inside its
commitment, and `C_rec` is no larger than `C_main`. Under them a column's lift (`liftAt`) is its
block, and a claim on the column is the claim on its commitment at the same point (the executable
verifier's `BlockClaim.point ⟨τ, off⟩`); without them `selOf` reads slice `0`. -/
def LayOk (L : Lay) (tabs : List Tab) : Prop := ∀ t ∈ tabs, ∀ i < t.w, Aligned L t i

/-- The high index of a column's slice (`0` if its offset is not aligned on the stack). -/
def selOf (L : Lay) (t : Tab) (hτ : t.τ ≤ L.μ) (i : ℕ) : Fin (2 ^ (L.μ - t.τ)) :=
  if h : 2 ^ t.τ ∣ stackOff L t i ∧ stackOff L t i + 2 ^ t.τ ≤ 2 ^ L.μ then
    ⟨stackOff L t i / 2 ^ t.τ, by
      obtain ⟨⟨k, hk⟩, hle⟩ := h
      have hp : 0 < 2 ^ t.τ := Nat.two_pow_pos _
      rw [hk, Nat.mul_div_cancel_left _ hp]
      have h2 : 2 ^ L.μ = 2 ^ t.τ * 2 ^ (L.μ - t.τ) := by rw [← pow_add, Nat.add_sub_cancel' hτ]
      rw [hk, h2] at hle
      have : 2 ^ t.τ * (k + 1) ≤ 2 ^ t.τ * 2 ^ (L.μ - t.τ) := by rw [mul_add, mul_one]; exact hle
      have := Nat.le_of_mul_le_mul_left this hp
      omega⟩
  else 0

/-- The point of the stack a point of a column of height `2^τ` at high index `sel` lifts to. -/
def liftAt {μ τ : ℕ} (h : τ ≤ μ) (sel : Fin (2 ^ (μ - τ))) (z : Vector E τ) : Vector E μ :=
  Vector.cast (Nat.add_sub_cancel' h) (z ++ (boolVec sel : Vector E (μ - τ)))

/-- Reading through the lift is the slice at `sel`. -/
theorem readWith_liftAt {μ : ℕ} {ι : Type} {κ : ι → ℕ} (h : ∀ c, κ c ≤ μ)
    (sel : (c : ι) → Fin (2 ^ (μ - κ c))) (q : Column μ) (c : ι) :
    (Layout.readWith (fun c ↦ liftAt (h c) (sel c)) q c).values =
      slice (Vector.cast (congrArg (2 ^ ·) (Nat.add_sub_cancel' (h c)).symm) q.values) (sel c) := by
  apply Vector.ext
  intro x hx
  simp only [Layout.readWith, liftAt, Vector.getElem_ofFn, boolVec_append, boolVec_cast,
    slice, Vector.getElem_cast]
  rw [boolIndex_boolVec]
  rfl

/-- **The reading law of the lift**: a slice's extension at `z` is the stack's at the lifted
point. -/
theorem read_eval_liftAt {μ : ℕ} {ι : Type} {κ : ι → ℕ} (h : ∀ c, κ c ≤ μ)
    (sel : (c : ι) → Fin (2 ^ (μ - κ c))) (q : Column μ) (c : ι) (z : Vector E (κ c)) :
    eval₂Mle (Layout.readWith (fun c ↦ liftAt (h c) (sel c)) q c).values (algebraMap K E) z =
      eval₂Mle q.values (algebraMap K E) (liftAt (h c) (sel c) z) := by
  rw [readWith_liftAt h sel q c, liftAt]
  have e := Nat.add_sub_cancel' (h c)
  rw [← eval₂Mle_cast (algebraMap K E) e.symm q.values, Vector.cast_cast, Vector.cast_rfl]
  rw [eval₂Mle, eval₂Mle, slice_map, evalMle_append_boolVec]

/-- The layout of a list of tables on the stack. -/
def layout (L : Lay) (tabs : List Tab) (hτ : ∀ t ∈ tabs, t.τ ≤ L.μ) :
    Layout L.μ (Σ j : Fin tabs.length, Fin (tabs.get j).w) (fun c ↦ (tabs.get c.1).τ) where
  extend c := liftAt (hτ _ (List.get_mem _ _)) (selOf L (tabs.get c.1) (hτ _ (List.get_mem _ _)) c.2)
  -- elaborated without the expected type, then closed syntactically (with it, unifying the
  -- `sel` metavariable unfolds `eval₂Mle` to `Array.mapM` and fails for seconds)
  read_eval q c z := by
    have h := read_eval_liftAt (ι := Σ j : Fin tabs.length, Fin (tabs.get j).w)
      (κ := fun c ↦ (tabs.get c.1).τ) (fun c ↦ hτ _ (List.get_mem _ c.1))
      (fun c ↦ selOf L (tabs.get c.1) (hτ _ (List.get_mem _ _)) c.2) q c z
    exact h

/-! ## The instance -/

/-- The fixed column `f` as a column of height `2^τ`. -/
def fixedColumn (τ : ℕ) (f : ℕ → FK) : Column τ := ⟨Vector.ofFn fun x ↦ FK.toBF64 (f x)⟩

/-- **The lvm M3 instance** of a list of tables on the two commitments. -/
@[reducible] noncomputable def inst (L : Lay) (tabs : List Tab) (hτ : ∀ t ∈ tabs, t.τ ≤ L.μ) : M3Instance where
  ntab := tabs.length
  τ j := (tabs.get j).τ
  width j := (tabs.get j).w
  Stmt := Unit
  constraints j := (tabs.get j).cons.map (CPoly.toMv _)
  flushes j := (tabs.get j).flushes
  d := 2
  constraints_degree j C hC := by
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hC
    exact CPoly.totalDegree_toMv ((tabs.get j).deg.1 P hP)
  flushes_degree j f hf k := by
    have hkey : ∀ (key : Key), key.Deg2 → ∀ (cnt : CPoly), cnt.Deg2 →
        ((key.vec (tabs.get j).w cnt).get k).totalDegree ≤ 2 := by
      intro key hk cnt hc
      simp only [Key.vec, Vector.get_ofFn]
      split
      · simp
      split
      · exact CPoly.totalDegree_toMv hk.1
      split
      · exact CPoly.totalDegree_toMv hc
      · rcases Nat.lt_or_ge (k.val - 3) key.val.length with hl | hl
        · rw [List.getD_eq_getElem _ _ hl]
          exact CPoly.totalDegree_toMv (hk.2 _ (List.getElem_mem hl))
        · rw [List.getD_eq_default _ _ hl]; simp [CPoly.toMv]
    have hvar : ∀ i, CPoly.Deg2 (CPoly.var i) := fun i m hm ↦ by
      simp [CPoly.var] at hm; subst hm; simp
    have hgx : ∀ i, CPoly.Deg2 [(FK.x, [i])] := fun i m hm ↦ by
      simp at hm; subst hm; simp
    have hc1 : CPoly.Deg2 (CPoly.const 1) := fun m hm ↦ by
      simp [CPoly.const] at hm; subst hm; simp
    simp only [Tab.flushes, List.mem_append, List.mem_map] at hf
    rcases hf with (((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact hkey _ ((tabs.get j).deg.2.1 r hr) _ (hvar _)
    · exact hkey _ ((tabs.get j).deg.2.1 r hr) _ (hgx _)
    · exact hkey _ ((tabs.get j).deg.2.2 s hs) _ hc1
    · exact hkey _ ((tabs.get j).deg.2.2 s hs) _ (hvar _)
  counts j := (tabs.get j).counts
  rows j := 2 ^ (tabs.get j).τ
  rows_le _ := le_rfl
  padRow _ _ := 0
  boundary := []
  μ := L.μ
  layout := layout L tabs hτ
  derived c := ((tabs.get c.1).fixedOf c.2).map fun f _ ↦ fixedColumn _ f
  nLines := 0
  publicLines _ := #v[]
  keccak := none

end Lvm.M3

end ScopeLvmM3Inst

section ScopeLvmSpineSeams
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Spine/Seams.lean` (formal rev 40f877dc) as `LvmSpineSeams` for lvm (WP-2).
/-
  LeanVM.Protocol.Spine.Seams

  The claims that travel between the phases, and the seam relations: the output relation of
  each phase, which is the input relation of the next by definition.
-/




/-!
# Claims and seams

The oracle protocol's front is four phases, `commit ⟫ bus ⟫ table ⟫ pub`, then the Keccak
reduction, ring switching and the opening, each a
reduction from a statement to a statement over the one committed stack `q`. The statement
types between phases and the relations on them are fixed here, so a phase is built and proved
knowing only its two seams.

Two kinds of claim, each a statement about an extension read off `q` at a point of `E`:

* a `ColumnClaim`: one column's extension at a point equals a value;
* a `WeightedClaim`: `Σ_x W(x)·q(x)` over the stack equals a value, with `W` a weight of the
  stack's oracle interface (`LeanVM.Protocol.Field`): its cube values and an evaluator the
  verifier can run (§3, Definition 3.13).

The bus phase hands on more than claims: the point `ζ` it ended at, since the table sumcheck
runs at it (§5.5), and the *forms* it built, one per side and sumcheck table, each a weighted
sum of row polynomials of the table (`Form`); the forms' values at `ζ` must add up, side by
side, to the totals the bus phase computed (`totals`). A row polynomial is one of the instance's
degree, at most `d` by type: the table sumcheck's round polynomials have degree `d + 1`, so its
completeness is owed only on terms within the bound. No polynomial with coefficients in `E` is
built: the row polynomials are over `K` and the weights carry `E`.

* `commit`: the statement is the public input; it holds when `M3Holds` of the oracle itself.
  Completeness starts from `commitHonest`, which also asks the padding rows to be honest
  (`M3Honest`): soundness cannot extract them.
* `bus`: the point, the forms and totals, and the boundary claims; it holds when every
  constraint's extension is zero at the point, the forms sum to the totals, every claim holds,
  and so do the public lines and the Keccak predicate.
* `table`: column claims and the table sumcheck's point; it holds when every claim and the public
  lines hold, and the Keccak predicate along the point (`M3Instance.auxAt`: the table sumcheck
  turns the predicate on the cube into its multilinear test at the point it draws,
  `Spine/KeccakZero.lean`).
* `pub`: column claims and the point; it holds when every claim holds, and the Keccak predicate
  along the point.
* `done`: nothing, and holds.

The claim pools have the sizes the instance fixes (`busClaims`, `tableClaims`, `pubClaims`): one
claim per boundary column, then per column of each sumcheck table, then per public line. A seam says which
claims hold, not which values a phase pools: that is fixed by the phase's knowledge soundness.
Seams carry no challenge; the escape "violated on the cube, zero at `ζ`" is charged to the bus
phase, where `ζ` is drawn (§5.5).
-/

namespace LeanVM.Protocol

open LeanVM.Parameters CompPoly CMlPolynomialEval

section

/-! ## Claims -/

/-- A claim on one column of the stack: its extension at a point equals a value. -/
structure ColumnClaim (I : M3Instance) where
  /-- The column. -/
  col : I.ColumnId
  /-- The point, in `E`. -/
  point : Vector E (I.κ col)
  /-- The claimed value. -/
  value : E

/-- The claim holds of the stack `q`. -/
def ColumnClaim.Holds {I : M3Instance} (q : Column I.μ) (c : ColumnClaim I) : Prop :=
  eval₂Mle (I.column q c.col).values (algebraMap K E) c.point = c.value

/-- A weighted claim on the stack: the inner product of a weight with the stack, the stack's
oracle answer to that weight, equals a value. -/
structure WeightedClaim (I : M3Instance) where
  /-- The weight. -/
  weight : Weight E I.μ
  /-- The claimed value. -/
  value : E

/-- The claim holds of the stack `q`. -/
def WeightedClaim.Holds {I : M3Instance} (q : Column I.μ) (c : WeightedClaim I) : Prop :=
  c.weight.pair (algebraMap K E) q.values = c.value

/-! ## Row polynomials and forms -/

namespace M3Instance

variable (I : M3Instance)

/-- A polynomial of a row of table `j` within the instance's degree bound. -/
abbrev RowPoly (j : Fin I.ntab) : Type :=
  {p : MvPolynomial (Fin (I.width j)) K // p.totalDegree ≤ I.d}

/-- A form on table `j`: a weighted sum, with weights in `E`, of row polynomials. -/
abbrev Form (j : Fin I.ntab) : Type := List (E × I.RowPoly j)

/-- The virtual table of a row polynomial: its value on every row of the table, lifted to
`E`. -/
def virtualTable (q : Column I.μ) (j : Fin I.ntab) (P : MvPolynomial (Fin (I.width j)) K) :
    CMlPolynomialEval E (I.τ j) :=
  Vector.ofFn fun x ↦ ofK (MvPolynomial.eval (I.row q j x) P)

/-- The value of a form on the stack at a point of its table: the weighted sum of the virtual
tables' extensions there. -/
def Form.eval {j : Fin I.ntab} (f : I.Form j) (q : Column I.μ) (z : Vector E (I.τ j)) : E :=
  (f.map fun t ↦ t.1 * evalMle (I.virtualTable q j t.2.1) z).sum

/-- The point of a sumcheck table inside the point of the table sumcheck: its low `τ j`
coordinates. -/
def lowPoint (p : Vector E I.τmax) (j : I.SumcheckTables) : Vector E (I.τ j.1) :=
  Vector.cast (min_eq_left (I.τ_le_τmax j)) (p.take (I.τ j.1))

end M3Instance

/-! ## Seam statements -/

/-- What the bus phase hands on, in the shape of leanVM's `BusVerify`: the point `ζ` the bus
phase ended at, the forms it built per side (push, pull, count) and sumcheck table, their
totals per side, and the boundary columns' claims. -/
structure BusOut (I : M3Instance) where
  /-- The point, on the sumcheck tables' variables. -/
  point : Vector E I.τmax
  /-- The forms, per side and sumcheck table. -/
  forms : Fin 3 → (j : I.SumcheckTables) → I.Form j.1
  /-- The totals the forms must sum to, per side. -/
  totals : Fin 3 → E
  /-- The boundary columns' claims. -/
  columns : Vector (ColumnClaim I) I.busClaims

/-- What the table sumcheck hands on: column claims, and the point it ended at, along which the
Keccak predicate now holds. -/
structure TableOut (I : M3Instance) where
  /-- The column claims. -/
  columns : Vector (ColumnClaim I) I.tableClaims
  /-- The sumcheck's final point, in coordinate order. -/
  point : Vector E I.τmax

/-- What the public-input phase hands on: column claims, now with the public lines' claims, and
the table sumcheck's point. -/
structure PubOut (I : M3Instance) where
  /-- The column claims. -/
  columns : Vector (ColumnClaim I) I.pubClaims
  /-- The table sumcheck's final point. -/
  point : Vector E I.τmax

/-! ## Seam relations

Each is a set of `((statement, oracle), witness)` with the one oracle the stack and the witness
trivial: after the commit phase the oracle is the witness. -/

/-- The stack behind the one oracle. -/
abbrev theStack {I : M3Instance} (o : ∀ i, TheOracle I i) : Column I.μ := o 0

namespace Seam

variable (I : M3Instance)

/-- The seam of a predicate of the statement and the stack behind the one oracle. -/
def of {S : Type} (P : S → Column I.μ → Prop) : Set ((S × ∀ i, TheOracle I i) × Unit) :=
  {p | P p.1.1 (theStack p.1.2)}

/-- After the commit phase: `M3Holds` of the oracle itself, which pins the oracle to the witness
of record. -/
def commit := of I (M3Holds I)

/-- Before the bus phase, for completeness: `M3Honest`, the stack's padding rows honest too. -/
def commitHonest := of I (M3Honest I)

/-- After the bus phase: every constraint of every sumcheck table has extension zero at the
point, every side's forms sum to the side's total at the point, every boundary claim holds, and
what the bus did not touch. -/
def bus := of I fun (s : I.Stmt × BusOut I) q ↦
  (∀ j : I.SumcheckTables, ∀ C ∈ I.constraints j.1,
    evalMle (I.virtualTable q j.1 C) (I.lowPoint s.2.point j) = 0) ∧
  (∀ side, ∑ j : I.SumcheckTables,
    M3Instance.Form.eval I (s.2.forms side j) q (I.lowPoint s.2.point j) = s.2.totals side) ∧
  (∀ c ∈ s.2.columns.toList, c.Holds q) ∧ I.PublicLinesHold s.1 q ∧ I.aux q

/-- After the table sumcheck: every column claim holds, the public lines hold, and the Keccak
predicate holds at the point. -/
def table := of I fun (s : I.Stmt × TableOut I) q ↦
  (∀ c ∈ s.2.columns.toList, c.Holds q) ∧ I.PublicLinesHold s.1 q ∧ I.auxAt s.2.point.toList q

/-- After the public-input phase: every column claim holds, and the Keccak predicate at the table
sumcheck's point. -/
def pub := of I fun (s : I.Stmt × PubOut I) q ↦
  (∀ c ∈ s.2.columns.toList, c.Holds q) ∧ I.auxAt s.2.point.toList q

/-- After the opening phase: nothing is left to check. -/
def done := of I fun (_ : Unit) _ ↦ True

end Seam

end
end LeanVM.Protocol

end ScopeLvmSpineSeams
