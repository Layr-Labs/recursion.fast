import LvmWhirWeights
import LvmFrontMech
import LvmKeccakRmfeLit

section ScopeLvmWireKernel
-- New for lvm2 (WP T-K): the tape's wiring kernels `ι`, `MS` and the threshold sum, their verifier
-- evaluators (automata over the bits) and the multilinear-extension lemmas (BLUEPRINT2 §1.2 T3,
-- "Closed forms"). Pattern: v1's `LvmShift` (adapted from flock-recursive `FRShift.lean`).

-- (GOLF2: 16 declarations that `certified` does not use moved verbatim to `LvmE2QNodeChkGOff`, outside its import closure.)

/-!
# The wiring kernels

The tape's GKR ends at the input claim `C_in = Σ_i ι(i)·⟨ω, in(i)⟩` with

* `iota ρ μ i = eq(ρ, i ≫ 4)·μ[i & 15]` (`ρ` the last pack point, `μ` the sixteen slot weights;
  `μ` is not a tensor, so the low four bits of `i` are one digit of sixteen values).

The wiring sumcheck (T3) needs three closed forms, generic in a row offset `base` (a multiple of
`2^w`) and a width `w ≥ 4` (`|σ| = w`, `|ρ| ≥ w − 4`):

* **`sum_msK`**: `MS_w^base(σ; t) = Σ_{x<2^w} eq(σ, x)·ι(base + x + 1)·[x + 1 ≤ t]` for `t < 2^w` is
  `msEval`, a four-state automaton over the bits, low bit first, state `(c, s)` = (carry of the
  `+1`, "the low bits of `x + 1` exceed those of `t`"); the low four bits are one sixteen-valued
  digit, and the bits of `base` above `w` give the fixed factor `eq(ρ_{≥ w−4}, base / 2^w)`.
  `K̃_ch(σ) = MS_20^0(σ; m)` (`sum_msK_zero`); an interval `[a, b]` is a difference of two
  (`sum_msIntK`), so `K̃_ks` is four evaluations.
* **`sum_ikK`**: `Σ_{x<2^w} eq(σ, x)·ι(base + x) = (Σ_d eq(σ_{<4}, d)·μ[d])·eq(ρ_{<w−4}, σ_{≥4})·
  eq(ρ_{≥w−4}, base / 2^w)` (`ikEval`; `Ĩ_ks` at `w = 15`, `base = 2^20`).
* **`thrEval_eq`**: `Σ_{i ≤ t} ι(i)` is `thrEval`, the two-state threshold automaton;
  `sum_range_iota_succ`: `Σ_{i=1}^{t} ι(i) = thrEval − ι(0)` (T3's `const`).
* `sum_eqAt_lowPad`: a table supported on `x < 2^w` has the extension of its low part times
  `eq(σ_{≥w}, 0)` (T3's factor `e'`).

For the circuit (T-Q), `msEvalA` and `thrEvalA` take the bits of `t` as field elements (`bitsE`)
and use no comparison on `t` (`msEvalA_bitsE`, `thrEvalA_bitsE`).

All of it is over `E`, characteristic two; the verifier's `FE` twins are T-V's.
-/

set_option autoImplicit false

namespace Lvm.WK

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset

/-! ## The `MS` automaton -/

/-- The strict flag after a bit: `[y₀ + s > t₀]` for the output bit `y₀` and `t`'s bit `t₀`. -/
def nextS (y0 s tb : Bool) : Bool := if tb then y0 && s else y0 || s

/-! ## Semantics of the automata (proof help) -/

/-- The comparison passes to the high bits through the strict flag. -/
theorem le_iff_nextS (y0 s : Bool) (y t : ℕ) :
    2 * y + y0.toNat + s.toNat ≤ t ↔ y + (nextS y0 s (t % 2 == 1)).toNat ≤ t / 2 := by
  rcases Nat.mod_two_eq_zero_or_one t with h | h <;> cases y0 <;> cases s <;>
    simp [nextS, h] <;> (clear * - y t h; omega)

end Lvm.WK

end ScopeLvmWireKernel

section ScopeLvmWhirProb
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Prob.lean` (formal rev 40f877dc) as `LvmWhirProb` for lvm (WP-7).
/-
  LeanVM.Protocol.Whir.Sound.Prob

  Expectations over the challenges of a group (`VerifierProgram.retExp`): their algebra (sequencing,
  monotonicity, sums, constants, independence of the commitments), the uniform tuple drawn by
  `sampleN`, and the query positions drawn by `sampleQueries`: disjoint bit chunks of uniform
  192-bit samples, i.i.d. uniform on the domain.
-/

/-!
# Expectations over a group of challenges

`LeanVM.Protocol.Compile.VerifierProgram.retExp g h₀ l p` is the expectation, over the challenges
`p` draws
before its first prover move, of `g` at the return. The joint bounds of `Spec.ofNoMove` are
expectations of indicators. This module computes them for the move-free fragments of the WHIR
verifier (`LeanVM.Protocol.Verifier.verifyWhir`, transcribing `verify_whir` at leanVM
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`):

* algebra: `retExp_bind` (sequencing is iterated expectation), `retExp_mono`, `retExp_add_le`,
  `retExp_const_mul`, `retExp_le_const`, and `retExp_commits` (a function of the commitments of the
  history is constant along a group: samples and openings commit nothing);
* `retExp_sampleN`: `sampleN n` draws a uniform vector of `E^n`;
* `retExp_sampleQueries_le`: the positions of `sampleQueries depth t` all land in a set `S` with
  probability at most `(|S ∩ [0, 2^depth)| / 2^depth)^t`. Each sample is a uniform `E`, read as a
  uniform 192-bit integer (`eToNat`, a bijection `E ≃ [0, 2^192)`), whose `⌊192/depth⌋` chunks of
  `depth` bits are independent and uniform (`card_chunks`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram Finset

section

variable {α β : Type}

/-! ## Algebra of expectations -/

/-- The expectation after a longer local history is the one after the longer base history. -/
theorem retExp_shift (g : α → List Ev → ENNReal) :
    ∀ (r : VerifierProgram α) (h₀ l m : List Ev), retExp g h₀ (l ++ m) r = retExp g (h₀ ++ l) m r
  | .ret a, h₀, l, m => by simp [retExp]
  | .fail, h₀, l, m => by simp [retExp]
  | .read k, h₀, l, m => by simp [retExp]
  | .grind b k, h₀, l, m => by simp [retExp]
  | .commit ht w k, h₀, l, m => by simp [retExp]
  | .sample k, h₀, l, m => by
    simp only [retExp, List.append_assoc]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ retExp_shift g (k c) h₀ l _
  | .query i ps k, h₀, l, m => by
    simp only [retExp, List.append_assoc]
    split <;> rename_i h
    · exact retExp_shift g _ h₀ l _
    · rfl

/-- **Sequencing** is iterated expectation. -/
theorem retExp_bind (g : β → List Ev → ENNReal) (f : α → VerifierProgram β) :
    ∀ (q : VerifierProgram α) (h₀ l : List Ev),
      retExp g h₀ l (q.bind f) = retExp (fun a h ↦ retExp g h [] (f a)) h₀ l q
  | .ret a, h₀, l => by
    simp only [VerifierProgram.bind, retExp]
    rw [← retExp_shift, List.append_nil]
  | .fail, h₀, l => by simp [VerifierProgram.bind, retExp]
  | .read k, h₀, l => by simp [VerifierProgram.bind, retExp]
  | .grind b k, h₀, l => by simp [VerifierProgram.bind, retExp]
  | .commit ht w k, h₀, l => by simp [VerifierProgram.bind, retExp]
  | .sample k, h₀, l => by
    simp only [VerifierProgram.bind, retExp]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ retExp_bind g f (k c) h₀ _
  | .query i ps k, h₀, l => by
    simp only [VerifierProgram.bind, retExp]
    split
    · exact retExp_bind g f _ h₀ _
    · rfl

/-- The commitments of a history extended by samples and openings. -/
theorem commits_append_sample (h : List Ev) (c : E) : commits (h ++ [Ev.sample c]) = commits h := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]

theorem commits_append_query (h : List Ev) (rows : List (List K)) :
    commits (h ++ [Ev.query rows]) = commits h := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]

/-- A function of the answers to an opening is evaluated at the answer of the base history. -/
theorem retExp_queryP (g : List (List K) → List Ev → ENNReal) (h₀ l : List Ev) (i : ℕ)
    (ps : List ℕ) :
    retExp g h₀ l (queryOpenings i ps) = match answer (h₀ ++ l) i ps with
      | some rows => g rows (h₀ ++ l ++ [Ev.query rows])
      | none => 0 := by
  simp only [queryOpenings, retExp]
  split <;> rename_i h <;> simp [h, List.append_assoc]

/-- One challenge: the average over `E`. -/
theorem retExp_sampleE (g : E → List Ev → ENNReal) (h₀ l : List Ev) :
    retExp g h₀ l sampleChallenge =
      (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, g c (h₀ ++ l ++ [Ev.sample c]) := by
  simp [sampleChallenge, retExp, List.append_assoc]

/-! ## Uniform tuples -/

/-- **`sampleN n` draws a uniform tuple**, for a function that ignores the history. -/
theorem retExp_sampleN (G : List E → ENNReal) :
    ∀ (n : ℕ) (h₀ l : List Ev), retExp (fun v _ ↦ G v) h₀ l (sampleChallenges n) =
      (Fintype.card E : ENNReal)⁻¹ ^ n * ∑ f : Fin n → E, G (List.ofFn f)
  | 0, h₀, l => by
    simp only [sampleChallenges, retExp, pow_zero, one_mul]
    rw [Fintype.sum_unique]
    simp
  | n + 1, h₀, l => by
    rw [sampleChallenges, show (do let x ← sampleChallenge; let xs ← sampleChallenges n; return x :: xs : VerifierProgram (List E)) =
      sampleChallenge.bind fun x ↦ (sampleChallenges n).bind fun xs ↦ ret (x :: xs) from rfl, retExp_bind,
      retExp_sampleE]
    have hin : ∀ c h, retExp (fun v _ ↦ G v) h [] ((sampleChallenges n).bind fun xs ↦ ret (c :: xs)) =
        (Fintype.card E : ENNReal)⁻¹ ^ n * ∑ f : Fin n → E, G (c :: List.ofFn f) := by
      intro c h
      rw [retExp_bind]
      have : (fun a (h' : List Ev) ↦ retExp (fun v _ ↦ G v) h' [] (ret (c :: a))) =
          fun a _ ↦ G (c :: a) := by
        funext a h'; simp [retExp]
      rw [this]
      exact retExp_sampleN (fun v ↦ G (c :: v)) n h []
    simp only [hin]
    rw [pow_succ, ← Finset.mul_sum, ← mul_assoc, mul_comm ((Fintype.card E : ENNReal)⁻¹ ^ n)]
    congr 1
    rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ : Fin (n + 1) ↦ E).sum_comp]
    exact Fintype.sum_congr _ _ fun cf ↦ by simp [Fin.consEquiv, List.ofFn_succ]

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirProb

section ScopeLvmFrontCommitDoom
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/CommitDoom.lean` (formal rev 40f877dc) as `LvmFrontCommitDoom` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.CommitDoom

  The doom the stack's commitment creates: no stack the committed word binds satisfies the
  leanISA instance's relation. Its definition on histories, and the specification of the
  program's first two phases (the announced sizes and the stack's root) that creates it.
-/

/-!
# The commitment's doom

Steps 1 and 2 of the verifier program (`readAnnouncedSizes`, `commitStack`; `verify_execution`,
`crates/verifier/src/lib.rs:219-237` at leanVM `40f877dc`) read
the announced sizes and the stack's root. Before the root, nothing is at stake: the doom is
false, so no group of challenges is charged. The root creates the doom `CommitDoom`: for the sizes
`s` the layout was built from, no candidate of the committed word `W₀` (`Candidates`, at the
Johnson threshold `A μ R`, a parameter) satisfies `M3Holds` of the leanISA instance at `s` for the
public input `input`.

* `firstWord h`: the word of the first commitment of a history, the stack's (commitment `0`).
* `CommitDoom prog input A (layout, ρ) h`: the doom after the root, for the value
  `(layout, ρ)` `readAnnouncedSizes` returned.
* `readSizesSpec`, `commitStackSpec`: the specifications of the two steps, from no doom; the
  second ends in `CommitDoom`. They compose with `Spec.bind` as the program does:
  `readSizesSpec.bind fun a ↦ (commitStackSpec a).bind fun _ ↦ …`.

The doom quantifies over the candidates; it says nothing about which candidate the prover had
in mind. Its negation, at the end of a run, is the knowledge statement: some candidate satisfies
the relation, and it is the extractor's output.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

section

/-- The word of the first commitment of a history. -/
def firstWord (h : List Ev) : Option Word := (commits h).head?.map (·.2.2)

-- lvm (WP-2) cut: `CommitDoom` and `CommitDoom.append` (the doom over the leanISA instance
-- `leanIsaInstance prog s` and `verifierLayout`, a leanISA seam) and `readSizesSpec` (over the
-- leanISA verifier's `readAnnouncedSizes`). The generic form of the doom is `HDoom cands
-- (Seam.commit I) input` (`LvmFrontBusSpec`); `commitStackSpec` is stated for any postcondition.

variable {εmax T : ENNReal}

end
end LeanVM.Protocol.EndToEnd.Front

end ScopeLvmFrontCommitDoom

section ScopeLvm6VS1Drv
-- New for lvm6 (VS1): the driver's draws without the 192-bit answer number where the schedule ignores it, the proof
-- of work on the answer's lane 2, and the cap index by shifts (`VS6H = VS6`).

/-!
# VS1: the driver's draws and cap comparisons

`PN`'s `draw chk upd` builds `N = answerBits a` (two GMP products and sums) for every draw and tests `chk N`. For the
schedule's `D` and `B` draws `chk = tt` and `upd = keepPs` ignore `N` (`drawTT`); for its ground groups `G g` the
check `pw g N` (`N < 2 ^ (192 - g)`, a GMP power) is the answer's lane 2 shifted right by `64 - g` (`pwA`, for
`g ≤ 64`). `capHit` computes `2 ^ ht`, `2 ^ (ht - lv)` and `2 ^ lv` per opened position; `capHitH` and `openNH` shift.

* `drawTT` (`drawTT_eq`), `pwA` (`pwA_eq`), `drawG` (`drawG_eq`);
* `capHitH` (`capHitH_eq`), `openNH` (`openNH_eq`), `PNH` (`PNH_eq : PNH π L = PN π L`);
* `itemH`, `walkH` (`walkH_eq`: the schedule's walk at `PN`); **`VS6H`**, **`VS6H_eq : VS6H = VS6`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast

/-! ## The walk -/

/-- **The header check at the magic `m`**. -/
def hdrOkWithM (m : List UInt8) (leafS : Digest → Nat → Digest) (nodeS : Digest → Digest → Digest) (nStar : Nat)
    (vk c : Digest) (x : ByteArray) : Bool :=
  (List.range 8).all (fun i => x.get! i == m.getD i 0) && decide (Lvm.digestAt x 88 = vk) &&
    (Lvm.u64At x 8 == 0 || Lvm.u64At x 8 == 1) && Lvm.u64At x 16 == nStar &&
    (Lvm.u64At x 8 != 0 || decide (Lvm.digestAt x 56 = Lvm.zeroDigest)) &&
    decide (c = stmtWith leafS nodeS x)

theorem get7_extract (π : ByteArray) (n : Nat) (hn : 8 ≤ n) (hs : n ≤ π.size) :
    (π.extract 0 n).get! 7 = π.data.getD 7 0 := by
  have h7 : 7 < π.data.size := by rw [ByteArray.size] at hs; omega
  have e : (π.extract 0 n).get! 7 = (π.extract 0 n).data[7]! := rfl
  rw [e, ByteArray.data_extract]
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_extract, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem h7]
  rfl

theorem hdrOkWithM_ver (m : List UInt8) (leafS : Digest → Nat → Digest) (nodeS : Digest → Digest → Digest)
    (nStar : Nat) (vk c : Digest) (π : ByteArray) (n : Nat) (hn : 8 ≤ n) (hs : n ≤ π.size)
    (hv : π.data.getD 7 0 ≠ m.getD 7 0) :
    hdrOkWithM m leafS nodeS nStar vk c (π.extract 0 n) = false := by
  have h : ((List.range 8).all fun i => (π.extract 0 n).get! i == m.getD i 0) = false := by
    rw [List.all_eq_false]
    exact ⟨7, by simp, by rw [get7_extract π n hn hs]; simpa using hv⟩
  simp only [hdrOkWithM, h, Bool.false_and]

end Lvm6.V

end ScopeLvm6VS1Drv

section ScopeLvm6WhirGround
-- New for lvm6 (WP W1). The challenge field and its group rule as a parameter (`ChalIface`): a
-- group `G(g), D(k)` is a program `grp g k` returning `k + 1` values, specified by its count
-- `grpE` (`2^-g · |bad values| / |F|^(k+1)`); a bind `B` is `sep`. The deployed instance is F1's
-- `grp6`/`doomGrp6`/`doomSep6` (`Lvm6WhirE2`). `PwIface` and `card_pw_tuple`/`pwCount_le` are the
-- answer counts behind it (season 1's grind fact). `NoMv` is season 1's `NoMoves`
-- (`LvmWhirGroupEscape`, which v6 drops) under a new name.

/-!
# Groups of challenges (BLUEPRINT §1 "Field", §4; FORMAT6 §4; W1)

* `PwIface F`: answers `c : E` with values `dec c ∈ F`, the proof of work `pw g c`, `m` answers per
  value (`|E| = m |F|`) and the grind fact `card_pw`. `card_pw_tuple`, `pwCount_le`: the answer tuples
  with values in `S` that pass the work have measure at most `2^-g · |S| / |F|^(k+1)`.
* `grpE F g k P`: **a group's escape** for bad values `P ⊆ F^(k+1)`: `2^-g · |P| / |F|^(k+1)`.
* `ChalIface F`: **the challenge field and its group rule**: reads `rd`, the group `grp g k`, the bind
  `sep`, with `grpSpec` (from an invariant of the commitments to good values, escape `e` whenever the
  bad values count at most `e`, lead `0`) and `sepSpec` (the bind keeps an invariant).
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
open scoped ENNReal

section

variable {α β : Type}

/-! ## Move-free programs (season 1's `NoMoves`) -/

/-- Every node of the program is a sample, an opening, a return or a rejection. -/
inductive NoMv : VerifierProgram α → Prop where
  | ret (a : α) : NoMv (VerifierProgram.ret a)
  | fail : NoMv VerifierProgram.fail
  | sample {k : E → VerifierProgram α} : (∀ c, NoMv (k c)) → NoMv (VerifierProgram.sample k)
  | query {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α} :
      (∀ rows, NoMv (k rows)) → NoMv (VerifierProgram.query i ps k)

theorem NoMv.after {p q : VerifierProgram α} (hp : NoMv p) :
    ∀ {l : List Ev}, p.after l = some q → NoMv q := by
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

theorem NoMv.not_isMove {q : VerifierProgram α} (hq : NoMv q) : ¬ q.IsMove := by
  cases hq <;> simp [VerifierProgram.IsMove]

/-- The hypothesis of `Spec.ofNoMove`. -/
theorem NoMv.noMove {p : VerifierProgram α} (hp : NoMv p) :
    ∀ {h₀ l : List Ev} {q : VerifierProgram α}, p.Reach h₀ l → p.after l = some q → ¬ q.IsMove :=
  fun _ ha ↦ (hp.after ha).not_isMove

theorem noMv_queryP (i : ℕ) (ps : List ℕ) : NoMv (queryOpenings i ps) :=
  NoMv.query fun rows ↦ NoMv.ret rows

/-- A read leaves the commitments. -/
theorem commits_append_read (h : List Ev) (x : E) : commits (h ++ [Ev.read x]) = commits h := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]

end

/-! ## Proof of work on answers -/

/-- **Answers with a proof of work** (the facts behind a group's count): values of answers, the
proof of work, and the grind fact. -/
structure PwIface (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  /-- The challenge value of an answer (deployed: lanes 0–1, `e2OfE`). -/
  dec : E → F
  /-- The proof of work of `g` bits on an answer (deployed: `powOK g`, lane 2). -/
  pw : ℕ → E → Prop
  pwDec : ∀ g c, Decidable (pw g c)
  /-- The answers per value. -/
  m : ℕ
  card_E : Fintype.card E = m * Fintype.card F
  fiber : ∀ y : F, (univ.filter fun c : E ↦ dec c = y).card = m
  /-- The largest grind the fact covers. -/
  gmax : ℕ
  /-- **The grind fact**: at most `2^-g · m · |P|` answers pass `g` bits with a value in `P`. -/
  card_pw : ∀ g ≤ gmax, ∀ P : Finset F,
    (@Finset.card E (@Finset.filter E (fun c ↦ pw g c ∧ dec c ∈ P)
      (fun c ↦ @instDecidableAnd _ _ (pwDec g c) inferInstance) univ) : ℝ≥0∞) ≤
      (2 : ℝ≥0∞)⁻¹ ^ g * (m * P.card)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (P : PwIface F)

instance PwIface.decPw (g : ℕ) : DecidablePred (P.pw g) := P.pwDec g

/-- **Answer tuples with values in `S`** that pass the proof of work: at most `2^-g m^(k+1) |S|`. -/
theorem card_pw_tuple {g : ℕ} (hg : g ≤ P.gmax) (k : ℕ) (S : Finset (Fin (k + 1) → F)) :
    ((univ.filter fun f : Fin (k + 1) → E ↦ P.pw g (f 0) ∧ (fun i ↦ P.dec (f i)) ∈ S).card :
      ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) * S.card := by
  classical
  let s : (Fin (k + 1) → F) → Fin (k + 1) → Finset E := fun u i ↦
    if i = 0 then univ.filter fun c ↦ P.pw g c ∧ P.dec c ∈ ({u 0} : Finset F)
    else univ.filter fun c ↦ P.dec c = u i
  have hsub : (univ.filter fun f : Fin (k + 1) → E ↦ P.pw g (f 0) ∧ (fun i ↦ P.dec (f i)) ∈ S) ⊆
      S.biUnion fun u ↦ Fintype.piFinset (s u) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_biUnion]
    refine ⟨_, hf.2.2, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    by_cases hi : i = 0
    · subst hi
      simp [s, hf.2.1]
    · simp [s, hi]
  have hcard : ∀ u, ((Fintype.piFinset (s u)).card : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) := by
    intro u
    rw [Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_succ]
    have h0 : ((s u 0).card : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ g * (P.m * 1) := by
      have := P.card_pw g hg {u 0}
      simpa [s] using this
    have hs : ∀ i : Fin k, ((s u i.succ).card : ℝ≥0∞) = P.m := by
      intro i
      simp only [s, Fin.succ_ne_zero, ↓reduceIte]
      exact_mod_cast P.fiber (u i.succ)
    simp only [hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one] at h0 ⊢
    calc ((s u 0).card : ℝ≥0∞) * (P.m : ℝ≥0∞) ^ k ≤ (2 : ℝ≥0∞)⁻¹ ^ g * P.m * (P.m : ℝ≥0∞) ^ k := by
          gcongr
      _ = (2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) := by ring
  calc ((univ.filter fun f : Fin (k + 1) → E ↦ P.pw g (f 0) ∧ (fun i ↦ P.dec (f i)) ∈ S).card : ℝ≥0∞)
      ≤ ((S.biUnion fun u ↦ Fintype.piFinset (s u)).card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ u ∈ S, ((Fintype.piFinset (s u)).card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S, (2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) := Finset.sum_le_sum fun u _ ↦ hcard u
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

open Classical in
/-- **The measure of the passing answer tuples** with values in `S`: `2^-g · |S| / |F|^(k+1)`. -/
theorem pwCount_le {g : ℕ} (hg : g ≤ P.gmax) (k : ℕ) (S : Finset (Fin (k + 1) → F)) :
    (Fintype.card E : ℝ≥0∞)⁻¹ ^ (k + 1) *
        ((univ.filter fun f : Fin (k + 1) → E ↦ P.pw g (f 0) ∧ (fun i ↦ P.dec (f i)) ∈ S).card :
          ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ g * S.card / (Fintype.card F : ℝ≥0∞) ^ (k + 1) := by
  have hF : (Fintype.card F : ℝ≥0∞) ≠ 0 := by simp
  have hm : (P.m : ℝ≥0∞) ≠ 0 := by
    intro h
    have := P.card_E
    have hE : 0 < Fintype.card E := Fintype.card_pos
    rw [Nat.cast_eq_zero.mp h, zero_mul] at this
    omega
  calc _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ (k + 1) * ((2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) *
          S.card) := by
        gcongr; exact card_pw_tuple P hg k S
    _ = (2 : ℝ≥0∞)⁻¹ ^ g * S.card / (Fintype.card F : ℝ≥0∞) ^ (k + 1) := by
        rw [P.card_E, Nat.cast_mul, ENNReal.mul_inv (Or.inl hm) (Or.inr hF), mul_pow,
          div_eq_mul_inv, ENNReal.inv_pow]
        have hmk : ((P.m : ℝ≥0∞)⁻¹) ^ (k + 1) * (P.m : ℝ≥0∞) ^ (k + 1) = 1 := by
          rw [← mul_pow, ENNReal.inv_mul_cancel hm (by simp), one_pow]
        calc (P.m : ℝ≥0∞)⁻¹ ^ (k + 1) * (Fintype.card F : ℝ≥0∞)⁻¹ ^ (k + 1) *
              ((2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) * S.card)
            = ((P.m : ℝ≥0∞)⁻¹ ^ (k + 1) * (P.m : ℝ≥0∞) ^ (k + 1)) *
                ((2 : ℝ≥0∞)⁻¹ ^ g * S.card * (Fintype.card F : ℝ≥0∞)⁻¹ ^ (k + 1)) := by ring
          _ = _ := by rw [hmk, one_mul]

/-! ## The challenge field and its group rule -/

open Classical in
/-- **A group's escape** for the bad values `P ⊆ F^(k+1)`: `2^-g · |P| / |F|^(k+1)`. -/
noncomputable def grpE (F : Type) [Fintype F] (g k : ℕ) (P : (Fin (k + 1) → F) → Prop) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ g * ((univ.filter P).card : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ (k + 1)

/-- The values of a group's list, as a tuple. -/
def gv {F : Type} [Zero F] {k : ℕ} (v : List F) : Fin k → F := fun i ↦ v.getD i 0

/-- **The challenge field and its group rule** (the first half of `OpeningIface`). -/
structure ChalIface (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  /-- The value of a read scalar. -/
  rd : E → F
  /-- The group `G(g), D(k)`: its `k + 1` values. -/
  grp : ℕ → ℕ → VerifierProgram (List F)
  /-- The bind `B`. -/
  sep : VerifierProgram Unit
  /-- The largest grind the rule covers. -/
  gmax : ℕ
  /-- **The group rule**: from an invariant of the commitments, the values are good, escape `e`. -/
  grpSpec : ∀ (g k : ℕ), g ≤ gmax → ∀ (Inv : List (ℕ × ℕ × Word) → Prop)
    (Good : (Fin (k + 1) → F) → List (ℕ × ℕ × Word) → Prop) (e : ℝ≥0∞), e < 1 →
    (∀ cs, Inv cs → grpE F g k (fun u ↦ ¬ Good u cs) ≤ e) →
    Spec (grp g k) (fun h ↦ Inv (commits h)) (fun v h ↦ Good (gv v) (commits h)) e 0 0
  /-- **The bind rule**: an invariant of the commitments survives. -/
  sepSpec : ∀ (Inv : List (ℕ × ℕ × Word) → Prop) (εmax T : ℝ≥0∞),
    Spec sep (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h)) εmax T T

end Lvm6.Whir

end ScopeLvm6WhirGround
