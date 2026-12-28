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

open LeanVM.Parameters LeanVM.Protocol.Verifier Finset Polynomial

section

/-! ## The kernel check (`LvmKeccakRmfeLit`), at the verifier's tables -/

theorem rmfeOk_at {a b i : ℕ} (ha : a < 16) (hb : b < 16) (hi : i < 16) :
    parityL (rmfeProject.getD i 0)
      (mulGF2 (bitsFrom (rmfeEmbed.getD a 0) 24) (bitsFrom (rmfeEmbed.getD b 0) 24)) =
        (i == a && a == b) := by
  rw [rmfeEmbed_eq, rmfeProject_eq]
  exact rmfeOk_lit_at ha hb hi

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

open LeanVM.Parameters LeanVM.Protocol.Verifier Finset Polynomial

section

/-! ## Claims -/

/-- States by segment, step and position. -/
abbrev States : Type := ℕ → ℕ → ℕ → Bool

/-- The state of the index `z` (pack `z mod 2^P`, segment `z / 2^P`) and instance `i`. -/
def stAt (st : States) (P z i : ℕ) : ℕ → Bool := st (z / 2 ^ P) (i + 16 * (z % 2 ^ P))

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

open LeanVM.Parameters LeanVM.Protocol.Verifier Finset Polynomial

section

variable (T : States) (P : ℕ) (s : E) (w : List E)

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

theorem noMoves_sampleN : ∀ n, NoMoves (sampleChallenges n)
  | 0 => NoMoves.ret []
  | n + 1 => noMoves_sampleE.bind fun _ ↦ (noMoves_sampleN n).bind fun _ ↦ NoMoves.ret _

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
open LeanVM.Protocol.EndToEnd.Front Finset Polynomial
open scoped ENNReal

section

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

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

/-! ## The statements -/

/-- Lane `l` of a state as a word. -/
def laneWord (a : KeccakState) (l : ℕ) : K := K.ofLane (Keccak.lane a l)

/-- **The committed middle state is twelve rounds of the input**, at every step. -/
def RegionValid (col : ℕ → K) : Prop :=
  ∀ x < 2 ^ h, inState h col 1 x = roundsFrom 0 12 (inState h col 0 x)

theorem lane_inState (col : ℕ → K) (m x : ℕ) {l : ℕ} (hl : l < 25) :
    Keccak.lane (inState h col m x) l = K.lane (col (x + 2 ^ h * (25 * m + l))) := by
  rw [lane_eq _ hl, inState, Vector.getElem_ofFn]

open LeanVM.Protocol.Compile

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

/-- The tape's shape, `24 × 1`. -/
def tape : Shape := ⟨24, 1⟩

/-- The shapes the generic statements cover. -/
def Ok (sh : Shape) : Prop := (sh.segments = 1 ∨ sh.segments = 2) ∧ sh.depth * sh.segments = 24

/-- The segment of a claim's top coordinate `m`. -/
def seg (sh : Shape) (m : ℕ) : ℕ := if sh.segments = 1 then 0 else m

/-- The step of the pair `(m, x)`: `x`, plus `2^(P+4)·m` with one segment. -/
def step (sh : Shape) (P m x : ℕ) : ℕ := if sh.segments = 1 then x + 2 ^ (P + 4) * m else x

/-- The log of the number of steps for claims with `P + 1` point coordinates. -/
def logSteps (sh : Shape) (P : ℕ) : ℕ := if sh.segments = 1 then P + 5 else P + 4

theorem tape_ok : tape.Ok := ⟨Or.inl rfl, rfl⟩

theorem tape_logSteps (P : ℕ) : tape.logSteps P = P + 5 := rfl

theorem seg_lt {sh : Shape} (hsh : sh.Ok) {m : ℕ} (hm : m < 2) : sh.seg m < sh.segments := by
  unfold seg; rcases hsh.1 with h | h <;> simp [h] <;> (clear * - hm; omega)

end Shape

/-! ### A layer at a shape -/

/-- The round constant of the pair's segment at layer `step`: round
`depth·(seg m + 1) - step - 1`. -/
def layerRCS (sh : Shape) (step m : ℕ) : UInt64 :=
  keccakRC.getD (sh.depth * (sh.seg m + 1) - step - 1) 0

/-- The states after the layer's round, at the shape `sh`. -/
def afterRoundS (sh : Shape) (T : States) (step : ℕ) : States :=
  fun m x j ↦ roundB (layerRCS sh step m) (T m x) j

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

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

section Program

variable (μ ℓ₀ per c₀ n₀ g : ℕ) (dir : Bool) (w : List E → E) (i : ℕ) (level next : Whir.Level)
  (rest : List Whir.Level)

end Program

section Doom

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P P' : LevelCode) (ℓ ℓ' pre : ℕ)

end Doom

section Lemmas

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {ℓ ℓ' pre : ℕ}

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

variable {μ ℓ₀ per c₀ n₀ g : ℕ} {dir : Bool} {w : List E → E} {i : ℕ} {P P' : LevelCode}
  {level next : Whir.Level} {rest : List Whir.Level} {pre : ℕ} {εmax : ENNReal}

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirLevelMidSpec
end BroadPackedBundle0124Part1
