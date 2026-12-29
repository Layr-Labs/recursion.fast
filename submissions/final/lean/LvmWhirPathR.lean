import PackedBundle0124Part1
import PackedBundle0102
import LvmCpAmbientStacking
import LvmFieldE2
import LvmFrontMech
import LvmWhirWeights
import Lvm6LeafBlock
import PackedBundle0002
import LvmLog
import RecursionFast.Library.Fast
import LvmNovelBasis
import PackedBundle0059
import LvmRS
import LvmXLayout

section BroadPackedBundle0125

section ScopeLvmE2Grind
-- New for lvm2 roll 7 (WP E2-S, phase G0). In-challenge grinding on an `E2` group (ARCH-7 §2.2,
-- PI-GRIND's `powOK` in lane 2) and the per-group soundness table at the frozen `max_group`.

/-!
# Grinding twins for the `E2` front

Every challenge is still one uniform `E` answer (24 bytes, three `K` lanes). An `E2` group reads
its challenge from lanes 0–1 (`e2OfE`) and accepts only if PI-GRIND's `powOK g c`
(`eToNat c < 2^(192 − g)`), which for `g ≤ 64` is "lane 2 `< 2^(64 − g)`" (`powOK_iff_lane2`).

* **`card_powOK_prod`** (the product-set lemma): for any set `P` of `E2` challenges,
  `#{c : E | powOK g c ∧ e2OfE c ∈ P} = |P| · 2^(64 − g)`: the accepted bad answers form the
  product set `P × [0, 2^(64−g))` under `E ≃ E2 × K` (`eSplit`).
* `avgE_powOK_prod`: the same as a probability, `2^-g · |P| / 2^128`.
* **`sz_escape_grind`**: the grinding twin of `sz_escape`: a nonzero `E2` polynomial of degree
  `≤ d` vanishes at an accepted challenge with probability `≤ 2^-g · d / 2^128`.

**The per-group table** (`grpEps L₀ c g = L₀ · c / 2^(128 + g)`, `L₀` the doom's candidate count,
`epsS = 7·2^-131` the frozen `max_group` of `kcertSJ`, `= Lvm.ASM.εS`):
* `table_arch7`: ARCH-7's `g = 1, 2, 3, 7` for `c = 1, 2, 3, 46` give `≤ 2^-129` at `L₀ = 1`;
* `table_min`: NOTE-FIELD's minimum `g = 1, 2, 2, 6` gives `≤ epsS` at `L₀ = 1` (not `≤ 2^-129` for
  `c = 3, 46`);
* **`table_cand_fails`**: at the certificate's current `L₀ = 98·304 = 29,792` (`candPairsJ_ncard_le`,
  `LkSJ`) none of ARCH-7's rows is `≤ epsS`;
* `table_cand_least`: there the least `g` with `≤ epsS` is `16, 17, 17, 21`.
-/

set_option autoImplicit false

namespace LeanVM.Parameters

open Finset LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

/-! ## The `E2` challenge inside an `E` answer -/

/-- **The `E2` challenge** of an answer: lanes 0 and 1. -/
def e2OfE (c : E) : E2 := ⟨c.limb 0, c.limb 1⟩

/-- `E ≃ E2 × K`: lanes 0–1 and lane 2. -/
def eSplit : E ≃ E2 × K where
  toFun c := (e2OfE c, c.limb 2)
  invFun p := E.ofLimbs p.1.re p.1.im p.2
  left_inv c := E.ext fun i ↦ by fin_cases i <;> simp [e2OfE]
  right_inv p := by
    obtain ⟨⟨a, b⟩, c⟩ := p
    simp [e2OfE]

theorem kToNat_lt (a : K) : kToNat a < 2 ^ 64 := a.toBitVec.isLt

/-- For `g ≤ 64`, `powOK g c` is "lane 2 `< 2^(64 − g)`". -/
theorem powOK_iff_lane2 {g : ℕ} (hg : g ≤ 64) (c : E) :
    powOK g c ↔ kToNat (c.limb 2) < 2 ^ (64 - g) := by
  have hlow : kToNat (c.limb 0) + 2 ^ 64 * kToNat (c.limb 1) < 2 ^ 128 := by
    have h0 := kToNat_lt (c.limb 0)
    have h1 := kToNat_lt (c.limb 1)
    have : 2 ^ 64 * kToNat (c.limb 1) ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by (clear * - c g h1; omega))
    (clear * - c g h0 h1; omega)
  have hsplit : 2 ^ (192 - g) = 2 ^ 128 * 2 ^ (64 - g) := by
    rw [← pow_add]
    congr 1
    (clear * - g hg c; omega)
  rw [powOK, eToNat, hsplit]
  set L := kToNat (c.limb 0) + 2 ^ 64 * kToNat (c.limb 1)
  set h := kToNat (c.limb 2)
  constructor
  · intro hl
    by_contra hh
    have : 2 ^ 128 * 2 ^ (64 - g) ≤ 2 ^ 128 * h := Nat.mul_le_mul_left _ (not_lt.mp hh)
    (clear * - g c hlow hl hh; omega)
  · intro hh
    have : 2 ^ 128 * (h + 1) ≤ 2 ^ 128 * 2 ^ (64 - g) := Nat.mul_le_mul_left _ hh
    rw [Nat.mul_succ] at this
    (clear * - L h g c hlow hh; omega)

/-- `2^k` words of `K` lie below `2^k`. -/
theorem card_kToNat_lt {k : ℕ} (hk : k ≤ 64) :
    (univ.filter fun a : K ↦ kToNat a < 2 ^ k).card = 2 ^ k := by
  have h1 : (univ.filter fun a : K ↦ kToNat a < 2 ^ k).card =
      (univ.filter fun x : Fin (2 ^ 64) ↦ (x : ℕ) < 2 ^ k).card := by
    rw [← Finset.card_map BF64.equivFin.toEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [h1, Fin.card_filter_val_lt]
  exact min_eq_right (Nat.pow_le_pow_right (by norm_num) hk)

/-- **The product-set lemma**: the accepted answers whose `E2` challenge lies in `P` are
`|P| · 2^(64 − g)`. -/
theorem card_powOK_prod {g : ℕ} (hg : g ≤ 64) (P : E2 → Prop) [DecidablePred P] :
    (univ.filter fun c : E ↦ powOK g c ∧ P (e2OfE c)).card =
      (univ.filter P).card * 2 ^ (64 - g) := by
  rw [← card_kToNat_lt (k := 64 - g) (by (clear * - g hg; omega)), ← Finset.card_product, ← Finset.card_map eSplit.toEmbedding]
  congr 1
  ext ⟨y, a⟩
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  rw [powOK_iff_lane2 hg]
  simp only [eSplit, Equiv.coe_fn_symm_mk]
  have h0 : (E.ofLimbs y.re y.im a).limb 2 = a := by simp
  have h1 : e2OfE (E.ofLimbs y.re y.im a) = y := by
    simp only [e2OfE, limb_ofLimbs]
    rfl
  rw [h0, h1, and_comm]

/-- **The product-set lemma as a probability**: `2^-g · |P| / 2^128`. -/
theorem avgE_powOK_prod {g : ℕ} (hg : g ≤ 64) (P : E2 → Prop) [DecidablePred P] :
    avgE (fun c ↦ indE (powOK g c ∧ P (e2OfE c))) =
      (2 : ℝ≥0∞)⁻¹ ^ g * ((univ.filter P).card * ((2 : ℝ≥0∞) ^ 128)⁻¹) := by
  have h : (2 : ℝ≥0∞) ^ 192 = 2 ^ g * 2 ^ 128 * 2 ^ (64 - g) := by
    rw [← pow_add, ← pow_add]
    congr 1
    (clear * - g hg; omega)
  rw [← card_filter_eq_avgE, card_powOK_prod hg, card_E, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, h, ENNReal.mul_inv (by simp) (by simp), ENNReal.mul_inv (by simp) (by simp),
    ENNReal.inv_pow]
  have h2 : ((2 : ℝ≥0∞) ^ (64 - g))⁻¹ * 2 ^ (64 - g) = 1 :=
    ENNReal.inv_mul_cancel (by simp) (by simp)
  calc (2 : ℝ≥0∞)⁻¹ ^ g * (2 ^ 128)⁻¹ * (2 ^ (64 - g))⁻¹ * ((univ.filter P).card * 2 ^ (64 - g))
      = (2 : ℝ≥0∞)⁻¹ ^ g * (2 ^ 128)⁻¹ * (univ.filter P).card *
          ((2 ^ (64 - g))⁻¹ * 2 ^ (64 - g)) := by ring
    _ = _ := by rw [h2]; ring

open Polynomial in
/-- **The grinding twin of `sz_escape`**: a nonzero `E2` polynomial of degree `≤ d` vanishes at
an accepted challenge with probability at most `2^-g · d / 2^128`. This is the joint probability
(accepted and bad) over all of `E`, the quantity a group's escape charges; it is not conditional on
acceptance. -/
theorem sz_escape_grind {g : ℕ} (hg : g ≤ 64) {p : E2[X]} (hp : p ≠ 0) {d : ℕ}
    (hd : p.natDegree ≤ d) :
    avgE (fun c ↦ indE (powOK g c ∧ p.eval (e2OfE c) = 0)) ≤
      (2 : ℝ≥0∞)⁻¹ ^ g * (d * ((2 : ℝ≥0∞) ^ 128)⁻¹) := by
  classical
  rw [avgE_powOK_prod hg (fun y ↦ p.eval y = 0)]
  gcongr
  have hsub : (univ.filter fun y : E2 ↦ p.eval y = 0) ⊆ p.roots.toFinset := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hy)
  exact_mod_cast ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
    ((card_roots' p).trans hd)

/-! ## The per-group table at the frozen `max_group` -/

/-- A group's per-query bound: `L₀` candidates, numerator `c`, `g` grinding bits, over `|E2|`. -/
def grpEps (L₀ c g : ℕ) : ℚ := L₀ * c / 2 ^ (128 + g)

/-- The frozen `max_group`: `εI = εS = 25·2^-133`. -/
def epsS : ℚ := 25 / 2 ^ 133

/-- With one candidate every ARCH-7 row is `≤ epsS`, and so is NOTE-FIELD's minimum
(`g = 1, 2, 2, 6`), which is not `≤ 2^-129` for `c = 3` and `c = 46`. -/
theorem table_min :
    (grpEps 1 1 1 ≤ epsS ∧ grpEps 1 2 2 ≤ epsS ∧ grpEps 1 3 3 ≤ epsS ∧ grpEps 1 46 7 ≤ epsS) ∧
    (grpEps 1 1 1 ≤ epsS ∧ grpEps 1 2 2 ≤ epsS ∧ grpEps 1 3 2 ≤ epsS ∧ grpEps 1 46 6 ≤ epsS) ∧
    (¬ grpEps 1 3 2 ≤ 1 / 2 ^ 129 ∧ ¬ grpEps 1 46 6 ≤ 1 / 2 ^ 129) := by
  unfold grpEps epsS
  norm_num

/-- A group's bound in the certificate's units: `L₀` candidates times `sz_escape_grind`'s bound. -/
noncomputable def grpEpsE (L₀ c g : ℕ) : ℝ≥0∞ := L₀ * ((2 : ℝ≥0∞)⁻¹ ^ g * (c * ((2 : ℝ≥0∞) ^ 128)⁻¹))

theorem grpEpsE_eq (L₀ c g : ℕ) :
    grpEpsE L₀ c g = ENNReal.ofReal (grpEps L₀ c g) := by
  rw [grpEpsE, grpEps]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, pow_add, div_eq_mul_inv,
    ENNReal.mul_inv (by simp) (by simp), ENNReal.inv_pow, ENNReal.inv_pow]
  ring

/-- `epsS` is `εS = 25·2^-133` in the certificate's units. -/
theorem epsS_eq : (25 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 133 = ENNReal.ofReal epsS := by
  rw [epsS]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]

end LeanVM.Parameters

end ScopeLvmE2Grind

section ScopeLvmWhirLevelFinal
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/LevelFinal.lean` (formal rev 40f877dc) as
-- `LvmWhirLevelFinal` for lvm (WP-7). Changed: the level is lvm's (no proof of work, positions `per` per challenge,
-- the opening of commitment `cidx c₀ n₀ i`, predicates on the opening's view); the glue is `glueLv`; and the doom
-- right after the residual is read is `ResC` — the residual's own doom `FinViol` (it violates the running claim, or
-- its encoding is not in the list of the folded word) — which leanVM's `AfterFold` implies and which the query step
-- needs (`exists_agreeSet_finViol`). `ResC` is the doom of a `Spec.ret` placed after the reads, so that an accepting
-- run that is not doomed there has `Enc(f) ∈ Λ(folded word)` (`LvmWhirDoom`, for the extractor).
/-
  LeanVM.Protocol.Whir.Sound.LevelFinal

  The specification of the final WHIR level: the fold rounds, the residual, the query group with
  `λ`, the tail rounds and the terminal check.
-/

-- ===== merged from `LvmWhirTail` (GOLF module merge: `LvmWhirTail.lean` is now a stub importing `LvmWhirLevelFinal`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Tail.lean` (formal rev 40f877dc) as `LvmWhirTail` for lvm (WP-7).
/-
  LeanVM.Protocol.Whir.Sound.Tail

  The final level's tail rounds and terminal check: the residual `f_final` violates the running
  claim, each tail round keeps it violated except at two challenges, and the terminal check
  rejects a violated claim.
-/

/-!
# The tail rounds

On the final level the prover sends the residual table `f_final` (`2^κ` entries), so no list is
involved: after the query group the verifier holds a claim about `f_final` itself, and the tail
(`LeanVM.Protocol.Verifier.tailRounds`, `crates/verifier/src/whir.rs:237-246` at leanVM
`40f877dc`) is a plain sumcheck on it.

* `tailMsg τ res n`: the residual folded by the tail challenges `τ` so far, as a message on `n`
  lane bits (the remaining variables) and no message bits.
* `TailInv`: the residual has `2^(|τ| + n)` entries, the running weight is multiaffine, the round
  polynomial sums to the target, and the folded residual violates the running claim.
* `tailSpec`: each tail round escapes with probability at most `eTail = 2/|E|`
  (`card_sumcheck_bad_le`), and the rounds return `TailDone`: the fully folded residual,
  `multilinear_eval(f_final, τ)`, times the running weight at `τ` differs from the final target.
* `tailDone_ne`: the terminal check `weight · multilinear_eval(residual, tail) = target` fails under
  `TailDone`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset

section

variable (ℓ₀ : ℕ) (w : List E → E) (s : WhirStateT) (res : List E)

variable {ℓ₀ w s res}

variable (ℓ₀ w s res)

end
end LeanVM.Protocol.Whir.Sound
end
-- ===== end of `LvmWhirTail` =====

/-!
# The final level

`whirLevelsUd μ ℓ₀ per c₀ n₀ g dir w i [level] s` is, definitionally, `finProg`: the fold rounds, the
residual `f_final` (`2^κ` scalars), positions, `λ`, opening, the query intro polynomial, the glue
(`λ^(1+q)` for the consistency claims), with `dir` the direct check of the opened positions
against `Enc(f_final)` (a `require`: doom is kept), the tail rounds and the terminal check
`weight · multilinear_eval(f_final, tail) = target` (leanVM `crates/verifier/src/whir.rs:167-260`
at `40f877dc`, without the proof of work).

Doom: `AfterFold` after the fold rounds (`A(r−1, ℓ)`); after the residual `ResC`: the bookkeeping
(`FinBook`) and `FinViol` of the residual; after the query group `GlueFinC`: `f_final` violates the
glued claim (`escRet_queryFrag_le_finViol`); then the tail invariant (`TailInv`, `tailSpec`) and
the failing terminal check (`tailDone_ne`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset

section

section Program

variable (μ ℓ₀ per c₀ n₀ g : ℕ) (dir : Bool) (w : List E → E) (i : ℕ) (level : Whir.Level)

end Program

section Doom

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P : LevelCode) (ℓ pre : ℕ)

end Doom

section Lemmas

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P : LevelCode} {ℓ pre : ℕ}

end Lemmas

variable {μ ℓ₀ per c₀ n₀ g : ℕ} {dir : Bool} {w : List E → E} {i : ℕ} {P : LevelCode} {level : Whir.Level}
  {pre : ℕ} {εmax : ENNReal}

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirLevelFinal

section ScopeLvm6Format
/-
# The lvm6 wire format: shapes, header, codec and schedule (WP S; `FORMAT6.md` v2.2 §1–§7, §S)

The data every implementation of the lvm6 verifier must agree on byte for byte (`FORMAT6.md`,
normative; **Category B**: transcribed, the Lean is wrong if it deviates from that file):

* the codec (§1): little-endian lanes, `E` scalars `c₀ ‖ c₁` (16 bytes), digests as 32 bytes;
* a parsed **view** of the header, `Hdr` (with `vk`), its bytes `hdrBytes`, the parser `parseHdr`,
  `HdrWF`, the statement `stmtOf` and the statement check `stmtOk` (§2): what `node6` reads. The
  scheme's statement is the header's **bytes** (V1's `Lvm6.V.scheme6V`: `hdr6`, `hdrOkWith`, `enc6`,
  `q06`, `magic6` are V1's and are not restated here);
* the challenge `chal6`, the proof-of-work lane `powLane` and the grind test `powOK6` (§4), tied to
  the scheme's `chalOf` (`e2OfE_chalOf`, `powOK6_iff`); the query positions `posOf` (§5);
* the schedule (§6) as a list of V1's `Item`s (`Lvm6.V.Item`, with `B` and `pos`), generated from a
  `Shape` record by `sched6`; the levels as V1's `Lev`s (`Shape.levs`); `toV sh`, the `VShape` the
  scheme walks. The counts are V1's: `qSOf` (queries, with `q₀` and the seed), `bodyLen`,
  `piLenOf`, the length rule `fsLenOK`. **`sched6_P18`** (in `Lvm6P18Park` since INT11, with `P18`'s other
  counts) proves `sched6 P18` equal to V1's `sched18` (its fixed parts `s61 … s66`), so there is one schedule.

`P18` is the season's shape, `T15` refv's three-level test shape (not normative; its Keccak
constants are `P18`'s, so only `shapeOK` holds for it, not `stackOK`). The sub-schedules of
`FORMAT6.md` §T and §6.4 (sponge caller and link, typed phases, mini-bus) are the four lists of a
`SubT` record carried by the `Shape`; `subT18` has them all frozen (sponge: CB's §T freeze; typed
phases and mini-bus: FORMAT6 v2.3 §6.4), and `P18.phiVars = 43` (v2.3: `κ ∈ E^2`, `r_x ∈ E^20`,
`r_y ∈ E^21`).

Deviations from the sketch in §S: the view's `Hdr.b`, `Hdr.n` are `UInt64` (the 8-byte fields);
`fsLenOK` takes the shape; `hdrOk`, `enc6`, `q06` are V1's, on header bytes.
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-! ## Codec (§1) -/

/-- Byte strings. -/
abbrev Bytes : Type := List UInt8

/-- The lane at byte offset `o` (bytes past the end read as zero). -/
def rdU64 (p : Bytes) (o : ℕ) : UInt64 := K.lane (Lvm.FS.kOfBytes (p.drop o))

/-- The `E` scalar at byte offset `o`. -/
def rdE (p : Bytes) (o : ℕ) : E2 := ⟨Lvm.FS.kOfBytes (p.drop o), Lvm.FS.kOfBytes (p.drop (o + 8))⟩

/-- The digest at byte offset `o`. -/
def rdD (p : Bytes) (o : ℕ) : Digest := Lvm.FS.dg (p.drop o)

/-! ## The header (§2) -/

/-- The zero digest (`c'` in leaf mode). -/
def zeroD : Digest := Vector.replicate 32 0

/-- **The header** of an `S` proof: the mode `b` (0 leaf, 1 node), the leaf size `n`, the data
root `h`, the left child's statement `c'` and the accumulator input `accIn = (pt, y)`. -/
structure Hdr where
  /-- `0`: leaf mode (step 1); `1`: node mode. -/
  b : UInt64
  /-- The number of blocks of the leaf's data. -/
  n : UInt64
  /-- The claimed data root. -/
  h : Digest
  /-- The left child's statement (zero in leaf mode). -/
  c' : Digest
  /-- The signer's public key (checked against `V_S`'s argument). -/
  vk : Digest
  /-- The accumulator input: a point of `E^v` and a value. -/
  accIn : List E2 × E2

/-- The statement a header proves: `L = leafStmt h n`, and `nodeStmt c' L` in node mode. -/
def stmtOf (x : Hdr) : Digest :=
  if x.b = 0 then leafStmtF x.h x.n.toNat else nodeStmtF x.c' (leafStmtF x.h x.n.toNat)

/-- **The statement check** of §2: `c` is the header's statement. -/
def stmtOk (c : Digest) (x : Hdr) : Bool := decide (c = stmtOf x)

/-! ## Challenges (§4, §5) -/

/-- The proof-of-work lane of an answer: lane 2 (bytes 16–23). -/
def powLane (a : Digest) : UInt64 := rdU64 a.toList 16

/-! ## Shapes and the schedule (§5, §6) -/

/-- One WHIR level (§5 table, §6.6). -/
structure Level where
  /-- `2^ht` positions. -/
  ht : ℕ
  /-- The cap is `2^lv` nodes. -/
  lv : ℕ
  /-- The bytes of a leaf. -/
  leafB : ℕ
  /-- The number of openings. -/
  nOpen : ℕ
  /-- The fold rounds `ℓ` of the level. -/
  fold : ℕ
  /-- The grind of a fold round. -/
  gFold : ℕ
  /-- The grind of the OOD sample after this level's commitment. -/
  gOod : ℕ
  /-- The grind of the level's position draws. -/
  gQuery : ℕ
deriving Inhabited, DecidableEq, Repr

/-- The grinds of the round groups outside WHIR (`P.groups`); one record serves both Keccak
batches. -/
structure Grinds where
  /-- Tree wiring point `ρ`. -/
  rho : ℕ
  /-- Tree fold challenge `u`. -/
  u : ℕ
  /-- Segment and lane point. -/
  seg : ℕ
  /-- Layer point `s` (pack product). -/
  layer : ℕ
  /-- Eq-mode pack and segment rounds. -/
  eqR : ℕ
  /-- Plain position rounds. -/
  posR : ℕ
  /-- Layer challenge `β`. -/
  beta : ℕ
  /-- Middle-state opening rounds. -/
  outR : ℕ
  /-- Input opening rounds. -/
  inR : ℕ
  /-- WHIR tail rounds. -/
  tail : ℕ
deriving Inhabited, DecidableEq, Repr

/-- **A schedule item** (§6): V1's `Lvm6.V.Item` (`E k`, `K k`, `cap i`, `G g`, `D k`, the bind `B`,
the position group `pos i g` = `G(g)`, `D(draws − 1)` of level `i`, `open i`). -/
abbrev Item : Type := V.Item

/-- **The sub-schedules not frozen yet** (`FORMAT6.md` §T): sponge caller and link, typed phases,
mini-bus. A parameter of the shape, so that `qSOf` and `bodyLen` stay kernel-checked. -/
structure SubT where
  /-- The sponge caller (instance point, output lanes against `Y`). -/
  spCaller : List Item
  /-- The sponge link. -/
  spLink : List Item
  /-- The typed phases. -/
  typed : List Item
  /-- The mini-bus. -/
  bus : List Item

/-- **A shape**: every constant of `FORMAT6.md`. -/
structure Shape where
  /-- `N★ = 2^logN` blocks. -/
  logN : ℕ
  /-- Tree batch: `2^κ` rows. -/
  κ : ℕ
  /-- Sponge batch: `2^κs` rows. -/
  κs : ℕ
  /-- The stack has `2^M` words. -/
  M : ℕ
  /-- Occupied lanes of a level-0 leaf. -/
  lanes : ℕ
  /-- `accIn.pt ∈ E^phiVars`. -/
  phiVars : ℕ
  /-- Keccak layers of the GKR (12). -/
  layers : ℕ
  /-- Scalars of a layer's pack product (47). -/
  prodLen : ℕ
  /-- Plain position rounds of a layer (11). -/
  posRounds : ℕ
  /-- The WHIR levels. -/
  levels : List Level
  /-- Scalars of the final polynomial. -/
  finalLen : ℕ
  /-- Tail sumcheck rounds. -/
  tail : ℕ
  /-- The grind of the ring-switching group. -/
  gRing : ℕ
  /-- The most stack claims `V_S` accepts. -/
  J₀ : ℕ
  /-- The level-0 list bound `L₀` (the batch group is priced at it). -/
  L₀ : ℕ
  /-- The grinds outside WHIR. -/
  gr : Grinds
  /-- The sub-schedules of §T. -/
  subT : SubT
  /-- The number of oracle queries of every accepted proof. -/
  qS : ℕ
  /-- The proof's length in bytes. -/
  piLen : ℕ
  /-- Whether §6.3 uses multi-segment (`D = 3, S = 8`) sponge GKR. -/
  spMulti : Bool := false
  /-- Whether §6.2 uses zero-midstate `16:1` packed RMFE (`D = 24, S = 1`, `Shape.tape`) tree GKR. -/
  treeTape : Bool := false

/-- `n` copies of a list of items. -/
def rep (n : ℕ) (l : List Item) : List Item := (List.replicate n l).flatten

/-- A sumcheck round `R(n, g)`: `n` scalars, then a ground group. -/
def rnd (n g : ℕ) : List Item := [.E n, .G g]

namespace Shape

variable (sh : Shape)

/-- Level `i`. -/
def lvl (i : ℕ) : Level := sh.levels.getD i default

/-- The variables left before level `i` folds. -/
def nu (i : ℕ) : ℕ := sh.M - ((sh.levels.take i).map (·.fold)).sum

/-- The words of a level's committed row: level 0's `2^ℓ` lanes (64), later levels `2^ℓ` scalars
as `2·2^ℓ` words. -/
def rowW (i : ℕ) : ℕ := if i = 0 then 2 ^ (sh.lvl 0).fold else 2 * 2 ^ (sh.lvl i).fold

/-- Level `i` as V1's `Lev`: height, cap, row width, occupied words (the lanes at level 0),
openings. -/
def lev (i : ℕ) : V.Lev :=
  ⟨(sh.lvl i).ht, (sh.lvl i).lv, sh.rowW i, if i = 0 then sh.lanes else sh.rowW i, (sh.lvl i).nOpen⟩

/-- The levels as V1's `Lev`s. -/
def levs : List V.Lev := (List.range sh.levels.length).map sh.lev

/-- One Keccak layer (`verify_layer`): product, `s`, eq-mode rounds over the pack coordinates and
the segment, plain position rounds, `t₀ t₁ t₂`, `β`. -/
def layer (κ : ℕ) : List Item :=
  [.E sh.prodLen, .G sh.gr.layer] ++ rep (κ - 3) (rnd 2 sh.gr.eqR) ++
    rep sh.posRounds (rnd 3 sh.gr.posR) ++ [.E 3, .G sh.gr.beta]

/-- The Keccak reduction of a batch of `2^κ` rows (§6.2 rows 6–10): segment and lane point,
`c_st`, the layers, the middle-state opening (6 slot rounds, `c_out`), the input opening
(4 low bits, the top row bit if `top`, 6 slot bits; then 64 slices). -/
def keccakCore (κ : ℕ) (top : Bool) : List Item :=
  [.G sh.gr.seg, .D 5, .E 1] ++ rep sh.layers (sh.layer κ) ++ rep 6 (rnd 2 sh.gr.outR) ++
    [.E 1] ++ rep (if top then 11 else 10) (rnd 2 sh.gr.inR) ++ [.E 64]

/-- One multi-segment Keccak layer (`D = 3, S = 8`, zero-RMFE): `κ + 3` eq-mode rounds (row + 3 seg bits). -/
def spLayerMulti (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 sh.gr.eqR) ++ rep sh.posRounds (rnd 3 sh.gr.posR) ++ [.E 3, .G sh.gr.beta]

/-- The multi-segment Keccak reduction core (`D = 3, S = 8`, zero-RMFE: 8 output rounds, 8 input rounds). -/
def spongeCoreMulti (κ : ℕ) : List Item :=
  [.G 4, .D 7, .E 1] ++ rep 3 (sh.spLayerMulti κ) ++ rep 8 (rnd 2 sh.gr.outR) ++
    [.E 1] ++ rep 8 (rnd 2 sh.gr.inR) ++ [.E 64]

/-- One zero-midstate `16:1` packed RMFE tree Keccak layer (`D = 24, S = 1`, `Shape.tape`,
`packBits = 4`): product (`E 47`), `s` (`G 6`), `κ − 4` eq-mode rounds (high row bits only),
plain position rounds, `t₀ t₁ t₂`, `β`. -/
def layerTape (κ : ℕ) : List Item :=
  [.E sh.prodLen, .G sh.gr.layer] ++ rep (κ - 4) (rnd 2 sh.gr.eqR) ++
    rep sh.posRounds (rnd 3 sh.gr.posR) ++ [.E 3, .G sh.gr.beta]

/-- The zero-midstate `16:1` packed RMFE Keccak reduction of a batch of `2^κ` rows (`D = 24, S = 1`,
no middle state): lane point (`G(3) D(4)`), 24 layers, input opening (`4` low row bits + top row
bit if `top` + `3` input-slot bits for slots `0..7`; then 64 slices). -/
def keccakCoreTape (κ : ℕ) (top : Bool) : List Item :=
  [.G sh.gr.seg, .D 4] ++ rep sh.layers (sh.layerTape κ) ++
    rep (if top then 8 else 7) (rnd 2 sh.gr.inR) ++ [.E 64]

/-- The Keccak reduction core used by §6.3 (12-layer or 3-layer multi-segment). -/
def spongeCore : List Item :=
  if sh.spMulti then sh.spongeCoreMulti sh.κs else sh.keccakCore sh.κs false

/-- §6.1: the stack's cap, a bind, its OOD point `z₀ ∈ E^M`, the value `y₀`. -/
def commitPart : List Item := [.cap 0, .B, .G (sh.lvl 0).gOod, .D (sh.M - 1), .E 1]

/-- §6.2 rows 1–5, then the reduction: `δ`, `ρ ∈ E^logN`, `D⁰ D¹`, `u`, `o₄ … o₂₄`. -/
def treePart : List Item :=
  [.K 4, .G sh.gr.rho, .D (sh.logN - 1), .E 8, .G sh.gr.u, .E 21] ++
    if sh.treeTape then sh.keccakCoreTape sh.κ true else sh.keccakCore sh.κ true

/-- §6.3: caller (§T), the reduction core, link (§T). -/
def spongePart : List Item := sh.subT.spCaller ++ sh.spongeCore ++ sh.subT.spLink

/-- §6.5: a bind, then one group: the two ring maps and `λ₀`. -/
def ringPart : List Item := [.B, .G sh.gRing, .D 32]

/-- §6.6, level `i`: fold rounds; then the high part, the next commitment, a bind, its OOD point
and value,
positions, `λ`, the openings; at the last level the final polynomial, positions, openings and
the tail rounds. -/
def levelPart (i : ℕ) : List Item :=
  rep (sh.lvl i).fold [.E 4, .G (sh.lvl i).gFold, .D 1] ++
    if i + 1 < sh.levels.length then
      [.E (sh.lvl i).fold, .B, .cap (i + 1), .B, .G (sh.lvl (i + 1)).gOod, .D (sh.nu (i + 1) - 1), .E 1,
        .pos i (sh.lvl i).gQuery, .D 1, .open i]
    else
      [.E sh.finalLen, .B, .pos i (sh.lvl i).gQuery, .open i] ++
        rep sh.tail (rnd 2 sh.gr.tail)

/-- §6.6, all levels. -/
def openPart : List Item := (List.range sh.levels.length).flatMap sh.levelPart

end Shape

/-- **The schedule** of a shape (§6, in `V_S`'s order: §6.1, §6.2, §6.3, §6.4, §6.5, §6.6). -/
def sched6 (sh : Shape) : List Item :=
  sh.commitPart ++ sh.treePart ++ sh.spongePart ++ sh.subT.typed ++ sh.subT.bus ++ sh.ringPart ++
    sh.openPart

/-- The header's length: `136 + 16v`. -/
def hdrLen (sh : Shape) : ℕ := 136 + 16 * sh.phiVars

/-- **The seed query's length** (FORMAT6 v2.5: `a₀ ‖ HDR`, `168 + 16v`). -/
def seedLen (sh : Shape) : ℕ := 32 + hdrLen sh

/-- **The shape V1's scheme walks**: the leaf size, `v`, the levels and the schedule. -/
def toV (sh : Shape) : V.VShape := ⟨2 ^ sh.logN, sh.phiVars, sh.levs, sched6 sh⟩

/-! ## The shapes -/

/-- The sub-schedules of `P18`, all frozen: the sponge caller and link of CB's §T freeze
(`Lvm6QKStmt.spCallerItems 13`, `linkItems 13`, copied here since that module imports this one:
13 draws and 25 scalars; 31 draws and 30 scalars), the typed phases and the mini-bus of FORMAT6
v2.3 §6.4a, §6.4b (84 draws and 176 scalars; 53 draws, 43 nonces, 194 scalars). -/
def subT18 : SubT where
  spCaller := rep 13 [.G 1] ++ [.E 25]
  spLink := rep 18 [.G 1] ++ rep 13 (rnd 2 2) ++ [.E 4]
  typed := rep 20 [.G 1] ++ rep 20 (rnd 2 2) ++ rnd 3 2 ++ rep 21 (rnd 2 2) ++ [.E 4, .E 4] ++
    rep 19 (rnd 2 2) ++ [.E 1] ++ rep 2 [.G 1] ++ rnd 44 6
  bus := [.G 16, .D 4, .E 2] ++ (List.range 6).flatMap fun k =>
    [.G 2] ++ rep (2 * k) (rnd 4 3) ++ [.E 4, .E 4, .E 4, .G (if k = 5 then 3 else 2), .D 1]

/-- The season's grinds outside WHIR (`P.groups`). -/
def grinds18 : Grinds := ⟨5, 1, 3, 6, 2, 2, 2, 2, 2, 2⟩

/-- **The season's shape** `P18` (`FORMAT6.md`): `N★ = 2^18`, `κ = 19`, `κs = 13`, `M = 25`,
46 lanes, the five WHIR levels of §5, `phiVars = 43`, the frozen sub-schedules `subT18`;
`qS = 4,349`, `|π| = 238,152`. -/
def P18 : Shape where
  logN := 18
  κ := 19
  κs := 13
  M := 25
  lanes := 46
  phiVars := 43
  layers := 12
  prodLen := 47
  posRounds := 11
  levels := [⟨21, 7, 368, 110, 6, 10, 18, 19⟩, ⟨20, 6, 256, 45, 4, 10, 18, 17⟩,
    ⟨19, 5, 256, 28, 4, 10, 18, 18⟩, ⟨18, 5, 256, 21, 4, 10, 18, 17⟩,
    ⟨17, 5, 256, 18, 4, 10, 18, 13⟩]
  finalLen := 12
  tail := 3
  gRing := 17
  J₀ := 1024
  L₀ := 111
  gr := grinds18
  subT := subT18
  qS := 4349
  piLen := 238152

/-! ## The header parser -/

/-- **The parsed view** of header bytes (§2 offsets: `b` 8, `n` 16, `h` 24, `c'` 56, `vk` 88,
`accIn` 120). -/
def hdrView (sh : Shape) (p : Bytes) : Hdr :=
  ⟨rdU64 p 8, rdU64 p 16, rdD p 24, rdD p 56, rdD p 88,
    ((List.range sh.phiVars).map fun i => rdE p (120 + 16 * i), rdE p (120 + 16 * sh.phiVars))⟩

/-- **What `parseHdr` guarantees** of a header (the hypotheses `node6` may use). -/
structure HdrWF (sh : Shape) (x : Hdr) : Prop where
  /-- Leaf or node mode. -/
  b_le : x.b = 0 ∨ x.b = 1
  /-- The season's leaf size. -/
  n_eq : x.n.toNat = 2 ^ sh.logN
  /-- No left child in leaf mode. -/
  c'_zero : x.b = 0 → x.c' = zeroD
  /-- `accIn.pt ∈ E^phiVars`. -/
  pt_len : x.accIn.1.length = sh.phiVars

/-! ## `chal6` and the PoW lane are lanes of season 1's challenge `chalOf` (the scheme's) -/

theorem chalOf_limb (a : Digest) (j : Fin 3) :
    (Lvm.FS.chalOf a).limb j = Lvm.FS.kOfBytes (a.toList.drop (8 * j)) := by
  simp only [Lvm.FS.chalOf, Lvm.FS.eOfBytes, E.limb]
  exact congrFun ((CompPoly.Extension.Ext.equivFn BF64.ext3Params).apply_symm_apply _) j

/-- The PoW lane is lane 2 of `chalOf a`. -/
theorem lane2_chalOf (a : Digest) : K.lane ((Lvm.FS.chalOf a).limb 2) = powLane a := by
  simp [powLane, rdU64, chalOf_limb]

end Lvm6

end ScopeLvm6Format

section ScopeLvmE2VBase
-- New for lvm2 S1 (E2-F, E2F-V): the shared base of the verifier's front over a field parameter (E2-G0 §2's
-- "shared base": `LvmVCore`'s `eqEval`/`multilinearEval`/`polyEval`, `LvmPolyLE`'s `PolyLE`/`RoundSplit`,
-- `LvmKeccakRounds`' families), generic in `F`, for the `E2` front. The `E3` originals are untouched.

/-!
# The front's base over a field `F`

The definitions of `LvmVCore` (Rust `multilinear.rs`, `transcript.rs`) and of the round families
(`LvmKeccakRounds`), with `E` replaced by a field parameter `F` (characteristic two where the
formulas use `1 + x` for `1 − x`, as the Rust does). At `F = E` each is its `E3` original by
unfolding; at `F = E2` they are the `E2` front's.

* lists: `sumF`, `prodF`, `dotF`, `powersF`, `polyEvalF`;
* multilinear: `eqKernelF`, `foldPairsF`, `multilinearEvalF`, `eqEvalF`, `eqAtF`, `selPtF`;
* rounds: `PolyLEF`, `RoundSplitF`, `PlainFamilyF`, `EqFamilyF`.
-/

set_option autoImplicit false

namespace Lvm.E2V

open Polynomial

section

variable {F : Type} [Field F]

/-! ## Lists -/

/-- `F::sum(values)`, from `0`, left to right. -/
def sumF (values : List F) : F := values.foldl (· + ·) 0

/-- The product from `1`, left to right. -/
def prodF (values : List F) : F := values.foldl (· * ·) 1

/-- `dot(left, right) = Σ x·y`. -/
def dotF (left right : List F) : F := (List.zipWith (· * ·) left right).foldl (· + ·) 0

/-- `acc, acc·base, …`, `count` terms. -/
def powersFromF (acc base : F) : ℕ → List F
  | 0 => []
  | count + 1 => acc :: powersFromF (acc * base) base count

/-- `powers(base, count)`: `1, base, …, base^(count−1)`. -/
def powersF (base : F) (count : ℕ) : List F := powersFromF 1 base count

/-- A polynomial's value from its coefficients, lowest first (Horner). -/
def polyEvalF (coefficients : List F) (point : F) : F :=
  coefficients.foldr (fun c acc ↦ acc * point + c) 0

/-! ## Multilinear -/

/-- `eq_kernel(point)`: the `2^|point|` equality weights, the first coordinate the lowest bit. -/
def eqKernelF (point : List F) : List F :=
  point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) [1]

/-- One fold: adjacent pairs `(a, b)` become `a·(1 + r) + b·r`. -/
def foldPairsF (r : F) : List F → List F
  | a :: b :: rest => (a * (1 + r) + b * r) :: foldPairsF r rest
  | _ => []

/-- `multilinear_eval(mle, point)`, the first coordinate folding adjacent entries. -/
def multilinearEvalF (mle point : List F) : F :=
  (point.foldl (fun cur r ↦ foldPairsF r cur) mle).headD 0

/-- `eq_eval(left, right) = Π (1 + x + y)`. -/
def eqEvalF (left right : List F) : F :=
  (List.zipWith (fun x z ↦ 1 + x + z) left right).foldl (· * ·) 1

/-- `eq(pt, w)` at a cube point given by its index (bit `i` of `w` is coordinate `i`). -/
def eqAtF : List F → ℕ → F
  | [], _ => 1
  | r :: rs, w => (if w % 2 = 1 then r else 1 + r) * eqAtF rs (w / 2)

/-- `selector_point(selector, length)`: the low `length` bits of `selector`, lowest first. -/
def selPtF (selector length : ℕ) : List F :=
  (List.range length).map fun bit ↦ if (selector >>> bit) % 2 = 1 then 1 else 0

/-! ## Round families -/

/-- `f` is a polynomial function of degree at most `d`. -/
def PolyLEF (d : ℕ) (f : F → F) : Prop :=
  ∃ P : F[X], P.natDegree ≤ d ∧ ∀ x, f x = P.eval x

/-- A round's check: `c(0) + c(1) = claim` (plain), `(1 + r)·c(0) + r·c(1) = claim` (equality). -/
def RoundSplitF (mode : Option F) (claim v0 v1 : F) : Prop :=
  match mode with
  | none => v0 + v1 = claim
  | some r => (1 + r) * v0 + r * v1 = claim

/-- A family of plain sumcheck claims valid below `N` challenges (`LvmKeccakRounds.PlainFamily`). -/
def PlainFamilyF {β : Type} (Fm : β → List F → F) (d N : ℕ) : Prop :=
  ∀ q acc, acc.length < N →
    PolyLEF d (fun x ↦ Fm q (acc ++ [x])) ∧ Fm q acc = Fm q (acc ++ [0]) + Fm q (acc ++ [1])

/-- A family of equality-mode claims at the point `r` (`LvmKeccakRounds.EqFamily`). -/
def EqFamilyF {β : Type} (Fm : β → List F → F) (r : List F) (d : ℕ) : Prop :=
  ∀ q acc, (h : acc.length < r.length) →
    PolyLEF d (fun x ↦ Fm q (acc ++ [x])) ∧
      Fm q acc = (1 + r[acc.length]) * Fm q (acc ++ [0]) + r[acc.length] * Fm q (acc ++ [1])

end

end Lvm.E2V

end ScopeLvmE2VBase

end BroadPackedBundle0125

section BroadPackedBundle0131Part1
section ScopeLvmWhirStart
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Start.lean` (formal rev 40f877dc) as `LvmWhirStart` for
-- lvm (WP-7). leanVM's `WhirPre`/`levelPre_zero` are kept (on the opening's view of the commitments); new:
-- `WhirPreUd`, the starting relation on the history's commitments (root `c₀` of `n₀`), and `whirPre_of_ud`.
/-
  LeanVM.Protocol.Whir.Sound.Start

  WHIR's starting relation in terms of the commitment's candidates: if every candidate stack
  violates the opening's claim, every member of the level-0 Johnson list violates the running
  claim the verifier starts from, `A(0, 0)`.
-/

-- ===== merged from `LvmWhirCandBase` (GOLF module merge: `LvmWhirCandBase.lean` is now a stub importing `LvmWhirStart`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Candidates.lean` (formal rev 40f877dc) as
-- `LvmWhirCandBase` for lvm (WP-7), unchanged but for this header and the threshold's wording.
/-
  LeanVM.Protocol.EndToEnd.Candidates

  The stacks a level-0 commitment binds: those whose encoding agrees with the committed word on
  enough columns. The object the front phases' doom and WHIR's starting relation quantify over,
  and from which the knowledge extractor picks.
-/

/-!
# The candidates of a commitment

The deployed commitment (`verify_execution` step 2 and `verify_whir` level 0,
`crates/verifier/src/lib.rs:235-237` and `whir.rs:185-211` at leanVM `40f877dc`) is a Merkle
root of a word of `2^(μ − 6 + R)` columns, each a leaf of `64` words of `K`. The
leaf stores the lanes of its column in reverse order (`row.reverse`): lane `u` of column `v` is
word `63 − u` of leaf `v` (`laneOf`). Lane `u` of an honest word is the encoding (`enc`, the
novel-basis Reed-Solomon code) of the stack's block `u`: the `2^(μ−6)` consecutive cells at offset
`u · 2^(μ−6)`, so that the stack's coordinates are the message's `μ − 6` low bits and the lane's
six high bits (`blockOf`, Annex B "Optimizations", `f(u, x) = q(x, u)`).

`Agrees μ R W q S` says the encoding of the stack `q` agrees with the word `W` on every lane at
every column of `S`. `Candidates μ R A W` are the stacks whose encoding agrees with `W` on at
least `A` columns (lvm: `A = udThr`, the unique-decoding radius; leanVM: `A = ⌈(√ρ₋ + η)·n⌉`, the
stacks of the Johnson list at radius `1 − √ρ₋ − η`). The front phases' doom (no candidate is in their state function) and WHIR's
starting relation (every candidate violates a pooled claim) quantify over them; the knowledge
extractor returns the candidate satisfying the relation when there is one.

Candidates are `K`-valued stacks by type: a codeword of the `E`-code close to a `K`-valued word is
`K`-valued (WHIR's soundness proves the list members are the encodings of candidates).
-/

namespace LeanVM.Protocol.EndToEnd

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir

section

end
end LeanVM.Protocol.EndToEnd
end
-- ===== end of `LvmWhirCandBase` =====

-- ===== merged from `LvmWhirCandidates` (GOLF module merge: `LvmWhirCandidates.lean` is now a stub importing `LvmWhirStart`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Candidates.lean` (formal rev 40f877dc) as `LvmWhirCandidates` for lvm (WP-7).
/-
  LeanVM.Protocol.Whir.Sound.Candidates

  The level-0 list of a committed word and the candidates the commitment binds: every
  list member is the lane-wise encoding of a candidate stack, and every candidate's encoding is a
  list member.
-/

/-!
# The level-0 list and the candidates

The level-0 oracle of the deployed WHIR opening (`verify_whir` level `0`,
`crates/verifier/src/whir.rs:141-232` at leanVM `40f877dc`)
is the committed word read lane by lane: lane `u` of column `v` is `laneOf W u v`, word `63 − u`
of leaf `v` (the program's `row.reverse.map ofK`). Its code is the novel-basis Reed-Solomon code
`C₀ = RS[E, D_{μ−6,R}, 2^(μ−6)]` (`range_enc`), and its list at agreement threshold `A` is
`iList C₀ A (laneWord μ R W)`.

* `isInK_of_agree`: a codeword of the `E`-code whose entries lie in `K` on at least `2^κ`
  coordinates has a `K`-valued message. The message's limbs `1` and `2` encode `K`-codewords
  vanishing on those coordinates (Annex B's remark: "limbs 1, 2 are codewords agreeing with `0` on
  more than `2^κ − 1` points"), hence vanish.
* `exists_candidate_of_mem_iList`: **every list member is the encoding of a candidate**, for a
  threshold `A ≥ 2^(μ−6)` (every Johnson threshold is: `LevelCode.two_pow_le_thr`).
* `mem_iList_of_candidate`: conversely, the encoding of a candidate is a list member.
* `encStack_injective`: the encoding determines the stack, so list members and candidates are in
  bijection.

The candidates are `LeanVM.Protocol.EndToEnd.Candidates`: the stack's block `u` (cells
`x + 2^(μ−6)·u`) is the message of lane `u`, `f(u, x) = q(x, u)` of Annex B "Optimizations".
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir
  LeanVM.Protocol.EndToEnd

section

section Limbs

variable {κ R : ℕ}

end Limbs

section Stack

variable {μ : ℕ}

end Stack

variable {μ R A : ℕ}

end
end LeanVM.Protocol.Whir.Sound
end
-- ===== end of `LvmWhirCandidates` =====

/-!
# The starting relation

The opening's input (`verify_whir(log_n, log_inv_rate, target, root, evaluate_basis)`,
`crates/verifier/src/whir.rs:141-149` at leanVM `40f877dc`) is the
level-0 commitment `W₀`, a weight function `w` (the batched `evaluate_basis`, a function of a point
of the stack's cube, bit `0` first) and a target `t`. Its relation, in the terms of
`LeanVM.Protocol.EndToEnd.Candidates`: **every candidate `q` of `W₀` at the Johnson threshold
violates the claim**, `¬ StackClaim.Holds μ (w, t) q`, i.e. `Σ_j w(j) q_j ≠ t`. lvm's openings
read the root `c₀` among the `n₀` commitments present at their start (`WhirPreUd`), which the
proofs see through the opening's view (`viewC`, `whirPre_of_ud`).

The verifier's sumcheck runs in the order (lanes, message bits): the first `ℓ₀ = 6` variables are
the lanes, which are the stack's six high bits, and its weight at a point `p` is
`w(p[6:] ++ p[:6])` (`runW` of the initial state, the terminal check's rotated point).

* `rowsOf_laneO_zero`: the level-0 lane oracle is the candidates' lane word (`laneWord`, leaf
  words reversed) with lanes indexed by their bits.
* `claimSum_encStack`: the running claim of the encoding of a stack `q` is `Σ_j w(j) q_j`: the
  rotation exactly undoes the stack/lane relayout `f(u, x) = q(x, u)`.
* `levelPre_zero`: **the starting doom** `LevelPre` of level `0` from the candidates' violation,
  through the bridge `exists_candidate_of_mem_iList` (a list member is the encoding of a
  candidate: `K`-valuedness and injectivity of the encoder).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset

section

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirStart

section ScopeLvm6FormatP17
-- New for lvm6 (PORT17 L1): the shape `P17` (`N★ = 2^17`, FORMAT6 v2.6, P17-freeze §1.1) beside `P18`, with the
-- kernel checks `Lvm6Format` has for `P18`, in the same form.

/-!
# The shape `P17` (FORMAT6 v2.6)

`P17` is the port's shape (P17-freeze §0, §1.1): `N★ = 2^17`, `κ = 18`, `κs = 13`, `M = 24`, 46 lanes,
`phiVars = 43`, the five WHIR levels `ht = 20, 19, 18, 17, 16` with `P18`'s caps, openings, folds and grinds
except level 4's query grind (18), the final polynomial of `2^2 + 4` scalars, two tail rounds; `qS = 4,106`,
`|π| = 230,424`. Its sub-schedules `subT17` are `subT18` with 18 relayout rounds (`C_rec = ⟨18, 33·2^18⟩`).
`P18` stays as it is until the port's rename (C1).

Every statement has the form of its `P18` counterpart in `Lvm6Format` (and `Lvm6FSCert` for the two ties to
`qS`/`qV`), with `P17`, `subT17`, `V.sched17`, `V.levs17` and PARAM's row at `M = 24` (`Lvm6.Params17`).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-- The sub-schedules of `P17` (Blueprint A-2): `κs = 12` sponge caller/link, typed phases without relayout,
and empty mini-bus (`lv = [2, 2, 2]` uses an inline 2-bit 4-to-1 cap MUX). -/
def subT17 : SubT where
  spCaller := rep 12 [.G 1] ++ [.E 25]
  spLink := rep 17 [.G 1] ++ rep 12 (rnd 2 2) ++ [.E 4]
  typed := rep 20 [.G 1] ++ rep 20 (rnd 2 2) ++ rnd 3 2 ++ rep 21 (rnd 2 2) ++ [.E 4, .E 4] ++
    rep 2 [.G 1] ++ rnd 44 6
  bus := []

/-- **The deployed shape** `P17` (Strike 2B-RMFE): `N★ = 2^17`, `κ = 18`, `κs = 12`, `M = 22`, 32 lanes,
three WHIR levels `ht = 21, 19, 17` (`lv = [2, 2, 2]`, `ws = [56, 38, 26]`), `phiVars = 43`,
zero-midstate `16:1` packed RMFE tree (`D = 24, S = 1`, `Shape.tape`) and zero-RMFE multi-segment
sponge (`D = 3, S = 8`), `qS = 3,263`, `|π| = 170,616`. -/
def P17 : Shape where
  logN := 17
  κ := 18
  κs := 12
  M := 22
  lanes := 32
  phiVars := 43
  layers := 24
  prodLen := 47
  posRounds := 11
  levels := [⟨21, 2, 256, 56, 5, 9, 17, 18⟩, ⟨19, 2, 256, 38, 4, 9, 16, 17⟩,
    ⟨17, 2, 512, 26, 5, 9, 16, 17⟩]
  finalLen := 261
  tail := 8
  gRing := 13
  J₀ := 64
  L₀ := 95
  gr := grinds18
  subT := subT17
  qS := 3263
  piLen := 170616
  spMulti := true
  treeTape := true

end Lvm6

end ScopeLvm6FormatP17

section ScopeLvm6QFormat
-- New for lvm6 (WP CA; WP CA2: V1's items with `B` and `pos`, FORMAT6 v2.5's seed). CA's plan of WP-S's
-- schedule: `Lvm6.Item` → `It`, `Lvm6.Level` → `Lv`, and the kernel's cross-check of the two counts at `P18`.

/-!
# The plan of the frozen schedule (CA-1 on WP-S's `sched6`)

`planOf sh` is the plan of `sched6 sh` (WP-S, `Lvm6Format`; its items are V1's `Lvm6.V.Item`): items
mapped by `itOfs` (one to one, except the position group `pos i g`, which is CA's `G(g)` then
`D(d − 1)`, `d` the level's position draws), levels from `sh.levels` (`lvOf`: the positions end one
draw before the openings, `λ`, except at the last level). **FORMAT6 v2.5**: the seed is `a₀ ‖ HDR`,
which is a chain query on `q₀`'s answer, so `planOf` plans it as the entry `fs 0 0` of `32 + |HDR|`
bytes (`Good6`: it starts with `a₀`; `contrib6`: it carries `HDR`); the `seed` class (v2.2's
`a₀ ‖ c ‖ HDR`) is no longer used by `planOf`. **`planOf_P18`** (in `Lvm6P18Park` since INT11): the walk's static conditions hold,
every link points backwards, the plan has `qSOf P18` entries and carries `bodyLen P18` bytes of
`BODY` (two independent counts agree), and every query fits `queryCap`.
-/

set_option autoImplicit false

namespace Lvm6.Q

/-- WP-S's levels as CA's (`gap 1` except at the last level). -/
def lvOf (sh : Lvm6.Shape) (i : ℕ) : Lv :=
  let L := sh.levels.getD i default
  ⟨L.ht, L.lv, L.leafB, L.nOpen, if i + 1 < sh.levels.length then 1 else 0⟩

/-- WP-S's items as CA's: one to one, except level `i`'s position group `pos i g` (FORMAT6 §6.6:
the ground draw `G(g)`, then the level's further position draws). -/
def itOfs (lv : ℕ → Lv) : Lvm6.Item → List It
  | .E k => [.E k]
  | .K k => [.K k]
  | .cap i => [.cap i]
  | .G g => [.G g]
  | .D k => [.D k]
  | .B => [.B]
  | .pos i g => [.G g, .D ((lv i).d - 1)]
  | .open i => [.open i]

/-- A shape's schedule as CA's items. -/
def itsOf (sh : Lvm6.Shape) : List It := (Lvm6.sched6 sh).flatMap (itOfs (lvOf sh))

/-- **The plan of a shape's schedule** (FORMAT6 v2.5): `q₀`, the seed `a₀ ‖ HDR` (a chain query on
entry 0, `Lvm6.seedLen sh` bytes), then the items' entries. -/
def planOf (sh : Lvm6.Shape) : List PE6 :=
  ⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen sh⟩ :: (walk (lvOf sh) w06 (itsOf sh)).1

end Lvm6.Q

end ScopeLvm6QFormat
end BroadPackedBundle0131Part1

section BroadLvmWhirPathR
-- The packed certificate uses the affine combiner. Keep the original module dependencies.
end BroadLvmWhirPathR
