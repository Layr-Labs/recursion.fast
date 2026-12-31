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

open LeanVM.Parameters LeanVM.Protocol.Verifier Finset

section

/-! ## Equality weights -/

/-- The equality weight of index `w` at the point `pt`, the first coordinate on the lowest bit. -/
def eqAt : List E → ℕ → E
  | [], _ => 1
  | r :: rs, w => (if w % 2 = 1 then r else 1 + r) * eqAt rs (w / 2)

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
  | [], b, w => by simp [eqAt]
  | r :: a, b, w => by
    rw [List.cons_append, eqAt_cons, eqAt_cons, eqAt_append a b, List.length_cons, pow_succ,
      Nat.div_div_eq_div_mul, mul_comm (2 ^ a.length) 2, mul_assoc]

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

end LevelCode

variable (P : LevelCode)

/-! ## Lane oracles -/

theorem bitsToNat_cons {m : ℕ} (b : Bool) (u : Fin m → Bool) :
    bitsToNat (Fin.cons b u : Fin (m + 1) → Bool) = b.toNat + 2 * bitsToNat u := by
  simp only [bitsToNat, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirCode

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

end
end LeanVM.Protocol.Whir.Sound
end BroadLvmWhirWeights
