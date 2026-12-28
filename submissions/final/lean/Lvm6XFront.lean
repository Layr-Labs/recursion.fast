import PackedBundle0208
import PackedBundle0156Part1
import PackedBundle0123
import Lvm6VHdr
import PackedBundle0116
import PackedBundle0116Part1
import Lvm6StmtPhase
import LvmVEqCodec

section BroadLvm6XTop
-- lvm6 X5 (BLUEPRINT v3 §3, §5 T8; X2 §4 item 3): the whole extractor program of lvm6, its specification `EX6`,
-- `computes6` (fuel `2^47 + 8192 t`, memory `2^31 + 3t`) and `ext_eq6` against `ExtSpec6` (the pinned member of
-- the opening's candidates). The frame is season 1's `LvmXComputes` (`extIRWith`, `Safe`, `den_of_run`) and
-- `Lvm6WOnly.eden_W`, with lvm6's memory and fuel.

/-!
# The extractor `extX6`, `computes6`, `ext_eq6`

**The program** (`extIRWith pz6 (dec6 descX)`, season 1's parse: the `W` branch on byte 0 `≠ 'S'`, which is
`isS`; the `S` branch at `|π| = pz6 = piLenOf P17 = 230,424`; PORT17 X1):

1. `frontIR6`: the log index (`idxIR4` at `bX6 = 2^31`), the chain scan `chain6 P17` (1,055 targets), the Merkle
   inversion of the five commitments (`read6IR i` at `capW6 i`, rows from `wB6 i`);
2. `descX`: the descent over FD1 per level (X4's `roundIR` per round, with the loaders and level transitions not yet
   written): **a parameter** with the structural facts `DescOk6` (well formed, no `loopT`, no output, cost
   `≤ descCost6 + 2^43`);
3. `outIR6`: the tree inversion's output, by header word `b`: `leafOutIR 2^17 colB6 2^18` or `nodeOutIR`.

**`computes6`** (`DescOk6 descX →`): `Computes (extX6 descX) (EX6 descX) fuel6`, through `budget6`.
**`ext_eq6`** (`K.ext = ExtSpec6 I`, `SFront6 … →`): `ExtEq6 (EX6 descX) K`. `SFront6` holds the facts not
proved here, as named fields: the accepted length (V1), the header words on the tape (V1/F1, pure bytes), the
goodness of every level's challenges on accepting logs (`goodL`: W1's doom chain, X4's `GoodL`) and the descent's
result under it (`descends`: X2's readers and chain, X4's `descD_correct`/`roundIR_sem`, W1's deployed instance
`hdom`/`E2` basis/`TailIface`, the loaders, the level transitions). Everything else (dispatch, output stage,
stack-to-witness bridge, decoding of the output words) is proved.

**`size_extX6`** (X6a, F-X5 fixed: the left segment is `rep`s over runs and blocks, `leftSegD`, 16,223 statements
instead of 1,525,793): `extX6 descX` is within `progCap = 2^20` statements whenever the descent has at most `2^19`
(the rest is at most 112,285 statements: the chain scan at most 82,203, the node output 26,849; `P17`).
-/

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile (Ev)

/-! The main size proofs below (`size_extX6`, and `sizeIR_F` downstream) rewrite with `rw` and generic equations
only. A `simp only [def]` on a goal that holds a closed `sizeIR` of a large part (`chain6 P18`, `fillIR`) leaves
a definitional step that the kernel's replay checks by evaluating that size (`Nat` addition reduces both arguments
to literals): seconds to a minute of kernel time a proof. -/

end Lvm6.X
end BroadLvm6XTop

section BroadLvm6XExt
-- lvm6 X5 (BLUEPRINT v3 §3 step 3, §5 T8; X2 §1b; CAND-decision §3): the extraction map `ExtSpec6` (the witness of the
-- pinned member of the opening's candidates), the output stage `outIR6_sem`, the stack-to-witness bridge and
-- `ext_eq6` from the named facts `SFront6`; X4's `foldsQX` is W1's `foldsQ`.

/-!
# `ExtSpec6` and `ext_eq6`

* **`ExtSpec6 I c x h`** `= witOf6 (hdrView P17 x) q (child6 q) (sigLeaf6 q)`, `q = pick6 I h` the member of
  `I.cands h` (any, by choice: on a pinned history there is at most one, `pinned_sub`). The children are read off the
  stack's slot 33 (`STREAM`, CD §0): `child6 q = leftOf6 lensD leafLsD (stW q) (33·2^18) (33·2^18 + 2^17)`,
  `sigLeaf6 q = sigOf (stW q) (33·2^18 + 2^17 + 597)` (`P17`).
* **`outIR6_sem`**: by header word `b` the program appends the leaf witness or the node witness (proved).
* **`out_witOf6`**: when the heap holds the stack `q` from `colB6` (`HeapHolds`), that witness is
  `witOf6 x q (child6 q) (sigLeaf6 q)` (X2's `xs6_blocksOf`, `leftOf6_congr`, `sigOf_congr`).
* **`SFront6`**: the facts this WP does not prove, as fields: `len` (V1: an accepted proof has `piLenOf P17`
  bytes), `hdrTape` (V1/F1, pure: tape words 6–15 are the parsed header's `b, n, h, c'`), `childFits` (pure: the
  left child fits the output format), `goodL` (W1's doom chain: on an available log every level's challenges are
  outside `excSet`, X4's `GoodL`, as the predicate `G`), `descends` (deterministic: under `G`, the state before the
  output holds `pick6 I h`; X2's readers/chain, X4's `descD_correct`/`roundIR_sem`, W1's deployed `hdom`, lane reads,
  level transitions and the loaders).
* **`ext_eq6`** (`K.ext = ExtSpec6 I`): `ExtEq6 (EX6 descX) K`.
* **`foldsQ_eq_foldsQX`**: X4 §4 item 5 (W1's `foldsQ` on `Rnd`s is X4's `foldsQX` on their `(α, β)`).
-/

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (K)

/-! ## The extraction map -/

/-- The stack as a word table: slot `s`'s word at row `r` is word `r + 2^17 s` (`P17`, `M = 22`). -/
def stW (q : Stack) (w : ℕ) : Word := (K.lane (q w)).toBitVec

end Lvm6.X
end BroadLvm6XExt

section BroadLvm6XFront
-- lvm6 X6a: the pure fields of X5's `SFront6`, proved: `childFits6` (the left child of every stack fits the output
-- format) and `hdrTape6` (the replayed header's `b, n, h, c'` are tape words 6, 7, 8–11, 12–15). New.

/-!
# The pure fields of `SFront6`

* **`childFits6`**: `(child6 q).Fits` for every stack `q`: the reassembled proof is `8 · 25,673` bytes (`pLen`, `P17`),
  the trace has `3,685` entries of fewer than `2^32` bytes, the signature's counts are fixed.
* **`hdrTape6`**: when the scheme's replay `Ex` returns the header bytes `x` (the first `hdrLen` bytes of `π`, V1's
  `hdr6`), the tape holds `hdrView P17 x`'s fields: `b` (offset 8) at word 6, `n` (16) at word 7, `h` (24) at words
  8–11, `c'` (56) at words 12–15 (the tape is `c`, `|π|`, then `π` packed from word 5).
* **`SFront6.ofOpen`**: `SFront6` from its three other fields (`len`, `goodL`, `descends`).
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS

/-! ## `hdrTape6` -/

theorem ofLE_take (l : List UInt8) : ∀ n, ofLE (l.take n) = ∑ i ∈ Finset.range n, (l.getD i 0).toNat * 256 ^ i := by
  induction l with
  | nil => intro n; simp [ofLE]
  | cons a r ih =>
    intro n
    cases n with
    | zero => simp [ofLE]
    | succ n =>
      rw [List.take_succ_cons, Finset.sum_range_succ', ofLE, List.foldr_cons, ← ofLE, ih n, Finset.mul_sum]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

theorem getD_drop' (l : List UInt8) (m k : ℕ) : (l.drop m).getD k 0 = l.getD (m + k) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_take' (l : List UInt8) {n k : ℕ} (h : k < n) : (l.take n).getD k 0 = l.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]

/-- Word `j` of packed bytes. -/
theorem packBytes_getElem (l : List UInt8) (j : ℕ) (hj : j < (packBytes l).length) :
    (packBytes l)[j] = toWord (∑ i ∈ Finset.range 8, (l.getD (8 * j + i) 0).toNat * 256 ^ i) := by
  simp only [packBytes, List.getElem_map, List.getElem_range, ofLE_take, getD_drop']

theorem toNat_rdU64' (x : List UInt8) (o : ℕ) :
    (rdU64 x o).toNat = ∑ i ∈ Finset.range 8, (x.getD (o + i) 0).toNat * 256 ^ i := by
  show (Lvm.FS.kOfBytes (x.drop o)).toBitVec.toNat = _
  rw [Lvm.VEq.toNat_kOfBytes, Fin.sum_univ_eq_sum_range (fun i => ((x.drop o).getD i 0).toNat * 256 ^ i)]
  exact Finset.sum_congr rfl fun i _ => by rw [getD_drop']

section Tape

variable {c : Digest} {π : Proof} {L : Log} {H j : ℕ}

/-- Tape word `5 + j` of a proof of at least `8 (j + 1)` bytes is its packed word `j`. -/
theorem tape_word (hH : 8 * (j + 1) ≤ π.size) :
    (extractorInput c π L).toArray.getD (5 + j) 0 =
      toWord (∑ i ∈ Finset.range 8, (π.data.toList.getD (8 * j + i) 0).toNat * 256 ^ i) := by
  have hj : j < (π.size + 7) / 8 := by omega
  rw [getD_toArray, tape_getD_proof c π L hj, packBytes_getElem]

/-- A `u64` header field at a word-aligned offset is its tape word. -/
theorem tape_u64 {o : ℕ} (ho : o % 8 = 0) (hoH : o + 8 ≤ H) (hH : H ≤ π.size) :
    (extractorInput c π L).toArray.getD (5 + o / 8) 0 = toWord (rdU64 (π.data.toList.take H) o).toNat := by
  rw [tape_word (by omega), toNat_rdU64']
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [getD_take' _ (by omega), show 8 * (o / 8) + i = o + i by omega]

/-- A digest's bytes. -/
theorem getD_rdD (x : List UInt8) (o : ℕ) {k : ℕ} (hk : k < 32) : (rdD x o).toList.getD k 0 = x.getD (o + k) 0 := by
  rw [rdD, Lvm.FS.dg, Vector.toList_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hk, dite_true, Option.getD_some]
  rw [getD_drop']

/-- A digest header field at a word-aligned offset is four tape words. -/
theorem tape_digest {o : ℕ} (ho : o % 8 = 0) (hoH : o + 32 ≤ H) (hH : H ≤ π.size) {i : ℕ} (hi : i < 4) :
    (extractorInput c π L).toArray.getD (5 + o / 8 + i) 0 =
      (packBytes (rdD (π.data.toList.take H) o).toList).getD i 0 := by
  have hl : (rdD (π.data.toList.take H) o).toList.length = 32 := by simp
  have hp : i < (packBytes (rdD (π.data.toList.take H) o).toList).length := by rw [packBytes_length, hl]; omega
  rw [List.getD_eq_getElem _ _ hp, packBytes_getElem, show 5 + o / 8 + i = 5 + (o / 8 + i) by omega,
    tape_word (by omega)]
  refine congrArg toWord (Finset.sum_congr rfl fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [getD_rdD _ _ (by omega), getD_take' _ (by omega), show 8 * (o / 8 + i) + k = o + (8 * i + k) by omega]

end Tape

end Lvm6.X
end BroadLvm6XFront
