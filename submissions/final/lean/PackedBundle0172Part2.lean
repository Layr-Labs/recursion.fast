import LvmQKeccakConst
import LvmKeccakCallerTape
import PackedBundle0090Part2
import PackedBundle0135
import LvmQSigLeafSound
import LvmQAsmLay
import PackedBundle0129Part1
import PackedBundle0090Part1
import LvmQSigPre
import LvmSelfEval

section BroadPackedBundle0171

section ScopeLvm6QSig
-- New for lvm6 (WP CA). `Q_sig` at v6: season 1's two walks (roll #33's `qsigSC`: the child's
-- signature `σ'` on its trace digest, then the node's own `σ_leaf` on `traceDigest []`, both read from
-- `STREAM`), after a header copy that puts the child's v6 `HDR` words where season 1's `header` reads them.

/-!
# `Q_sig` at v6 (CA-3)

Season 1's child walk `qsigNoSl I` checks the child's header at the cells `I.hd + {0, 1…4, 5…8, 13,
14…17}` (`b`, `vk`, `c'`, `n`, `h`: season 1's header layout, `ChildOkS`). At v6 the child's header is
the seed query's `HDR` (FORMAT6 §2), at other stream words. **`hdrCopy6`** asserts, gated by the node
flag, that those cells equal the stream words of the seed's `HDR` (FORMAT6 v2.5: stream word `hdrW k = 11 + k`
for `HDR` word `k`; the same cells `Q_link` reads as the seed entry's words, `seedLane_hdrW`): `b` (word 1), `n`
(word 2), `h` (words 3–6), `c'` (words 7–10), `vk` (words 11–14); and that `HDR` word 0 is the magic and
`n = 2^18`. Then **`qsig6`** runs `qsigSC` (both walks, unchanged).

**`qsig6_sound`**: with the gate on and the walks' `KS` and `BITS` hypotheses (CB's sponge batch,
CD's `BITS` table), the child's signature verifies on the digest cells, `σ_leaf` verifies on
`traceDigest []`, `ChildOkS` holds on the copy, and the copies, the magic and `n = 2^18` hold.
No proof of the walks is redone: `qsigNoSl_sound` and `qSigLeaf_sound` are season 1's.
-/

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig

/-- The magic word as a `K` constant (bytes `53 6C 76 6D 36 00 00 01`, little-endian). -/
def magicK : FK := w64 0x010000366D766C53

/-- `n = 2^17` as a `K` constant (P17-freeze §2.1). -/
def nStarK : FK := w64 0x20000

/-- The copies `(cell of season 1's header, stream cell)`: `b`, `vk`, `c'`, `n`, `h`. -/
def hdrPairs6 (hd sb : ℕ) : List (ℕ × ℕ) :=
  [(hd, sb + hdrW 1)] ++ (List.range 4).map (fun l => (hd + 1 + l, sb + hdrW 11 + l)) ++
    (List.range 4).map (fun l => (hd + 5 + l, sb + hdrW 7 + l)) ++ [(hd + 13, sb + hdrW 2)] ++
    (List.range 4).map (fun l => (hd + 14 + l, sb + hdrW 3 + l))

/-- **The header copy**, gated by the flag `fg`: the copies, the magic, `n = 2^17`. -/
def hdrCopy6 (hd sb fg : ℕ) : BM Unit := do
  let _ ← seqAll ((hdrPairs6 hd sb).map fun pr => assertEq (kc pr.1) (kc pr.2) (kc fg))
  assertEqK (kc (sb + hdrW 0)) magicK (kc fg)
  assertEqK (kc (hd + 13)) nStarK (kc fg)

/-- **`Q_sig` at v6**: the header copy (stream cells from `sb`), then both walks. -/
def qsig6 (I Il : SigIn) (sb : ℕ) : BM (SigOut × WalkC) := do
  hdrCopy6 I.hd sb I.flag
  qsigSC I Il

/-! ## The header copy's rows -/

section
variable {c : Ctx} {M : Mem}

theorem assertEqK_spec' {a g : ℕ} {k : FK} {p : Ptr} (h : Ok c M (assertEqK (kc a) k (kc g)) p)
    (hg : M.k g = 1) : M.k a = k := by
  obtain ⟨h, hA⟩ := h
  rw [assertEqK, hold_bind] at h
  rw [assertEqK, assert_bind] at hA
  have h1 := linK_spec h.1
  have h2 := assert0K_spec (a := p.k) hA.2
  rw [hg, one_mul, h1, zero_mul, add_zero] at h2
  have := congrArg (· + k) h2
  simpa [add_assoc, FK.add_self] using this

end

end Lvm6.Q

end ScopeLvm6QSig

end BroadPackedBundle0171

section BroadPackedBundle0172Part2
section ScopeLvm6QSigHdr
-- New for lvm6 (WP CA). From `qsig6_sound`'s cell facts to the trace-level `ChildHdr6` on the stream's
-- decoded trace (season 1's `hdrBridgeS`, re-done on `decode6` instead of the reassembled proof).

/-!
# The child's header, from cells to the trace (CA-3)

**`childHdr6_of_cells`**: if the stream cells from `sb` hold the stream words, the header copy's facts
hold (`hdrCopy6_spec`) and season 1's `ChildOkS` holds on the copy, then the decoded trace's `HDR`
passes `ChildHdr6` for the statement in the cells `I.cL`.
-/

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Loop Lvm.Replay Lvm.QLink Lvm.QSig Lvm.Wots

/-- Entry 0 (`q₀`) takes the stream's bytes 1–47. -/
theorem slen1 {P : List PE6} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length) :
    slenS ((P.map PE6.len).take 1) = 47 := by
  cases P with
  | nil => simp at hP
  | cons e es => simp only [List.getD_cons_zero] at h0; simp [slenS, h0]

theorem lens1 {P : List PE6} (hP : 2 ≤ P.length) : (P.map PE6.len).getD 1 0 = (P.getD 1 default).len := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  simp

theorem seed_entry {P : List PE6} {ws : List Word} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length) :
    (decode6 P ws).getD 1 dflt = entryAt (wordsBytes ws) 48 (P.getD 1 default).len := by
  rw [decode6, readEntries_getD _ _ _ _ (by simp; omega), slen1 h0 hP, lens1 hP]

/-- Byte `j` of the seed's `HDR` is stream byte `88 + j` (the seed's query starts at byte 56; FORMAT6
v2.5: `HDR` follows `a₀`). -/
theorem hdr_getD {P : List PE6} {ws : List Word} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length)
    {j : ℕ} (hj : 32 + j < (P.getD 1 default).len) :
    (hdrOf6 (decode6 P ws)).getD j 0 = (wordsBytes ws).getD (88 + j) 0 := by
  rw [hdrOf6, qOf, seed_entry h0 hP, entryAt, bl_mk, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_take, if_pos hj, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  congr 1
  omega

/-- Eight bytes of a word, read back little-endian. -/
theorem le8_word (x : ℕ) (hx : x < 2 ^ 64) :
    ((List.range 8).map fun t => (x / 256 ^ t % 256).toUInt8.toNat * 2 ^ (8 * t)).sum = x := by
  have e : ∀ y : ℕ, y.toUInt8.toNat = y % 256 := fun y => by simp [Nat.toUInt8]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_append, List.sum_append, e]
  norm_num
  omega

theorem lw_lt64 (ws : List Word) (j : ℕ) : lw ws j < 2 ^ 64 := (ws.getD j 0).isLt

/-- `HDR` word `k` read little-endian is stream word `hdrW k`. -/
theorem le8_hdr {P : List PE6} {ws : List Word} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length)
    {k : ℕ} (hk : 32 + 8 * k + 8 ≤ (P.getD 1 default).len) :
    le8 (hdrOf6 (decode6 P ws)) (8 * k) = lw ws (hdrW k) := by
  unfold le8
  rw [← le8_word (lw ws (hdrW k)) (lw_lt64 _ _)]
  congr 1
  apply List.map_congr_left
  intro t ht
  have ht8 := List.mem_range.mp ht
  rw [hdr_getD h0 hP (by omega), show 88 + (8 * k + t) = 8 * hdrW k + t by simp [hdrW, seedW]; omega,
    byte_of_lane ws _ _ ht8]

/-- `HDR` bytes `8k … 8k + 31` as a digest are the four stream words from `hdrW k`, as `digAt` reads
them from cells holding the words. -/
theorem dig32_hdr {P : List PE6} {ws : List Word} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length)
    {k : ℕ} (hk : 32 + 8 * k + 32 ≤ (P.getD 1 default).len) {v : ℕ → FK} {a : ℕ}
    (hv : ∀ l < 4, v (a + l) = laneK ws (hdrW k + l)) :
    dig32 (hdrOf6 (decode6 P ws)) (8 * k) = digAt v a := by
  apply Vector.ext
  intro x hx
  simp only [dig32, Vector.getElem_ofFn, digAt]
  rw [digOfW_get _ hx, hdr_getD h0 hP (by omega),
    show 88 + (8 * k + x) = 8 * (hdrW k + x / 8) + x % 8 by simp [hdrW, seedW]; omega,
    byte_of_lane ws _ _ (Nat.mod_lt _ (by norm_num)), hv _ (by omega), byteW_toNat _ (Nat.mod_lt _ (by norm_num)),
    laneK_val]
  exact toUInt8_mod _

end Lvm6.Q

end ScopeLvm6QSigHdr

section ScopeLvmQTypedBits
-- New for lvm2 (roll 8 = B1, B1-Q; B-DES §1.1, B1-P1P2 §5.3): `BITS` as typed rows. A `BITS` class (WP-12's
-- `BSpec`, the bus's auxiliary table) becomes auxiliary constraint blocks of the typed layout (`Lay.aux`,
-- `LvmTypedLayout.ABlk`): the 64 bit words are free committed words, the word and the outputs are program cells.
-- Reuses `BSpec` (`LvmBitsTab`), `bspecs` (`LvmQAsmTabs`), `BOut.coef`, `wt` (`LvmBits`).

/-!
# `BITS` as typed rows

A class `S` with `n` real rows becomes, per **chunk** `[x₀, x₀ + 2^l)` of its real rows on which every cell function
(`wc`, `oc j`) is affine, one auxiliary block of `2^l` iterations (`BSpec.chunks`: the binary pieces of `[0, n)`,
halved until affine; no padding row, so no extrapolated cell is constrained). Its rows, at iteration `j` (row
`x = x₀ + j`), bit `z`'s word being `bw + 64 x + z`:

* **booleanity** `β_z·β_z + β_z = 0` (`A`, `B`, `D` on the bit word), `z < 64`;
* **the word** (when `rd`): `w + Σ_z x^z·β_z = 0` (`D` on the cell `wc x` and the bit words);
* **output `j`**: `oc_j + Σ_z coef_j(z)·β_z = 0` (`D`).

These are WP-12's `Row.Constraints` and `Row.out` (`LvmBits.row_sound` gives the outputs from them); the bus's
reads, counts and address columns are gone. Rows: `64 + [rd] + |outs|` per class row [exact].

* **`BSpec.ablks S bw`**: the blocks of class `S`, its bits from word `bw`.
* **`bitsAux C bw`**: the node program's classes (`bspecs`: Q_sig's six, the lane classes, `s'`, the PoW fields),
  class `k`'s bits from `bw k` (the layout solver's).
-/

set_option autoImplicit false

namespace Lvm.QTyped

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QAsm

/-- `f` is affine on `[x₀, x₀ + 2^l)`: its value at `x₀` and its step. -/
def affOn (f : Nat → Nat) (x₀ l : Nat) : Option (Nat × Nat) :=
  let b := f x₀
  let s := f (x₀ + 1) - b
  if l = 0 then some (b, 0)
  else if b ≤ f (x₀ + 1) ∧ (List.range (2 ^ l)).all (fun j => f (x₀ + j) == b + s * j) then some (b, s) else none

/-- The address of a cell function on a chunk (`K` memory). -/
def cellAddr (f : Nat → Nat) (x₀ l : Nat) : Addr :=
  match affOn f x₀ l with
  | some (b, s) => ⟨.K, b, [s]⟩
  | none => ⟨.K, f x₀, [0]⟩

/-- Bit `z`'s word at iteration `j` of the chunk at `x₀`: `bw + 64 (x₀ + j) + z`. -/
def bitOp (bw x₀ z : Nat) : AOp := .word (bw + 64 * x₀ + z) 64

/-- The rows of a chunk. -/
def _root_.Lvm.BitsTab.BSpec.chunkRows (S : BSpec) (bw x₀ l : Nat) : List ARow :=
  ((List.range 64).map fun z => (⟨[(0, bitOp bw x₀ z, 1), (1, bitOp bw x₀ z, 1), (2, bitOp bw x₀ z, 1)]⟩ : ARow)) ++
  (if S.rd then [⟨(2, .cell (cellAddr S.wc x₀ l), 1) ::
      (List.range 64).map fun z => (2, bitOp bw x₀ z, FE.ofK (wt z))⟩] else []) ++
  (List.range S.outs.length).map fun j =>
    ⟨(2, .cell (cellAddr (S.oc j) x₀ l), 1) ::
      ((List.range 64).filter fun z => (S.out j).coef z != 0).map fun z => (2, bitOp bw x₀ z, FE.ofK ((S.out j).coef z))⟩

end Lvm.QTyped

end ScopeLvmQTypedBits

section ScopeLvm6NodeBitsBlk
-- New for lvm6 (PORT17 L2: split from `Lvm6NodeBits`, WP NODE3 F2). A `BITS` class row as the layout's two aux
-- blocks (`boolBlk6`, `outBlk6`), without `Lvm6NodeBits`' imports (the node theorem's modules), so the exporter's
-- layout solve (`Lvm6NodeLaySolve`) builds before N1.

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits

/-- **Row `x` of class `S`'s rows** (one iteration; bit `z`'s word `w + z`): `S`'s chunk rows at the single row `x`
(`LvmQTypedBits`): 64 booleanity rows, then the word row (when `rd`) and the output rows. -/
def rowRows6 (S : BSpec) (w x : ℕ) : List ARow :=
  BSpec.chunkRows ⟨S.τ, 1, S.outs, S.rd, fun _ ↦ S.wc x, fun j _ ↦ S.oc j x, S.pl, 0, by intros; omega⟩ w 0 0

/-- **The booleanity block of row `x`** (its 64 booleanity rows: exactly `2^6` slots, no padding). -/
def boolBlk6 (S : BSpec) (w x : ℕ) : ABlk := ⟨0, (rowRows6 S w x).take 64⟩

/-- **The word/output block of row `x`** (the word row and the output rows, on the booleanity block's bit words). -/
def outBlk6 (S : BSpec) (w x : ℕ) : ABlk := ⟨0, (rowRows6 S w x).drop 64⟩

end Lvm6.Node.Dep

end ScopeLvm6NodeBitsBlk
end BroadPackedBundle0172Part2
