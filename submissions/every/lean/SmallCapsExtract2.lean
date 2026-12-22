-- New for M-c3x (C7 stage 2, item 2): the extractor's program at the stage-2 layout (140,660-byte compact proofs,
-- 165,408-byte raw proofs, the stage-2 message map `msg2`). Copies of `SmallCapsExtractLayout` and
-- `SmallCapsExtractProgram`'s compact branch and of `Lvm6XFill18`'s table; nothing existing is changed.
import SmallCapsExtractProgram
import SmallCapsResourceFrontSize
import SmallCapsMsg2
import SmallCapsFallback2

/-!
# The extractor at stage 2

Stage 2 moves region 1's end from 61,944 to 52,656; everything behind it lies 6,128 bytes earlier in the raw proof,
and the openings (regions 2, 3 and the tail) keep their sizes. So the compact front keeps the shifts 50,400 /
82,784 / 103,200 of `localOffset`, with the region bounds of the stage-2 layout (`SmallCapsS2V.layout2`'s
`frames`):

| region | raw bytes | front bytes |
|---|---|---|
| 1 | [0, 52656) | same |
| 2 (opening 0's tail part) | [103056, 103696) | [52656, 53296) |
| 3 | [136080, 144632) | [53296, 61848) |
| tail | [165048, 165408) | [61848, 62208) |

* **`localOffset2`**, **`layoutWord2`**, **`allowedMsg2`**, **`msgs2_kept`** (every stage-2 message lies in a kept
  region, `decide +kernel`), **`layoutWord2_local`**.
* **`compactMsg2`**, **`chainEntry2`**, **`chainTable2`**, **`chainCut2`** (= `nCh2 − 9`: the nine tail rounds),
  **`compactTable2`**, **`ckCopies2`**/**`sdCk2`** (the checkpoint at `ckByte2`), **`compactChain2`**.
* **`capW2`** (a level's cap as a raw tape word, from `vS2`'s schedule), **`compactCapBase2`**.
* **`recoverPacked2`** (stored words, then the 739 coded fields at `streamBase2`), **`compactFront2`**.
* The fill: **`ND2`** (the opening's first event at stage 2), **`reqs2`** (today's requests with the event
  index moved from `ND` to `ND2`; the openings are unchanged), **`srcsD2`**, **`fillTab2`**,
  **`relocatedSource2`**, **`layeredFillTab2`**, **`layeredFill2`**.
* **`layeredDec2`**, **`layeredIR2`**, **`layeredExt2`**: today's assembly with the compact branch, the parse size
  and the fill replaced; the fallback branch at stage 2 (M-c7e: `fallbackFront2`, `checkFallbackSize2` at
  268,352 bytes, front words at `layoutWord2`, chain `chainTable2`, caps `capW2`); `descentBody` and `layeredOut`
  are today's (the descent reads the
  fill destinations `FDep` and the caps' rows, whose geometry `vS2.levs = P17.levs` keeps).
-/

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCapsX2

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open Multiproof.SmallCaps
open Multiproof.SmallCaps2 (vS2 msgs2 msg2 nCh2 packedBytes2 ckByte2 ckChain2 streamBase2 frontSlots2
  staticSlots2 codedSlots2)
open ShortFrontAligned (recoverList denseChainK denseBase)

/-! ## The layout -/

def localOffset2 (off : Nat) : Nat :=
  if off < 52656 then off
  else if off < 103696 then off - 50400
  else if off < 144632 then off - 82784
  else off - 103200

/-- The raw word of front word `j` at stage 2. -/
def layoutWord2 (j : Nat) : Nat :=
  if j < 6582 then j
  else if j < 6662 then j + 6300
  else if j < 7731 then j + 10348
  else j + 12900

def allowedMsg2 (m : Nat × Nat) : Prop :=
  m.2 = 0 ∨ (m.1 % 8 = 0 ∧ m.2 % 8 = 0 ∧
    ((m.1+m.2 ≤ 52656) ∨
      (103056 ≤ m.1 ∧ m.1+m.2 ≤ 103696) ∨
      (136080 ≤ m.1 ∧ m.1+m.2 ≤ 144632) ∨
      (165048 ≤ m.1 ∧ m.1+m.2 ≤ 165408)))

instance (m : Nat × Nat) : Decidable (allowedMsg2 m) := by
  unfold allowedMsg2
  infer_instance

-- M-hr: the messages' check and their count in one kernel evaluation of `msgs2` (`nCh2_eq` reads the count).
theorem msgs2_checks : msgs2.all (fun m => decide (allowedMsg2 m)) = true ∧ msgs2.length = 891 := by
  decide +kernel

/-- **Every stage-2 message lies in a region the compact front keeps.** -/
theorem msgs2_kept : msgs2.all (fun m => decide (allowedMsg2 m)) = true :=
  msgs2_checks.1

theorem layoutWord2_local {m : Nat × Nat} (kept : allowedMsg2 m) (nonzero : m.2 ≠ 0)
    {j : Nat} (hj : j < m.2/8) :
    localOffset2 m.1 % 8 = 0 ∧ localOffset2 m.1/8+j < 7776 ∧
    layoutWord2 (localOffset2 m.1/8+j) = m.1/8+j := by
  obtain ⟨ha, hl, ranges⟩ := kept.resolve_left nonzero
  rcases ranges with h | h | h | h
  · have h₁ : m.1 < 52656 := by omega
    have h₂ : m.1 / 8+j < 6582 := by omega
    simp [localOffset2, h₁, layoutWord2, h₂, ha]
    omega
  · have a : ¬ m.1 < 52656 := by omega
    have b : m.1 < 103696 := by omega
    have x : ¬ (m.1-50400)/8+j < 6582 := by omega
    have y : (m.1-50400)/8+j < 6662 := by omega
    simp [localOffset2, a, b, layoutWord2, x, y]
    omega
  · have a : ¬ m.1 < 52656 := by omega
    have b : ¬ m.1 < 103696 := by omega
    have c : m.1 < 144632 := by omega
    have x : ¬ (m.1-82784)/8+j < 6582 := by omega
    have y : ¬ (m.1-82784)/8+j < 6662 := by omega
    have z : (m.1-82784)/8+j < 7731 := by omega
    simp [localOffset2, a, b, c, layoutWord2, x, y, z]
    omega
  · have a : ¬ m.1 < 52656 := by omega
    have b : ¬ m.1 < 103696 := by omega
    have c : ¬ m.1 < 144632 := by omega
    have x : ¬ (m.1-103200)/8+j < 6582 := by omega
    have y : ¬ (m.1-103200)/8+j < 6662 := by omega
    have z : ¬ (m.1-103200)/8+j < 7731 := by omega
    simp [localOffset2, a, b, c, layoutWord2, x, y, z]
    omega

/-! ## The chain scan -/

def compactMsg2 (p : Nat) : Nat × Nat :=
  let m := msg2 p
  (if m.2 = 0 then 0 else localOffset2 m.1, m.2)

def chainEntry2 (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0]
  else [toWord (32+(compactMsg2 p).2), toWord (5+(compactMsg2 p).1/8), 0, 0]

def chainTable2 : List Word := (List.range (nCh2+1)).flatMap chainEntry2

theorem nCh2_eq : nCh2 = 892 := by
  rw [show nCh2 = msgs2.length + 1 from rfl, msgs2_checks.2]

/-- The chain positions from `chainCut2` on are the nine tail rounds (derived words only). -/
def chainCut2 : Nat := 883

theorem chainCut2_eq : chainCut2 + 9 = nCh2 := by rw [nCh2_eq] <;> rfl

def compactTable2 : List Word := (List.range (chainCut2+1)).flatMap chainEntry2

theorem chainTable2_prefix_length (n : Nat) : ((List.range n).flatMap chainEntry2).length = 4*n := by
  have each : ∀ p, (chainEntry2 p).length = 4 := fun p => by unfold chainEntry2; split <;> rfl
  rw [List.length_flatMap]
  simp only [each, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

theorem compactTable2_length : compactTable2.length = 4*(chainCut2+1) :=
  chainTable2_prefix_length _

def ckTl2 : Nat := 32+(compactMsg2 (ckChain2+1)).2

def ckOff2 : Nat := 5+(compactMsg2 (ckChain2+1)).1/8

/-- The checkpoint's four tape words at stage 2. -/
def ckCopies2 : List (Bool × Nat × Nat) :=
  [(false, 5 + ckByte2/8, hB), (false, 5 + ckByte2/8 + 1, hB + 1), (false, 5 + ckByte2/8 + 2, hB + 2),
    (false, 5 + ckByte2/8 + 3, hB + 3)]

def sdCk2 : XIR := cpsIR ckCopies2

/-- **The chain scan of a compact stage-2 proof**: from position `ckChain2+1` with the checkpoint as the state, up
to position `chainCut2-1`. -/
def compactChain2 : XIR :=
  denseChainK (posL packedBytes2) chainCut2 compactTable2 sdCk2 (ckChain2+1) ckTl2 ckOff2

/-! ## The caps and the front -/

/-- Level `i`'s cap as a raw tape word at stage 2: `5 + off/8`, `off` its byte offset in the raw proof. -/
def capW2 (i : Nat) : Nat :=
  5 + (Lvm6.V.hdrLen vS2 +
    Lvm6.V.bytesOf Lvm6.Ride.L17 (vS2.sched.takeWhile fun it => decide (it ≠ Lvm6.V.Item.cap i))) / 8

def compactCapBase2 (i : Nat) : Nat :=
  let j := localOffset2 (8*(capW2 i-5))/8
  5+(frontSlots2.getD j (0,0)).1/8

/-- Restore the stored words, then decode the coded fields (stage 2). -/
def recoverPacked2 : XIR := .seq (recoverList staticSlots2) (NonceCode.decodeFront streamBase2 codedSlots2)

def compactFront2 : XIR := layeredFront (posL packedBytes2) recoverPacked2 compactChain2 compactCapBase2

/-! ## The fallback branch at stage 2 (M-c7e, item C: the fallback form at 268,352 bytes) -/

/-- The front words of a stage-2 fallback proof: front word `i` is the raw proof's word `layoutWord2 i`. -/
def fallbackSlots2 : List ((Nat × Nat) × Nat) :=
  (List.range 7776).map fun i => ((8*layoutWord2 i, 8), i)

def recoverFallback2 : XIR := recoverList fallbackSlots2

/-- The chain scan of a stage-2 fallback proof: from the seed (the proof carries every word). -/
def fallbackChain2 : XIR := ShortFrontAligned.denseChain (posL answerFallbackBytes2) nCh2 chainTable2 sd6

def fallbackFront2 : XIR := layeredFront (posL answerFallbackBytes2) recoverFallback2 fallbackChain2 capW2

/-- The fallback size test at stage 2 (`answerFallbackBytes2` = 268,352). -/
def checkFallbackSize2 : XIR :=
  .blk [.const rK (toWord answerFallbackBytes2), .op .eq rK rLen rK,
    .op .or rB0 rIsSz rK]

theorem sizeIR_check2 : sizeIR checkFallbackSize2 = 5 := rfl

/-! ## The fill -/

/-- **The sources of the stage-2 replay's events**, from π offset `hdrLen` and chain position 1. -/
def srcsD2 : List Src :=
  srcsOp (V.capOfL vS2.levs) (V.occL vS2.levs) tPD [] (V.widths vS2.sched) (Lvm6.V.hdrLen vS2) 1
    (opsOf vS2.levs vS2.sched)

/-- The opening's first event in the stage-2 history. -/
def ND2 : Nat := (opsOf vS2.levs vS2.sched).length - opsG.length

/-- **The requests at stage 2**: today's, with the opening's first event at `ND2`. -/
def reqs2 : List (Nat × Nat) := reqs.map fun r => (r.1 - ND + ND2, r.2)

def fillTab2 : List (Bool × Nat × Nat) := reqs2.flatMap fun r ↦ cpOf (srcsD2.getD r.1 default) r.2

def relocatedSource2 (e : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if e.1 then e
  else (true,denseBase+localOffset2 (8*(e.2.1-5))/8,e.2.2)

def layeredFillTab2 : List (Bool × Nat × Nat) := fillTab2.map relocatedSource2

def layeredFill2 : XIR := cpsIR layeredFillTab2

/-! ## The program -/

def layeredDec2 (desc : XIR) : XIR :=
  .seq (.ite rIsSz compactFront2 fallbackFront2) (.seq layeredFill2 (.seq desc layeredOut))

def layeredIR2 (desc : XIR) : XIR :=
  .seq (parseIR packedBytes2) (.ite rIsK
    (.seq checkFallbackSize2 (.ite rB0 (layeredDec2 desc) (.blk [])))
    wIR)

def layeredExt2 (desc : XIR) : XProg := toProg mem6 mpwX (layeredIR2 desc)

end Multiproof.SmallCapsX2
