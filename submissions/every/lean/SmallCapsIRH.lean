-- New for every H(0) (Δ6 step 6): the extractor IR builder `layeredIRWith` over its data `XData` (the leader's
-- `layeredIR` is its instance at `XLeader`, a control), the chain's schedule-map templates (`msgsAt`, `nChAt`,
-- `fsQAt`), the front's layout templates (`wordAt`, `localOffAt`, `allowedAt`, `wordAt_local`), the H(0) cap words
-- `capWH`, and the front interface `FrontReadyAt` between the front, the fill and the descent.
import SmallCapsExtractProgram
import SmallCapsFrontSem
import SmallCapsLayoutH
import Lvm6P17MemoSH

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (denseChain denseBase)

/-! ## The builder -/

/-- **The fallback-size test at `fb` bytes** (`checkFallbackSize` at `fb`): `rB0 := rIsSz ∨ (rLen = fb)`. -/
def checkSizeAt (fb : Nat) : XIR :=
  .blk [.const rK (toWord fb), .op .eq rK rLen rK, .op .or rB0 rIsSz rK]

/-- **The front of an extractor IR** (`layeredFront` with its chain's length `nCh` and table `table`): index the
log at the tape position `pos`, recover the dense front (`recover`), reset the dense registers, replay the chain and
read the three levels' rows from their caps at tape words `caps i`. -/
def layeredFrontWith (pos : Nat) (recover : XIR) (nCh : Nat) (table : List Word) (caps : Nat → Nat) : XIR :=
  .seq (idxIR4 bX6 pos) (.seq recover (.seq resetDense (.seq (denseChain pos nCh table sd6) (layeredReads pos caps))))

/-- **The data of a layered extractor IR**: the compact proof's size `packed`, the fallback proof's size
`fallbackBytes`, the compact and fallback fronts, the fill and the output. -/
structure XData where
  /-- The compact proof's size (the parse flags proofs of this size). -/
  packed : Nat
  /-- The fallback proof's size. -/
  fallbackBytes : Nat
  /-- The compact proof's front. -/
  compactFront : XIR
  /-- The fallback proof's front. -/
  fallbackFront : XIR
  /-- The fill of the descent's front heap. -/
  fill : XIR
  /-- The witness output. -/
  out : XIR

/-- **The layered extractor IR on the data `d` and the descent `desc`** (`layeredIR` on `d`): parse at `d.packed`;
on a kind byte, test the fallback size, and on either size run the front its size selects, the fill, the descent
and the output; otherwise the witness-sending decoder `wIR`. -/
def layeredIRWith (d : XData) (desc : XIR) : XIR :=
  .seq (parseIR d.packed) (.ite rIsK
    (.seq (checkSizeAt d.fallbackBytes) (.ite rB0
      (.seq (.ite rIsSz d.compactFront d.fallbackFront) (.seq d.fill (.seq desc d.out))) (.blk [])))
    wIR)

/-- **The leader's data**: its sizes, fronts, fill and output. -/
def XLeader : XData :=
  ⟨packedBytes, answerFallbackBytes, compactFront, fallbackFront, layeredFill, layeredOut⟩

/-! ## The chain at a schedule map -/

/-- **The chain's messages** (`msgs6` at the schedule map `schedOf`): the seed, then the schedule's draws. -/
def msgsAt (schedOf : Shape → List V.Item) (sh : Shape) : List (ℕ × ℕ) :=
  seedMsg6 sh :: msgsAux sh.levs (schedOf sh) (hdrLen sh) 0

/-- The message of chain position `p ≥ 1` (`msg6` at `schedOf`). -/
def msgAt (schedOf : Shape → List V.Item) (sh : Shape) (p : ℕ) : ℕ × ℕ := (msgsAt schedOf sh).getD (p - 1) (0, 0)

/-- The chain's length (`nCh6` at `schedOf`): `q₀` and one per message. -/
def nChAt (schedOf : Shape → List V.Item) (sh : Shape) : ℕ := (msgsAt schedOf sh).length + 1

/-- **The query of chain position `p`** (`fsQ6` at `schedOf`), the previous answer being `a`. -/
def fsQAt (schedOf : Shape → List V.Item) (sh : Shape) (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then Lvm.FS.toQ V.q06
  else digestBytes a ++ π.extract (msgAt schedOf sh p).1 ((msgAt schedOf sh p).1 + (msgAt schedOf sh p).2)

/-! ## The front at a layout -/

/-- **The four front regions of a layout**, `(start, stop, dest)` each without region 0's start and dest. -/
structure Regs where
  (e0 s1 e1 d1 s2 e2 d2 s3 e3 d3 : Nat)

/-- **A layout's regions as `Regs`** (zeros unless the layout has four regions). -/
def regsOf (y : Layout) : Regs :=
  match y.regions with
  | [(_, e0, _), (s1, e1, d1), (s2, e2, d2), (s3, e3, d3)] => ⟨e0, s1, e1, d1, s2, e2, d2, s3, e3, d3⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- **The raw word of front word `j`** at the layout `y` (`layoutWord` at `y`). -/
def wordAt (y : Layout) (j : Nat) : Nat :=
  let r := regsOf y
  if j < r.d1 / 8 then j
  else if j < r.d2 / 8 then j + (r.s1 - r.d1) / 8
  else if j < r.d3 / 8 then j + (r.s2 - r.d2) / 8
  else j + (r.s3 - r.d3) / 8

/-- **The front offset of the raw offset `off`** at the layout `y` (`localOffset` at `y`). -/
def localOffAt (y : Layout) (off : Nat) : Nat :=
  let r := regsOf y
  if off < r.e0 then off
  else if off < r.e1 then off - (r.s1 - r.d1)
  else if off < r.e2 then off - (r.s2 - r.d2)
  else off - (r.s3 - r.d3)

/-- **A message the compact chain can read** at the layout `y` (`allowedMsg` at `y`): empty, or lane-aligned
inside one front region. -/
def allowedAt (y : Layout) (m : Nat × Nat) : Prop :=
  let r := regsOf y
  m.2 = 0 ∨ (m.1 % 8 = 0 ∧ m.2 % 8 = 0 ∧
    ((m.1+m.2 ≤ r.e0) ∨ (r.s1 ≤ m.1 ∧ m.1+m.2 ≤ r.e1) ∨ (r.s2 ≤ m.1 ∧ m.1+m.2 ≤ r.e2) ∨
      (r.s3 ≤ m.1 ∧ m.1+m.2 ≤ r.e3)))

instance (y : Layout) (m : Nat × Nat) : Decidable (allowedAt y m) := by unfold allowedAt; infer_instance

/-- **The region facts the front proofs use**: the regions are ordered and lane-aligned, each placed after the
previous in the front, and the front has `fb` bytes. -/
def RegsOk (r : Regs) (fb : Nat) : Prop :=
  r.d1 = r.e0 ∧ r.e0 ≤ r.s1 ∧ r.s1 ≤ r.e1 ∧ r.d2 = r.d1 + (r.e1 - r.s1) ∧ r.e1 ≤ r.s2 ∧ r.s2 ≤ r.e2 ∧
  r.d3 = r.d2 + (r.e2 - r.s2) ∧ r.e2 ≤ r.s3 ∧ r.s3 ≤ r.e3 ∧ fb = r.d3 + (r.e3 - r.s3) ∧
  r.e0 % 8 = 0 ∧ r.s1 % 8 = 0 ∧ r.e1 % 8 = 0 ∧ r.s2 % 8 = 0 ∧ r.e2 % 8 = 0 ∧ r.s3 % 8 = 0 ∧ r.e3 % 8 = 0

instance (r : Regs) (fb : Nat) : Decidable (RegsOk r fb) := by unfold RegsOk; infer_instance

/-- **A readable message's words are the front's** at every layout with ok regions (`layoutWord_local` at `y`):
its front offset is aligned, its words lie in the front and map back to its raw words. -/
theorem wordAt_local (y : Layout) (hy : RegsOk (regsOf y) y.frontBytes) {m : Nat × Nat}
    (kept : allowedAt y m) (nonzero : m.2 ≠ 0) {j : Nat} (hj : j < m.2/8) :
    localOffAt y m.1 % 8 = 0 ∧ localOffAt y m.1/8+j < y.frontBytes/8 ∧
    wordAt y (localOffAt y m.1/8+j) = m.1/8+j := by
  unfold allowedAt at kept
  unfold localOffAt wordAt
  generalize regsOf y = r at *
  generalize y.frontBytes = fb at *
  obtain ⟨e0, s1, e1, d1, s2, e2, d2, s3, e3, d3⟩ := r
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, a0, a1, a2, a3, a4, a5, a6⟩ := hy
  dsimp only at *
  obtain ⟨ha, hl, ranges⟩ := kept.resolve_left nonzero
  rcases ranges with h | h | h | h <;> split_ifs <;> omega

/-- The H(0) layout's regions are ok. -/
theorem regsOk_H : RegsOk (regsOf layoutH) layoutH.frontBytes := by decide

/-! ## The H(0) caps and the front interface -/

/-- **The H(0) cap words**: level `i`'s cap at tape word `5 + off/8`, `off` its byte offset in the H(0) raw proof
(`824`, `57352`, `109752`; `capWH_sched` checks them against the H(0) schedule). Levels past `2` are unread. -/
def capWH : ℕ → ℕ
  | 0 => 108
  | 1 => 7174
  | _ => 13724

/-- **The caps' byte offsets in a raw proof** `(level, offset)`, in schedule order, the walk starting at `off`. -/
def capOffs (L : List V.Lev) : List V.Item → Nat → List (Nat × Nat)
  | [], _ => []
  | .cap i :: r, off => (i, off) :: capOffs L r (off + V.bytesI L (.cap i))
  | it :: r, off => capOffs L r (off + V.bytesI L it)

/-- **The H(0) cap words are the H(0) schedule's.** -/
theorem capWH_sched :
    (capOffs P17H.levs (sched6H P17H) (hdrLen P17H)).map (fun e => (e.1, 5 + e.2 / 8)) =
      [(0, capWH 0), (1, capWH 1), (2, capWH 2)] := by
  rw [sched6H_P17H_eq]
  decide +kernel

/-- **The front is ready** at the layout `y`, the schedule map `schedOf` at `sh` and the cap words `capW`
(`FrontReady` at its slots): the three levels' rows the log holds under the raw proof's caps are at `wB6 i`, the
chain's answers at `ansB`, and the raw proof's front words (`wordAt y`) at `denseBase`. -/
def FrontReadyAt (y : Layout) (schedOf : Shape → List V.Item) (sh : Shape) (capW : ℕ → ℕ)
    (M : Mem) (raw : Proof) (L : Log) : Prop :=
  (∀ i < 3, ∀ p < 2^ht6 i, ∀ t < occ6 i,
    rdK M (wB6 i+occ6 i*p+t) = (rows6 i L (capOf6 raw (8 * (capW i - 5)) (lv6 i)) p).getD t 0) ∧
  (∀ p < nChAt schedOf sh, ∀ a, fmAns (fsQAt schedOf sh raw) zeroDL L p = some a → ∀ m < 4,
    rd M (ansB+4*p+m) = (packBytes a.toList).getD m 0) ∧
  (∀ j < y.frontBytes / 8, rd M (denseBase+j) = (packBytes raw.data.toList).getD (wordAt y j) 0)

/-- **The H(0) front is ready** (`FrontReadyAt` at the H(0) layout, schedule map, shape and cap words). -/
abbrev FrontReadyH : Mem → Proof → Log → Prop := FrontReadyAt layoutH sched6H P17H capWH

end Multiproof.SmallCaps
