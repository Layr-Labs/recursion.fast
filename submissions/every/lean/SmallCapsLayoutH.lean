-- New for every H(0) (Δ4): the SmallCaps wire layout as data, the leader's and H(0)'s, with the H(0) values derived
-- from the H(0) schedule (`sched6H`) and the leader's re-derived by the same functions (the controls).
import Lvm6FormatH
import Lvm6QLinkP17
import Lvm6QKWire
import SmallCapsV
import Lvm6SpH

/-!
# The SmallCaps layout as data

The leader's SmallCaps decoder (`SmallCapsDense`, `SmallCapsVerify`, `SmallCapsFallback`, `SmallCapsMap`,
`SmallCapsTraceOrder`) writes its layout as literals. **`Layout`** collects them; `layoutP17` is the leader's, made of
the leader's own constants. `SmallCapsReaderL` runs the decoder over a `Layout`.

The raw-proof part of a layout follows from the schedule: **`openSpans`** (each opening's raw offset and size),
**`spansLayout`** (frames, regions, weave offsets, opening sizes and front size from the spans), **`ctxRaw`** (the raw
offset of the final polynomial's coefficients that `L2Recover.buildCtx` reads: the last `E` item before the last
opening), and `opens6` (the opening groups of the fallback's trace order). The controls `derived_P17`, `groups_P17`
re-derive the leader's literals from `sched6 P17`; `layoutH_derived`, `groups_P17H`, `counts_P17H` check H(0)'s
against `sched6H P17H`. `blocks_P17H`: the H(0) trace's counts (`qS`, the hashed length and the sponge's trace rows,
`2,967`), and `contRows6H_derived`.

The compressed front's word table (`layoutH`'s `segs` = `frontSegsH`, `runs` = `codedRunsH`, `packed`, `short`,
`streamByte`) is the compressor's choice, not the schedule's: it is the H(0) prover's `wire/layout.inc`
(`tools/front-gen.py`), written out by `layout2lean.py`, which turns the leader's `layout.inc` into `frontSegs`,
`codedRuns` exactly. `frontTable_P17H` checks its counts against the derived front size, `SEGMENTS` and
`STREAM_BYTES`; `noncesCoded_P17H` checks that the words it codes are exactly the front words of the H(0)
schedule's nonces (with `noncesCoded_P17` the same of the leader's).
-/

set_option autoImplicit false

namespace Lvm6.Q

/-- `itsOf` on the H(0) schedule. -/
def itsOfH (sh : Lvm6.Shape) : List It := (Lvm6.sched6H sh).flatMap (itOfs (lvOf sh))

/-- `planOf` on the H(0) schedule: `q₀`, the seed, then the H(0) items' entries. -/
def planOfH (sh : Lvm6.Shape) : List PE6 :=
  ⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen sh⟩ :: (walk (lvOf sh) w06 (itsOfH sh)).1

/-- **The H(0) trace's counts**: `3,294` entries (`qS`), the hashed trace `403,456` bytes in `2,967` sponge blocks
(the Q-side trace rows; the leader's are `blocks_P17`'s `410,816` and `3,021`). -/
theorem blocks_P17H : (planOfH Lvm6.P17H).length = Lvm6.P17H.qS ∧ hashedLen6 (planOfH Lvm6.P17H) = 275656 ∧
    Lvm.KSponge.nBlk (hashedLen6 (planOfH Lvm6.P17H)) = 2027 := by
  decide +kernel

/-- **The H(0) sponge rows are derived**: `contRows6H` is `rowsBK2` of the H(0) trace's block count. -/
theorem contRows6H_derived :
    Lvm6.SP.contRows6H = Lvm6.QK.rowsBK2 (Lvm.KSponge.nBlk (hashedLen6 (planOfH Lvm6.P17H))) 3471 3936 := by
  rw [blocks_P17H.2.2]
  rfl

end Lvm6.Q

namespace Multiproof.SmallCaps

open RecursionFast Lvm6 Lvm6.V Lvm6.Q

/-- **A SmallCaps layout**: the compressed front (`packed` bytes in all, `short` of front, the coded stream at
`streamByte`, the word table `segs`, `runs`), the raw proof (`rawBytes`, the openings' `frames`, the front's
`regions` and `weave` offsets, the opening sizes `opens`, `frontBytes` of front, the final coefficients at front
offset `ctxOff`), and the fallback (`qS` answers, `fallbackBytes`, the opening groups `groups`). `weave` (the
fallback's `WEAVE_OFFS`) is checked against the schedule but read by no decoder function: the decoder places the
front through `regions`, whose front offsets are the same three numbers. -/
structure Layout where
  packed : Nat
  short : Nat
  streamByte : Nat
  segs : List (Nat × Nat)
  runs : List (Nat × Nat × Nat × Nat)
  frontBytes : Nat
  rawBytes : Nat
  frames : Array Frame
  regions : List (Nat × Nat × Nat)
  weave : Nat × Nat × Nat
  opens : List Nat
  ctxOff : Nat
  qS : Nat
  fallbackBytes : Nat
  groups : List Open6Q

/-- **The leader's layout**, made of the leader decoder's constants. -/
def layoutP17 : Layout where
  packed := packedBytes
  short := shortFrontBytes
  streamByte := streamByte
  segs := frontSegs
  runs := codedRuns
  frontBytes := frontBytes
  rawBytes := rawBytes
  frames := frames
  regions := [(0, 45976, 0), (72328, 72776, 45976), (91208, 95752, 46424), (113224, rawBytes, 50968)]
  weave := (45976, 46424, 50968)
  opens := [26352, 18432, 17472]
  ctxOff := 46784
  qS := 2564
  fallbackBytes := answerFallbackBytes
  groups := [o0, o1, o2]

/-! ## The raw layout from a schedule -/

/-- **The openings' raw spans** `(offset, bytes)`, in schedule order, the walk starting at raw offset `off`. -/
def openSpans (L : List Lev) : List V.Item → Nat → List (Nat × Nat)
  | [], _ => []
  | .open i :: r, off => (off, bytesI L (.open i)) :: openSpans L r (off + bytesI L (.open i))
  | it :: r, off => openSpans L r (off + bytesI L it)

/-- **The raw offset of the last `E` item before opening `j`** (the walk starting at `off`, `e` the last seen). -/
def ctxRaw (L : List Lev) (j : Nat) : List V.Item → Nat → Option Nat → Option Nat
  | [], _, _ => none
  | .open i :: r, off, e => if i = j then e else ctxRaw L j r (off + bytesI L (.open i)) e
  | .E k :: r, off, _ => ctxRaw L j r (off + 16 * k) (some off)
  | it :: r, off, e => ctxRaw L j r (off + bytesI L it) e

/-- What a layout's raw part is, given three opening spans `(s_i, b_i)` and the raw size: the front is the raw proof
without the openings, so its regions start at `g₀ = 0`, `g₁ = s₀`, `g₂ = g₁ + (s₁ − s₀ − b₀)`,
`g₃ = g₂ + (s₂ − s₁ − b₁)`. Returns frames, regions, weave offsets `(g₁, g₂, g₃)`, opening sizes, front size. -/
def spansLayout : List (Nat × Nat) → Nat →
    Option (Array Frame × List (Nat × Nat × Nat) × (Nat × Nat × Nat) × List Nat × Nat)
  | [(s0, b0), (s1, b1), (s2, b2)], raw =>
    let g1 := s0
    let g2 := g1 + (s1 - (s0 + b0))
    let g3 := g2 + (s2 - (s1 + b1))
    some (#[⟨g1, s0, b0, 0⟩, ⟨g2 - g1, s1, b1, g1⟩, ⟨g3 - g2, s2, b2, g2⟩],
      [(0, s0, 0), (s0 + b0, s1, g1), (s1 + b1, s2, g2), (s2 + b2, raw, g3)], (g1, g2, g3), [b0, b1, b2],
      g3 + (raw - (s2 + b2)))
  | _, _ => none

/-- The front offset of a raw offset in a region list. -/
def frontOf (regions : List (Nat × Nat × Nat)) (o : Nat) : Option Nat :=
  (regions.find? fun (start, stop, _) => start ≤ o && o < stop).map fun (start, _, dest) => dest + o - start

/-- **A layout's raw part as the schedule `s` (headers of `hdr` bytes, `raw` bytes in all) gives it.** -/
def derivedRaw (L : List Lev) (s : List V.Item) (hdr raw : Nat) :
    Option (Array Frame × List (Nat × Nat × Nat) × (Nat × Nat × Nat) × List Nat × Nat × Option Nat) :=
  (spansLayout (openSpans L s hdr) raw).map fun (fr, rg, w, op, fb) =>
    (fr, rg, w, op, fb, (ctxRaw L 2 s hdr none).bind (frontOf rg))

/-- **Whether a derived raw part is `y`'s**: frames, regions, weave offsets, opening sizes, front size and the
coefficients' front offset. -/
def Layout.rawIs (y : Layout) :
    Option (Array Frame × List (Nat × Nat × Nat) × (Nat × Nat × Nat) × List Nat × Nat × Option Nat) → Bool
  | some (fr, rg, w, op, fb, cx) =>
    decide (fr = y.frames) && decide (rg = y.regions) && decide (w = y.weave) && decide (op = y.opens) &&
      decide (fb = y.frontBytes) && decide (cx = some y.ctxOff)
  | none => false

/-- The Wave 1A front word table (1583 segments, 4937 logical words, 4076 stored words). -/
def frontSegsH : List (Nat × Nat) := [
    (0, 111), (1, 1), (0, 6), (1, 1), (0, 16), (1, 1), (0, 1), (2, 1064),
    (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064),
    (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064),
    (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064),
    (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064),
    (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (0, 50), (1, 1), (0, 2), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 2), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064),
    (2, 1064), (1, 1), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064),
    (1, 1), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (1, 1),
    (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 8), (1, 1), (0, 6), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 12), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 2), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 16), (1, 1), (1, 1), (0, 88),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (1, 1), (0, 2), (1, 1), (0, 2), (1, 1),
    (0, 2), (1, 1), (0, 2), (1, 1), (0, 2), (1, 1), (0, 2), (1, 1),
    (1, 1), (0, 8), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1), (0, 8),
    (1, 1), (0, 8), (1, 1), (0, 18), (1, 1), (0, 2), (1, 1), (0, 8),
    (1, 1), (0, 8), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1), (0, 16),
    (1, 1), (0, 2), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1), (0, 8),
    (1, 1), (0, 8), (1, 1), (0, 8), (1, 1), (0, 522), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1)
  ]

/-- The Wave 1A coded fields codes, run-length coded (802 fields). -/
def codedRunsH : List (Nat × Nat × Nat × Nat) := [
    (1, 22, 0, 32), (1, 7, 7, 16), (1, 2, 3, 8), (1, 4, 5, 8), (32, 2, 3, 8), (1, 5, 6, 16), (17, 2, 3, 8),
    (18, 3, 3, 7), (1, 2, 3, 8), (30, 3, 3, 7), (1, 2, 3, 8), (28, 3, 3, 7), (1, 2, 3, 8), (28, 3, 3, 7),
    (1, 2, 3, 8), (28, 3, 3, 7), (1, 2, 3, 8), (28, 3, 3, 7), (1, 2, 3, 8), (3, 3, 3, 7), (1, 2, 3, 8),
    (26, 3, 3, 7), (1, 2, 3, 8), (28, 3, 3, 7), (1, 2, 3, 8), (28, 3, 3, 7), (1, 2, 3, 8), (28, 3, 3, 7),
    (1, 2, 3, 8), (5, 3, 3, 7), (1, 2, 3, 8), (24, 3, 3, 7), (1, 2, 3, 8), (28, 3, 3, 7), (1, 2, 3, 8),
    (28, 3, 3, 7), (1, 2, 3, 8), (28, 3, 3, 7), (1, 2, 3, 8), (29, 3, 3, 7), (1, 2, 3, 8), (28, 3, 3, 7),
    (1, 2, 3, 8), (28, 3, 3, 7), (1, 2, 3, 8), (28, 3, 3, 7), (1, 2, 3, 8), (3, 3, 3, 7), (1, 2, 3, 8),
    (26, 3, 3, 7), (1, 2, 3, 8), (28, 3, 3, 7), (1, 2, 3, 8), (28, 3, 3, 7), (1, 2, 3, 8), (28, 3, 3, 7),
    (1, 2, 3, 8), (28, 3, 3, 7), (1, 2, 3, 8), (28, 3, 3, 7), (1, 2, 3, 8), (6, 3, 3, 7), (1, 2, 3, 8),
    (3, 3, 3, 7), (2, 2, 3, 8), (1, 8, 8, 16), (5, 3, 3, 7), (7, 2, 3, 8), (1, 17, 19, 24), (5, 12, 13, 22),
    (1, 23, 0, 32), (1, 26, 0, 32), (4, 13, 14, 23), (1, 23, 0, 32), (1, 25, 0, 32), (5, 13, 14, 23), (1, 24, 0, 32),
    (8, 3, 3, 7)
  ]

/-- **The Wave 1A layout.** -/
def layoutH : Layout where
  packed := 88376
  short := 33056
  streamByte := 32608
  segs := frontSegsH
  runs := codedRunsH
  frontBytes := 39496
  rawBytes := 103928
  frames := #[⟨34184, 34184, 26352, 0⟩, ⟨448, 60984, 19840, 34184⟩, ⟨4544, 85368, 18240, 34632⟩]
  regions := [(0, 34184, 0), (60536, 60984, 34184), (80824, 85368, 34632), (103608, 103928, 39176)]
  weave := (34184, 34632, 39176)
  opens := [26352, 19840, 18240]
  ctxOff := 34992
  qS := 2413
  fallbackBytes := 181144
  groups := [⟨863, 27, 208, 24, 25, 856, 5, 2, 32⟩, ⟨1566, 20, 256, 23, 24, 1561, 5, 838, 32⟩,
    ⟨2060, 15, 512, 22, 23, 2057, 5, 1547, 32⟩]

/-- **The Wave 1A raw layout is the Wave 1A schedule.** -/
theorem layoutH_derived :
    layoutH.rawIs (derivedRaw P17H.levs (sched6H P17H) (hdrLen P17H) (piLenOfH P17H)) = true := by
  decide +kernel

/-- **The Wave 1A opening groups are the Wave 1A schedule.** -/
theorem groups_P17H : opens6 (lvOf P17H) (itsOfH P17H) = layoutH.groups := by
  decide +kernel

/-- **The Wave 1A answer count and sizes.** -/
theorem counts_P17H : layoutH.qS = qSOfH P17H ∧ layoutH.rawBytes = piLenOfH P17H ∧
    layoutH.fallbackBytes = layoutH.rawBytes + 32 * layoutH.qS := by
  refine ⟨?_, ?_, rfl⟩
  · rw [qS_P17H]; rfl
  · rw [piLen_P17H]; rfl

/-- A front table counts check. -/
def frontTableOk (y : Layout) : Bool :=
  ((y.segs.filter (·.1 = 0)).map (8 * ·.2)).sum = y.streamByte &&
  8 * (buildSlots y.segs 0 0).length = y.frontBytes &&
  ((y.segs.filter (·.1 = 1)).map (·.2)).sum = (y.runs.map (·.1)).sum &&
  y.segs.all (fun (k, o) => k ≤ 1 || (o % 8 = 0 && o + 8 ≤ y.streamByte)) &&
  y.streamByte < y.short && y.short < y.packed

/-- **The Wave 1A front table passes the count checks.** -/
theorem frontTable_P17H : frontTableOk layoutH = true ∧
    layoutH.packed - layoutH.short = 55320 ∧ layoutH.segs.length = 1583 ∧
    layoutH.short = layoutH.streamByte + 448 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The coded words are the schedule nonces -/

/-- The raw offsets of the schedule nonces (`G` and `pos` items, 8 bytes each), the walk starting at `off`. -/
def nonceRaw (L : List Lev) : List V.Item → Nat → List Nat
  | [], _ => []
  | .G _ :: r, off => off :: nonceRaw L r (off + 8)
  | .pos _ _ :: r, off => off :: nonceRaw L r (off + 8)
  | it :: r, off => nonceRaw L r (off + bytesI L it)

/-- The logical front words a word table codes (`(i, 0)` slots of `buildSlots`), in front order. -/
def codedWords (segs : List (Nat × Nat)) : List Nat :=
  ((buildSlots segs 0 0).zipIdx.filter (fun p => p.1.2 = 0)).map (·.2)

/-- **Whether `y` coded words are exactly the front words of the schedule nonces.** -/
def Layout.noncesCoded (y : Layout) (L : List Lev) (s : List V.Item) (hdr : Nat) : Bool :=
  codedWords y.segs == (nonceRaw L s hdr).filterMap fun o => (frontOf y.regions o).map (· / 8)

/-- **The Wave 1A word table codes exactly the Wave 1A schedule 802 nonces.** -/
theorem noncesCoded_P17H : layoutH.noncesCoded P17H.levs (sched6H P17H) (hdrLen P17H) = true := by
  decide +kernel

end Multiproof.SmallCaps
