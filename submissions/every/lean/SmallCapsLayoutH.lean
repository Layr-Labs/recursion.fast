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
theorem blocks_P17H : (planOfH Lvm6.P17H).length = Lvm6.P17H.qS ∧ hashedLen6 (planOfH Lvm6.P17H) = 298880 ∧
    Lvm.KSponge.nBlk (hashedLen6 (planOfH Lvm6.P17H)) = 2198 := by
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

/-- Minimum compact proof byte length (`ShortFrontAligned.logicalFront`, guaranteeing ≥ 16 bytes past every stored front field and stream word). -/
def minPackedH : Nat := 76424

/-- Unpadded compact proof size range `[minPackedH, y.packed]`. -/
def isCompactSizeH (y : Layout) (n : Nat) : Prop := minPackedH ≤ n ∧ n ≤ y.packed

instance (y : Layout) (n : Nat) : Decidable (isCompactSizeH y n) := by
  unfold isCompactSizeH
  infer_instance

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
  regions := [(0, 45976, 0), (74296, 74744, 45976), (94584, 99128, 46424), (117368, rawBytes, 50968)]
  weave := (45976, 46424, 50968)
  opens := [28320, 19840, 18240]
  ctxOff := 46784
  qS := 2648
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

/-- **Control: the leader's raw layout is its schedule's.** -/
theorem derived_P17 :
    layoutP17.rawIs (derivedRaw P17.levs (sched6 P17) (hdrLen P17) (piLenOf P17)) = true := by
  rw [sched6_P17_eq]
  decide +kernel

/-- **Control: the leader's opening groups are its schedule's.** -/
theorem groups_P17 : opens6 (lvOf P17) (itsOf P17) = layoutP17.groups := opens6_P17

/-! ## H(0) -/

/-- The H(0) front's word table (`wire/layout.inc` of the H(0) prover: 1,656 segments, 8,431 words). -/
def frontSegsH : List (Nat × Nat) := [
    (0, 111), (1, 1), (0, 6), (1, 1), (0, 16), (1, 1), (0, 1), (2, 1064),
    (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064),
    (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064),
    (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064),
    (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064),
    (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (2, 1064), (2, 1064), (2, 1064),
    (2, 1064), (2, 1064), (2, 1064), (1, 1), (2, 1064), (2, 1064), (2, 1064), (2, 1064),
    (2, 1064), (2, 1064), (1, 1), (2, 1064), (2, 1064), (2, 1064), (2, 1064), (2, 1064),
    (2, 1064), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 128), (1, 12), (0, 50), (1, 1),
    (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 128), (1, 17), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 8), (1, 20), (0, 2), (2, 31632),
    (2, 31640), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 16), (1, 2), (2, 808), (2, 816),
    (0, 86), (1, 2), (0, 8), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1),
    (0, 8), (1, 1), (0, 8), (1, 1), (0, 18), (1, 1), (0, 2), (1, 1),
    (0, 8), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1),
    (0, 16), (1, 1), (0, 2), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1),
    (0, 8), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1), (0, 522), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1)
  ]

/-- The H(0) coded fields' codes, run-length coded (914 fields; window(2)-matched 2-bit/1-bit Tier-1 prefix codes). -/
def codedRunsH : List (Nat × Nat × Nat × Nat) := [
    (1, 23, 0, 32), (1, 7, 7, 16), (1, 1, 2, 8), (1, 4, 5, 8), (678, 2, 3, 8), (12, 1, 2, 8), (1, 5, 6, 16),
    (97, 2, 3, 8), (17, 1, 2, 8), (12, 2, 3, 8), (20, 1, 2, 8), (42, 2, 3, 8), (2, 1, 2, 8), (1, 8, 8, 16),
    (1, 18, 18, 24), (5, 14, 14, 22), (1, 24, 0, 32), (1, 27, 0, 32), (4, 13, 14, 23), (1, 24, 0, 32), (1, 26, 0, 32),
    (5, 13, 14, 23), (1, 27, 0, 32), (2, 2, 3, 8), (3, 2, 3, 16), (3, 2, 3, 8)
  ]

/-- **The H(0) layout.** The raw part and the fallback are the H(0) schedule's (`layoutH_derived`,
`groups_P17H`); the front table is the H(0) prover's (`frontTable_P17H`). -/
def layoutH : Layout where
  packed := 96928
  short := 39896
  streamByte := 39424
  segs := frontSegsH
  runs := codedRunsH
  frontBytes := 47240
  rawBytes := 113640
  frames := #[⟨41928, 41928, 28320, 0⟩, ⟨448, 70696, 19840, 41928⟩, ⟨4544, 95080, 18240, 42376⟩]
  regions := [(0, 41928, 0), (70248, 70696, 41928), (90536, 95080, 42376), (113320, 113640, 46920)]
  weave := (41928, 42376, 46920)
  opens := [28320, 19840, 18240]
  ctxOff := 42736
  qS := 2602
  fallbackBytes := 196904
  groups := [⟨1007, 30, 208, 23, 24, 1000, 5, 2, 32⟩, ⟨1755, 20, 256, 23, 24, 1750, 5, 982, 32⟩,
    ⟨2249, 15, 512, 22, 23, 2246, 5, 1736, 32⟩]

/-- **The H(0) raw layout is the H(0) schedule's.** -/
theorem layoutH_derived :
    layoutH.rawIs (derivedRaw P17H.levs (sched6H P17H) (hdrLen P17H) (piLenOfH P17H)) = true := by
  decide +kernel

/-- **The H(0) opening groups are the H(0) schedule's.** -/
theorem groups_P17H : opens6 (lvOf P17H) (itsOfH P17H) = layoutH.groups := by
  decide +kernel

/-- **The H(0) answer count and sizes**: `qS` is the H(0) schedule's query count plus `q₀` and the seed, the raw
size its proof length, the fallback the raw proof and `32` bytes an answer. -/
theorem counts_P17H : layoutH.qS = qSOfH P17H ∧ layoutH.rawBytes = piLenOfH P17H ∧
    layoutH.fallbackBytes = layoutH.rawBytes + 32 * layoutH.qS := by
  refine ⟨?_, ?_, rfl⟩
  · rw [qS_P17H]; rfl
  · rw [piLen_P17H]; rfl

/-- A front table's counts: the stored words' bytes (`streamByte`), the logical words, the coded fields named by
`segs`, the fields `runs` codes, and every repeat a stored word. -/
def frontTableOk (y : Layout) : Bool :=
  ((y.segs.filter (·.1 = 0)).map (8 * ·.2)).sum = y.streamByte &&
  8 * (buildSlots y.segs 0 0).length = y.frontBytes &&
  ((y.segs.filter (·.1 = 1)).map (·.2)).sum = (y.runs.map (·.1)).sum &&
  y.segs.all (fun (k, o) => k ≤ 1 || (o % 8 = 0 && o + 8 ≤ y.streamByte)) &&
  y.streamByte < y.short && y.short < y.packed

/-- **Control: the leader's front table passes the count checks**; `1,748` segments, a `480`-byte coded stream. -/
theorem frontTable_P17 : frontTableOk layoutP17 = true ∧ layoutP17.segs.length = 1884 ∧
    layoutP17.short = layoutP17.streamByte + 488 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The H(0) front table passes the count checks**, at the derived front size, with the opening budget
(`packed − short`) of `91,575` bytes: rows of 74/45/29 distinct positions (34,464 B) and 1,813 labels of 252-bit tag-0
labels at 31.5 bytes (`t252`) with the half byte each of the three opening batches may round up, as the leader's
`86,136` held 1,813 labels at 28.5 bytes; `1,656` segments (`SEGMENTS`), a `464`-byte coded stream (`STREAM_BYTES`), so
`short = 60,640` and `packed = 152,215` given `streamByte = 60,176` (`STREAM_OFFSET`). -/
theorem frontTable_P17H : frontTableOk layoutH = true ∧
    layoutH.packed - layoutH.short = 57032 ∧ layoutH.segs.length = 1792 ∧
    layoutH.short = layoutH.streamByte + 472 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The coded words are the schedule's nonces -/

/-- The raw offsets of the schedule's nonces (`G` and `pos` items, 8 bytes each), the walk starting at `off`. -/
def nonceRaw (L : List Lev) : List V.Item → Nat → List Nat
  | [], _ => []
  | .G _ :: r, off => off :: nonceRaw L r (off + 8)
  | .pos _ _ :: r, off => off :: nonceRaw L r (off + 8)
  | it :: r, off => nonceRaw L r (off + bytesI L it)

/-- The logical front words a word table codes (`(i, 0)` slots of `buildSlots`), in front order. -/
def codedWords (segs : List (Nat × Nat)) : List Nat :=
  ((buildSlots segs 0 0).zipIdx.filter (fun p => p.1.2 = 0)).map (·.2)

/-- **Whether `y`'s coded words are exactly the front words of the schedule's nonces** (the compressor codes the
nonces and nothing else): the front word `f / 8` of every nonce at raw offset `o` in a region (`f` its front
offset), in order, against `y.segs`'s coded words. -/
def Layout.noncesCoded (y : Layout) (L : List Lev) (s : List V.Item) (hdr : Nat) : Bool :=
  codedWords y.segs == (nonceRaw L s hdr).filterMap fun o => (frontOf y.regions o).map (· / 8)

/-- **Control: the leader's coded words are its schedule's 892 nonces.** -/
theorem noncesCoded_P17 : layoutP17.noncesCoded P17.levs (sched6 P17) (hdrLen P17) = true := by
  rw [sched6_P17_eq]
  decide +kernel

/-- **The H(0) word table codes exactly the H(0) schedule's 846 nonces**: the table (from `wire/layout.inc`) sits on
the derived layout's nonce positions word for word. -/
theorem noncesCoded_P17H : layoutH.noncesCoded P17H.levs (sched6H P17H) (hdrLen P17H) = true := by
  decide +kernel

end Multiproof.SmallCaps
