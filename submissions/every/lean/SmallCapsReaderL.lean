-- New for every H(0) (Δ6 cone 3): the SmallCaps fast decoder over a `Layout` (`codedValuesWL` … `runSmallCapsFastL`),
-- moved unchanged from `SmallCapsH` (removed in the swap, with the leader-layout `_P17` controls and `shV6H`), so
-- that the statements naming it (S8, `Lvm6StmtH`) do not import the leader's cone.
import SmallCapsLayoutH
import SmallCapsInplace30
import SmallCapsFastReader
import SmallCapsVerify
import SmallCapsFallback
import SmallCapsDense
import SmallCapsV
import SmallCapsTraceOrder
import Lvm6VM2KH
import Lvm6XBridge

/-!
# The SmallCaps fast decoder over a layout (Δ6 cone 3)

Moved unchanged from `SmallCapsH` (removed in the swap, with the leader-layout controls `runSmallCapsFastL_P17`,
…). Controls at `layoutH` in `Lvm6ControlsH`.
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.T Lvm6 Lvm6.X Lvm6.V Lvm6.Cert
open RecursionFast.Multiproof (Opening Cursor Prefix openCompressed levelMajor)
open Multiproof.Plan

/-! ## The compressed front -/

/-- `codedValuesW` at `y`'s stream and codes. -/
def codedValuesWL (y : Layout) (packed : ByteArray) : Array UInt64 :=
  decodeW (tapeWordW packed) (.ofBitVec (toWord (5 + y.streamByte / 8)))
    ((y.runs.flatMap fun (n, a, b, c) => List.replicate n (⟨a, b, c⟩ : NonceCode.Spec)).map SpecW.of) 0 #[]

/-- `expandFrontW` at `y`. -/
def expandFrontWL (y : Layout) (packed : Proof) : Option Proof :=
  if ¬ isCompactSizeH y packed.size then none else
    some (assembleW packed (codedValuesWL y packed) y.segs 0 0 (ByteArray.emptyWithCapacity 53360))

/-! ## The raw proof's walk -/

/-- `readFieldPos` at `y`'s regions. -/
def readFieldPosL (y : Layout) (frontSize off size : Nat) : Option Nat :=
  match y.regions.find? fun (start, stop, _) => start ≤ off && off+size ≤ stop with
  | none => none
  | some (start, _, dest) =>
    let pos := dest + off - start
    if pos + size ≤ frontSize then some pos else none

/-- `readField` at `y`'s regions. -/
def readFieldL (y : Layout) (front : ByteArray) (off size : Nat) : Option ByteArray := do
  let (start, _, dest) ← y.regions.find? fun (start, stop, _) => start ≤ off && off+size ≤ stop
  let pos := dest + off - start
  if pos + size ≤ front.size then some (front.extract pos (pos+size)) else none

/-- `capHit` over `readFieldL`: the opened path's top is the cap's digest at `y`'s front position of raw offset
`co + 32 loc` (the leader's `capHit` reads the leader's regions, so it misses a cap whose raw offset lies outside
them, as H(0)'s level-2 cap in region 1 does). -/
def capHitL (y : Layout) (front : ByteArray) (co ht lv p : Nat) (top : Digest) : Bool :=
  let loc := p % 2 ^ ht / 2 ^ (ht - lv)
  if loc < 2 ^ lv then
    match readFieldL y front (co + 32 * loc) 32 with
    | none => false
    | some bytes => decide (bytes = digestBytes top)
  else false

/-- `L2Recover.buildCtx` with the final coefficients at `y.ctxOff`. -/
def buildCtxL (y : Layout) (front : ByteArray) (acc : List NV) : L2Recover.Ctx :=
  let cre := Array.ofFn fun j : Fin 261 => L2Recover.le64At front (y.ctxOff + 16 * j.val)
  let cim := Array.ofFn fun j : Fin 261 => L2Recover.le64At front (y.ctxOff + 8 + 16 * j.val)
  let z : L2Recover.Rnd2 := ⟨0, 0, 0, 0⟩
  match L2Recover.takeRound (acc.drop 266) with
  | none => ⟨cre, cim, z, z, z, z, z⟩
  | some (r4, rest4) =>
    match L2Recover.takeRound rest4 with
    | none => ⟨cre, cim, z, z, z, z, z⟩
    | some (r3, rest3) =>
      match L2Recover.takeRound rest3 with
      | none => ⟨cre, cim, z, z, z, z, z⟩
      | some (r2, rest2) =>
        match L2Recover.takeRound rest2 with
        | none => ⟨cre, cim, z, z, z, z, z⟩
        | some (r1, rest1) =>
          match L2Recover.takeRound rest1 with
          | none => ⟨cre, cim, z, z, z, z, z⟩
          | some (r0, _) => ⟨cre, cim, r0, r1, r2, r3, r4⟩

/-- `rowTailOf` over `buildCtxL`. -/
def rowTailOfL (y : Layout) (front : ByteArray) (acc : List NV) (i : Nat) : RowTail :=
  if i = 2 then
    let ctx := buildCtxL y front acc
    ⟨16, fun p raw => L2Recover.recoverTail ctx p raw⟩
  else
    ⟨0, fun _ _ => ByteArray.empty⟩

/-- `primitivesFast` at `y`'s frames and regions. -/
def primitivesFastL (y : Layout) (front : ByteArray) (levs : List Lev) : Prims StepFast where
  skip := fun s k => k s
  seq := fun a b s k => a s fun s' => b s' k
  rd := fun width s k =>
    match readFieldPosL y front.size s.off width with
    | none => .ret false
    | some pos =>
      k { s with
        off := s.off + width
        nr := s.nr + 1
        buf := pushSlice front pos width s.buf
        fastAcc := .rd pos width :: s.fastAcc }
  draw := fun chk upd s k =>
    if 32 + s.buf.size ≤ queryCap then
      .query (digestBytes s.st ++ s.buf) fun a =>
        let value := answerBits a
        if chk value then
          k { s with
            st := a
            buf := ByteArray.empty
            ps := upd s.ps value
            fastAcc := .draw a :: s.fastAcc }
        else .ret false
    else .ret false
  cap := fun ht w s k =>
    let size := 32 * 2 ^ capOfL levs ht w
    match readFieldPosL y front.size s.off size with
    | none => .ret false
    | some pos =>
      k { s with
        off := s.off + size
        buf := pushSlice front pos size s.buf
        caps := s.caps ++ [(s.off, ht, w)]
        fastAcc := .cap ht w :: s.fastAcc }
  reset := fun s k => k { s with ps := [] }
  opn := fun i s k =>
    match s.caps[i]?, y.frames[i]? with
    | some (co, ht, wd), some f =>
      let lv := capOfL levs ht wd
      let oc := occL levs ht wd
      let lb := 8 * min oc wd
      let path := ht - lv
      let record := lb + 32 * path
      let zeros := 0
      if s.openSizes.size ≠ i ∨ s.off ≠ f.start ∨ s.ps.length > 128 ∨ path > 23 then .ret false
      else
        let tail := rowTailOfL y front s.fastAcc i
        let p := openCompressed path zeros tail.bytes lb tail.fill s.ps s.read
        p.bind fun result =>
          match result with
          | none => .ret false
          | some (opened, next) =>
            if opened.all (fun o => decide (o.row.size = lb ∧ o.position < 2 ^ ht) &&
                capHitL y front co ht lv o.position o.current) then
              let outSize := opened.length * record
              if outSize ≠ f.bytes ∨ outSize ≠ s.ps.length * record then .ret false else
                let base := s.view.size
                let view' := pushRows s.view opened
                let os := (List.range s.ps.length).map fun row => base + row * lb
                k { s with
                  off := s.off + outSize
                  fastAcc := .rows i s.ps wd oc lb os :: s.fastAcc
                  read := next
                  openSizes := s.openSizes.push outSize
                  view := view' }
            else .ret false
    | _, _ => .ret false

/-- `finishFast` at `y`'s opening sizes and raw size. -/
def finishFastL (y : Layout) (F : ByteArray → List NV → Bool) (s : DriverFast) : OProg Bool :=
  if s.openSizes.toList ≠ y.opens ∨ s.off ≠ y.rawBytes then .ret false else
    .ret (F s.view s.fastAcc)

/-- `verifyWithFast` at `y`. -/
def verifyWithFastL (y : Layout) (shape : VShape) (F : ByteArray → List NV → Bool)
    (vk c : Digest) (front payload : Proof) : OProg Bool :=
  if front.size = y.frontBytes then
    let header := front.extract 0 (hdrLen shape)
    if hdrOkWith leafStmtF nodeStmtF shape.nStar vk c header && decide (32 + hdrLen shape ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (digestBytes a₀ ++ header) fun st =>
          let initial : DriverFast := ⟨hdrLen shape, ByteArray.empty, st, [], [], 0, ⟨payload, 0, none⟩, #[], front, []⟩
          (primitivesFastL y front shape.levs).walk shape.levs shape.sched initial (finishFastL y F)
    else .ret false
  else .ret false

/-- Bit cursor after decoding `specs` from `base`, starting at bit `p` (machine-word fast walk). -/
def decodeEndWL (get : Nat → UInt64) (base : UInt64) : List SpecW → UInt64 → UInt64
  | [], p => p
  | sp :: rest, p =>
    let r := stepW sp (windowW get base p)
    decodeEndWL get base rest (p + r.2)

/-- Exact bit length of `y`'s coded nonces in `packed`. -/
def codedEndBitWL (y : Layout) (packed : ByteArray) : UInt64 :=
  decodeEndWL (tapeWordW packed) (.ofBitVec (toWord (5 + y.streamByte / 8)))
    ((y.runs.flatMap fun (n, a, b, c) => List.replicate n (⟨a, b, c⟩ : NonceCode.Spec)).map SpecW.of) 0

/-- Exact byte offset where the opening payload begins immediately after the coded nonce bit-stream. -/
def payloadByteWL (y : Layout) (packed : ByteArray) : Nat :=
  y.streamByte + ((codedEndBitWL y packed).toNat + 7) / 8

/-- Canonical stream check: bit length fits within `y.short - y.streamByte` (`472 B = 3,776` bits at `layoutH`)
and unused high bits in the final stream byte are zero. -/
def streamCanonicalWL (y : Layout) (packed : ByteArray) : Bool :=
  let bits := (codedEndBitWL y packed).toNat
  decide (bits ≤ 8 * (y.short - y.streamByte)) &&
    let rem := bits % 8
    if rem == 0 then true
    else
      let lastByte := packed.get! (y.streamByte + bits / 8)
      (lastByte >>> rem.toUInt8) == 0

/-- `verifyCompactFast` at `y` (unpadded exact-byte `NonceCode` framing). -/
def verifyCompactFastL (y : Layout) (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (packed : Proof) : OProg Bool :=
  match expandFrontWL y (Inplace30.restoreHead packed) with
  | none => .ret false
  | some front =>
    if streamCanonicalWL y (Inplace30.restoreHead packed) = true ∧ Inplace30.admissible packed then
      let restored := Inplace30.restore packed
      verifyWithFastL y shape decision vk c front
        (restored.extract (payloadByteWL y (Inplace30.restoreHead packed)) restored.size)
    else .ret false

/-! ## The fallback -/

/-- `toRawItem` at `y`'s opening groups. -/
def toRawItemL (y : Layout) (i : Nat) : Nat :=
  let g := y.groups
  if inside (g.getD 0 default) i then returnWithin (g.getD 0 default) i
  else if inside (g.getD 1 default) i then returnWithin (g.getD 1 default) i
  else if inside (g.getD 2 default) i then returnWithin (g.getD 2 default) i
  else i

/-- `physicalOrder` at `y`. -/
def physicalOrderL (y : Layout) (tr : Trace) : Trace := toCanonical y.qS (toRawItemL y) tr

/-- `fallbackAnswerTape` at `y`. -/
def fallbackAnswerTapeL (y : Layout) (proof : Proof) : List Digest :=
  (List.range y.qS).map fun i => digestAt proof (y.rawBytes + 32 * i)

/-- `fallbackVerifier` at `y`. -/
def fallbackVerifierL (y : Layout) (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) : OProg Bool :=
  if proof.size = y.fallbackBytes then
    let raw := proof.extract 0 y.rawBytes
    match predict (VS6 shape decision vk c raw) (fallbackAnswerTapeL y proof) with
    | some (true, canonical) => compareAnswers (physicalOrderL y canonical)
    | _ => .ret false
  else .ret false

/-- **`runSmallCapsFast` at `y`.** -/
def runSmallCapsFastL (y : Layout) (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) : OProg Bool :=
  if isCompactSizeH y proof.size then
    verifyCompactFastL y shape f vk c proof
  else fallbackVerifierL y shape f vk c proof

end Multiproof.SmallCaps
