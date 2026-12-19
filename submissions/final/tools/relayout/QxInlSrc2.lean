-- HQ1 copy (2026-12-19) of rf-exporter pv/QxInlSrc.lean made INTERPRETED and layout-parametric: the layout is
-- EXPORTQ_LAYHEX (no inline set: `layOfP`, as ExportBlob), the program `progQ6F lay`; output file EXPORTQ_OUT.
-- Run: EXPORTQ_LAYHEX=.. EXPORTQ_OUT=FILE lake env lean QxInlSrc2.lean
-- dev/q-exporter (2026-12-17), item 3: the inline-set emitter's Lean source. A dev executable in a pv tree (never
-- part of an entry). On this tree's deployed layout `layQ6` and program `Q = progQ6F layQ6` it writes the list the
-- start-up guard compares and the non-entry readers the inline predicate must protect, all from Lean:
-- * the deployed `rowsKG Q lay` (`phiChkG`'s list; `rowsKG_eq`, `rowsK_toList`: Q's entries keyed `keyE`), unmerged;
-- * the `readd` address words: per block and template `readd` row, iteration `jf`, the word of its address operand
--   `args[0].at (unflat dims jf)` (the cell `aliasInstB` reads; constant cells skipped);
-- * the alias target words (a `.alias` result cell shares its target's word: C7);
-- * the auxiliary slot ranges (`lay.xs` chunks of blocks `≥ |blocks|`): words with an entry there are aux readers;
-- * the auxiliary `word` operands (every iteration) and the words of `cell` operands;
-- * the input-cell words (`lay.inp`) and the block slot-cell words (for C7's cells-per-word count);
-- * the com region (`yregs` entry with source `.com`).
-- Output `OUT` (binary, little-endian u64): a sequence of sections `tag:u64 n:u64 payload`, tags 1..8 as above
-- (1 rowsKG: n × (idx, re, im); 2 readd words; 3 alias target words; 4 aux slot ranges n × (lo, hi); 5 aux word
-- operands; 6 input-cell words; 7 block slot-cell words; 8 com region (base, log)).
import Lvm6VGuard6

set_option autoImplicit false

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm6 Lvm6.Node Lvm.QSig Lvm6.V
open Lvm6.Node.Dep
open Lvm6.Node.LayQ

namespace QxInlSrc

def push64 (b : ByteArray) (v : Nat) : ByteArray := Id.run do
  let mut b := b
  let mut v := v
  for _ in [0:8] do
    b := b.push (v % 256).toUInt8
    v := v / 256
  return b

def sec (b : ByteArray) (tag : Nat) (xs : Array Nat) : ByteArray :=
  xs.foldl push64 (push64 (push64 b tag) xs.size)

def main : IO Unit := do
  let some out ← IO.getEnv "EXPORTQ_OUT" | throw (IO.userError "EXPORTQ_OUT not set")
  let some f ← IO.getEnv "EXPORTQ_LAYHEX" | throw (IO.userError "EXPORTQ_LAYHEX not set")
  let t0 ← IO.monoNanosNow
  let hx := String.join ((← IO.FS.readFile f).splitOn "\n")
  let lay ← match Lvm6.LayData.LayP.ofHex hx with
    | some p =>
      let r := Lvm6.LayData.layOfP p [] cstOf6
      pure (Lvm6.LayData.layOfP p (auxOf6 (Lvm6.Q.qsig6 sigI sigIl sbC (pS r ⟨nK, 0⟩)).1
        (Lvm6.LayData.auxBaseOfP p)) cstOf6)
    | none => throw (IO.userError s!"EXPORTQ_LAYHEX {f}: not a LayP hex string")
  let Q := Lvm6.BF.progQ6F lay
  IO.println s!"layout {f}: blocks {lay.blocks.length} aux {lay.aux.length} inl {lay.inl.length}"
  let ka := rowsKG Q lay
  let t1 ← IO.monoNanosNow
  IO.println s!"rowsKG: {ka.size} entries ({(t1 - t0) / 1000000} ms)"
  let mut b := ByteArray.emptyWithCapacity (24 * ka.size + 8 * 4000000)
  b := push64 (push64 b 1) ka.size
  for (c, i) in ka do
    b := push64 (push64 (push64 b i) c.re.val.toNat) c.im.val.toNat
  -- readd address words
  let qb := Q.blocks.toArray
  let mut rd : Array Nat := #[]
  for bi in [0:qb.size] do
    let B := qb.getD bi default
    for r in B.tpl do
      match r.op with
      | .readd _ _ =>
        for jf in [0:B.size] do
          let a := (r.args.getD 0 default).at (unflat B.dims jf)
          if (lay.cst? a).isNone then rd := rd.push (lay.wordK a)
      | _ => pure ()
  b := sec b 2 rd
  -- alias target words
  let mut al : Array Nat := #[]
  for B in lay.blocks do
    for s in B.srcK do
      match s with
      | .alias tg => for t in tg do al := al.push (lay.wordK t)
      | _ => pure ()
  b := sec b 3 al
  -- auxiliary slot ranges
  let nB := lay.blocks.length
  let mut xr : Array Nat := #[]
  for c in lay.xs do
    if c.blk ≥ nB then xr := (xr.push c.base).push c.top
  b := push64 (push64 b 4) (xr.size / 2)
  b := xr.foldl push64 b
  -- auxiliary operands' words
  let mut aw : Array Nat := #[]
  for blk in lay.aux do
    for row in blk.rows do
      for (_, op, _) in row.ops do
        match op with
        | .word base stride => for j in [0:2 ^ blk.l] do aw := aw.push (base + stride * j)
        | .cell a =>
          for j in [0:2 ^ blk.l] do
            let n := a.at [j]
            if (lay.cst? n).isNone then aw := aw.push (lay.wordK n)
        | .one => pure ()
  b := sec b 5 aw
  -- input-cell words
  let mut iw : Array Nat := #[]
  for d in lay.inp do
    if d.ty == .K then
      for i in [0:d.n] do iw := iw.push (d.word (d.lo + i) 0)
  b := sec b 6 iw
  -- block slot-cell words
  let mut sw : Array Nat := #[]
  for B in lay.blocks do
    let srcs := B.srcK.toArray
    for off in [0:B.twK * 2 ^ B.l] do
      match srcs.getD (off % B.twK) default with
      | .slot s => sw := sw.push (lay.wordC B .K (B.stK + off) s (off / B.twK) 0)
      | _ => pure ()
  b := sec b 7 sw
  -- the com region
  let com := (lay.yregs.find? fun r ↦ r.src == .com).map (fun r ↦ #[r.base, r.log]) |>.getD #[]
  b := sec b 8 com
  IO.FS.writeBinFile out b
  let t2 ← IO.monoNanosNow
  IO.println s!"readd {rd.size} alias {al.size} auxSlotRanges {xr.size / 2} auxWords {aw.size} inp {iw.size} slotCells {sw.size} com {com}; {b.size} B to {out} ({(t2 - t0) / 1000000} ms)"

end QxInlSrc

#eval QxInlSrc.main
