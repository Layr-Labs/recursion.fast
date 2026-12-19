-- HQ1 copy (2026-12-19) of rf-exporter qx/QxWmap.lean, plus a text side file OUT/wmap-TAG.aux.txt: one line
-- "A idx l nWordOps firstBase firstStride" per auxiliary block (to align the aux operand list of two programs).
-- dev/q-exporter (2026-12-16): the word map of two typed layouts of the same `Q` (DESIGN-placer amendment F1).
-- For every word identity of `Q` it writes the word each layout gives it, so the leader's page classes can be
-- carried to a new layout. The identities are:
-- * every K cell `n`: `Lay.wordK n`, iterated over the dense and input regions and the blocks' own result cells.
--   A block cell overrides a region cell, as `owner?` does. Load and alias cells are skipped, because they are
--   another cell's word.
-- * every E cell `n`, limbs 0 and 1 (slot and region cells only);
-- * every auxiliary `word base stride` operand at iteration `j` (blocks, rows and operands in order).
-- Output: `OUT/wmap-TAG.bin` with little-endian u32 values:
--   nK nE nAux, then wK[nK], wE0[nE], wE1[nE], aux[nAux];
--   0xFFFFFFFF means "no word".
-- Development tool, not part of the entry. Run: `lake env lean qx/QxWmap.lean` with `EXPORTQ_OUT`, and optionally
-- `EXPORTQ_LAYHEX` (a LayP hex file; without it the shipped `layQ6` is used) and `EXPORTQ_TAG`.
import Lvm6PhiCls
import Lvm6FLB
import Lvm6NodeDeploy
import Lvm6NodeBits
import Lvm6NodeGuardB
import Lvm6NodeLay
import Lvm6NodeTiQ

set_option autoImplicit false

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm6 Lvm6.Node Lvm.QSig
open Lvm6.Node.Dep
open Lvm6.Node.LayQ

namespace QxWmap

def none32 : Nat := 0xFFFFFFFF

def push32 (b : ByteArray) (v : Nat) : ByteArray :=
  let v := if v < 2 ^ 32 then v else none32
  ((b.push (v % 256).toUInt8).push (v / 256 % 256).toUInt8 |>.push (v / 65536 % 256).toUInt8).push
    (v / 16777216 % 256).toUInt8

/-- Region words of memory `τ` limb `m`, earlier regions winning (`dreg?` is a `find?` over `dense ++ inp`). -/
def regionFill (lay : Lay) (τ : Ty) (m : Nat) (a : Array Nat) : Array Nat := Id.run do
  let mut a := a
  for d in (lay.dense ++ lay.inp).reverse do
    if d.ty == τ then
      for i in [0:d.n] do
        let n := d.lo + i
        if n < a.size then a := a.set! n (d.word n m)
  return a

/-- Block result words of memory `τ` limb `m` (slot cells only). -/
def blockFill (lay : Lay) (τ : Ty) (m : Nat) (a : Array Nat) : Array Nat := Id.run do
  let mut a := a
  for B in lay.blocks do
    let tw := B.tw τ
    let st := B.st τ
    let srcs := (B.src τ).toArray
    for off in [0:tw * 2 ^ B.l] do
      let n := st + off
      match srcs.getD (off % tw) default with
      | .slot s => if n < a.size then a := a.set! n (lay.wordC B τ n s (off / tw) m)
      | _ => pure ()
  return a

def cellBound (lay : Lay) (τ : Ty) : Nat :=
  let r := (lay.dense ++ lay.inp).foldl (fun acc d ↦ if d.ty == τ then max acc (d.lo + d.n) else acc) 0
  lay.blocks.foldl (fun acc B ↦ max acc (B.st τ + B.tw τ * 2 ^ B.l)) r

def auxWords (lay : Lay) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for blk in lay.aux do
    for row in blk.rows do
      for (_, op, _) in row.ops do
        match op with
        | .word base stride =>
          for j in [0:2 ^ blk.l] do
            out := out.push (base + stride * j)
        | _ => pure ()
  return out

def main : IO Unit := do
  let some out ← IO.getEnv "EXPORTQ_OUT" | throw (IO.userError "EXPORTQ_OUT not set")
  let tag := (← IO.getEnv "EXPORTQ_TAG").getD "leader"
  let lay ← match (← IO.getEnv "EXPORTQ_LAYHEX") with
    | none => pure layQ6
    | some f => do
      let hx := String.join ((← IO.FS.readFile f).splitOn "\n")
      match Lvm6.LayData.LayP.ofHex hx with
      | some p =>
        let r := Lvm6.LayData.layOfP p [] cstOf6
        pure (Lvm6.LayData.layOfP p (auxOf6 (Lvm6.Q.qsig6 sigI sigIl sbC (pS r ⟨nK, 0⟩)).1
          (Lvm6.LayData.auxBaseOfP p)) cstOf6)
      | none => throw (IO.userError s!"EXPORTQ_LAYHEX {f}: not a LayP hex string")
  let nKc := cellBound lay .K
  let nEc := cellBound lay .E
  let wK := blockFill lay .K 0 (regionFill lay .K 0 (Array.replicate nKc none32))
  let wE0 := blockFill lay .E 0 (regionFill lay .E 0 (Array.replicate nEc none32))
  let wE1 := blockFill lay .E 1 (regionFill lay .E 1 (Array.replicate nEc none32))
  let ax := auxWords lay
  let mut b := ByteArray.emptyWithCapacity (4 * (3 + nKc + 2 * nEc + ax.size))
  b := push32 (push32 (push32 b nKc) nEc) ax.size
  for v in wK do b := push32 b v
  for v in wE0 do b := push32 b v
  for v in wE1 do b := push32 b v
  for v in ax do b := push32 b v
  IO.FS.writeBinFile s!"{out}/wmap-{tag}.bin" b
  let h ← IO.FS.Handle.mk s!"{out}/wmap-{tag}.aux.txt" .write
  let mut k := 0
  for blk in lay.aux do
    let ws := blk.rows.flatMap fun row ↦ row.ops.filterMap fun (_, op, _) ↦
      match op with | .word base stride => some (base, stride) | _ => none
    let f := ws.headD (0, 0)
    h.putStrLn s!"A {k} {blk.l} {ws.length} {f.1} {f.2} {blk.rows.length}"
    k := k + 1
  h.flush
  IO.println s!"wmap {tag}: K {nKc} E {nEc} aux {ax.size} blocks {lay.blocks.length} auxBlks {lay.aux.length}"

end QxWmap

#eval QxWmap.main
