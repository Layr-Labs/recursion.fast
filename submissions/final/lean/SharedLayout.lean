import PackedBundle0335
import BitLabels

/- Layout experiment for the shared gate and wire schedule of
   Layr-Labs/recursion.fast#1183 (ad8a6853). Keep the compact terminal's
   five Frobenius halvings and 15/12/9 opening. No verifier dispatch. -/
namespace Packed674.Columns14.SharedLayout
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Machine RowFold LeanVM.Parameters
open Machine.Chain (Span initialSpans four bridge validSpan)
set_option maxRecDepth 20000
set_option autoImplicit false

-- Each pair records the number of FE2 elements and following nonce bits.
-- A zero bit count is a write without a new challenge.
def slots : List (Nat × Nat) :=
  [(0,11)] ++ List.replicate 6 (0,6) ++
  List.replicate 15 (3,7) ++ List.replicate 5 (4,8) ++ [(3,0)] ++
  List.replicate 4 (4,8) ++ [(9,8),(0,7),(0,6)] ++
  List.replicate 15 (2,7) ++ List.replicate 6 (3,7) ++ [(1,0)] ++
  List.replicate 3 (3,7) ++ [(4,8)] ++
  List.replicate 15 (2,7) ++ List.replicate 9 (3,7) ++
  [(4,8),(1,7)] ++ List.replicate 5 (1,7) ++ [(0,20)]

def widths := (slots.map Prod.snd).filter (· != 0)
def fields := (slots.map Prod.fst).sum
def dataEnd := 824 + 16 * fields
def packedSize := dataEnd + 8 * ((widths.sum - 48 + 63) / 64)
def logicalSize := 840 + 16 * fields + 8 * widths.length

def schedule : List Lvm6.V.Item :=
  [.G 6, .D 26] ++ V.rep 6 [.G 1] ++
  V.rep 15 (rnd 3 2) ++ V.rep 5 (rnd 4 3) ++ [.E 3] ++
  V.rep 4 (rnd 4 3) ++ [.E 9,.G 3,.G 2,.G 1] ++
  V.rep 15 (rnd 2 2) ++ V.rep 6 (rnd 3 2) ++ [.E 1] ++
  V.rep 3 (rnd 3 2) ++ [.E 4,.G 3] ++
  V.rep 15 (rnd 2 2) ++ V.rep 9 (rnd 3 2) ++
  [.E 4,.G 3,.E 1,.G 2] ++ V.rep 5 (rnd 1 1) ++ [.G 0]

def slotShape := slots.flatMap fun (n,w) =>
  (if n = 0 then [] else [n*16]) ++ (if w = 0 then [] else [8])

def queryShape := schedule.flatMap fun item => match item with
  | .E n => [n*16]
  | .G _ => [8]
  | .D _ => []
  | _ => [0]

theorem layout : fields = 222 ∧ widths.length = 91 ∧ widths.sum = 659 ∧
    packedSize = 4456 ∧ Front.packedSize - packedSize = 1344 ∧
    logicalSize = 5120 ∧ slotShape = queryShape ∧ 840 + queryShape.sum = logicalSize := by decide +kernel

-- Packed high padding is canonical. A nonzero suffix after the last
-- nonce causes BitLabels.read to fail, even with 29 spare bits.
theorem nonce_roundtrip (ns : List Nat) (n : Nat) :
    BitLabels.read widths n = some ns ↔ BitLabels.pack widths ns = some n :=
  ⟨BitLabels.pack_read,BitLabels.read_pack⟩

def frontSpans := msgsAux [] schedule 976 96

def replay : List Span :=
  let d := Front.logicalSize - logicalSize
  initialSpans ++ frontSpans ++ [(6984-d,56)] ++
    four (7040-d) ++ bridge (7856-d) 2 3840 ++ four (11912-d) ++
    bridge (12728-d) 2 3072 ++ four (16016-d)

theorem replay_layout : frontSpans.length = 117 ∧ replay.length = 271 ∧
    replay.all (fun m => decide (validSpan m)) = true := by decide +kernel

end Packed674.Columns14.SharedLayout
