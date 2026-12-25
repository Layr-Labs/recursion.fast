import TerminalStorage
import SparsePack003

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Typed
open Lvm6 Lvm6.Tower32 Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Placement
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def lanes (c w n stride : Nat) : DReg :=
  ⟨.K, c, n*stride, [w], n, (List.range n).map fun i => w + stride*i⟩

/-- Check each lane family once. The result holds for every row in that family. -/
def laneCheck (ly : Lay) (c w n stride : Nat) : Bool :=
  ly.blocks.all (fun b => decide (b.stK + b.twK * 2 ^ b.l ≤ c ∨ c + n*stride ≤ b.stK)) &&
  ly.cst.all (fun r => decide (r.1 + r.2.length ≤ c ∨ c + n*stride ≤ r.1)) &&
  firstCover c (n*stride) (ly.dense ++ ly.inp) == some (lanes c w n stride)

def aliases (ly : Lay) : Bool :=
  cellsAtRB ly sbC trY 65536 && cellsAtRB ly sgC sigY 597 && cellsAtRB ly pbC pubY 1024 &&
  laneCheck ly xsC xsY 17 512 && laneCheck ly ysC ysY 4 512 && laneCheck ly mdC mdY 4 1 &&
  aligned ly

def liveLay : Lay :=
  match Matrix.solve program specification with
  | .ok l => l.lay
  | .error _ => Lvm6.Inner4Ary.Asm.tiLeaf4.lay

namespace Matrix
open Lvm6.V

private def checkEntries (ka : Array (FE2 × Nat)) (P : PT) : Bool :=
  let ks := ka.map (·.2)
  let ix := mkIx ka
  let st := P.foldG (stepK ks ix) ⟨true, ka.map (·.1), []⟩
  let sa := st.side.toArray
  P.okBG && st.ok && (zpassK ks ix st.D).all (· == 0) && (zpassF sa (mkIx sa) (sa.map (·.1))).all (· == 0)

private def validate (ka : Array (FE2 × Nat)) (m : Cache) : Bool :=
  checkEntries ka m.table && twinOK false m.even && twinOK true m.odd &&
  m.plain.okB && m.plain.gk.size == 1 && (m.plain.gk.getD 0 default).l == 11 &&
  gk2lOk (m.plain.gk.getD 0 default) m.plan && gk2lOk m.even m.evenPlan

/-- The row array is local to this function. Only the compact matrix
    representation and its validation result survive initialization. -/
def buildChecked (q : Program) (ly : Lay) : Cache × Bool :=
  let entries := rowsKG q ly
  let m := build entries
  (m, validate entries m)

theorem buildChecked_eq (q : Program) (ly : Lay) :
    (buildChecked q ly).1 = build (rowsKG q ly) ∧
    (buildChecked q ly).2 = (buildChecked q ly).1.checked q ly := ⟨rfl, rfl⟩

end Matrix

private def initialized := Matrix.buildChecked program liveLay
def liveCache := initialized.1

def liveOk : Bool :=
  Terminal.guard liveLay && aliases liveLay && initialized.2

private theorem validated :
    initialized.2 = liveCache.checked program liveLay :=
  (Matrix.buildChecked_eq program liveLay).2

attribute [local irreducible] program liveLay liveCache

theorem live_sound (h : liveOk = true) :
    liveLay.Ok program ∧ Terminal.guard liveLay = true ∧ aliases liveLay = true ∧
      liveCache.checked program liveLay = true := by
  simp only [liveOk, validated, Bool.and_eq_true] at h
  refine ⟨?_,h.1.1,h.1.2,h.2⟩
  have g := h.1.1
  simp only [Terminal.guard, Gsp.okBX_eq, Bool.and_eq_true] at g
  exact g.1.1.1.1.1.1.1.1

end Packed674.Unified.Terminal
