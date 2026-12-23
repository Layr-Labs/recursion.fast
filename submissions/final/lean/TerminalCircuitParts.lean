import Lvm6FormatP17
import Lvm6NodeDeploy
import TerminalHorner

open Lvm6

def terminalL3 : Shape := P17

theorem terminalL3_counts :
    qSOf terminalL3 = terminalL3.qS ∧ piLenOf terminalL3 = terminalL3.piLen := by decide +kernel

theorem terminalL3_geometry :
    fsLenOK terminalL3 = true ∧ shapeOK terminalL3 = true ∧ stackOK terminalL3 = true := by decide +kernel

theorem terminalL3_query :
    let l := Params17.levels.getD 2 (0, 0, 0, 0, [])
    Params17.queryOK l 29 0 16 = true := by decide +kernel

theorem terminalL3_ledger :
    let l := Params17.levels.take 3
    (List.range l.length).all (fun i =>
      let level := l.getD i (0, 0, 0, 0, [])
      let nextList := if i + 1 < l.length then Params17.listOf (l.getD (i + 1) (0, 0, 0, 0, [])) else 0
      Params17.levelRoundsOK level (Params17.foldGrind.getD i 0) &&
      Params17.listOK (i == 0) level (Params17.oodGrind.getD i 0) &&
      Params17.queryOK level (Params17.queries.getD i 0) nextList (Params17.queryGrind.getD i 0)) = true ∧
    Params17.admits 2 2 = true ∧
    3 * terminalL3.qS / 2 ≤ Params17.qV := by decide +kernel

open Lvm6.Q Lvm6.QC Lvm6.Node.Dep Lvm.Loop Lvm.Loop.Build Lvm.Q2

def terminalCc (I : Inp) (B : ℕ) (gate : Cell) : BM Unit := ccGI I B gate

def terminalPlan := planOf terminalL3

def terminalOpens := opens6 (lvOf terminalL3) (itsOf terminalL3)

def terminalProgram := Lvm.VF.toProgramF nK 0 (terminalCc inpD ccbC gateC)

def originalProgram := Lvm.VF.toProgramF nK 0 (ccGI inpD ccbC gateC)

def reportProgram (p : Program) : Nat × Nat :=
  (p.blocks.length, (p.blocks.map fun b => b.tpl.length).sum)

