import LogLoad
import ProjectedDirectCrop
import ProjectedWiringLoad
import ProjectedWiringSteps
import ProjectedFrontMachine
import ProjectedExecDelivery
import ProjectedDirectPrograms

-- ProjectedDirectLog.lean
section
namespace ProjectedRow.LogTree
open RecursionFast Lvm.X
open Lvm6.ProjectedLedger (Stage)
open Lvm6.Hybrid.Lut (table)
open LogWords (crop)
set_option maxRecDepth 6000
set_option maxHeartbeats 500000
namespace Rows
def columnWith (project:List Prim):Stage→ℕ→List Prim
  | .outer,k => if k=23 then project else [.op .or 155 154 154]
  | .middle,_ => [.op .or 155 154 154]
def sweepWith (project:List Prim) (a:Stage) (k:ℕ):XIR :=
  .seq (beginFetch a k) (.loopK 200 192 (toWord (rows a))
    (.seq (.seq (probe k) (.blk (columnWith project a k)))
      (.seq (.store 191 155) (bump a))))
def copyWith (project:List Prim) (a:Stage):ℕ→XIR
  | 0 => Depth.skip
  | n+1 => .seq (copyWith project a n) (sweepWith project a n)
def cacheWith (project:List Prim):XIR :=
  .seq (copyWith project .outer 24) (copyWith project .middle 32)
theorem column_with (a:Stage) (k:ℕ) :
    column a k=columnWith (table crop 155 154) a k:=by
  cases a <;> simp [column,columnWith]
theorem copy_with (a:Stage) (n:ℕ) :
    copy a n=copyWith (table crop 155 154) a n:=by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copy,copyWith,ih,sweep,step,fetch,column_with]
    rfl
theorem cache_with:cache=cacheWith (table crop 155 154):=by
  rw [cache,copy_with,copy_with]
  rfl
end Rows
def loadWith (project:List Prim):XIR :=
  .seq Keys.setup (.seq Depth.tree (Rows.cacheWith project))
theorem load_with:load=loadWith (table crop 155 154):=by
  rw [load,Rows.cache_with]
  rfl
def loadExec:XIR:=loadWith (table LogWords.cropExec 155 154)
theorem load_exec:load=loadExec:=by
  rw [load_with,LogWords.table_crop,loadExec]
end ProjectedRow.LogTree
end

-- ProjectedWiring.lean
section
namespace Lvm6.ProjectedWorker.Core
open RecursionFast Lvm.X ProjectedRow.LogTree ProjectedRow.Recode
open ProjectedFront ProjectedActual ProjectedSwitch
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
attribute [local irreducible] semXIR Entry.ready
noncomputable section
def body:XIR := .seq terminal (.seq reset (.seq reload decoders))
theorem execution:Execution terminalScheme terminalBase body:=by
  intro hg vk L c π x t j _ _ hc hv _ hl hj y U u m hm h₁ h₂ hd
  obtain ⟨hi,hr,hs⟩:=terminal_spec hv hc.ok hl hj hm hd
  obtain ⟨hi',hr',hs',hmd,hod⟩:=reload_spec hd hc.ok hc.ready hv hl
    (fullHeader terminalScheme terminalBase L x j) hi hr hs
  rw [recovered,body,semXIR_seq,semXIR_seq,semXIR_seq]
  exact decode_spec _ hi' hr' hv _ hs' hmd hod h₁ h₂
theorem budget:Budget body 269781009232118 42404 506237:=by
  have first:=(Tape.records_budget.chain ProjectedTerminalRun.budget Tape.records_keeps).thenFixed
    fromTerminal_fixed
  have again:=Tape.budget.chain load_budget Tape.keeps
  have last:=Core.middle_fixed.seq (fromMiddle_fixed.seq Core.outer_fixed)
  exact first.restart (again.thenFixed last)
theorem certificate:CertificateR Fuel.claim (Fuel.prover (wrap body)) :=
  finalize execution budget (by decide) (by decide) (by decide)
end
end Lvm6.ProjectedWorker.Core
end

-- ProjectedExecFinal.lean
section
namespace Lvm6.ProjectedWorker.Core
open RecursionFast Lvm.X ProjectedFront
open ProjectedRow ProjectedRow.Delivery
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
def terminalExec:XIR :=
  .seq (.seq Tape.records ProjectedTerminalRun.program) (Recode.Transfer.programExec .middle).ir
def solveMiddleExec:XIR :=
  .seq (Fold.programExec .middle).ir (.seq (Recode.stage .middle) (Delivery.middleExec midMap))
def solveOuterExec:XIR :=
  .seq (Fold.programExec .first).ir (.seq (Recode.stage .first) (Delivery.outerExec bigMap))
def decodersExec:XIR :=
  .seq solveMiddleExec (.seq (Recode.Transfer.programExec .first).ir solveOuterExec)
def bodyExec:XIR :=
  .seq terminalExec (.seq reset (.seq (.seq Tape.readTape LogTree.loadExec) decodersExec))
theorem terminal_exec:terminal=terminalExec:=by
  rw [terminal,terminalExec,Recode.fromTerminal,Recode.Transfer.program_exec]
theorem decoders_exec:decoders=decodersExec:=by
  rw [decoders,decodersExec,solveMiddle,solveMiddleExec,Fold.program_exec,Delivery.middle_exec,
    Recode.fromMiddle,Recode.Transfer.program_exec,solveOuter,solveOuterExec,
    Fold.program_exec,Delivery.outer_exec]
theorem body_exec:body=bodyExec:=by
  rw [body,bodyExec,terminal_exec,reload,LogTree.load_exec,decoders_exec]
def implementation:Submission:=Fuel.prover (wrap bodyExec)
theorem implementation_certified:CertificateR Fuel.claim implementation:=by
  rw [implementation,← body_exec]
  exact certificate
end Lvm6.ProjectedWorker.Core
end
