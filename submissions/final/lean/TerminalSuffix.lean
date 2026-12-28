import TerminalOpening

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo iopen)

def address (k : ℕ) := geo.laneAt (iopen+k)
def row0 := openings.getD 0 default
def row1 := openings.getD 1 default
def firstRounds := rep4 8 [.E 4,.G 16,.D 1]
def lastRounds := rep4 5 [.E 4,.G 16,.D 1]
def lastSum := rep4 9 (rnd4 2 2)
def hiCursor := (walkPlan4Sim shape.levels openCursor firstRounds).2
def cap1Cursor := (walkPlan4Sim shape.levels hiCursor [.E 8,.B]).2
def oodCursor := (stepPlan4 shape.levels cap1Cursor (.cap4 1)).2
def pos0Cursor := (walkPlan4Sim shape.levels oodCursor [.D 28,.E 2]).2
def lamCursor := (stepPlan4 shape.levels pos0Cursor (.pos 0 21)).2
def row0Cursor := (walkPlan4Sim shape.levels lamCursor [.G 16]).2
def lastCursor := (stepPlan4 shape.levels row0Cursor (.open4 0)).2
def scCursor := (walkPlan4Sim shape.levels lastCursor lastRounds).2
def pos1Cursor := (walkPlan4Sim shape.levels scCursor [.E 517,.B]).2
def row1Cursor := (stepPlan4 shape.levels pos1Cursor (.pos 1 20)).2
def sumCursor := (stepPlan4 shape.levels row1Cursor (.open4 1)).2

theorem suffix_schedule : shape.openPart2 =
    firstRounds ++ ([.E 8,.B] ++ (.cap4 1 :: ([.D 28,.E 2] ++ (.pos 0 21 ::
    ([.G 16] ++ (.open4 0 :: (lastRounds ++ ([.E 517,.B] ++ (.pos 1 20 ::
    .open4 1 :: (lastSum ++ [])))))))))) := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem suffix_geometry :
    row0.t = 27 ∧ row0.h = 22 ∧ row0.per = 5 ∧ row0.row = 1552 ∧ row0.pd0 + 6 ≤ plan.length ∧
    1 ≤ row0.pd0 ∧ (plan.getD row0.pd0 default).len = 72 ∧
    (∀ i : Fin 6, 1 ≤ i.val → (plan.getD (row0.pd0+i.val) default).len = 32) ∧
    row1.t = 20 ∧ row1.h = 20 ∧ row1.per = 6 ∧ row1.row = 512 ∧ row1.pd0 + 4 ≤ plan.length ∧
    1 ≤ row1.pd0 ∧ (plan.getD row1.pd0 default).len = 40 ∧
    (∀ i : Fin 4, 1 ≤ i.val → (plan.getD (row1.pd0+i.val) default).len = 32) ∧
    (shape.levels.getD 1 default).ht = 20 ∧ (shape.levels.getD 1 default).leafB / 8 = 64 ∧
    (shape.levels.getD 0 default).draws - 1 = 5 ∧ (shape.levels.getD 1 default).draws - 1 = 3 ∧
    laneW4 plan openCursor = address 0 ∧ laneW4 plan hiCursor = address 24 ∧
    laneW4 plan oodCursor = address 27 ∧ address 28 = address 27 + 9 * 28 ∧
    laneW4 plan pos0Cursor = address 29 ∧ address 29 = eLane6 plan row0.pd0 + 5 + 4 ∧
    laneW4 plan lamCursor = address 30 ∧ laneW4 plan lastCursor = address 32 ∧
    laneW4 plan scCursor = address 47 ∧ laneW4 plan pos1Cursor = address 49 ∧
    address 49 = eLane6 plan row1.pd0 + 5 + 0 ∧ laneW4 plan sumCursor = address 51 := by
  decide +kernel

def suffixProgram (σc : C2) (w0 : List RndC → List C2 → Cell → BM C2) :=
  openingProgram ccbC gateC σc w0 (address 0) (address 24) (address 27) (address 28)
    (address 29) (address 30) (address 32) (address 47) (address 49) (address 51)
    row0 row1 (eLane6 plan row0.i0) (eLane6 plan row1.i0)

end Packed674.Unified.Terminal
