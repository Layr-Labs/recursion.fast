import ProjectedRecodeFlags
import ProjectedActual
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 60000
set_option maxRecDepth 1000
open Lvm6
open ProjectedOuterRecovery
open ProjectedSetup (Both)
open LeanVM.Parameters (E2)
attribute [local irreducible] Fintype.card Finset.univ
def outerAnswers (t:Both) (i:Fin (length .first)):Answer .first :=
  .large (ProjectedSetup.outer t) i
def middleAnswers (t:Both) (i:Fin (length .middle)):Answer .middle :=
  .small (ProjectedSetup.middle t i)
def outerEntry (x:E2) (l:Fin 4):K:=Physical.embed (Lanes.convert (ProjectedPack.coord x l))
def middleEntry (x:E2) (l:Fin 2):K:=Lanes.whole (ProjectedSwitch.coords x l)
def outerInput (m:ProjectedSwitch.Row):Input .first:=fun l i => outerEntry (m i) l
def middleInput (U:ProjectedTerminal.Reading):Input .middle :=
  fun l i => middleEntry (ProjectedSwitch.Last.message U i) l
end
end ProjectedRow.Recode
