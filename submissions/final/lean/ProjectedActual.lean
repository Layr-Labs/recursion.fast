import ProjectedPlay
import ProjectedPackOrigin
import ProjectedSwitchRewindLast
import RhsRecover
namespace Lvm6.ProjectedActual
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedParser ProjectedPending
open ProjectedMatrix ProjectedMatrix.Puncture LeanVM.Parameters
open ProjectedRun (Terms decode)
open Lvm (FE2)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8100
attribute [local irreducible] Fintype.card Finset.univ
open ProjectedScheduleProof ProjectedFront
open ProjectedSetup (Both good)
open ProjectedFront (Input Verified expanded inputOf)
open ProjectedSwitch (First Second firstLog nextLog secondLog)
open ProjectedPack (WireWord)
open ProjectedCode.Transport (middleRows64)
open ProjectedRow.Delivery (recover_outer)
variable {t:Both} (ht:good t)
abbrev small (t:Both):=middleRows64 (ProjectedSetup.middle t)
def outerD:ProjectedPack.decoder :=
  (ProjectedPack.stage_certificate (Probe.valid ht)).2.2.choose
def middleD:ProjectedSwitch.Decoder :=
  (ProjectedSwitch.stage_certificate ht.2.2.1).2.2.choose
theorem outerD_ok:Function.LeftInverse (outerD ht) (ProjectedPack.linear (Probe.code t)) :=
  (ProjectedPack.stage_certificate (Probe.valid ht)).2.2.choose_spec
theorem middleD_ok:Function.LeftInverse (middleD ht) (ProjectedSwitch.linear (small t)) :=
  (ProjectedSwitch.stage_certificate ht.2.2.1).2.2.choose_spec
def paritySet (Y:WireWord):Finset (Tape 60) :=
  (recover_outer (ω:=ProjectedSetup.outer t) ht.1.1 ht.1.2.1 Y).choose
abbrev RowsSeen:=Finset (Fin (2^22))
def masked (Y:WireWord) (I:RowsSeen):WireWord:=fun j =>
  if j∈I then Y j else none
theorem masked_hits (Y:WireWord) (I:RowsSeen) (m:ProjectedPack.Message) :
    ProjectedOuterRecovery.Lanes.hits (ProjectedRow.Collect.big (ProjectedSetup.outer t))
        (ProjectedPack.partialWord (masked Y I)) m =
      agree (ProjectedPack.sites Y∩I) (ProjectedPack.received Y)
        (ProjectedPack.encoded (Probe.code t) m):=by
  change ProjectedCode.support (ProjectedPack.encode (Probe.code t)) m
    (ProjectedPack.partialWord (masked Y I))=_
  rw [←ProjectedPack.positions]
  ext j
  rw [ProjectedMatrix.Puncture.coord,ProjectedMatrix.Puncture.coord,Finset.mem_inter,
      ProjectedPack.sites,ProjectedPack.sites,Finset.mem_filter,Finset.mem_filter]
  by_cases hj:j∈I <;>
    simp [ProjectedPack.received,ProjectedPack.partialWord,masked,hj]
def outerGame (Y:WireWord) (I:RowsSeen) (S:ProjectedSwitch.Start) :=
  game .outer (ProjectedPack.linear (Probe.code t)) (outerD ht)
    (ProjectedPack.sites Y) S (fun v => v∉paritySet ht (masked Y I))
def middleGame (V:ProjectedSwitch.Partial) (S:ProjectedSwitch.Last.Start) :=
  game .middle (ProjectedSwitch.linear (small t)) (middleD ht)
    (ProjectedSwitch.sites V) S (fun _ => True)
theorem outer_start (Y:WireWord) (I:RowsSeen) (S:ProjectedSwitch.Start) :
    admits (p0 .outer) (outerGame ht Y I S).at0:=by
  unfold outerGame
  refine (game_start .outer _ _ _ _ _).mpr ?_
  refine certified .outer _ _ _ _ (outerD_ok ht)
    (ProjectedPack.linear_certificate (Probe.valid ht) (by decide)) ht.1.2.2.2.1 _
    ⟨paritySet ht (masked Y I),?_,fun _ h => h⟩
  exact (recover_outer (ω:=ProjectedSetup.outer t) ht.1.1 ht.1.2.1 (masked Y I)).choose_spec.1
theorem middle_start (V:ProjectedSwitch.Partial) (S:ProjectedSwitch.Last.Start) :
    admits (p0 .middle) (middleGame ht V S).at0:=by
  unfold middleGame
  refine (game_start .middle _ _ _ _ _).mpr ?_
  refine certified .middle _ _ _ _ (middleD_ok ht)
    (ProjectedSwitch.single ht.2.2.1) ht.2.2.2.1 _ ⟨∅,?_,fun _ _ => trivial⟩
  simp [ProjectedScalar.fraction,reserveFee]
end
end Lvm6.ProjectedActual
