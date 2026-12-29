import PrivateRoot

namespace Packed674.Columns14.Tagged
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Layer Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.Subfield32.Fast PackedTable Table Cascade
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
def trial_terminal : XIR :=
  trial_indexed (trial_ingest (Input.stagedSetup (bitPrepare (.seq setLimits SharedChain.stage)))) Install.finish

theorem trial_resources : TerminalOk trial_terminal ∧ sizeIR trial_terminal ≤ 793000 := by
  have bounds := Install.finish_static
  let pre := bitPrepare (.seq setLimits SharedChain.stage)
  have st (i : Fin 3) : SafeStage (pre i) ∧ hasOut (pre i) = false := by
    obtain ⟨a,b,_⟩ := setLimits_static 0
    obtain ⟨c,d,_⟩ := SharedChain.stage_static
    obtain ⟨e,f,_⟩ := bitInputs_static i 0
    unfold pre bitPrepare
    split
    · exact ⟨(a.seq c).seq e,by simp [hasOut,b,d,f]⟩
    · exact ⟨e,f⟩
  have setup (i : Fin 3) : SafeStage (Input.stagedSetup pre i) ∧
      hasOut (Input.stagedSetup pre i) = false :=
    ⟨(st i).1.seq (Input.rebuild_static i 0).1,by
      simp only [Input.stagedSetup,hasOut,(st i).2,(Input.rebuild_static i 0).2.1,Bool.or_self]⟩
  -- The last layer loads the tagged polynomial and needs no lower stage.
  have n : sizeIR (Input.stagedSetup pre 0) + sizeIR (Input.stagedSetup pre 1) +
      sizeIR (Input.stagedSetup pre 2) ≤ 300000 := by
    have := (setLimits_static 0).2.2.1
    have := SharedChain.stage_static.2.2.1
    have := (bitInputs_static 0 0).2.2.1
    have := (bitInputs_static 1 0).2.2.1
    have := (bitInputs_static 2 0).2.2.1
    have := (Input.rebuild_static 0 0).2.2.1
    have := (Input.rebuild_static 1 0).2.2.1
    have top : sizeIR (Input.rebuild 2) ≤ 16730 := (Input.build_static 2 0).2.2.2.1
    simp only [Input.stagedSetup,pre,bitPrepare,show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide,↓reduceIte,sizeIR]
    omega
  have m := (bounds 0).2.2.1
  refine (trial_probe_resources (Input.stagedSetup pre) Install.finish (fun i => (setup i).1)
    (fun i => (setup i).2) (bounds 0).1 (fun t => (bounds t).2.1) (by omega) ?_)
  intro t
  have := (bitInputs_static 0 t).2.2.2
  have := (bitInputs_static 1 t).2.2.2
  have := (bitInputs_static 2 t).2.2.2
  have := (Input.rebuild_static 0 t).2.2.2
  have := (Input.rebuild_static 1 t).2.2.2
  have := (Input.rebuild_static 2 t).2.2.2
  have := (bounds t).2.2.2
  have := (setLimits_static t).2.2.2
  have := SharedChain.stage_static.2.2.2 t
  simp only [Input.stagedSetup,pre,bitPrepare,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide,↓reduceIte,Lvm.X.cost]
  omega

/-- Resource certificate on the full contract input domain, independent of
the semantic recovery proof on accepting logs. -/
theorem trial_computes (outside : Digest → Proof → Log → Option Wit) :
    Computes (Unified.Machine.machine trial_terminal) (Unified.Machine.E trial_terminal outside) XB.fuel6B :=
  Unified.Machine.computes trial_terminal trial_resources.1 outside

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem private_size : sizeIR trial_terminal = 483856 := by decide +kernel

theorem private_program_size : (Unified.Machine.machine trial_terminal).body.size ≤ progCap :=
  Unified.Machine.program_size trial_terminal (by rw [private_size]; decide)

theorem private_program_words :
    (Unified.Machine.machine trial_terminal).body.size = 1044591 := by
  rw [Unified.Machine.program_words, private_size]
end Packed674.Columns14.Tagged
