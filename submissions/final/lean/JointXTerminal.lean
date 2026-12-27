import PackedBundle0362

namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Layer Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.Subfield32.Fast PackedTable Table Cascade
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

def endProgram (emit : XIR) :=
  indexed (ingest (stagedSetup (prepareInputs (.seq setLimits chainStage)))) emit

/-- Only the last output stage changes. The setup, Merkle readers and three
    decoders remain shared with the existing packed terminal. -/
theorem end_resources (emit : XIR)
    (bounds : ∀ t, SafeStage emit ∧ outs emit t ≤ outCap ∧ sizeIR emit ≤ 124908 ∧
      Lvm.X.cost emit t ≤ 832000000000) :
    TerminalOk (endProgram emit) ∧ sizeIR (endProgram emit) ≤ 610000 := by
  let pre := prepareInputs (.seq setLimits chainStage)
  have st (i : Fin 3) : SafeStage (pre i) ∧ hasOut (pre i) = false := by
    obtain ⟨a,b,_⟩ := setLimits_static 0
    obtain ⟨c,d,_⟩ := chainStage_static
    obtain ⟨e,f,_⟩ := stageInputs_static i 0
    unfold pre prepareInputs
    split
    · exact ⟨(a.seq c).seq e,by simp [hasOut,b,d,f]⟩
    · exact ⟨e,f⟩
  have setup (i : Fin 3) : SafeStage (stagedSetup pre i) ∧
      hasOut (stagedSetup pre i) = false :=
    ⟨(st i).1.seq (rebuild_static i 0).1,by
      simp only [stagedSetup,hasOut,(st i).2,(rebuild_static i 0).2.1,Bool.or_self]⟩
  -- The last layer reads all coefficients directly. It needs no lower stage.
  have n : sizeIR (stagedSetup pre 0) + sizeIR (stagedSetup pre 1) +
      sizeIR (stagedSetup pre 2) ≤ 300000 := by
    have := (setLimits_static 0).2.2.1
    have : sizeIR chainStage ≤ 88000 := by decide +kernel
    have := (stageInputs_static 0 0).2.2.1
    have := (stageInputs_static 1 0).2.2.1
    have := (stageInputs_static 2 0).2.2.1
    have := (rebuild_static 0 0).2.2.1
    have := (rebuild_static 1 0).2.2.1
    have top : sizeIR (rebuild 2) ≤ 16730 := (build_static 2 0).2.2.2.1
    simp only [stagedSetup,pre,prepareInputs,show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide,↓reduceIte,sizeIR]
    omega
  have sz : sizeIR (endProgram emit) ≤ 610000 := by
    have ing (k : Fin 3) := (ingest_static (stagedSetup pre) k (setup k).1 (setup k).2).2.2.1
    have := ing 0
    have := ing 1
    have := ing 2
    have := (index_static 0).1
    have := (Recovery.scan_and_decode_budget 0).1
    have := (bounds 0).2.2.1
    change sizeIR (indexed (ingest (stagedSetup pre)) emit) ≤ 610000
    simp only [indexed,pipeline,Machine.level,indexedIngest,show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide,↓reduceIte,sizeIR,show (2 : Fin 3).val = 2 from rfl,
      show (1 : Fin 3).val = 1 from rfl,Fin.val_zero]
    omega
  have m := (bounds 0).2.2.1
  refine ⟨(probe_resources (stagedSetup pre) emit (fun i => (setup i).1)
    (fun i => (setup i).2) (bounds 0).1 (fun t => (bounds t).2.1) (by omega) ?_).1,sz⟩
  intro t
  have := (stageInputs_static 0 t).2.2.2
  have := (stageInputs_static 1 t).2.2.2
  have := (stageInputs_static 2 t).2.2.2
  have := (rebuild_static 0 t).2.2.2
  have := (rebuild_static 1 t).2.2.2
  have := (rebuild_static 2 t).2.2.2
  have := (bounds t).2.2.2
  have := (setLimits_static t).2.2.2
  have := chainStage_static.2.2.2 t
  simp only [stagedSetup,pre,prepareInputs,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide,↓reduceIte,Lvm.X.cost]
  omega

open private Packed674.Machine.Cascade.reassociate from PackedExtCascadeTerminal

theorem end_eq (emit : XIR) (I : Array Word) (s : St) :
    semXIR I (endProgram emit) s = semXIR I emit (semXIR I beforeFinish s) := by
  have i₁ : (1 : Fin 3) ≠ 2 := by decide
  have i₀ : (0 : Fin 3) ≠ 2 := by decide
  simp only [endProgram,indexed,pipeline,Machine.level,indexedIngest,ingest,stagedSetup,prepareInputs,
    ite_true,show (2 : Fin 3).val = 2 from rfl,ite_eq_right i₁,ite_eq_right i₀,beforeFinish,initStage,layers,nextLayer,body,
    decodeLayer]
  exact Packed674.Machine.Cascade.reassociate I s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Packed674.JointInner.View
