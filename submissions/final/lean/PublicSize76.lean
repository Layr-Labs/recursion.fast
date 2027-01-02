import PublicFinish76
namespace Packed674.Columns14.PublicTagged
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Layer Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.Subfield32.Fast PackedTable Table Cascade
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
def detached (code : XIR) : XIR :=
  let stage := XIR.seq code (.seq (Chain.guardedScan PublicChain.replayTab) (cpsIR PublicChain.copies))
  public_indexed (public_ingest (Input.stagedSetup (bitPrepare (.seq setLimits stage)))) finish
theorem detached_size : sizeIR (detached (.blk [])) = 411534 := by decide +kernel
theorem terminal_size (pre : PublicChain.Prefix) :
    sizeIR (public_terminal pre finish) = sizeIR pre.code + 411533 := by
  have eq (a : XIR) : sizeIR (detached a) + 1 = sizeIR a + sizeIR (detached (.blk [])) := by
    simp only [detached,public_indexed,public_pipeline,public_level,indexedIngest,public_ingest,
      Input.stagedSetup,bitPrepare,show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide,↓reduceIte,sizeIR]
    have h : blkSteps 0 = 1 := rfl
    simp only [List.length_nil,h]
    omega
  have h := eq pre.code
  rw [detached_size] at h
  change sizeIR (detached pre.code) = _
  omega
theorem terminal_bound (pre : PublicChain.Prefix) (h : sizeIR pre.code ≤ 51952) :
    sizeIR (public_terminal pre finish) ≤ 477799 := by
  rw [terminal_size]
  omega
end Packed674.Columns14.PublicTagged
