import Full26
import Replay26
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 12000000
namespace Wide.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters Lvm6
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (occB zpB reqsB)
open Lvm6.CompactB Wide.Priced
open Multiproof.TruncatedMerkle (projectedReadMIR projectedReadMIR_sem logicalAnswer)
open Multiproof.TruncatedMerkle (projectedRow projectedRead)
def capWB : ℕ → ℕ
  | 0 => 194
  | 1 => 1398
  | _ => 5052
theorem frontDB :
    msgsBwide.drop 1 = msgsOp (V.capOfL (levsB P17Bwide)) (V.occL (levsB P17Bwide)) tPBwide [] (V.widths (sched6B P17Bwide))
      (hdrLen P17Bwide) 0 (opsOf (levsB P17Bwide) (sched6B P17Bwide)) ∧
    contigOp (V.capOfL (levsB P17Bwide)) [] (V.widths (sched6B P17Bwide)) 0 (opsOf (levsB P17Bwide) (sched6B P17Bwide)) = true ∧
    capsOp (V.capOfL (levsB P17Bwide)) (V.occL (levsB P17Bwide)) tPBwide [] (V.widths (sched6B P17Bwide)) (hdrLen P17Bwide)
      (opsOf (levsB P17Bwide) (sched6B P17Bwide)) = (List.range 3).map (fun i => (Wide.Priced.ht i, zpB i + occB i, 8 * (capWB i - 5))) ∧
    (List.range 3).all (fun i => V.capOfL (levsB P17Bwide) (Wide.Priced.ht i) (zpB i + occB i) == XB.lvB i &&
      V.occL (levsB P17Bwide) (Wide.Priced.ht i) (zpB i + occB i) == occB i && 5 ≤ capWB i) = true := by
  unfold msgsBwide
  decide +kernel
theorem rowsB_layout : regs ≤ wBBwide 0 ∧ (∀ i < 2, wBBwide i + occB i * 2 ^ Wide.Priced.ht i ≤ wBBwide (i + 1)) ∧
    wBBwide 2 + occB 2 * 2 ^ Wide.Priced.ht 2 ≤ bXBwide := by
  refine ⟨by decide, fun i hi => ?_, by decide⟩
  interval_cases i <;> decide
def capB (π : Proof) (i : ℕ) : List Digest := capOf6 π (8 * (capWB i - 5)) (XB.lvB i)
theorem levDB {i : ℕ} (hi : i < 3) : V.capOfL (levsB P17Bwide) (Wide.Priced.ht i) (zpB i + occB i) = XB.lvB i ∧
    V.occL (levsB P17Bwide) (Wide.Priced.ht i) (zpB i + occB i) = occB i ∧ 5 ≤ capWB i := by
  have h := List.all_eq_true.1 frontDB.2.2.2 i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
def rowsBT (i : Nat) (L : Log) (cap : List Digest) (p : Nat) : List K :=
  projectedRow (Wide.Priced.ht i) (XB.lvB i) 0 (occB i) L cap p

end Wide.Front
