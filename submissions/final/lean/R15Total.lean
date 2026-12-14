-- Full size, cost, termination and output bounds. Based on #229 CompactBCert and #140 G3C24Exec.
import R15Linked
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

namespace Lvm6.H19.Linked
open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6.X Lvm6.CompactB Lvm6.CompactB.R15
open Lvm6.Subfield32.Static

theorem output_wf : WF output :=
  ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIRConst _ _, wf_leftOutIR _ _ _ segment_ok.2.1,
    wf_leftOutIR _ _ _ segment_ok.2.1⟩

theorem output_fixed : NoLoopT output :=
  ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT], noLoopT_leafStmtIRConst _ _,
    noLoopT_leftOutIR _ _ _, noLoopT_leftOutIR _ _ _⟩

theorem segment_caps : segCost sg ≤ 10000000 ∧ segOuts sg ≤ 1000000 := by decide +kernel

attribute [local irreducible] sg downward frontAllBC

theorem output_cost (t : ℕ) : cost output t ≤ 30000000 := by
  have hc := cost_leafStmtIRConst 6 (toWord 131072) t
  rw [cost_leafStmtIR] at hc
  have h := segment_caps.1
  simp only [output, cost, emit6IR, tcp6IR, tcp6Body, blkSteps,
    List.length_cons, List.length_nil, cost_leftOutIR sg XB.tBA XB.sBA t segment_ok.1,
    cost_leftOutIR sg XB.tBB XB.sBB t segment_ok.1, toNat_toWord (show 4 < 2 ^ 64 by norm_num)]
  rw [ite_eq_right (show ¬ 0 + 1 = (0 : ℕ) by decide), ite_eq_right (show ¬ 0 + 1 + 1 = (0 : ℕ) by decide)]
  omega

theorem output_outs (t : ℕ) : outs output t ≤ outCap := by
  have h1 := outs_leftOutIR_le sg XB.tBA XB.sBA t
  have h2 := outs_leftOutIR_le sg XB.tBB XB.sBB t
  have h := segment_caps.2
  simp only [outCap, output, outs, emit6IR, tcp6IR, tcp6Body, outs_leafStmtIRConst,
    toNat_toWord (show 4 < 2 ^ 64 by norm_num)]
  omega

theorem terminal_ok : DecOkBC terminal where
  wf := ⟨wf_frontAllBC, (wellFormed_iff _).mp descent_checked.1, output_wf⟩
  bounds c π L s hp hq ht hi hm := by
    have hB := decOkBC_main.bounds c π L s hp hq ht hi hm
    rw [decBOfC, boundsOk_seq] at hB
    rw [terminal, boundsOk_seq, boundsOk_seq]
    exact ⟨hB.1, boundsOk_of_noLoopT' ((fixed_iff _).mp descent_checked.2.1) _,
      boundsOk_of_noLoopT' output_fixed _⟩
  cost t := by
    have hf := cost_frontAllBC_le t
    rw [show sizesBC.length = 10 from rfl] at hf
    have hd : cost downward t ≤ 276000000000000 :=
      (cost_fixed _ t ((fixed_iff _).mp descent_checked.2.1)).le.trans descent_checked.2.2.2.1
    have ho := output_cost t
    change cost frontAllBC t + (cost downward t + cost output t + 1) + 1 ≤ _
    generalize cost downward t = cd at hd ⊢
    generalize cost frontAllBC t = cf at hf ⊢
    generalize cost output t = co at ho ⊢
    omega
  outs t := by
    have hd : outs downward t = 0 := outs_zero _ t descent_checked.2.2.1
    change outs frontAllBC t + (outs downward t + outs output t) ≤ _
    rw [outs_frontAllBC, hd, zero_add, zero_add]
    exact output_outs t

theorem code_wf : WF code :=
  ⟨wf_parseIR _, ⟨wf_dec24, wf_parseIR _, by simp [WF], terminal_ok.wf⟩, wf_wIR⟩

theorem fuel (t : ℕ) : XB.mem6B + mpwX * t + cost code t + 8 ≤ XB.fuel6B t := by
  have a := cost_dec24 t
  change cost Wide.decodeH t ≤ _ at a
  have b := terminal_ok.cost t
  have e : blkSteps 0 ≤ 8 := by simp [blkSteps]
  simp only [code, both, elseBC, cost, cost_parseIR, cost_wIR, List.length_nil, XB.mem6B, mpwX, XB.fuel6B]
  generalize blkSteps 0 = z at e ⊢
  generalize cost terminal t = cb at b ⊢
  generalize cost Wide.decodeH t = ca at a ⊢
  omega

#print axioms terminal_ok
#print axioms code_wf
#print axioms fuel
end Lvm6.H19.Linked
