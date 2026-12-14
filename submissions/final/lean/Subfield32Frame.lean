import Subfield32FDLane
import Lvm6FDNw
import Lvm6XDescSb
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.Frame
open RecursionFast Lvm.X Lvm.Nb Finset Lvm6.FD Lvm6.Subfield32.Machine

theorem basis_below {b r : Nat} (hr : r < b) (hb : 9 ≤ b) :
    ∀ gs, AllBelow b (basisCode r gs)
  | [] => by simp [basisCode, AllBelow]
  | g :: gs => by
    refine ⟨?_, basis_below hr hb gs⟩
    simp [AllBelow, shearCode, Prim.dst]; omega

theorem basis_free (r : Nat) : ∀ gs, hasOut (basisCode r gs) = false
  | [] => rfl
  | g::gs => by simp [basisCode, hasOut, basis_free r gs]

theorem rowFirst_writes {r : Nat} (h : r ≠ fG) (h7 : r ≠ 7) (h8 : r ≠ 8) :
    ¬ Writes NTT.rowFirst r := by
  simp [NTT.rowFirst, Writes, Prim.dst, h.symm, basis_no_write fG r h h7 h8 gates]

theorem rowFirst_below : AllBelow 187 NTT.rowFirst :=
  ⟨by simp [AllBelow, Prim.dst, fG], basis_below (by decide) (by decide) gates⟩

theorem copyPoint_below : AllBelow 208 (copyPoint zU zI) :=
  ⟨by simp [AllBelow, Prim.dst, zU], basis_below (by decide) (by decide) gates⟩

theorem mulPoint_below : AllBelow 208 mulPoint :=
  ⟨copyPoint_below, (allBelow_mulK_iff (by decide) (by decide)).2 trivial⟩

theorem mulIndex_below : AllBelow 208 mulIndex :=
  ⟨(allBelow_mulK_iff (by decide) (by decide)).2 trivial, basis_below (by decide) (by decide) _⟩

theorem copyPoint_nw {r : Nat} (h : r ≠ zU) (h7 : r ≠ 7) (h8 : r ≠ 8) :
    ¬ Writes (copyPoint zU zI) r := by
  simp [copyPoint, Writes, Prim.dst, h.symm, basis_no_write zU r h h7 h8 gates]
theorem wf_wtabNIR (N tb : ℕ) : WF (NTT.wtabNIR N tb) := by
  have rf := rowFirst_writes (r := rC2) (by decide) (by decide) (by decide)
  change ¬ Writes NTT.rowFirst 159 at rf
  have n3 : ¬ Writes (mulK fH fU fW) rC3 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  have n4 : ¬ Writes (invK fAl fH) rC3 := by rw [invK_writes_iff (by decide) (by decide)]; simp
  have n5 : ¬ Writes (mulK fN fH fAl) rC3 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, wf_rowNIR N⟩
  · simp [WF, Prim.dst, rTr]
  · simp +decide only [NTT.row0NIR, NTT.row0Body, rf, NTT.rowFirst_wf, WF, Writes, Prim.dst, uI, rTa, rN2, rC2, fG, cTmp, regs,
      List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp, forall_eq,
      exists_eq_left, or_false, and_true]
  · simp [WF, Prim.dst, rLv, rN3]
  · decide
  · decide
  · simp only [rowNIR, rowNBody, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, n3, n4, n5]
    simp [rLv, uT1, rAH, rTa, rTr, rC2, rN2, rC3, fU, fW, cTmp]


theorem allBelow_wtabNIR (N tb : ℕ) : AllBelow 187 (NTT.wtabNIR N tb) := by
  simp (disch := decide) only [NTT.wtabNIR, NTT.row0NIR, NTT.row0Body, rowFirst_below, rowNIR, rowNBody, AllBelow,
    allBelow_mulK_iff (show 9 ≤ 187 by decide), allBelow_invK_iff (show 12 ≤ 187 by decide), List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, Prim.dst, rTr, rLv, rN3, rC3, uI, rTa, rN2, rC2, fG, fU, fW, fH,
    fAl, fN, uT1, rAH, cTmp]
  decide


theorem allBelow_lamIR (N ℓ m B : ℕ) : AllBelow 208 (Lvm6.Subfield32.FD.lamIR N ℓ m B) := by
  refine ⟨allBelow_mono (by decide) (allBelow_wtabNIR N _), ?_, ?_, allBelow_treeIR N ℓ B ℓ, ?_⟩
  all_goals simp (disch := decide) only [Lvm6.Subfield32.FD.leavesIR, Lvm6.Subfield32.FD.leafBody, (show AllBelow 208 (copyPoint 195 190) from copyPoint_below), dummiesIR, dummyBody, invsIR, invBody, AllBelow,
    allBelow_invK_iff (show 12 ≤ 208 by decide),
    List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, Prim.dst, zA, zB, Lvm6.FD.zC,
    zD, Lvm6.FD.zT, zU, zW, zI, zC1, zN1, cTmp]
  all_goals decide


theorem allBelow_laneIR (N ℓ m B : ℕ) : AllBelow 208 (Lvm6.Subfield32.FD.laneIR N ℓ m B) := by
  have b1 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_bflyNIR16 N ℓ (tbA B))
  have b2 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_bflyNIR16 N (ℓ + 1) (tbA B))
  have f1 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_fwdNIR16 N (ℓ + 1) (tbA B))
  simp (disch := decide) only [Lvm6.Subfield32.FD.laneIR, zeroGIR, zeroBodyG, Lvm6.Subfield32.FD.synIR, Lvm6.Subfield32.FD.synBody, Lvm6.Subfield32.FD.corrIR, mulPoint_below, mulIndex_below, cosIR, cosBody, AllBelow,
    allBelow_mulK_iff (show 9 ≤ 208 by decide), allBelow_invK_iff (show 12 ≤ 208 by decide), List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, Prim.dst, b1, b2, f1, and_true, false_implies, implies_true, true_and, zA, zB, Lvm6.FD.zC, zD, zE,
    Lvm6.FD.zT, zU, zV, zW, zI, Lvm6.FD.zK, zS0, zS1, zC1, zN1, rA0, cTmp]
  decide


theorem nw_lamIR (N ℓ m B : ℕ) {r : ℕ} (hr : 208 ≤ r) : ¬ Writes (Lvm6.Subfield32.FD.lamIR N ℓ m B) r :=
  nw_of_allBelow hr (allBelow_lamIR N ℓ m B)


theorem nw_laneIR (N ℓ m B : ℕ) {r : ℕ} (hr : 208 ≤ r) : ¬ Writes (Lvm6.Subfield32.FD.laneIR N ℓ m B) r :=
  nw_of_allBelow hr (allBelow_laneIR N ℓ m B)


theorem wf_leavesIR (ℓ B : ℕ) : WF (Lvm6.Subfield32.FD.leavesIR ℓ B) := by
  have p := copyPoint_wf zU zI (by decide)
  have q := copyPoint_nw (r := zC1) (by decide) (by decide) (by decide)
  simp +decide [Lvm6.Subfield32.FD.leavesIR, Lvm6.Subfield32.FD.leafBody, p, q, WF, Writes, Prim.dst, zI, zA, zB, Lvm6.FD.zT, zC1, zN1, cTmp, regs]

  exact ⟨q, p⟩

theorem wf_lamIR (N ℓ m B : ℕ) : WF (Lvm6.Subfield32.FD.lamIR N ℓ m B) :=
  ⟨wf_wtabNIR N _, wf_leavesIR ℓ B, wf_dummiesIR ℓ m B, wf_treeIR N ℓ B ℓ, wf_invsIR ℓ B⟩


theorem wf_laneIR (N ℓ m B : ℕ) : WF (Lvm6.Subfield32.FD.laneIR N ℓ m B) := by
  refine ⟨?_, ?_, ?_, ?_, wf_bflyNIR16 N _ _, wf_fwdNIR16 N _ _, ?_, ?_, wf_bflyNIR16 N _ _⟩
  · refine ⟨by simp +decide [WF, Prim.dst, zA, zV, zN1], ⟨by decide, by decide, by decide⟩, by decide,
      ?_, ?_⟩
    · exact nw_seq (fun h => by simp only [Writes, cTmp, zC1] at h; omega)
        (nw_blk (by simp +decide [Prim.dst, zA, zC1]))
    · exact ⟨by simp [WF, zA, cTmp], by simp +decide [WF, Prim.dst, zA]⟩
  · refine ⟨by simp +decide [WF, Prim.dst, Lvm6.FD.zC, zS0, zS1, zN1], ⟨by decide, by decide, by decide⟩,
      by decide, ?_, ?_⟩
    · simp only [Lvm6.Subfield32.FD.synBody]
      refine nw_seq (fun h => ?_) (nw_seq (nw_blk ?_) (nw_seq (fun h => ?_) (nw_seq (fun h => ?_)
        (nw_seq (nw_mulK (by decide) (by decide)) (nw_seq (fun h => ?_) (nw_seq (nw_blk ?_)
          (nw_seq (nw_seq (copyPoint_nw (by decide) (by decide) (by decide)) (nw_mulK (by decide) (by decide))) (nw_blk ?_))))))))
      all_goals first
        | (simp only [Writes, zI, zU, zV, cTmp, zC1] at h; omega)
        | simp +decide [Prim.dst, zD, zA, zB, zE, zS0, zS1, Lvm6.FD.zC, zC1]
    · refine ⟨by simp [WF, zI], by simp +decide [WF, Prim.dst, zD, zA, zB, zE], by simp [WF, zU],
        by simp [WF, zV], wf_mulK _ _ _ (by decide), by simp [WF, zE, cTmp],
        by simp +decide [WF, Prim.dst, zS0], mulPoint_wf,
        by simp +decide [WF, Prim.dst, zS1, Lvm6.FD.zC]⟩
  · refine ⟨⟨wf_invK _ _ (by decide), mulIndex_wf,
      by simp +decide [WF, Prim.dst, Lvm6.FD.zK, Lvm6.FD.zT], ⟨by simp +decide [WF, Prim.dst, zD, zA], by simp [WF, zV],
      by simp +decide [WF, Prim.dst, zV], by simp [WF, zA, cTmp]⟩, by simp [WF]⟩, by simp [WF]⟩
  · simp +decide [WF, Prim.dst, rA0]
  · refine ⟨by simp +decide [WF, Prim.dst, zA, zB, Lvm6.FD.zC, zV, zN1], ⟨by decide, by decide, by decide⟩,
      by decide, ?_, ?_⟩
    · simp only [cosBody]
      refine nw_seq (fun h => ?_) (nw_seq (fun h => ?_) (nw_seq (fun h => ?_)
        (nw_seq (nw_mulK (by decide) (by decide)) (nw_seq (fun h => ?_) (nw_blk ?_)))))
      all_goals first
        | (simp only [Writes, zU, zW, cTmp, zC1] at h; omega)
        | simp +decide [Prim.dst, zA, zB, Lvm6.FD.zC, zC1]
    · exact ⟨by simp [WF, zA, cTmp], by simp [WF, zU], by simp [WF, zW], wf_mulK _ _ _ (by decide),
        by simp [WF, zB, cTmp], by simp +decide [WF, Prim.dst, zA, zB, Lvm6.FD.zC]⟩
  · simp +decide [WF, Prim.dst, rA0]


theorem hasOut_wtabNIR' (N tb : ℕ) : hasOut (NTT.wtabNIR N tb) = false := by
  simp [NTT.wtabNIR, NTT.row0NIR, NTT.row0Body, NTT.rowFirst, basis_free, rowNIR, rowNBody, Lvm.X.mulK, Lvm.X.invK, hasOut]


end Lvm6.Subfield32.Frame
