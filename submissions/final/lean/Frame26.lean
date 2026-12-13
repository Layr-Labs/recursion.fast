import Builder26
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6500000
namespace Wide.Priced
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32 Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
theorem wf_parentBody (N ℓ B h : ℕ) : WF (parentBody N ℓ B h) := by
  refine ⟨?_, ⟨?_, ?_, nw_copyBody _ (by decide) (by decide), wf_copyBody _⟩, ?_, wf_bflyNIR N _ _, wf_fwdNIR N _ _, ?_,
    wf_bflyNIR N _ _, wf_fwdNIR N _ _, ?_, ⟨?_, ?_, nw_prodBody (by decide) (by decide), wf_prodBody⟩, ?_⟩ <;>
    simp +decide [WF, Prim.dst, zA, zD, zB, Lvm6.FD.zC, zE, zN2, zC2, zP, rA0, cTmp, regs]

theorem nw_parentBody (N ℓ B h : ℕ) {r : ℕ} (hr : 201 ≤ r) (hr' : r ≤ 205) (h3 : r ≠ zC2) (h4 : r ≠ zN2)
    (h5 : r ≠ zP) : ¬ Writes (parentBody N ℓ B h) r := by
  have hT : r ≠ cTmp := by simp [cTmp]; omega
  simp only [parentBody]
  refine nw_seq (nw_blk ?_) (nw_seq (nw_loopK h3 hT (nw_copyBody _ (by omega) hr')) (nw_seq (nw_blk ?_)
    (nw_seq (bflyNIR_nw_hi N _ _ (by omega)) (nw_seq (fwdNIR_nw_hi N _ _ (by omega)) (nw_seq (nw_blk ?_)
    (nw_seq (bflyNIR_nw_hi N _ _ (by omega)) (nw_seq (fwdNIR_nw_hi N _ _ (by omega)) (nw_seq (nw_blk ?_)
    (nw_seq (nw_loopK h3 hT (nw_prodBody (by omega) hr')) (nw_blk ?_))))))))))
  all_goals simp only [List.mem_cons, List.mem_nil_iff, or_false]
  all_goals rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp_all [Prim.dst, zA, zD, zB, Lvm6.FD.zC, zE, zN2, zP, rA0, zC2, cTmp] <;> omega

theorem wf_tLevelIR (N ℓ B h : ℕ) : WF (tLevelIR N ℓ B h) :=
  ⟨by simp +decide [WF, Prim.dst, zP, zN1], ⟨by decide, by decide,
    nw_parentBody N ℓ B h (by decide) (by decide) (by decide) (by decide) (by decide),
    wf_parentBody N ℓ B h⟩⟩

theorem wf_treeIR (N ℓ B : ℕ) : ∀ h, WF (treeIR N ℓ B h)
  | 0 => by simp [treeIR, WF]
  | h + 1 => ⟨wf_treeIR N ℓ B h, wf_tLevelIR N ℓ B h⟩

theorem allBelow_bflyNIR (N ℓ tb : ℕ) : AllBelow 187 (bflyNIR N ℓ tb) := by
  simp (disch := decide) only [bflyNIR, lvlNStep, levelNIR, pairNBody, pairPs, fastAlpha, lookup9, arithIR, addK,
    AllBelow, allBelow_mulK_iff (show 9 ≤ 187 by decide), allBelow_invK_iff (show 12 ≤ 187 by decide), List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, Prim.dst, rLv, rTr, rN3, rC3, rQ, rP2, rN1, rC1, uT1, uX, uT2, rBs,
    rAL, rAH, rA0, rBit, uI, rTa, rN2, rC2, fAl, fG, fU, fW, fH, fT, fN, cTmp]
  decide

theorem allBelow_fwdNIR (N ℓ tb : ℕ) : AllBelow 187 (fwdNIR N ℓ tb) := by
  simp (disch := decide) only [fwdNIR, fStepN, fPreN, flevelNIR, fpairNBody, pairPs, fastAlpha, lookup9, farithIR,
    addK, AllBelow, allBelow_mulK_iff (show 9 ≤ 187 by decide), allBelow_invK_iff (show 12 ≤ 187 by decide), List.mem_cons, List.mem_nil_iff,
    or_false, forall_eq_or_imp, forall_eq, Prim.dst, rLv, rTr, rN3, rC3, rQ, rP2, rN1, rC1, uT1, uX,
    uT2, rBs, rAL, rAH, rA0, rBit, uI, rTa, rN2, rC2, fAl, fG, fU, fW, fH, fT, fN, cTmp, rKf, rTbf]
  decide

theorem allBelow_treeIR (N ℓ B : ℕ) : ∀ h, AllBelow 208 (treeIR N ℓ B h)
  | 0 => fun p hp => by simp at hp
  | h + 1 => by
    refine ⟨allBelow_treeIR N ℓ B h, ?_⟩
    simp (disch := decide) only [tLevelIR, parentBody, copyBody, prodBody, AllBelow,
      allBelow_mulK_iff (show 9 ≤ 208 by decide), allBelow_invK_iff (show 12 ≤ 208 by decide), List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, Prim.dst, zA, zB, Lvm6.FD.zC, zD, zE, Lvm6.FD.zT, zU, zV, zW, zP, zC1, zN1, zC2,
      zN2, rA0, cTmp]
    have b1 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_bflyNIR N (h + 1) (tbA B))
    have f1 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_fwdNIR N (h + 2) (tbA B))
    simp only [b1, f1, and_true, true_and]
    decide

theorem allBelow_lamIR (N ℓ m B : ℕ) : AllBelow 208 (lamIR N ℓ m B) := by
  refine ⟨?_, ?_, allBelow_treeIR N ℓ B ℓ, ?_⟩
  all_goals simp (disch := decide) only [Lvm6.Subfield32.FD.leavesIR, Lvm6.Subfield32.FD.leafBody, (show AllBelow 208 (copyPoint 195 190) from Lvm6.Subfield32.Frame.copyPoint_below), dummiesIR, dummyBody, invsIR, invBody, AllBelow,
    allBelow_invK_iff (show 12 ≤ 208 by decide),
    List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, Prim.dst, zA, zB, Lvm6.FD.zC,
    zD, Lvm6.FD.zT, zU, zW, zI, zC1, zN1, cTmp]
  all_goals decide

theorem allBelow_laneIR (N ℓ m B : ℕ) : AllBelow 208 (laneIR N ℓ m B) := by
  have b1 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_bflyNIR N ℓ (tbA B))
  have b2 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_bflyNIR N (ℓ + 1) (tbA B))
  have f1 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_fwdNIR N (ℓ + 1) (tbA B))
  simp (disch := decide) only [laneIR, zeroGIR, zeroBodyG, Lvm6.Subfield32.FD.synIR, Lvm6.Subfield32.FD.synBody, Lvm6.Subfield32.FD.corrIR, Lvm6.Subfield32.Frame.mulPoint_below, Lvm6.Subfield32.Frame.mulIndex_below, cosIR, cosBody, AllBelow,
    allBelow_mulK_iff (show 9 ≤ 208 by decide), allBelow_invK_iff (show 12 ≤ 208 by decide), List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, Prim.dst, b1, b2, f1, and_true, false_implies, implies_true, true_and, zA, zB, Lvm6.FD.zC, zD, zE,
    Lvm6.FD.zT, zU, zV, zW, zI, Lvm6.FD.zK, zS0, zS1, zC1, zN1, rA0, cTmp]
  decide

theorem nw_lamIR (N ℓ m B : ℕ) {r : ℕ} (hr : 208 ≤ r) : ¬ Writes (lamIR N ℓ m B) r :=
  nw_of_allBelow hr (allBelow_lamIR N ℓ m B)

theorem nw_laneIR (N ℓ m B : ℕ) {r : ℕ} (hr : 208 ≤ r) : ¬ Writes (laneIR N ℓ m B) r :=
  nw_of_allBelow hr (allBelow_laneIR N ℓ m B)

theorem wf_lamIR (N ℓ m B : ℕ) : WF (lamIR N ℓ m B) :=
  ⟨Lvm6.Subfield32.Frame.wf_leavesIR ℓ B, wf_dummiesIR ℓ m B, wf_treeIR N ℓ B ℓ, wf_invsIR ℓ B⟩

theorem wf_laneIR (N ℓ m B : ℕ) : WF (laneIR N ℓ m B) := by
  refine ⟨?_, ?_, ?_, ?_, wf_bflyNIR N _ _, wf_fwdNIR N _ _, ?_, ?_, wf_bflyNIR N _ _⟩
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
          (nw_seq (nw_seq (Lvm6.Subfield32.Frame.copyPoint_nw (by decide) (by decide) (by decide)) (nw_mulK (by decide) (by decide))) (nw_blk ?_))))))))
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

theorem lamOk_of_frame' {N ℓ B : ℕ} {S : List ℕ} {M M' : Mem} (hN64 : N ≤ 27) (hRoom : extra + 1536 * N ≤ 4096 + 2^ℓ) (hL : LamReady N ℓ B S M)
    (hf : ∀ x, regs ≤ x → x < fdEnd B ℓ → (x < yA B ℓ ∨ Lvm6.FD.tA B ℓ ≤ x) → rd M' x = rd M x)
    (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ) : LamReady N ℓ B S M' := by
  obtain ⟨l1, l2, l3, l4⟩ := hL
  simp only [regs] at hB

  have hp : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  refine ⟨fun v hv b hb i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [← l1 v hv b hb i hi]
    exact rdK_eq (hf _ (by simp only [regs, tbA]; omega) (by simp only [tbA, fdEnd]; omega)
      (Or.inl (by simp only [tbA, yA]; omega)))
  · rw [← l2 i hi]
    exact hf _ (by simp only [regs, sA]; omega) (by simp only [sA, fdEnd]; omega)
      (Or.inl (by simp only [sA, yA]; omega))
  · rw [← l3 i hi]
    exact rdK_eq (hf _ (by simp only [regs, Lvm6.FD.tA]; omega) (by simp only [Lvm6.FD.tA, fdEnd]; omega)
      (Or.inr (by simp only [Lvm6.FD.tA]; omega)))
  · rw [← l4 j hj]
    exact rdK_eq (hf _ (by simp only [regs, iA]; omega) (by simp only [iA, fdEnd]; omega)
      (Or.inr (by simp only [Lvm6.FD.tA, iA]; omega)))

end Wide.Priced
