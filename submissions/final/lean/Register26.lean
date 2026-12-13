import Scan26
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6500000
namespace Wide.Priced
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32 Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
theorem wf_bflyNIR (N ℓ tb : ℕ) : WF (bflyNIR N ℓ tb) := by
  simp +decide only [bflyNIR, lvlNStep, levelNIR, pairNBody, pairPs, arithIR, fastAlpha, lookup9,
    addK, WF, Writes, Prim.dst, rQ, rLv, rP2, rBs, uX, uT1, uT2, rAL, rAH, rTa, rBit, uI, rTr, rC1,
    rN1, rC2, rN2, rC3, rN3, fAl, fU, fW, fH, fT, fN, fG, cTmp, regs, mulK_wf_iff,
    mulK_writes_iff, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp,
    forall_eq, exists_eq_left, or_false, and_true]

theorem wf_fwdNIR (N ℓ tb : ℕ) : WF (fwdNIR N ℓ tb) := by
  simp +decide only [fwdNIR, fStepN, fPreN, flevelNIR, fpairNBody, pairPs, farithIR, fastAlpha, lookup9,
    addK, WF, Writes, Prim.dst, rQ, rLv, rP2, rBs, uX, uT1, uT2, rAL, rAH, rTa, rBit, uI, rTr, rC1,
    rN1, rC2, rN2, rC3, rN3, fAl, fU, fW, fH, fT, fN, fG, rKf, rTbf, cTmp, regs, mulK_wf_iff,
    mulK_writes_iff, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp,
    forall_eq, exists_eq_left, or_false, and_true]

theorem fwdNIR_nw_hi (N ℓ tb : ℕ) {r : ℕ} (hr : 187 ≤ r) : ¬ Writes (fwdNIR N ℓ tb) r := by
  intro hw
  simp only [fwdNIR, fStepN, fPreN, flevelNIR, fpairNBody, pairPs, fastAlpha, lookup9, farithIR,
    addK, mulK, mulKC, redC, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, List.cons_append,
    List.nil_append, exists_eq_or_imp, exists_eq_left, or_false, false_or] at hw
  simp only [rLv, rTr, rN3, rC3, rQ, rP2, rN1, rC1, uT1, uX, uT2, rBs, rAL, rAH, rA0, rBit, uI,
    rTa, rN2, rC2, fAl, fG, fU, fW, fH, fT, fN, cTmp, rKf, rTbf] at hw
  omega

theorem bflyNIR_nw_hi (N ℓ tb : ℕ) {r : ℕ} (hr : 187 ≤ r) : ¬ Writes (bflyNIR N ℓ tb) r := by
  intro hw
  simp only [bflyNIR, lvlNStep, levelNIR, pairNBody, pairPs, fastAlpha, lookup9, arithIR, addK, mulK,
    mulKC, redC, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, List.cons_append,
    List.nil_append, exists_eq_or_imp, exists_eq_left, or_false, false_or] at hw
  simp only [rLv, rTr, rN3, rC3, rQ, rP2, rN1, rC1, uT1, uX, uT2, rBs, rAL, rAH, rA0, rBit, uI,
    rTa, rN2, rC2, fAl, fG, fU, fW, fH, fT, fN, cTmp] at hw
  omega

theorem bflyNIR_nw_rA0 (N ℓ tb : ℕ) : ¬ Writes (bflyNIR N ℓ tb) rA0 := by
  intro hw
  simp only [bflyNIR, lvlNStep, levelNIR, pairNBody, pairPs, fastAlpha, lookup9, arithIR, addK, mulK,
    mulKC, redC, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, List.cons_append,
    List.nil_append, exists_eq_or_imp, exists_eq_left, or_false] at hw
  simp only [rLv, rTr, rN3, rC3, rQ, rP2, rN1, rC1, uT1, uX, uT2, rBs, rAL, rAH, rA0, rBit, uI,
    rTa, rN2, rC2, fAl, fG, fU, fW, fH, fT, fN, cTmp] at hw
  omega

theorem fwdNIR_nw_rA0 (N ℓ tb : ℕ) : ¬ Writes (fwdNIR N ℓ tb) rA0 := by
  intro hw
  simp only [fwdNIR, fStepN, fPreN, flevelNIR, fpairNBody, pairPs, fastAlpha, lookup9, farithIR,
    addK, mulK, mulKC, redC, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, List.cons_append,
    List.nil_append, exists_eq_or_imp, exists_eq_left, or_false] at hw
  simp only [rLv, rTr, rN3, rC3, rQ, rP2, rN1, rC1, uT1, uX, uT2, rBs, rAL, rAH, rA0, rBit, uI,
    rTa, rN2, rC2, fAl, fG, fU, fW, fH, fT, fN, cTmp, rKf, rTbf] at hw
  omega

end Wide.Priced
