import Subfield32FDLane
import Lvm6FDCost
import PackedBundle0231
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

theorem hasOut_wtabNIR' (N tb : ℕ) : hasOut (NTT.wtabNIR N tb) = false := by
  simp [NTT.wtabNIR, NTT.row0NIR, NTT.row0Body, NTT.rowFirst, basis_free, rowNIR, rowNBody, Lvm.X.mulK, Lvm.X.invK, hasOut]

end Lvm6.Subfield32.Frame
