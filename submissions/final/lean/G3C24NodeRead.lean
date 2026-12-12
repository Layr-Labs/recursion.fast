import G3R24NodeRows
import G3R24Read
import Lvm6NodeAsmG

set_option autoImplicit false

namespace Lvm6.Node.T24

open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.QSig
open LeanVM.Parameters
open Lvm6.BF Lvm6.Node.Dep Lvm6.Node.Mb Lvm6.Ty
open Lvm6.Node.Ti (regBase6)

section Guard

variable (lay : Lay) (P : V.PT)

local notation "Ti" => (tiOfLM24 lay (progMbT24 lay))
local notation "bs" => regBase6 lay YSrc.sflat
local notation "bg" => regBase6 lay YSrc.sigma

theorem sig_cell24 (h : StaticFacts24 Ti P) (pw : ℕ → FK) (q : Stack) {j : ℕ} (hj : j < 2 * 597) :
    (memTi Ti L6 pw (toPair24 q)).k (sgC + j) = FK.ofBF64 (q (recOff24 + (QD.sB + j))) := by
  have hg : GrdFacts Ti (cellPar6 bs bg) := grdB_sound h.layout h.grounded
  obtain ⟨hc, hw⟩ := (cells6 hg).2 j hj
  rw [memTi_cell hc hw]
  obtain ⟨hd, _, hr⟩ := V.tyLayOkRB_regs h.tyRegions
  have hj' : j < 2 ^ QD.sigLog := by simp only [QD.sigLog]; omega
  have hsrc : (Ti).src? (bg + j) = some .sigma :=
    src?_of_mem (r := ⟨bg, QD.sigLog, .sigma⟩) hd hr (y := bg + j)
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj' _⟩
  have eh : (Ti).sigmaW (bg + j) = QD.sB + j := regW6_affine (mbPar24 lay) hd hr rfl hj'
  have hn : QD.sB + j < 2 ^ 18 := by simp only [QD.sB]; omega
  simp only [TInst6.zOf, hsrc, eh, comCell_rec24 q hn]

private theorem sigAt'_rebase (v : ℕ → FK) (a : ℕ) : sigAt' (fun j => v (a + j)) 0 = sigAt' v a := by
  simp only [sigAt', digAt, Nat.zero_add, Nat.add_zero, Nat.add_assoc]

theorem stored_signatures24 (h : StaticFacts24 Ti P) (pw : ℕ → FK) (q : Stack) :
    sigAt' (memTi Ti L6 pw (toPair24 q)).k sgC = Cert.childSig24 q ∧
    sigAt' (memTi Ti L6 pw (toPair24 q)).k (sgC + 597) = Cert.leafSig24 q := by
  constructor
  · rw [Cert.childSig24, ← sigAt'_rebase]
    refine sigAt'_congr fun j hj => ?_
    simp only [Nat.zero_add, Cert.sigWord24, streamIdx24, Nat.add_zero]
    rw [sig_cell24 lay P h pw q (by omega)]
    rw [Nat.add_comm recOff24]
  · rw [Cert.leafSig24, ← sigAt'_rebase]
    refine sigAt'_congr fun j hj => ?_
    simp only [Nat.zero_add, Cert.sigWord24, streamIdx24]
    rw [Nat.add_assoc, sig_cell24 lay P h pw q (by omega)]
    rw [show recOff24 + (QD.sB + (597 + j)) = QD.sB + 597 + j + recOff24 by omega]

end Guard

#print axioms sig_cell24
#print axioms stored_signatures24

end Lvm6.Node.T24
