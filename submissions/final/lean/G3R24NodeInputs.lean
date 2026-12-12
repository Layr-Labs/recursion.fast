import G3R24NodeRows
import G3R24Link

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace Lvm6.Node.T24

open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.QSig Lvm.QLink
open Lvm6.Q Lvm6.QD Lvm6.BF Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Ty

attribute [local irreducible] P6T24 opens24

/-- Wiring and the deployed startup checks supply the externally read node lanes. -/
theorem nodeInputs24 (lay : Lay) (P : V.PT) (pw : ℕ → FK) (q : Stack)
    (h : StaticFacts24 (tiOfLM24 lay (progMbT24 lay)) P)
    (hg : TGoodE (tiOfLM24 lay (progMbT24 lay)) L6 (typedBusFacts_progMbT24 lay).depth pw (toPair24 q))
    (hflag : (memTi (tiOfLM24 lay (progMbT24 lay)) L6 pw (toPair24 q)).k lay6.fg = 1) :
    let Ti := tiOfLM24 lay (progMbT24 lay)
    let M := memTi Ti L6 pw (toPair24 q)
    let so := soOf24 lay
    QIn6 P6T24 opens24 lay6 (wsOf M) M ∧
      SigBits sigI so.1 M.k ∧ SigBitsC sigIl so.2.pa M.k ∧
      PowLanes6 P6T24 (wsOf M) := by
  let Ti := tiOfLM24 lay (progMbT24 lay)
  let M := memTi Ti L6 pw (toPair24 q)
  let z := Ti.zOf L6 pw (toPair24 q).1 (toPair24 q).2
  have hGrd := grdB_sound h.layout h.grounded
  have hok : Ti.Ok := ⟨h.layout, h.one⟩
  have hrows : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r :=
    fun _ hblk ↦ blkRows_of_tgoodE Ti L6 _ pw (toPair24 q) hok hGrd.noE3 hg hblk
  have hl := h.nodeLayout
  simp only [nodeLayB3T24, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨hp, hq⟩, -⟩, -⟩, hb⟩, -⟩ := hl
  have hb' := bitsAux24_sound hb
  have hc : lay.cst = [(zC, [0]), (qtC, qltData6 P6T24 lay6)] := by
    have ht := of_decide_eq_true hq
    simpa only [tiOfLM24, cstOf6T24, qltData6F_eq] using ht
  have hs : ∀ j < 2 ^ 18, M.k (sbC + j) = laneK (wsOf M) j :=
    fun j hj ↦ (laneK_wsOf M hj).symm
  have hp' : PowRowsHold24 lay z := by
    intro a ha
    obtain ⟨bw, hmem⟩ := powAuxInB24_sound hp a ha
    exact ⟨bw, hrows _ hmem⟩
  have hw : hashedLen6 P6T24 ≤ 8 * (wsOf M).length := by
    rw [plan24_eq, R8T24.blocks_P17T24.1, wsOf_length]
    decide
  exact ⟨⟨hflag, hs, fun _ hx ↦ qlt_of_cst_aux hc z hx, posBits24_of hb' hrows⟩,
    sigBits24P hb' hrows, sigBitsC24P hb' hrows,
    powLanes24_of_rows hp' hs hw (wsOf_length M).le⟩

#print axioms nodeInputs24

end Lvm6.Node.T24
