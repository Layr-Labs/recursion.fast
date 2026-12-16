import Lvm6XDescBuild
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open Lvm6.FocusWire (fillIRBC fillTabBC)
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

theorem allBelow_sbIR (N ℓ B colB str d tS K : ℕ) : AllBelow 248 (Lvm6.Subfield32.Desc.sbIR N ℓ B colB str d tS K) := by
  have w := allBelow_mono (show 187 ≤ 248 by decide) (Lvm6.Subfield32.Frame.allBelow_wtabNIR N (tbA' B ℓ))
  have f := allBelow_mono (show 187 ≤ 248 by decide) (Lvm6.Subfield32.Frame.allBelow_fwd2NIR N ℓ (tbA' B ℓ))
  refine ⟨allBelow_sIR (by norm_num) _ (by simp +decide [sbPro, SOp.dst, Lvm6.X.bT, bU, bBase, bOcc, bQ]), w,
    allBelow_mono (by decide) (allBelow_zeroIR _ _), ⟨by decide, by decide, ?_⟩, ?_⟩
  · refine ⟨allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bU, Lvm6.X.bT, ySr, yStr, yDs]),
      allBelow_mono (by decide) (allBelow_mcpLoop _), allBelow_mono (by decide) (allBelow_zeroIR _ _),
      by simp +decide [AllBelow, Prim.dst, rA0], f,
      allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bP, bF, bR, Lvm6.X.bN2]), ⟨by decide, by decide, ?_⟩,
      allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bQ])⟩
    exact ⟨allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bv, be, bf]), by simp [AllBelow, cTmp],
      allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bP, bR, bF])⟩
  · refine ⟨allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bF, Lvm6.X.bJ, bCnt, Lvm6.X.bS, bDm, bZ0, Lvm6.X.bN2]),
      by decide, by decide, ?_⟩
    exact ⟨allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bf, bz, Lvm6.X.bl]),
      ⟨⟨by simp [AllBelow, cTmp], allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, Lvm6.X.bS, bCnt])⟩,
        by simp [AllBelow]⟩, allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bF, Lvm6.X.bJ])⟩

theorem wf_sbIR (N ℓ B colB str d tS K : ℕ) : WF (Lvm6.Subfield32.Desc.sbIR N ℓ B colB str d tS K) := by
  have nf1 : ¬ Writes (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ)) Lvm6.X.bC1 :=
    nw_of_allBelow (by decide) (Lvm6.Subfield32.Frame.allBelow_fwd2NIR ..)
  have nm : ∀ n, ¬ Writes (mcpLoop n) Lvm6.X.bC1 := fun n ↦ nw_of_allBelow (by decide) (allBelow_mcpLoop n)
  have nz : ∀ n a, ¬ Writes (zeroIR n a) Lvm6.X.bC1 := fun n a ↦ nw_of_allBelow (by decide) (allBelow_zeroIR n a)
  refine ⟨wf_sIR _ (by simp +decide [sbPro, SOp.Ok, Trk, regs, Lvm6.X.bT, bU, bBase, bOcc, bQ, xR, cOne]),
    Lvm6.Subfield32.Frame.wf_wtabNIR .., wf_zeroIR .., ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩, ?_⟩
  · simp only [Lvm6.Subfield32.Desc.laneB2, Writes, writes_sIR_iff, not_or]
    refine ⟨by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bU, Lvm6.X.bT, ySr, yStr, yDs, Lvm6.X.bC1], nm _, nz _ _,
      by simp +decide [Prim.dst, rA0, Lvm6.X.bC1], nf1, by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bP, bF, bR, Lvm6.X.bN2, Lvm6.X.bC1],
      ⟨by decide, by decide, ?_⟩, by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bQ, Lvm6.X.bC1]⟩
    simp only [cmpBody, Writes, writes_sIR_iff, not_or]
    refine ⟨by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bv, be, bf, Lvm6.X.bC1], by decide,
      by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bP, bR, bF, Lvm6.X.bC1]⟩
  · refine ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bU, Lvm6.X.bT, bQ, ySr, yStr, yDs]), wf_mcpLoop _,
      wf_zeroIR .., by simp +decide [WF, Prim.dst, rA0], Lvm6.Subfield32.NTT.wf_fwd2NIR .., wf_sIR _ (by
        simp +decide [SOp.Ok, Trk, regs, bP, bBase, bQ, bF, bR, Lvm6.X.bN2]), ⟨⟨by decide, by decide, by decide⟩,
        by decide, ?_, ?_⟩, wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bQ, cOne])⟩
    · simp only [cmpBody, Writes, writes_sIR_iff, not_or]
      refine ⟨by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bv, be, bf, Lvm6.X.bC2], by decide,
        by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bP, bR, bF, Lvm6.X.bC2]⟩
    · exact ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bv, be, bf, bP, bR, bF]), by simp only [WF]; decide,
        wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bP, bR, bF, bOcc, cOne])⟩
  · refine ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bF, Lvm6.X.bJ, bCnt, Lvm6.X.bS, bDm, bZ0, Lvm6.X.bN2]),
      ⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
    · simp +decide [scanBody, Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul, bf, bz, Lvm6.X.bl, Lvm6.X.bS, bCnt, bF, Lvm6.X.bJ,
        Lvm6.X.bC2, cTmp]
    · exact ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bf, bF, bz, bZ0, Lvm6.X.bl, bCnt, bDm]),
        ⟨⟨by simp only [WF]; decide, wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, Lvm6.X.bS, bCnt, cOne])⟩,
          by simp [WF]⟩, wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bF, Lvm6.X.bJ, cOne])⟩

noncomputable def encRow (M : Mem) (N ℓ colB str d q : ℕ) : ℕ → BF64 :=
  fwdRun Lvm6.Subfield32.point N ℓ (fun x ↦ if x < d + 1 then rdK M (colB + str * q + x) else 0)

def GoodB (M : Mem) (N ℓ colB str d tS r j : ℕ) : Prop :=
  ∀ q < tbOcc M tS r, Lvm6.Subfield32.X.encRow M N ℓ colB str d q j = rdK M (tbBase M tS r + q + tbOcc M tS r * j)

noncomputable def sbSpec (M : Mem) (N ℓ colB str d tS r : ℕ) : List ℕ := by
  classical
  exact ((List.range (2 ^ ℓ)).filter fun j ↦ decide (Lvm6.Subfield32.X.GoodB M N ℓ colB str d tS r j)).take (d + 3)

end Lvm6.Subfield32.X
