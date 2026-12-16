import Subfield32Static
set_option autoImplicit false
set_option maxRecDepth 800000
set_option maxHeartbeats 5500000
namespace Lvm6.Subfield32
open Lvm6.FocusWire (fillIRBC fillTabBC)
open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.XGB Lvm6.XB Lvm6.Subfield32.Static

private def sNrBlk : XirStats := xirStats (.blk [.const nRd 0])
private def sMidBlk : XirStats := xirStats (.blk [.const Lvm6.X.rLn 0, .const rDs 0, .const rSt 0, .const nLn 0])
private def sEndBlk : XirStats := xirStats (.blk [.op .add rRd rRd cOne])
private def sRd0Blk : XirStats := xirStats (.blk [.const rRd 0])
private def sNilBlk : XirStats := xirStats (.blk [])

private def sbStats (sPro sWtab sZero sBody sScan : XirStats) (K : Nat) : XirStats :=
  sPro.seq (sWtab.seq (sZero.seq ((XirStats.loopK Lvm6.X.bC1 bOcc (toWord K) sBody.wB1 sBody).seq sScan)))

private def groupStats (sPro sWtab sZero sBody sScan sLam sLane : XirStats) (nr n K : Nat) : XirStats :=
  let sRnd := (sbStats sPro sWtab sZero sBody sScan K).seq
    (sLam.seq (sMidBlk.seq ((XirStats.loopK cLn nLn (toWord n) sLane.wLn sLane).seq sEndBlk)))
  sNrBlk.seq (XirStats.loopK cRd nRd (toWord nr) sRnd.wRd sRnd)

private def groupsStats (sPro sWtab sZero sBody sScan sLam sLane : XirStats) :
    List (Nat × Nat × Nat) → XirStats
  | [] => sNilBlk
  | (nr, n, K) :: gs =>
    (groupStats sPro sWtab sZero sBody sScan sLam sLane nr n K).seq
      (groupsStats sPro sWtab sZero sBody sScan sLam sLane gs)

private def levelStatsC (sTr sPro sWtab sZero sBody sScan sLam sLane : XirStats)
    (specs : List (Nat × Nat × Nat)) : XirStats :=
  sTr.seq (sRd0Blk.seq (groupsStats sPro sWtab sZero sBody sScan sLam sLane specs))

private theorem xirStats_groupX_eq (N ℓ B colB str d tS tb nr n K : Nat) :
    xirStats (Desc.groupX N ℓ B colB str
      ⟨Desc.sbIR N ℓ B colB str d tS K, Lvm6.X.ldF tb B ℓ, nr, n, d + 3⟩) =
      groupStats (xirStats (sIR (sbPro tS))) (xirStats (Lvm6.Subfield32.NTT.wtabNIR N (tbA' B ℓ)))
        (xirStats (zeroIR (2 ^ ℓ) (flA B ℓ))) (xirStats (Desc.laneB2 N ℓ B colB str d))
        (xirStats (scanIR ℓ B d)) (xirStats (Lvm6.Subfield32.FD.lamIR N ℓ (d + 3) B))
        (xirStats (Desc.laneX N ℓ (d + 3) B (Lvm6.X.ldF tb B ℓ))) nr n K := by
  unfold Desc.groupX Desc.roundL Desc.lanesX Desc.sbIR groupStats sbStats
  simp only [xirStats_seq, xirStats_loopK_cRd, xirStats_loopK_cLn, xirStats_loopK_bC1]
  rfl

-- Each shared sub-block of levels 2, 1, 0 and `finXB` is kernel-checked ONCE and cached as a literal `XirStats`.
private abbrev mkS (c0 sz : Nat) : XirStats := ⟨true, true, false, false, false, false, c0, sz⟩

private theorem h_finXB : xirStats finXB = mkS 3407941 125 := by decide +kernel
private theorem h_tr2 : xirStats (Desc.LvB FDep 2).tr = mkS 158376926193 8609 := by decide +kernel
private theorem h_pro2 : xirStats (sIR (sbPro (XGB.tSD 2))) = mkS 15 15 := by decide +kernel
private theorem h_wtab2 : xirStats (Lvm6.Subfield32.NTT.wtabNIR (XGB.ht6 2 + 1) (tbA' (XGB.BD 2) (XGB.ht6 2))) = mkS 100052 3040 := by decide +kernel
private theorem h_zero2 : xirStats (zeroIR (2 ^ XGB.ht6 2) (flA (XGB.BD 2) (XGB.ht6 2))) = mkS 150994958 24 := by decide +kernel
private theorem h_body2 : xirStats (Desc.laneB2 (XGB.ht6 2 + 1) (XGB.ht6 2) (XGB.BD 2) (XGB.colBD 2) (XGB.strD 2) (XGB.dD 2)) = mkS 15544092435 801 := by decide +kernel
private theorem h_scan2 : xirStats (scanIR (XGB.ht6 2) (XGB.BD 2) (XGB.dD 2)) = mkS 503316504 56 := by decide +kernel
private theorem h_lam2 : xirStats (Lvm6.Subfield32.FD.lamIR (XGB.ht6 2 + 1) (XGB.ht6 2) (XGB.dD 2 + 3) (XGB.BD 2)) = mkS 1945632871874 20855 := by decide +kernel
private theorem h_lane2 : xirStats (Desc.laneX (XGB.ht6 2 + 1) (XGB.ht6 2) (XGB.dD 2 + 3) (XGB.BD 2) (Lvm6.X.ldF (XGB.tbD 2) (XGB.BD 2) (XGB.ht6 2))) = mkS 78456803322 7075 := by decide +kernel

private theorem h_tr1 : xirStats (Desc.LvB FDep 1).tr = mkS 316753945619 9603 := by decide +kernel
private theorem h_pro1 : xirStats (sIR (sbPro (XGB.tSD 1))) = mkS 15 15 := by decide +kernel
private theorem h_wtab1 : xirStats (Lvm6.Subfield32.NTT.wtabNIR (XGB.ht6 1 + 1) (tbA' (XGB.BD 1) (XGB.ht6 1))) = mkS 105266 3040 := by decide +kernel
private theorem h_zero1 : xirStats (zeroIR (2 ^ XGB.ht6 1) (flA (XGB.BD 1) (XGB.ht6 1))) = mkS 301989902 24 := by decide +kernel
private theorem h_body1 : xirStats (Desc.laneB2 (XGB.ht6 1 + 1) (XGB.ht6 1) (XGB.BD 1) (XGB.colBD 1) (XGB.strD 1) (XGB.dD 1)) = mkS 32294978350 801 := by decide +kernel
private theorem h_scan1 : xirStats (scanIR (XGB.ht6 1) (XGB.BD 1) (XGB.dD 1)) = mkS 1006632984 56 := by decide +kernel
private theorem h_lam1 : xirStats (Lvm6.Subfield32.FD.lamIR (XGB.ht6 1 + 1) (XGB.ht6 1) (XGB.dD 1 + 3) (XGB.BD 1)) = mkS 4204844487113 21529 := by decide +kernel
private theorem h_lane1 : xirStats (Desc.laneX (XGB.ht6 1 + 1) (XGB.ht6 1) (XGB.dD 1 + 3) (XGB.BD 1) (Lvm6.X.ldF (XGB.tbD 1) (XGB.BD 1) (XGB.ht6 1))) = mkS 162961764675 7075 := by decide +kernel

private theorem h_tr0 : xirStats (Desc.LvB FDep 0).tr = mkS 5475615245599 15864 := by decide +kernel
private theorem h_pro0 : xirStats (sIR (sbPro (XGB.tSD 0))) = mkS 15 15 := by decide +kernel
private theorem h_wtab0 : xirStats (Lvm6.Subfield32.NTT.wtabNIR (XGB.ht6 0 + 1) (tbA' (XGB.BD 0) (XGB.ht6 0))) = mkS 110570 3040 := by decide +kernel
private theorem h_zero0 : xirStats (zeroIR (2 ^ XGB.ht6 0) (flA (XGB.BD 0) (XGB.ht6 0))) = mkS 603979790 24 := by decide +kernel
private theorem h_body0 : xirStats (Desc.laneB2 (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0)) = mkS 67007415121 801 := by decide +kernel
private theorem h_scan0 : xirStats (scanIR (XGB.ht6 0) (XGB.BD 0) (dB 0)) = mkS 2013265944 56 := by decide +kernel
private theorem h_lam0 : xirStats (Lvm6.Subfield32.FD.lamIR (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0 + 3) (XGB.BD 0)) = mkS 9064890869338 22203 := by decide +kernel
private theorem h_lane0 : xirStats (Desc.laneX (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0 + 3) (XGB.BD 0) (Lvm6.X.ldF (XGB.tbD 0) (XGB.BD 0) (XGB.ht6 0))) = mkS 338135306410 7075 := by decide +kernel

private def descBStats : XirStats :=
  let s2 := levelStatsC (mkS 158376926193 8609) (mkS 15 15) (mkS 100052 3040) (mkS 150994958 24)
    (mkS 15544092435 801) (mkS 503316504 56) (mkS 1945632871874 20855) (mkS 78456803322 7075)
    [(2, 8, 4), (2, 32, 16)]
  let s1 := levelStatsC (mkS 316753945619 9603) (mkS 15 15) (mkS 105266 3040) (mkS 301989902 24)
    (mkS 32294978350 801) (mkS 1006632984 56) (mkS 4204844487113 21529) (mkS 162961764675 7075)
    [(2, 8, 4), (1, 16, 8), (1, 32, 16)]
  let s0 := levelStatsC (mkS 5475615245599 15864) (mkS 15 15) (mkS 110570 3040) (mkS 603979790 24)
    (mkS 67007415121 801) (mkS 2013265944 56) (mkS 9064890869338 22203) (mkS 338135306410 7075)
    [(2, 8, 4), (1, 16, 8), (1, 32, 16), (1, 64, 32), (1, 100, 64)]
  s2.seq (s1.seq (s0.seq (mkS 3407941 125)))

private theorem xirStats_descB : xirStats (Desc.descB FDep) = descBStats := by
  have h2 : xirStats (Desc.levelX 2 (Desc.LvB FDep 2)) =
      levelStatsC (mkS 158376926193 8609) (mkS 15 15) (mkS 100052 3040) (mkS 150994958 24)
        (mkS 15544092435 801) (mkS 503316504 56) (mkS 1945632871874 20855) (mkS 78456803322 7075)
        [(2, 8, 4), (2, 32, 16)] := by
    unfold Desc.levelX Desc.LvB Desc.LvD Desc.gsD Desc.grpD Desc.groupsX levelStatsC groupsStats
    simp only [xirStats_seq, xirStats_groupX_eq]
    rw [show xirStats (Desc.trF (XGB.kapD 2) 4 FDep.s (XGB.colBD 2) (XGB.strD 2) (XGB.ht6 2) (XGB.bfD 2)
      (FDep.ch 2) (XGB.tbD 2) (XGB.tSD 2)) = mkS 158376926193 8609 from h_tr2,
      h_pro2, h_wtab2, h_zero2, h_body2, h_scan2, h_lam2, h_lane2]
    rfl
  have h1 : xirStats (Desc.levelX 1 (Desc.LvB FDep 1)) =
      levelStatsC (mkS 316753945619 9603) (mkS 15 15) (mkS 105266 3040) (mkS 301989902 24)
        (mkS 32294978350 801) (mkS 1006632984 56) (mkS 4204844487113 21529) (mkS 162961764675 7075)
        [(2, 8, 4), (1, 16, 8), (1, 32, 16)] := by
    unfold Desc.levelX Desc.LvB Desc.LvD Desc.gsD Desc.grpD Desc.groupsX levelStatsC groupsStats
    simp only [xirStats_seq, xirStats_groupX_eq]
    rw [show xirStats (Desc.trM (XGB.kapD 2) 4 4 (XGB.colBD 2) (XGB.strD 2) (FDep.hi 1) (XGB.colBD 1)
      (XGB.strD 1) (XGB.ht6 1) (XGB.bfD 1) (FDep.ch 1) (XGB.tbD 1) (XGB.tSD 1)) = mkS 316753945619 9603 from h_tr1,
      h_pro1, h_wtab1, h_zero1, h_body1, h_scan1, h_lam1, h_lane1]
    rfl
  have h0 : xirStats (Desc.levelX 0 (Desc.LvB FDep 0)) =
      levelStatsC (mkS 5475615245599 15864) (mkS 15 15) (mkS 110570 3040) (mkS 603979790 24)
        (mkS 67007415121 801) (mkS 2013265944 56) (mkS 9064890869338 22203) (mkS 338135306410 7075)
        [(2, 8, 4), (1, 16, 8), (1, 32, 16), (1, 64, 32), (1, 100, 64)] := by
    unfold Desc.levelX Desc.LvB Desc.gsB0 Desc.grpB0 Desc.groupsX levelStatsC groupsStats
    simp only [xirStats_seq, xirStats_groupX_eq]
    rw [show xirStats (Desc.tr0MB (XGB.kapD 1) 4 (XGB.colBD 1) (XGB.strD 1) (FDep.hi 0) (XGB.colBD 0)
      (XGB.strD 0) (XGB.ht6 0) (XGB.wB6 0) (XGB.bfD 0) (FDep.ch 0) (XGB.tbD 0) (XGB.tSD 0)) =
        mkS 5475615245599 15864 from h_tr0,
      h_pro0, h_wtab0, h_zero0, h_body0, h_scan0, h_lam0, h_lane0]
    rfl
  unfold Desc.descB Desc.descX6 descBStats
  simp only [xirStats_seq]
  rw [h2, h1, h0, h_finXB]

private theorem descBStats_ok :
    descBStats.wf = true ∧ descBStats.fx = true ∧ descBStats.ho = false ∧
    descBStats.c0 ≤ 237999999993442 ∧ descBStats.sz ≤ 365846 := by
  decide +kernel

/-- Structural proof of the five closed facts of `Desc.descBcC`: `fillIRBC` is factored out
symbolically (`cost = 6,557`, `size = 7,153`) and each level's shared NTT/FD sub-blocks are
checked ONCE via `xirStats`. -/
theorem descent_checked :
    wellFormed Desc.descBcC = true ∧ fixed Desc.descBcC = true ∧
    Lvm6.FD.hasOutF Desc.descBcC = false ∧ cost Desc.descBcC 0 ≤ 238000000000000 ∧
    sizeIR Desc.descBcC ≤ 373000 := by
  have htab : fillTabBC.length = 596 := by
    rw [fillTabBC, List.length_map, FocusWire.fill_okB.2.2.2.2.2.2]
  have hwfF : wellFormed fillIRBC = true := (wellFormed_iff _).mpr (wf_cpsIR fillTabBC)
  have hfxF : fixed fillIRBC = true := (fixed_iff _).mpr (noLoopT_cpsIR fillTabBC)
  have hhoF : Lvm6.FD.hasOutF fillIRBC = false := hasOutF_cpsIR fillTabBC
  have hcF : cost fillIRBC 0 = 6557 := by
    unfold fillIRBC; rw [cost_cpsIR_exact 0 fillTabBC, htab]
  have hsF : sizeIR fillIRBC = 7153 := by
    unfold fillIRBC; rw [sizeIR_cpsIR_exact fillTabBC, htab]
  have hst := (xirStats_eq (Desc.descB FDep)).symm.trans xirStats_descB
  obtain ⟨hwD, hfD, hoD, hcD, hsD⟩ := descBStats_ok
  have hwfD : wellFormed (Desc.descB FDep) = true := by
    have := congrArg XirStats.wf hst; simpa using this.trans hwD
  have hfxD : fixed (Desc.descB FDep) = true := by
    have := congrArg XirStats.fx hst; simpa using this.trans hfD
  have hhoD : Lvm6.FD.hasOutF (Desc.descB FDep) = false := by
    have := congrArg XirStats.ho hst; simpa using this.trans hoD
  have hcD' : cost (Desc.descB FDep) 0 ≤ 237999999993442 := by
    have hEq : cost (Desc.descB FDep) 0 = descBStats.c0 := congrArg XirStats.c0 hst
    omega
  have hsD' : sizeIR (Desc.descB FDep) ≤ 365846 := by
    have hEq : sizeIR (Desc.descB FDep) = descBStats.sz := congrArg XirStats.sz hst
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show wellFormed fillIRBC && wellFormed (Desc.descB FDep) = true; simp [hwfF, hwfD]
  · show fixed fillIRBC && fixed (Desc.descB FDep) = true; simp [hfxF, hfxD]
  · show (Lvm6.FD.hasOutF fillIRBC || Lvm6.FD.hasOutF (Desc.descB FDep)) = false; simp [hhoF, hhoD]
  · show cost fillIRBC 0 + cost (Desc.descB FDep) 0 + 1 ≤ 238000000000000; omega
  · show sizeIR fillIRBC + sizeIR (Desc.descB FDep) + 1 ≤ 373000; omega

theorem descent_ok : Lvm6.XB.DescOkGB Desc.descBcC where
  wf := (wellFormed_iff _).mp descent_checked.1
  noLoopT := (fixed_iff _).mp descent_checked.2.1
  outs t := outs_zero _ t descent_checked.2.2.1
  cost t := by
    rw [cost_fixed _ _ ((fixed_iff _).mp descent_checked.2.1)]
    exact descent_checked.2.2.2.1.trans (by norm_num)

end Lvm6.Subfield32
