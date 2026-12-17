import Subfield32Static
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
namespace Lvm6.Subfield32
open RecursionFast Lvm.X Lvm6.CompactB Lvm6.Subfield32.Static Lvm6.Subfield32.Desc

private def OkX (p : XIR) (C S : ℕ) : Prop :=
  wellFormed p = true ∧ fixed p = true ∧ Lvm6.FD.hasOutF p = false ∧ cost p 0 ≤ C ∧ sizeIR p ≤ S

private def okXB (p : XIR) (C S : ℕ) : Bool :=
  wellFormed p && fixed p && !Lvm6.FD.hasOutF p && decide (cost p 0 ≤ C) && decide (sizeIR p ≤ S)

private theorem okX_of_okXB {p : XIR} {C S : ℕ} (h : okXB p C S = true) : OkX p C S := by
  unfold okXB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem OkX.seq {p q : XIR} {Cp Sp Cq Sq : ℕ}
    (hp : OkX p Cp Sp) (hq : OkX q Cq Sq) : OkX (.seq p q) (Cp + Cq + 1) (Sp + Sq + 1) :=
  ⟨by simp [wellFormed, hp.1, hq.1], by simp [fixed, hp.2.1, hq.2.1],
   by simp [Lvm6.FD.hasOutF, hp.2.2.1, hq.2.2.1],
   by simp only [cost]; have := hp.2.2.2.1; have := hq.2.2.2.1; omega,
   by simp only [sizeIR]; have := hp.2.2.2.2; have := hq.2.2.2.2; omega⟩

private theorem OkX.mono {p : XIR} {C S C' S' : ℕ}
    (hp : OkX p C S) (hC : C ≤ C') (hS : S ≤ S') : OkX p C' S' :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1.trans hC, hp.2.2.2.2.trans hS⟩

private theorem OkX.loopK {c n : ℕ} {K : Word} {b : XIR} {Cb Sb : ℕ}
    (hc : decide (4 < c ∧ n ≠ c ∧ n ≠ cTmp) && decide (c < regs) = true)
    (hw : writesB b c = false) (hb : OkX b Cb Sb) :
    OkX (.loopK c n K b) (8 + K.toNat * (Cb + 3)) (Sb + 11) :=
  ⟨by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; simp [wellFormed, hc, hw, hb.1],
   hb.2.1, hb.2.2.1,
   by simp only [cost]; have := Nat.mul_le_mul_left K.toNat (Nat.add_le_add_right hb.2.2.2.1 3); omega,
   by simp only [sizeIR]; have := hb.2.2.2.2; omega⟩

private theorem hasOutF_eq_hasOut : ∀ p : XIR, Lvm6.FD.hasOutF p = hasOut p
  | .blk _ => rfl
  | .load .. => rfl
  | .store .. => rfl
  | .input .. => rfl
  | .out _ => rfl
  | .seq p q => by simp [Lvm6.FD.hasOutF, hasOut, hasOutF_eq_hasOut p, hasOutF_eq_hasOut q]
  | .ite _ p q => by simp [Lvm6.FD.hasOutF, hasOut, hasOutF_eq_hasOut p, hasOutF_eq_hasOut q]
  | .loopK _ _ _ b => hasOutF_eq_hasOut b
  | .loopT _ _ _ b => hasOutF_eq_hasOut b

private theorem sizeIR_cpsIR_tight : ∀ tab, sizeIR (Lvm6.X.cpsIR tab) ≤ 12 * tab.length + 1
  | [] => by decide
  | e :: es => by
    have h1 := sizeIR_cpsIR_tight es
    have h2 : sizeIR (Lvm6.X.cp1IR (false, 0, 0)) = 11 := by decide
    simp only [Lvm6.X.cpsIR, sizeIR, Lvm6.X.sizeIR_cp1IR, h2, List.length_cons]
    omega

private theorem ok_fillIRBC : OkX fillIRBC 7200 4081 := by
  refine ⟨(wellFormed_iff _).mpr (Lvm6.X.wf_cpsIR fillTabBC),
    (fixed_iff _).mpr (Lvm6.X.noLoopT_cpsIR fillTabBC),
    by rw [hasOutF_eq_hasOut]; exact Lvm6.X.hasOut_cpsIR fillTabBC,
    (Lvm6.X.cost_cpsIR 0 fillTabBC).trans (by rw [fillTabBC_facts.2.2]; decide),
    (sizeIR_cpsIR_tight fillTabBC).trans (by rw [fillTabBC_facts.2.2])⟩

private theorem ok_finXB : OkX Lvm6.XB.finXB 1704005 125 :=
  okX_of_okXB (by decide +kernel)

/-- Compositional check for a `sbIR` block given pre-checked `head`, `laneB2`, and `scanIR`. -/
private theorem ok_sbIR {N ℓ B colB str d tS K : ℕ}
    {Ch Sh Cl Sl Cs Ss : ℕ}
    (hh : OkX (.seq (Lvm6.X.sIR (Lvm6.X.sbPro tS)) (.seq (Lvm6.Subfield32.NTT.wtabNIR N (Lvm6.X.tbA' B ℓ)) (zeroIR (2 ^ ℓ) (Lvm6.X.flA B ℓ)))) Ch Sh)
    (hl : OkX (laneB2 N ℓ B colB str d) Cl Sl)
    (hwl : writesB (laneB2 N ℓ B colB str d) Lvm6.X.bC1 = false)
    (hs : OkX (Lvm6.X.scanIR ℓ B d) Cs Ss)
    (hK : K < 2 ^ 64) :
    OkX (sbIR N ℓ B colB str d tS K)
      (Ch + (8 + K * (Cl + 3) + Cs + 1) + 1) (Sh + (Sl + 11 + Ss + 1) + 1) := by
  have h1 : OkX (.loopK Lvm6.X.bC1 Lvm6.X.bOcc (toWord K) (laneB2 N ℓ B colB str d))
      (8 + K * (Cl + 3)) (Sl + 11) := by
    have := OkX.loopK (c := Lvm6.X.bC1) (n := Lvm6.X.bOcc) (K := toWord K)
      (by decide) hwl hl
    rwa [toNat_toWord hK] at this
  have h2 := h1.seq hs
  unfold sbIR
  have hseq : ∀ (a b c d : XIR),
      wellFormed (.seq a (.seq b (.seq c d))) = (wellFormed (.seq a (.seq b c)) && wellFormed d) ∧
      fixed (.seq a (.seq b (.seq c d))) = (fixed (.seq a (.seq b c)) && fixed d) ∧
      Lvm6.FD.hasOutF (.seq a (.seq b (.seq c d))) = (Lvm6.FD.hasOutF (.seq a (.seq b c)) || Lvm6.FD.hasOutF d) ∧
      cost (.seq a (.seq b (.seq c d))) 0 = cost (.seq a (.seq b c)) 0 + cost d 0 + 1 ∧
      sizeIR (.seq a (.seq b (.seq c d))) = sizeIR (.seq a (.seq b c)) + sizeIR d + 1 := fun a b c d => by
    simp only [wellFormed, fixed, Lvm6.FD.hasOutF, cost, sizeIR, Bool.and_assoc, Bool.or_assoc]
    exact ⟨trivial, trivial, trivial, by omega, by omega⟩
  obtain ⟨hw, hf, ho, hc, hsz⟩ := hseq (Lvm6.X.sIR (Lvm6.X.sbPro tS))
    (Lvm6.Subfield32.NTT.wtabNIR N (Lvm6.X.tbA' B ℓ)) (zeroIR (2 ^ ℓ) (Lvm6.X.flA B ℓ))
    (.seq (.loopK Lvm6.X.bC1 Lvm6.X.bOcc (toWord K) (laneB2 N ℓ B colB str d)) (Lvm6.X.scanIR ℓ B d))
  refine ⟨by rw [hw, hh.1, h2.1]; rfl, by rw [hf, hh.2.1, h2.2.1]; rfl,
    by rw [ho, hh.2.2.1, h2.2.2.1]; rfl,
    by rw [hc]; have := hh.2.2.2.1; have := h2.2.2.2.1; omega,
    by rw [hsz]; have := hh.2.2.2.2; have := h2.2.2.2.2; omega⟩

/-- Compositional check for `groupX` given pre-checked `sb`, `lamIR`, and `laneX`. -/
private theorem ok_groupX {N ℓ B colB str : ℕ} {g : Lvm6.X.GroupX}
    {Csb Ssb Clm Slm Cln Sln : ℕ}
    (hsb : OkX g.sb Csb Ssb) (hwsb : writesB g.sb Lvm6.X.cRd = false)
    (hlm : OkX (Lvm6.Subfield32.FD.lamIR N ℓ g.m B) Clm Slm) (hwlm : writesB (Lvm6.Subfield32.FD.lamIR N ℓ g.m B) Lvm6.X.cRd = false)
    (hln : OkX (Desc.laneX N ℓ g.m B g.ld) Cln Sln)
    (hwln1 : writesB (Desc.laneX N ℓ g.m B g.ld) Lvm6.X.cLn = false)
    (hwln2 : writesB (Desc.laneX N ℓ g.m B g.ld) Lvm6.X.cRd = false)
    (hnr : g.nr < 2 ^ 64) (hn : g.n < 2 ^ 64) :
    OkX (groupX N ℓ B colB str g)
      (1 + (8 + g.nr * (Csb + (Clm + (7 + ((8 + g.n * (Cln + 3)) + 1 + 1) + 1) + 1) + 1 + 3)) + 1)
      (1 + ((Ssb + (Slm + (7 + ((Sln + 11) + 1 + 1) + 1) + 1) + 1) + 11) + 1) := by
  have hlanes : OkX (lanesX N ℓ g.m B g.ld g.n) (8 + g.n * (Cln + 3)) (Sln + 11) := by
    have := OkX.loopK (c := Lvm6.X.cLn) (n := Lvm6.X.nLn) (K := toWord g.n) (by decide) hwln1 hln
    rwa [toNat_toWord hn] at this
  have hblk1 : OkX (.blk [.const Lvm6.X.rLn 0, .const Lvm6.X.rDs (toWord colB),
      .const Lvm6.X.rSt (toWord str), .const Lvm6.X.nLn (toWord g.n)]) 7 7 := by
    refine ⟨?_, rfl, rfl, by simp [cost, blkSteps], by simp [sizeIR, blkSteps]⟩
    simp +decide [wellFormed, Prim.dst, Lvm6.X.rLn, Lvm6.X.rDs, Lvm6.X.rSt, Lvm6.X.nLn]
  have hblk2 : OkX (.blk [.op .add Lvm6.X.rRd Lvm6.X.rRd cOne]) 1 1 := by
    refine ⟨by decide, rfl, rfl, by decide, by decide⟩
  have hblk0 : OkX (.blk [.const Lvm6.X.nRd (toWord g.nr)]) 1 1 := by
    refine ⟨?_, rfl, rfl, by simp [cost, blkSteps], by simp [sizeIR, blkSteps]⟩
    simp +decide [wellFormed, Prim.dst, Lvm6.X.nRd]
  have hround : OkX (roundL N ℓ B colB str g)
      (Csb + (Clm + (7 + ((8 + g.n * (Cln + 3)) + 1 + 1) + 1) + 1) + 1)
      (Ssb + (Slm + (7 + ((Sln + 11) + 1 + 1) + 1) + 1) + 1) :=
    hsb.seq (hlm.seq (hblk1.seq (hlanes.seq hblk2)))
  have hw_round : writesB (roundL N ℓ B colB str g) Lvm6.X.cRd = false := by
    simp only [roundL, lanesX, writesB, hwsb, hwlm, hwln2, Bool.false_or, Bool.or_false,
      List.any_cons, List.any_nil, Prim.dst]
    decide
  have hloop : OkX (.loopK Lvm6.X.cRd Lvm6.X.nRd (toWord g.nr) (roundL N ℓ B colB str g))
      (8 + g.nr * (Csb + (Clm + (7 + ((8 + g.n * (Cln + 3)) + 1 + 1) + 1) + 1) + 1 + 3))
      ((Ssb + (Slm + (7 + ((Sln + 11) + 1 + 1) + 1) + 1) + 1) + 11) := by
    have := OkX.loopK (c := Lvm6.X.cRd) (n := Lvm6.X.nRd) (K := toWord g.nr) (by decide) hw_round hround
    rwa [toNat_toWord hnr] at this
  exact hblk0.seq hloop

private theorem writesB_sbIR {N ℓ B colB str d tS K : ℕ}
    (h1 : writesB (.seq (Lvm6.X.sIR (Lvm6.X.sbPro tS)) (.seq (Lvm6.Subfield32.NTT.wtabNIR N (Lvm6.X.tbA' B ℓ))
      (zeroIR (2 ^ ℓ) (Lvm6.X.flA B ℓ)))) Lvm6.X.cRd = false)
    (h2 : writesB (laneB2 N ℓ B colB str d) Lvm6.X.cRd = false)
    (h3 : writesB (Lvm6.X.scanIR ℓ B d) Lvm6.X.cRd = false) :
    writesB (sbIR N ℓ B colB str d tS K) Lvm6.X.cRd = false := by
  simp only [writesB, Bool.or_eq_false_iff] at h1
  simp only [sbIR, writesB, h1.1, h1.2.1, h1.2.2, h2, h3, Bool.false_or, Bool.or_false]
  decide

private theorem ok_level_comp {i : ℕ} {L : Lvm6.X.LevelX}
    {Ctr Str Cg Sg : ℕ}
    (htr : OkX L.tr Ctr Str)
    (hgs : OkX (groupsX (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str L.gs) Cg Sg) :
    OkX (levelX i L) (Ctr + (1 + Cg + 1) + 1) (Str + (1 + Sg + 1) + 1) := by
  have hblk : OkX (.blk [.const Lvm6.X.rRd 0]) 1 1 := ⟨by decide, rfl, rfl, by decide, by decide⟩
  exact htr.seq (hblk.seq hgs)

private theorem okX_and_w1 {p : XIR} {C S r1 : ℕ}
    (h : (okXB p C S && !writesB p r1) = true) : OkX p C S ∧ writesB p r1 = false := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨okX_of_okXB h.1, h.2⟩

private theorem okX_and_w2 {p : XIR} {C S r1 r2 : ℕ}
    (h : (okXB p C S && !writesB p r1 && !writesB p r2) = true) :
    OkX p C S ∧ writesB p r1 = false ∧ writesB p r2 = false := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨okX_of_okXB h.1.1, h.1.2, h.2⟩

-- Level 0 shared pieces (each kernel-checked ONCE with exact numeric bounds!)
private abbrev lv0 := Desc.LvB Lvm6.X.FDep 0
private abbrev sbH0 : XIR :=
  .seq (Lvm6.X.sIR (Lvm6.X.sbPro (Lvm6.XGB.tSD 0)))
    (.seq (Lvm6.Subfield32.NTT.wtabNIR (Lvm6.XGB.ht6 0 + 1) (Lvm6.X.tbA' (Lvm6.XGB.BD 0) (Lvm6.XGB.ht6 0)))
      (zeroIR (2 ^ Lvm6.XGB.ht6 0) (Lvm6.X.flA (Lvm6.XGB.BD 0) (Lvm6.XGB.ht6 0))))
private abbrev lb0 : XIR := laneB2 (Lvm6.XGB.ht6 0 + 1) (Lvm6.XGB.ht6 0) (Lvm6.XGB.BD 0) (Lvm6.XGB.colBD 0) (Lvm6.XGB.strD 0) (Lvm6.XB.dB 0)
private abbrev sc0 : XIR := Lvm6.X.scanIR (Lvm6.XGB.ht6 0) (Lvm6.XGB.BD 0) (Lvm6.XB.dB 0)
private abbrev lm0 : XIR := Lvm6.Subfield32.FD.lamIR (Lvm6.XGB.ht6 0 + 1) (Lvm6.XGB.ht6 0) (Lvm6.XB.dB 0 + 3) (Lvm6.XGB.BD 0)
private abbrev ln0 : XIR := Desc.laneX (Lvm6.XGB.ht6 0 + 1) (Lvm6.XGB.ht6 0) (Lvm6.XB.dB 0 + 3) (Lvm6.XGB.BD 0)
  (Lvm6.X.ldF (Lvm6.XGB.tbD 0) (Lvm6.XGB.BD 0) (Lvm6.XGB.ht6 0))

private theorem lv0_tr_ok : OkX lv0.tr 2737807623455 15864 := okX_of_okXB (by decide +kernel)
private theorem lv0_sbH_ok : OkX sbH0 302095185 3081 ∧ writesB sbH0 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv0_lb_ok : OkX lb0 32295093046 801 ∧ writesB lb0 Lvm6.X.bC1 = false ∧ writesB lb0 Lvm6.X.cRd = false := okX_and_w2 (by decide +kernel)
private theorem lv0_sc_ok : OkX sc0 1006632984 56 ∧ writesB sc0 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv0_lm_ok : OkX lm0 4204845175289 21529 ∧ writesB lm0 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv0_ln_ok : OkX ln0 163017248865 7075 ∧ writesB ln0 Lvm6.X.cLn = false ∧ writesB ln0 Lvm6.X.cRd = false := okX_and_w2 (by decide +kernel)

-- Level 1 shared pieces (each kernel-checked ONCE with exact numeric bounds!)
private abbrev lv1 := Desc.LvB Lvm6.X.FDep 1
private abbrev sbH1 : XIR :=
  .seq (Lvm6.X.sIR (Lvm6.X.sbPro (Lvm6.XGB.tSD 1)))
    (.seq (Lvm6.Subfield32.NTT.wtabNIR (Lvm6.XGB.ht6 1 + 1) (Lvm6.X.tbA' (Lvm6.XGB.BD 1) (Lvm6.XGB.ht6 1)))
      (zeroIR (2 ^ Lvm6.XGB.ht6 1) (Lvm6.X.flA (Lvm6.XGB.BD 1) (Lvm6.XGB.ht6 1))))
private abbrev lb1 : XIR := laneB2 (Lvm6.XGB.ht6 1 + 1) (Lvm6.XGB.ht6 1) (Lvm6.XGB.BD 1) (Lvm6.XGB.colBD 1) (Lvm6.XGB.strD 1) (Lvm6.XGB.dD 1)
private abbrev sc1 : XIR := Lvm6.X.scanIR (Lvm6.XGB.ht6 1) (Lvm6.XGB.BD 1) (Lvm6.XGB.dD 1)
private abbrev lm1 : XIR := Lvm6.Subfield32.FD.lamIR (Lvm6.XGB.ht6 1 + 1) (Lvm6.XGB.ht6 1) (Lvm6.XGB.dD 1 + 3) (Lvm6.XGB.BD 1)
private abbrev ln1 : XIR := Desc.laneX (Lvm6.XGB.ht6 1 + 1) (Lvm6.XGB.ht6 1) (Lvm6.XGB.dD 1 + 3) (Lvm6.XGB.BD 1)
  (Lvm6.X.ldF (Lvm6.XGB.tbD 1) (Lvm6.XGB.BD 1) (Lvm6.XGB.ht6 1))

private theorem lv1_tr_ok : OkX lv1.tr 158376973331 9603 := okX_of_okXB (by decide +kernel)
private theorem lv1_sbH_ok : OkX sbH1 151095027 3081 ∧ writesB sbH1 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv1_lb_ok : OkX lb1 15544099603 801 ∧ writesB lb1 Lvm6.X.bC1 = false ∧ writesB lb1 Lvm6.X.cRd = false := okX_and_w2 (by decide +kernel)
private theorem lv1_sc_ok : OkX sc1 503316504 56 ∧ writesB sc1 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv1_lm_ok : OkX lm1 1945632914882 20855 ∧ writesB lm1 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv1_ln_ok : OkX ln1 78460270842 7075 ∧ writesB ln1 Lvm6.X.cLn = false ∧ writesB ln1 Lvm6.X.cRd = false := okX_and_w2 (by decide +kernel)

-- Level 2 shared pieces (each kernel-checked ONCE with exact numeric bounds!)
private abbrev lv2 := Desc.LvB Lvm6.X.FDep 2
private abbrev sbH2 : XIR :=
  .seq (Lvm6.X.sIR (Lvm6.X.sbPro (Lvm6.XGB.tSD 2)))
    (.seq (Lvm6.Subfield32.NTT.wtabNIR (Lvm6.XGB.ht6 2 + 1) (Lvm6.X.tbA' (Lvm6.XGB.BD 2) (Lvm6.XGB.ht6 2)))
      (zeroIR (2 ^ Lvm6.XGB.ht6 2) (Lvm6.X.flA (Lvm6.XGB.BD 2) (Lvm6.XGB.ht6 2))))
private abbrev lb2 : XIR := laneB2 (Lvm6.XGB.ht6 2 + 1) (Lvm6.XGB.ht6 2) (Lvm6.XGB.BD 2) (Lvm6.XGB.colBD 2) (Lvm6.XGB.strD 2) (Lvm6.XGB.dD 2)
private abbrev sc2 : XIR := Lvm6.X.scanIR (Lvm6.XGB.ht6 2) (Lvm6.XGB.BD 2) (Lvm6.XGB.dD 2)
private abbrev lm2 : XIR := Lvm6.Subfield32.FD.lamIR (Lvm6.XGB.ht6 2 + 1) (Lvm6.XGB.ht6 2) (Lvm6.XGB.dD 2 + 3) (Lvm6.XGB.BD 2)
private abbrev ln2 : XIR := Desc.laneX (Lvm6.XGB.ht6 2 + 1) (Lvm6.XGB.ht6 2) (Lvm6.XGB.dD 2 + 3) (Lvm6.XGB.BD 2)
  (Lvm6.X.ldF (Lvm6.XGB.tbD 2) (Lvm6.XGB.BD 2) (Lvm6.XGB.ht6 2))

private theorem lv2_tr_ok : OkX lv2.tr 158376922865 8609 := okX_of_okXB (by decide +kernel)
private theorem lv2_sbH_ok : OkX sbH2 151095027 3081 ∧ writesB sbH2 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv2_lb_ok : OkX lb2 15544091923 801 ∧ writesB lb2 Lvm6.X.bC1 = false ∧ writesB lb2 Lvm6.X.cRd = false := okX_and_w2 (by decide +kernel)
private theorem lv2_sc_ok : OkX sc2 503316504 56 ∧ writesB sc2 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv2_lm_ok : OkX lm2 1945632868802 20855 ∧ writesB lm2 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv2_ln_ok : OkX ln2 78456555642 7075 ∧ writesB ln2 Lvm6.X.cLn = false ∧ writesB ln2 Lvm6.X.cRd = false := okX_and_w2 (by decide +kernel)

private theorem ok_blk_nil : OkX (.blk []) 1 1 := ⟨rfl, rfl, rfl, by decide, by decide⟩

/-- Structural composition of the five closed facts on `Desc.descBcC` (eliminates monolithic `decide +kernel`). -/
theorem descent_checked :
    wellFormed Desc.descBcC = true ∧ fixed Desc.descBcC = true ∧
    Lvm6.FD.hasOutF Desc.descBcC = false ∧ cost Desc.descBcC 0 ≤ 103000000000000 ∧
    sizeIR Desc.descBcC ≤ 362000 := by
  have hgrp0 : ∀ nr n K, nr < 2 ^ 64 → n < 2 ^ 64 → K < 2 ^ 64 →
      OkX (groupX (Lvm6.XGB.ht6 0 + 1) (Lvm6.XGB.ht6 0) (Lvm6.XGB.BD 0) (Lvm6.XGB.colBD 0) (Lvm6.XGB.strD 0) (grpB0 nr n K))
        (1 + (8 + nr * ((302095185 + (8 + K * (32295093046 + 3) + 1006632984 + 1) + 1) +
          (4204845175289 + (7 + ((8 + n * (163017248865 + 3)) + 1 + 1) + 1) + 1) + 1 + 3)) + 1)
        (1 + (((3081 + (801 + 11 + 56 + 1) + 1) +
          (21529 + (7 + ((7075 + 11) + 1 + 1) + 1) + 1) + 1) + 11) + 1) := fun nr n K hnr hn hK =>
    ok_groupX (g := grpB0 nr n K) (ok_sbIR lv0_sbH_ok.1 lv0_lb_ok.1 lv0_lb_ok.2.1 lv0_sc_ok.1 hK)
      (writesB_sbIR lv0_sbH_ok.2 lv0_lb_ok.2.2 lv0_sc_ok.2)
      lv0_lm_ok.1 lv0_lm_ok.2 lv0_ln_ok.1 lv0_ln_ok.2.1 lv0_ln_ok.2.2 hnr hn
  have hgrp1 : ∀ nr n K, nr < 2 ^ 64 → n < 2 ^ 64 → K < 2 ^ 64 →
      OkX (groupX (Lvm6.XGB.ht6 1 + 1) (Lvm6.XGB.ht6 1) (Lvm6.XGB.BD 1) (Lvm6.XGB.colBD 1) (Lvm6.XGB.strD 1) (grpD 1 nr n K))
        (1 + (8 + nr * ((151095027 + (8 + K * (15544099603 + 3) + 503316504 + 1) + 1) +
          (1945632914882 + (7 + ((8 + n * (78460270842 + 3)) + 1 + 1) + 1) + 1) + 1 + 3)) + 1)
        (1 + (((3081 + (801 + 11 + 56 + 1) + 1) +
          (20855 + (7 + ((7075 + 11) + 1 + 1) + 1) + 1) + 1) + 11) + 1) := fun nr n K hnr hn hK =>
    ok_groupX (g := grpD 1 nr n K) (ok_sbIR lv1_sbH_ok.1 lv1_lb_ok.1 lv1_lb_ok.2.1 lv1_sc_ok.1 hK)
      (writesB_sbIR lv1_sbH_ok.2 lv1_lb_ok.2.2 lv1_sc_ok.2)
      lv1_lm_ok.1 lv1_lm_ok.2 lv1_ln_ok.1 lv1_ln_ok.2.1 lv1_ln_ok.2.2 hnr hn
  have hgrp2 : ∀ nr n K, nr < 2 ^ 64 → n < 2 ^ 64 → K < 2 ^ 64 →
      OkX (groupX (Lvm6.XGB.ht6 2 + 1) (Lvm6.XGB.ht6 2) (Lvm6.XGB.BD 2) (Lvm6.XGB.colBD 2) (Lvm6.XGB.strD 2) (grpD 2 nr n K))
        (1 + (8 + nr * ((151095027 + (8 + K * (15544091923 + 3) + 503316504 + 1) + 1) +
          (1945632868802 + (7 + ((8 + n * (78456555642 + 3)) + 1 + 1) + 1) + 1) + 1 + 3)) + 1)
        (1 + (((3081 + (801 + 11 + 56 + 1) + 1) +
          (20855 + (7 + ((7075 + 11) + 1 + 1) + 1) + 1) + 1) + 11) + 1) := fun nr n K hnr hn hK =>
    ok_groupX (g := grpD 2 nr n K) (ok_sbIR lv2_sbH_ok.1 lv2_lb_ok.1 lv2_lb_ok.2.1 lv2_sc_ok.1 hK)
      (writesB_sbIR lv2_sbH_ok.2 lv2_lb_ok.2.2 lv2_sc_ok.2)
      lv2_lm_ok.1 lv2_lm_ok.2 lv2_ln_ok.1 lv2_ln_ok.2.1 lv2_ln_ok.2.2 hnr hn
  have hL0 := ok_level_comp (i := 0) lv0_tr_ok
    ((hgrp0 2 8 4 (by decide) (by decide) (by decide)).seq
      ((hgrp0 1 16 8 (by decide) (by decide) (by decide)).seq
        ((hgrp0 1 32 16 (by decide) (by decide) (by decide)).seq
          ((hgrp0 1 64 32 (by decide) (by decide) (by decide)).seq
            ((hgrp0 1 128 64 (by decide) (by decide) (by decide)).seq ok_blk_nil)))))
  have hL1 := ok_level_comp (i := 1) lv1_tr_ok
    ((hgrp1 2 8 4 (by decide) (by decide) (by decide)).seq
      ((hgrp1 1 16 8 (by decide) (by decide) (by decide)).seq
        ((hgrp1 1 32 16 (by decide) (by decide) (by decide)).seq ok_blk_nil)))
  have hL2 := ok_level_comp (i := 2) lv2_tr_ok
    ((hgrp2 2 8 4 (by decide) (by decide) (by decide)).seq
      ((hgrp2 2 32 16 (by decide) (by decide) (by decide)).seq ok_blk_nil))
  have hAll := ok_fillIRBC.seq (hL2.seq (hL1.seq (hL0.seq ok_finXB)))
  exact hAll.mono (by decide) (by decide)

theorem descent_ok : Lvm6.XB.DescOkGB Desc.descBcC where
  wf := (wellFormed_iff _).mp descent_checked.1
  noLoopT := (fixed_iff _).mp descent_checked.2.1
  outs t := outs_zero _ t descent_checked.2.2.1
  cost t := by
    rw [cost_fixed _ _ ((fixed_iff _).mp descent_checked.2.1)]
    exact descent_checked.2.2.2.1.trans (by norm_num)

end Lvm6.Subfield32
