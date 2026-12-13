import Groups26
import Subfield32GlueXDescLv
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6500000
namespace Wide.Priced
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32 Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
open Lvm6.X Lvm6.Subfield32.X
theorem allBelow_sbIR (N ℓ B colB str d tS K : ℕ) : AllBelow 248 (sbIR N ℓ B colB str d tS K) := by
  have w := allBelow_mono (show 187 ≤ 248 by decide) (belowTables N B)
  have f := allBelow_mono (show 187 ≤ 248 by decide) (allBelow_fwdNIR N ℓ B)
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

theorem wf_sbIR (N ℓ B colB str d tS K : ℕ) : WF (sbIR N ℓ B colB str d tS K) := by
  have nf1 : ¬ Writes (fwdNIR N ℓ B) Lvm6.X.bC1 := nw_of_allBelow (by decide) (allBelow_fwdNIR ..)
  have nm : ∀ n, ¬ Writes (mcpLoop n) Lvm6.X.bC1 := fun n ↦ nw_of_allBelow (by decide) (allBelow_mcpLoop n)
  have nz : ∀ n a, ¬ Writes (zeroIR n a) Lvm6.X.bC1 := fun n a ↦ nw_of_allBelow (by decide) (allBelow_zeroIR n a)
  refine ⟨wf_sIR _ (by simp +decide [sbPro, SOp.Ok, Trk, regs, Lvm6.X.bT, bU, bBase, bOcc, bQ, xR, cOne]),
    wfTables .., wf_zeroIR .., ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩, ?_⟩
  · simp only [laneB, Writes, writes_sIR_iff, not_or]
    refine ⟨by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bU, Lvm6.X.bT, ySr, yStr, yDs, Lvm6.X.bC1], nm _, nz _ _,
      by simp +decide [Prim.dst, rA0, Lvm6.X.bC1], nf1, by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bP, bF, bR, Lvm6.X.bN2, Lvm6.X.bC1],
      ⟨by decide, by decide, ?_⟩, by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bQ, Lvm6.X.bC1]⟩
    simp only [cmpBody, Writes, writes_sIR_iff, not_or]
    refine ⟨by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bv, be, bf, Lvm6.X.bC1], by decide,
      by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bP, bR, bF, Lvm6.X.bC1]⟩
  · refine ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bU, Lvm6.X.bT, bQ, ySr, yStr, yDs]), wf_mcpLoop _,
      wf_zeroIR .., by simp +decide [WF, Prim.dst, rA0], wf_fwdNIR .., wf_sIR _ (by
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

def GrpOK (M₀ : Mem) (N ℓ B colB str d tb tS : ℕ) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ) (sz : ℕ) (g : GroupX)
    (r : ℕ) : Prop :=
  ∃ K, g.sb = sbIR N ℓ B colB str d tS K ∧ g.ld = ldF tb B ℓ ∧ g.m = d + 3 ∧ K < 2 ^ 64 ∧
    colB + str * g.n < 2 ^ 64 ∧ colB + str * g.n ≤ sz ∧ r + g.nr < 2 ^ 64 ∧
    ∀ j < g.nr, tS + 2 * (r + j) + 1 < B ∧ tb + 2 * (r + j) + 2 ≤ B ∧ tbOcc M₀ tS (r + j) ≤ K ∧
      tbOcc M₀ tS (r + j) ≤ nc (r + j) ∧ nc (r + j) ≤ g.n ∧ nc (r + (j + 1)) ≤ g.n ∧
      tbOcc M₀ tb (r + j) ≤ 4096 ∧
      (∀ q < tbOcc M₀ tS (r + j), ∀ p < 2 ^ ℓ, regs ≤ tbBase M₀ tS (r + j) + q + tbOcc M₀ tS (r + j) * p ∧
        tbBase M₀ tS (r + j) + q + tbOcc M₀ tS (r + j) * p < B) ∧
      (∀ q < g.n, regs ≤ tbBase M₀ tb (r + j) + q ∧
        ∀ p < 2 ^ ℓ, tbBase M₀ tb (r + j) + q + tbOcc M₀ tb (r + j) * p < B) ∧
      (Lvm6.Subfield32.X.sbList M₀ N ℓ d tS (r + j) (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ (r + j))).length = d + 3

theorem groupSem_L (I : Array Word) {N ℓ B colB str d tb tS : ℕ} (M₀ : Mem) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ)
    {sz : ℕ} (g : GroupX) (r : ℕ) (hN : N ≤ 27) (hRoom : extra + 1536 * N ≤ 4096 + 2^ℓ) (hN1 : 1 ≤ N) (hℓN : ℓ ≤ N) (hB : regs ≤ B)
    (hE : fdEnd B ℓ < 2 ^ 64) (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 3 ≤ 2 ^ ℓ) (hsmall : 4096 + d + 3 ≤ extra) (hcol : fdEnd B ℓ ≤ colB)
    (hstr : 2 ^ ℓ ≤ str) (htb : regs ≤ tb) (htS : regs ≤ tS)
    (hg : GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r) :
    GroupSem I N ℓ B colB str M₀ (fun r ↦ Lvm6.Subfield32.X.sbList M₀ N ℓ d tS r (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ r))
      (fun r ↦ ysF M₀ tb r) (Lvm6.Subfield32.X.QL M₀ N ℓ B colB str d tb tS C₀ nc) sz g r := by
  obtain ⟨K, hsb, hld, hgm, hK, h64, hsz, hr64, hR⟩ := hg
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have eS : sA B = B + 4096 := rfl
  refine ⟨h64, hsz, hr64, fun j hj ↦ by rw [hgm]; exact (hR j hj).2.2.2.2.2.2.2.2.2, by omega,
    fun j _ x hx ↦ List.mem_range.1 (List.mem_filter.1 (List.mem_of_mem_take hx)).1,
    by rw [hsb]; exact wf_sbIR .., by rw [hsb]; exact allBelow_sbIR .., by rw [hld]; exact wf_ldF ..,
    by rw [hld]; exact allBelow_ldF .., ?_, ?_, ?_⟩
  · 
    rintro j hj s ⟨⟨hC, h0⟩, hRd⟩ hM hsz'
    obtain ⟨t1, -, hK', hnc, hncn, -, -, hWd, -, -⟩ := hR j hj
    rw [hsb]
    have hb : tbBase s.M tS (r + j) = tbBase M₀ tS (r + j) := by
      simp only [tbBase]; rw [h0 _ (le_trans htS (by omega)) (by omega)]
    have ho : tbOcc s.M tS (r + j) = tbOcc M₀ tS (r + j) := by
      simp only [tbOcc]; rw [h0 _ (le_trans htS (by omega)) (by omega)]
    have hok := sbIR_okW I (N := N) (ℓ := ℓ) (B := B) (colB := colB) (str := str) (d := d) (tS := tS) (K := K)
      (r := r + j) s.M hN hRoom hN1 hℓN hB hE hNN hd hsmall hK (by rw [ho]; exact hK')
      ⟨le_trans htS (by omega), Or.inl (by omega)⟩ ⟨le_trans htS (by omega), Or.inl (by omega)⟩ (by omega)
      (fun q hq p hp ↦ by
        rw [ho] at hq
        rw [hb, ho]
        obtain ⟨a1, a2⟩ := hWd q hq p hp
        exact ⟨⟨a1, Or.inl (by omega)⟩, by omega⟩)
      (fun q hq ↦ by
        rw [ho] at hq
        have hm : str * (q + 1) ≤ str * g.n := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at hm
        exact ⟨fun x hx ↦ ⟨le_trans hB (by omega), Or.inr (by omega)⟩, by omega⟩)
    have e := Lvm6.Subfield32.X.sbSpec_eq_sbList (N := N) (colB := colB) (str := str) (d := d)
      (C := Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ (r + j)) hb ho
      (fun q hq p hp ↦ by
        obtain ⟨a1, a2⟩ := hWd q hq p hp
        simp only [rdK]; rw [h0 _ a1 a2])
      (fun q hq x hx ↦ hC q (by omega) x hx)
    rw [e] at hok
    exact hok s ⟨hRd, fun _ _ _ ↦ rfl⟩ hM hsz'
  · 
    intro j hj q hq
    obtain ⟨-, t2, -, -, -, -, hocc, -, hL, -⟩ := hR j hj
    obtain ⟨a1, a2⟩ := hL q hq
    rw [hld]
    exact ldF_ok I M₀ htb t2 hocc a1 a2 hE
  · 
    rintro j hj s s' ⟨_, h0⟩ ⟨-, -, -, hcols, hfr⟩
    obtain ⟨-, -, -, -, -, hn1, -⟩ := hR j hj
    refine ⟨fun q hq x hx ↦ ?_, fun x hx hxB ↦ (hfr x hx (Or.inl hxB)).trans (h0 x hx hxB)⟩
    rw [hcols q (by omega) x (by omega)]
    rfl

def GrpsOK (M₀ : Mem) (N ℓ B colB str d tb tS : ℕ) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ) (sz : ℕ) :
    List GroupX → ℕ → Prop
  | [], _ => True
  | g :: gs, r => GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r ∧ GrpsOK M₀ N ℓ B colB str d tb tS C₀ nc sz gs (r + g.nr)

theorem groupsSem_L (I : Array Word) {N ℓ B colB str d tb tS : ℕ} (M₀ : Mem) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ)
    {sz : ℕ} (hN : N ≤ 27) (hRoom : extra + 1536 * N ≤ 4096 + 2^ℓ) (hN1 : 1 ≤ N) (hℓN : ℓ ≤ N) (hB : regs ≤ B)
    (hE : fdEnd B ℓ < 2 ^ 64) (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 3 ≤ 2 ^ ℓ) (hsmall : 4096 + d + 3 ≤ extra) (hcol : fdEnd B ℓ ≤ colB)
    (hstr : 2 ^ ℓ ≤ str) (htb : regs ≤ tb) (htS : regs ≤ tS) :
    ∀ (gs : List GroupX) (r : ℕ), GrpsOK M₀ N ℓ B colB str d tb tS C₀ nc sz gs r →
      GroupsSem I N ℓ B colB str M₀ (fun r ↦ Lvm6.Subfield32.X.sbList M₀ N ℓ d tS r (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ r))
        (fun r ↦ ysF M₀ tb r) (Lvm6.Subfield32.X.QL M₀ N ℓ B colB str d tb tS C₀ nc) sz gs r
  | [], _, _ => trivial
  | g :: gs, r, ⟨h1, h2⟩ =>
    ⟨groupSem_L I M₀ C₀ nc g r hN hRoom hN1 hℓN hB hE hNN hd hsmall hcol hstr htb htS h1,
      groupsSem_L I M₀ C₀ nc hN hRoom hN1 hℓN hB hE hNN hd hsmall hcol hstr htb htS gs (r + g.nr) h2⟩

end Wide.Priced
