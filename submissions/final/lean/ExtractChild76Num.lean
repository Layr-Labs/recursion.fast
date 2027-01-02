import ExtractChild76Segment
import ExtractChild76Goal
import ExtractChild76Ok
import ExtractChild76Expand
import Child76Weight
section
namespace Packed674.ExtractChild76
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
open Lvm6.Inner4Ary.XDesc
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Phases
  Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel
  Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Out
  Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Q (decode6)
open Lvm6.BipBridge (notStateHit_of_notFullBad)
open scoped ENNReal
open _root_.Trial.Ladder (initial lastStd)
theorem num4_1 :
    ((last.gs).map GroupX.nr).sum = 6 ∧ 128 ≤ nc4 1 6 ∧ 1 ≤ 517 ∧
    (∀ k ≤ 6, regs ≤ buffer1 k ∧ buffer1 k + bsz 20 0 6 k ≤ 2 ^ 36 ∧ wB4 0 ≤ buffer1 k) ∧
    (∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → buffer1 k + bsz 20 0 6 k ≤ buffer1 k' ∨ buffer1 k' + bsz 20 0 6 k' ≤ buffer1 k) ∧
    (∀ k ≤ 6, 1 ≤ k → cutoff ≤ buffer1 k ∧ buffer1 k + bsz 20 0 6 k ≤ columns1) ∧
    (∀ k ≤ 6, (tables1 + 12 ≤ buffer1 k ∨ buffer1 k + bsz 20 0 6 k ≤ tables1) ∧
      ((tables1 + 16) + 12 ≤ buffer1 k ∨ buffer1 k + bsz 20 0 6 k ≤ (tables1 + 16))) ∧
    cutoff ≤ tables1 ∧ tables1 + 12 ≤ (tables1 + 16) ∧ (tables1 + 16) + 13 < scratch1 ∧ cutoff ≤ scratch1 ∧
    fdEnd (scratch1) 20 ≤ columns1 ∧ columns1 + str4 1 * 128 ≤ 2 ^ 36 ∧ buffer1 0 = wB4 1 := by
  decide +kernel
theorem num4_0 :
    ((first.gs).map GroupX.nr).sum = 7 ∧ 256 ≤ nc4 0 7 ∧ 1 ≤ 32774 ∧
    (∀ k ≤ 7, regs ≤ buffer k ∧ buffer k + bsz 22 0 7 k ≤ 2 ^ 36 ∧
      columns1 + str4 1 * 128 ≤ buffer k ∧ buffer k + bsz 22 0 7 k ≤ columns) ∧
    (∀ k ≤ 7, ∀ k' ≤ 7, k ≠ k' → buffer k + bsz 22 0 7 k ≤ buffer k' ∨ buffer k' + bsz 22 0 7 k' ≤ buffer k) ∧
    (∀ k ≤ 7, (tables + 14 ≤ buffer k ∨ buffer k + bsz 22 0 7 k ≤ tables) ∧
      ((tables + 16) + 14 ≤ buffer k ∨ buffer k + bsz 22 0 7 k ≤ (tables + 16))) ∧
    tables + 14 ≤ (tables + 16) ∧ (tables + 16) + 15 < scratch ∧ fdEnd (scratch) 22 ≤ columns ∧
    columns + str4 0 * 256 ≤ 2 ^ 36 ∧ rows + 97 * 2 ^ 22 ≤ cutoff := by
  decide +kernel
theorem groups0 {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 36 ≤ sz)
    (hT : TabW M₀ (7) 0 (tables) ((tables + 16)) (buffer) (7))
    (hL : ∀ r < 7, (sbList M₀ (ht4 0 + 1) (ht4 0) (32774) ((tables + 16)) r
      (colsL M₀ (ht4 0 + 1) (ht4 0) (32774) (tables) ((tables + 16)) C₀ r)).length = 32774 + 3) :
    GrpsOK M₀ (ht4 0 + 1) (ht4 0) (scratch) (columns) (str4 0) (32774) (tables) ((tables + 16)) C₀ (nc4 0) sz (first.gs) 0 := by
  have hbf : ∀ k ≤ 7, buffer k < 2 ^ 64 := fun k hk ↦ by
    interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 7 → (sbList M₀ (ht4 0 + 1) (ht4 0) (32774) ((tables + 16)) (r + j)
      (colsL M₀ (ht4 0 + 1) (ht4 0) (32774) (tables) ((tables + 16)) C₀ (r + j))).length = 32774 + 3 :=
    fun r j h ↦ hL (r + j) h
  · simp only [first, GrpsOK]
    refine ⟨?_, ?_, trivial⟩
    · refine grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ by simp only [group] at hj; interval_cases j <;> decide +kernel)
        (fun j hj ↦ hL' 0 j (by simp only [group] at hj ⊢; omega))
    · refine grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ by simp only [group] at hj; interval_cases j <;> decide +kernel)
        (fun j hj ↦ hL' (0 + 4) j (by simp only [group] at hj ⊢; omega))
theorem groups1 {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 36 ≤ sz)
    (hT : TabW M₀ (6) 0 (tables1) ((tables1 + 16)) (buffer1) (6))
    (hL : ∀ r < 6, (sbList M₀ (ht4 1 + 1) (ht4 1) (517) ((tables1 + 16)) r
      (colsL M₀ (ht4 1 + 1) (ht4 1) (517) (tables1) ((tables1 + 16)) C₀ r)).length = 517 + 3) :
    GrpsOK M₀ (ht4 1 + 1) (ht4 1) (scratch1) (columns1) (str4 1) (517) (tables1) ((tables1 + 16)) C₀ (nc4 1) sz (last.gs) 0 := by
  have hbf : ∀ k ≤ 6, buffer1 k < 2 ^ 64 := fun k hk ↦ by
    interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 6 → (sbList M₀ (ht4 1 + 1) (ht4 1) (517) ((tables1 + 16)) (r + j)
      (colsL M₀ (ht4 1 + 1) (ht4 1) (517) (tables1) ((tables1 + 16)) C₀ (r + j))).length = 517 + 3 :=
    fun r j h ↦ hL (r + j) h
  · simp only [last, GrpsOK]
    refine ⟨grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
      (fun j hj ↦ by simp only [lastGroup] at hj; interval_cases j <;> decide +kernel)
      (fun j hj ↦ hL' 0 j (by simp only [lastGroup] at hj ⊢; omega)), trivial⟩
theorem bitsToNat_whir_eq {κ : ℕ} (u : Fin κ → Bool) :
    Lvm6.Subfield32.Whir.bitsToNat u = bitsToNat u := rfl
theorem holdsW_rows4_1 {M : Mem} {capBytes : ByteArray} {L : Log}
    (hrow : ∀ p < 2 ^ 20, ∀ t < 128, rdK M (wB4 1 + 128 * p + t) = (word4Of L capBytes 20 1024 p).getD t 0)
    (c0 : ℕ × ℕ × LeanVM.Protocol.Compile.Word) :
    HoldsW M (wB4 1) 20 (0 + 6) (lastStd.word ([c0, (20, 128, word4Of L capBytes 20 1024)].take (lastStd.i + 1))) := by
  intro p u
  have hu : bitsToNat u < 64 := bitsToNat_lt u
  have hp := p.isLt
  have a0 := hrow p hp (2 * bitsToNat u) (by omega)
  have a1 := hrow p hp (2 * bitsToNat u + 1) (by omega)
  show Lvm6.X.rdE2 M (wB4 1 + 2 * (↑p * 2 ^ 6 + bitsToNat u)) =
    word4K lane4E2 1 (0 + 6) 20 ([c0, (20, 128, word4Of L capBytes 20 1024)].take 2) u p
  simp only [word4K, List.take_succ_cons, List.take_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
    lane4E2, Nat.mod_eq_of_lt hp, bitsToNat_whir_eq]
  rw [show wB4 1 + 2 * (↑p * 2 ^ 6 + bitsToNat u) = wB4 1 + 128 * ↑p + 2 * bitsToNat u by ring,
    Lvm6.X.rdE2, show wB4 1 + 128 * (p : ℕ) + 2 * bitsToNat u + 1 = wB4 1 + 128 * p + (2 * bitsToNat u + 1) by omega,
    a0, a1]
theorem dec4_of_rep {Tc : CT E2 (0 + 7)} {U : Tup E2 (0 + 7)} (hR : RepT (32774) Tc U) (x : ℕ) :
    Packed674.ExtractChild76.dec4 U x = (Tc (fun i ↦ x.testBit (15 + i)) (bitsToNat fun i : Fin 15 ↦ x.testBit i)).re := by
  have hR' : ∀ u, U u = ∑ j : Fin (2 ^ 15 - 1 + 7 + 1), Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2) := hR
  set u : Fin (0 + 7) → Bool := fun i ↦ x.testBit (15 + i)
  have hs : ∑ j ∈ Finset.range (2 ^ 15 + 7), Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2) =
      ∑ j ∈ Finset.range (2 ^ 15 + 7), Polynomial.C (Tc u j) * Lvm6.Whir.novelF j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [novM_eq_novelF (F := E2) (lt_of_lt_of_le (Finset.mem_range.1 hj) (by norm_num))]
  simp only [Packed674.ExtractChild76.dec4]
  rw [hR' u, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2)) (2 ^ 15 - 1 + 7 + 1),
    show 2 ^ 15 - 1 + 7 + 1 = 2 ^ 15 + 7 by norm_num, hs, lowMsgF_sum_novelF (by norm_num) (by norm_num)]
theorem fdep4_bounds (i k : ℕ) (hi : i < 2) (hk : k < 8) :
    (∀ o < 4, regs ≤ FDep4.ch i k + o ∧ FDep4.ch i k + o < cutoff ∧ FDep4.ch i k + o < columns1) ∧
    FDep4.ch i k + 4 < 2 ^ 64 ∧ FDep4.ch i k + 4 ≤ wB4 0 ∧ FDep4.ch i k + 4 ≤ cutoff := by
  interval_cases i <;> interval_cases k <;> decide +kernel
theorem fdep4_hi_bounds (k : ℕ) (hk : k < 7) :
    regs ≤ FDep4.hi 0 + 2 * k ∧ FDep4.hi 0 + 2 * k < cutoff ∧
    regs ≤ FDep4.hi 0 + 2 * k + 1 ∧ FDep4.hi 0 + 2 * k + 1 < cutoff := by
  interval_cases k <;> decide +kernel
theorem fin4_par_facts :
    (∀ s, lastStd.t₀ ≤ s → s + 1 < lastStd.t₀ + 6 →
      (lastStd.par s).A ≤ (lastStd.par (s + 1)).A - 1) ∧
    (0 < 6 → 24162 - 6 ≤ (lastStd.par lastStd.t₀).A - 1) ∧
    (∀ t, lastStd.t₀ ≤ t → t < lastStd.t₀ + 6 → lastStd.Fv.d + 3 ≤ (lastStd.par t).A) := by
  refine ⟨fun s h1 h2 => ?_, by decide +kernel, fun t h1 h2 => ?_⟩
  · change 1 ≤ s at h1; change s + 1 < 7 at h2
    have hs : s < 6 := by omega
    interval_cases s <;> decide +kernel
  · change 1 ≤ t at h1; change t < 7 at h2
    interval_cases t <;> decide +kernel
theorem mid4_par_facts :
    (∀ s, initial.t₀ ≤ s → s + 1 < initial.t₀ + 7 →
      (initial.par s).A ≤ (initial.par (s + 1)).A - 1) ∧
    (0 < 7 → 373500 - 7 ≤ (initial.par initial.t₀).A - 1) ∧
    (∀ t, initial.t₀ ≤ t → t < initial.t₀ + 7 →
      initial.L.d + 3 ≤ (initial.par t).A) := by
  · refine ⟨fun s h1 h2 => ?_, by decide +kernel, fun t h1 h2 => ?_⟩
    · change 1 ≤ s at h1; change s + 1 < 8 at h2; have hs : s < 7 := by omega
      interval_cases s <;> decide +kernel
    · change 1 ≤ t at h1; change t < 8 at h2
      interval_cases t <;> decide +kernel
end Packed674.ExtractChild76
end
section
namespace Packed674.ExtractChild76
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
open Lvm6.Inner4Ary.XDesc
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Phases
  Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel
  Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Out
  Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Q (decode6)
open Lvm6.BipBridge (notStateHit_of_notFullBad)
open scoped ENNReal
open _root_.Trial.Ladder (initial lastStd)
theorem descent_sem {I : Array Word} {L : Log} {h : List Ev}
    {cap0 cap1 : ByteArray} {w : WtE.Wt (0 + 7)} {σ : E2}
    {rs0 : List (Rnd E2)} {o0 : TailOut2 E2 14 31 (2 ^ 22)} {rs1 : List (Rnd E2)} {sc : List E2}
    (hcm : commits h = [(22, 97, word4Of L cap0 22 776),
                        (20, 128, word4Of L cap1 20 1024)])
    (hw0 : initial.WOK w)
    (hG0 : GoodRs initial.L.dom (fun t => (initial.par t).A) initial.L.d 7
      initial.t₀ rs0 (initial.word ((commits h).take 1)) (WtE.den w) σ)
    (htf0 : TailFacts2 initial.L
      (foldsQ initial.L.dom 7 rs0 (initial.word ((commits h).take 1)))
      (lastStd.word ((commits h).take 2))
      (WtE.den (wFolds WtE 7 rs0 w)) (foldsC 7 rs0 σ)
      (aOut (fun t => (initial.par t).A) (373500 - 7) initial.t₀ 7)
      initial.A' o0)
    (hG1 : GoodRs lastStd.Fv.dom (fun t => (lastStd.par t).A) lastStd.Fv.d 6 lastStd.t₀ rs1
      (lastStd.word ((commits h).take 2))
      (WtE.den (initial.wGlue (wFolds WtE 7 rs0 w) o0))
      (gluedCSum (foldsC 7 rs0 σ) o0.y o0.y' o0.lam o0.cSum))
    (hA1 : aOut (fun t => (lastStd.par t).A) initial.A' lastStd.t₀ 6 ≤
      (agree lastStd.Fv.dom (lastStd.Fv.fpoly sc)
        (foldsQ lastStd.Fv.dom 6 rs1 (lastStd.word ((commits h).take 2)))).card)
    (hC1 : lastStd.WOK (initial.wGlue (wFolds WtE 7 rs0 w) o0) →
      WtE.den (wFolds WtE 6 rs1 (initial.wGlue (wFolds WtE 7 rs0 w) o0))
        (lastStd.Fv.fpoly sc) =
      foldsC 6 rs1 (gluedCSum (foldsC 7 rs0 σ) o0.y o0.y' o0.lam o0.cSum))
    (sf : St) (hMf : Inv sf.M) (hOf : sf.o = #[]) (hszf : 2 ^ 36 ≤ sf.M.size)
    (hr0 : ∀ p < 2 ^ 22, ∀ t < (97),
      rdK sf.M (rows + (97) * p + t) =
        (word4Of L cap0 22 776 p).getD t 0)
    (hr1 : ∀ p < 2 ^ 20, ∀ t < 128,
      rdK sf.M (wB4 1 + 128 * p + t) = (word4Of L cap1 20 1024 p).getD t 0)
    (hch0 : ∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.ch 0 k) = (rs0.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 0 k + 2) = (rs0.getD k default).β)
    (hhi0 : ∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.hi 0 + 2 * k) = o0.hi.getD k 0)
    (hch1 : ∀ k < 6, Lvm6.X.rdE2 sf.M (FDep4.ch 1 k) = (rs1.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 1 k + 2) = (rs1.getD k default).β)
    (hsc1 : ∀ k < 518, Lvm6.X.rdE2 sf.M (FDep4.s + 2 * k) = sc.getD k 0) :
    let sl0 := semXIR I descent sf
    ∃ U0 : Tup E2 (0 + 7),
      DegLE (2 ^ 15 - 1 + 7) U0 ∧
      373500 - 7 ≤ (agree (domE 22 (by norm_num)) U0
        (word4K Trial.Ladder.lane 0 (0 + 7) 22 (commits h))).card ∧
      WtE.den w U0 = σ ∧
      Inv sl0.M ∧ sl0.o = #[] ∧ sl0.M.size = sf.M.size ∧
      ∀ m < 128, ∀ r < 32768,
        rd sl0.M (columns + str4 0 * (2 * m) + r) = (Packed674.ExtractChild76.dec4 U0 (m * 32768 + r)).toBitVec := by
  intro sl0
  have hw1 : lastStd.WOK (initial.wGlue (wFolds WtE 7 rs0 w) o0) :=
    hglue_E2Std_2L (by norm_num) w hw0 rs0 o0
  obtain ⟨n1_1, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14⟩ := num4_1
  obtain ⟨n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11⟩ := num4_0
  have hW1 : HoldsW sf.M (wB4 1) 20 (0 + 6) (lastStd.word ((commits h).take (lastStd.i + 1))) := by
    rw [hcm]; exact holdsW_rows4_1 hr1 _
  have hsc0 : SclOK sf.M FDep4.s (2 ^ 9 + 6) sc := fun k hk => hsc1 k (lt_of_lt_of_le hk (by decide))
  obtain ⟨st1, st2, st3, st4⟩ := startIR_cols I sf hMf (κ := 9) (ℓ := 6) (sA := FDep4.s) (colB := columns1)
    (str := str4 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : columns1 + 2 * str4 1 ≤ 2 ^ 36) hszf) (Or.inr (by decide)) hsc0
  generalize hs1a_eq : semXIR I (startIR 9 6 FDep4.s (columns1) (str4 1)) sf = s1a at st1 st2 st3 st4
  have hsz1a : 2 ^ 36 ≤ s1a.M.size := by rw [← hs1a_eq, size_sem]; exact hszf
  have hW1a : HoldsW s1a.M (buffer1 0) 20 (0 + 6) (lastStd.word ((commits h).take (lastStd.i + 1))) := by
    rw [n1_14]; exact hW1.of_frame fun x hx1 hx2 => st2 x (le_trans (by decide : regs ≤ wB4 1) hx1)
      (Or.inl (lt_of_lt_of_le hx2 (by decide : wB4 1 + 2 * (2 ^ 20 * 2 ^ (0 + 6)) ≤ columns1)))
  have hch1a : ∀ k < 6, Lvm6.X.rdE2 s1a.M (FDep4.ch 1 k) = ((rs1.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      Lvm6.X.rdE2 s1a.M (FDep4.ch 1 k + 2) = ((rs1.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk => by
    have hb := (fdep4_bounds 1 k (by decide) (Nat.lt_trans hk (by decide))).1
    have hmap : ((rs1.map fun r ↦ (r.α, r.β)).getD k (0, 0)) = ((rs1.getD k default).α, (rs1.getD k default).β) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases rs1[k]? <;> rfl
    have e0 := st2 _ (hb 0 (by decide)).1 (Or.inl (hb 0 (by decide)).2.2)
    have e1 := st2 _ (hb 1 (by decide)).1 (Or.inl (hb 1 (by decide)).2.2)
    have e2 := st2 _ (hb 2 (by decide)).1 (Or.inl (hb 2 (by decide)).2.2)
    have e3 := st2 _ (hb 3 (by decide)).1 (Or.inl (hb 3 (by decide)).2.2)
    rw [Nat.add_zero] at e0
    have h21 : FDep4.ch 1 k + 2 + 1 = FDep4.ch 1 k + 3 := rfl
    rw [hmap, rdE2_of_frame e0 e1, rdE2_of_frame e2 (h21 ▸ e3)]
    exact hch1 k hk
  obtain ⟨t1a, t1b, t1c, t1d, t1e, t1f⟩ := trIR_sem I (h := 20) (by decide) (m := 0) (j := 6)
    (rs1.map fun r ↦ (r.α, r.β)) _ s1a st3 (by norm_num)
    (fun k hk => ⟨(n1_4 k hk).1, lt_of_le_of_lt (n1_4 k hk).2.1 (by norm_num), (n1_4 k hk).2.1.trans hsz1a⟩)
    (fun k hk => ⟨(fdep4_bounds 1 k (by decide) (Nat.lt_trans hk (by decide))).1 0 (by decide) |>.1,
      (fdep4_bounds 1 k (by decide) (Nat.lt_trans hk (by decide))).2.1⟩) n1_5
    (fun k hk k' _ hk' => Or.inl (le_trans (fdep4_bounds 1 k (by decide) (Nat.lt_trans hk (by decide))).2.2.1 (n1_4 k' hk').2.2))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : tables1 + 12 ≤ 2 ^ 36) hsz1a) (le_trans (by decide : (tables1 + 16) + 12 ≤ 2 ^ 36) hsz1a)
    n1_7 hW1a hch1a
  have hLv1 : LvRun4 I 20 (last) sf (517) (tables1) ((tables1 + 16)) 0 6 (nc4 1) 128 cutoff
      (domE 20 (by norm_num)) rs1 (lastStd.word ((commits h).take (lastStd.i + 1))) (fun _ x ↦ sc.getD x 0) := by
    have hchEq1 : (fun k => FDep4.ch 1 k + 0) = FDep4.ch 1 := funext fun _ => Nat.add_zero _
    have htr1 : semXIR I (last).tr sf =
        semXIR I (trIR 20 0 6 (buffer1) (FDep4.ch 1) (tables1) ((tables1 + 16))) s1a := by
      change semXIR I (trF 9 6 FDep4.s (columns1) (str4 1) 20 (buffer1) (FDep4.ch 1) (tables1) ((tables1 + 16))) sf = _
      rw [trF, semXIR_seq, hs1a_eq]
    rw [hchEq1, ← htr1] at t1a t1b t1c t1d t1f
    refine lvRun4_post I 20 (last) sf s1a (by decide)
      (Out := fun x => (∀ k, 1 ≤ k → k ≤ 6 → x < buffer1 k ∨ buffer1 k + bsz 20 0 6 k ≤ x) ∧
        (x < tables1 ∨ tables1 + 12 ≤ x) ∧ (x < (tables1 + 16) ∨ (tables1 + 16) + 12 ≤ x))
      st4 (fun u i' x hx => st1 u i' x (lt_of_lt_of_le hx (by decide)))
      (fun x hx hlo => st2 x hx (Or.inl (lt_of_lt_of_le hlo (by decide : cutoff ≤ columns1))))
      t1a t1b t1c t1d (fun x hx ho => t1f x hx ho.1 ho.2.1 ho.2.2)
      (fun x hx1 _ => ⟨fun k hk1 hk2 => Or.inr (le_trans (n1_6 k hk2 hk1).2 hx1),
        Or.inr (le_trans (by decide : tables1 + 12 ≤ columns1) hx1),
        Or.inr (le_trans (by decide : (tables1 + 16) + 12 ≤ columns1) hx1)⟩) (by decide)
      (fun x hx => ⟨fun k hk1 hk2 => Or.inl (lt_of_lt_of_le hx (n1_6 k hk2 hk1).1),
        Or.inl (lt_of_lt_of_le hx n1_8), Or.inl (lt_of_lt_of_le hx (by decide : cutoff ≤ (tables1 + 16)))⟩)
      (fun k hk => lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (n1_4 k hk).2.1) (by norm_num))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) n1_12 (by decide) (by decide) (by decide) n1_11
      (fun hL => groups1 _ (by rw [show (semXIR I (last).tr sf).M.size = sf.M.size from size_sem ..]; exact hszf) t1b hL)
      n1_1 n1_2
  obtain ⟨U1, hU1, hA1', hW1', ⟨Tc1, hRc1, hCc1⟩, hI1, hO1, hF1⟩ :=
    fin_step4 I (last) sf lastStd fin4_par_facts.1 fin4_par_facts.2.1 fin4_par_facts.2.2
      (fun _ => rfl) _ _ (commits h) hw1 rs1 sc hG1 hA1 hC1
      ⟨tables1, (tables1 + 16), nc4 1, _, rep_fpoly (κ := 9) (ℓ := 6) (by norm_num) (by norm_num) sc, hLv1⟩
  generalize hsl1_eq : semXIR I (levelX4 20 (last)) sf = sl1 at hCc1 hI1 hO1 hF1
  have hszL1 : 2 ^ 36 ≤ sl1.M.size := by rw [← hsl1_eq, size_sem]; exact hszf
  have hhi0' : SclOK sl1.M (FDep4.hi 0) 7 o0.hi := fun k hk => by
    have hb := fdep4_hi_bounds k hk
    rw [rdE2_of_frame (hF1 _ hb.1 hb.2.1) (hF1 _ hb.2.2.1 hb.2.2.2)]; exact hhi0 k hk
  obtain ⟨g1, g2, g3, g4⟩ := glueIR_cols I sl1 hI1 (κ' := 9) (ℓ' := 6) (ℓ := 7) (colB' := columns1) (str' := str4 1)
    (hA := FDep4.hi 0) (colB := columns) (str := str4 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : columns + 2 * str4 0 ≤ 2 ^ 36) hszL1)
    (Or.inr (by decide)) (Or.inr (by decide))
    (fun u i' x hx => hCc1 u i' (lt_of_lt_of_le (Nat.add_lt_add_left i'.isLt _) (by have := bitsToNat_lt u; exact Nat.add_le_of_le_sub (by decide) (by have h := Nat.mul_le_mul_left 2 (Nat.le_sub_one_of_lt this); exact le_trans h (by decide)))) x (lt_of_lt_of_le hx (by decide))) hhi0'
  generalize hs0a_eq : semXIR I (glueIR 9 6 7 (columns1) (str4 1) (FDep4.hi 0) (columns) (str4 0)) sl1 = s0a at g1 g2 g3 g4
  have hsz0a : 2 ^ 36 ≤ s0a.M.size := by rw [← hs0a_eq, size_sem]; exact hszL1
  have read : ∀ p < 2 ^ 22, ∀ t < 97, rdK s0a.M (rows + 97 * p + t) =
      (word4Of L cap0 22 776 p).getD t 0 := by
    intro p hp t ht
    have low : regs ≤ rows + 97 * p + t :=
      le_trans (by decide : regs ≤ rows) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have high : rows + 97 * p + t < cutoff := by
      clear * - hp ht
      change 700000000 + 97 * p + t < 1200000000
      omega
    unfold rdK
    rw [g2 _ low (Or.inl (lt_of_lt_of_le high (by decide : cutoff ≤ columns))), hF1 _ low high]
    exact hr0 p hp t ht
  have hW0_and_exp := expand_sem I s0a g3 hsz0a (word4Of L cap0 22 776) read
    (20, 128, word4Of L cap1 20 1024)
  rw [← hcm] at hW0_and_exp
  obtain ⟨eb1, eb2, eb3, hW0b, eb5⟩ := hW0_and_exp
  generalize hs0b_eq : semXIR I expand s0a = s0b at eb1 eb2 eb3 hW0b eb5
  have hsz0b : 2 ^ 36 ≤ s0b.M.size := by rw [eb3]; exact hsz0a
  have hch0b : ∀ k < 7, Lvm6.X.rdE2 s0b.M (FDep4.ch 0 k) = ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      Lvm6.X.rdE2 s0b.M (FDep4.ch 0 k + 2) = ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk => by
    have hb := (fdep4_bounds 0 k (by decide) (Nat.lt_trans hk (by decide))).1
    have hmap : ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)) = ((rs0.getD k default).α, (rs0.getD k default).β) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases rs0[k]? <;> rfl
    have hcell : ∀ y, regs ≤ y → y < cutoff → rd s0b.M y = rd sf.M y := fun y hy1 hy2 => by
      rw [eb5 y hy1 (Or.inl (lt_of_lt_of_le hy2 (by decide : cutoff ≤ buffer 0))),
        g2 y hy1 (Or.inl (lt_of_lt_of_le hy2 (by decide : cutoff ≤ columns))), hF1 y hy1 hy2]
    have e0 := hcell _ (hb 0 (by decide)).1 (hb 0 (by decide)).2.1
    have e1 := hcell _ (hb 1 (by decide)).1 (hb 1 (by decide)).2.1
    have e2 := hcell _ (hb 2 (by decide)).1 (hb 2 (by decide)).2.1
    have e3 := hcell _ (hb 3 (by decide)).1 (hb 3 (by decide)).2.1
    rw [Nat.add_zero] at e0
    have h21 : FDep4.ch 0 k + 2 + 1 = FDep4.ch 0 k + 3 := rfl
    rw [hmap, rdE2_of_frame e0 e1, rdE2_of_frame e2 (h21 ▸ e3)]
    exact hch0 k hk
  obtain ⟨t0a, t0b, t0c, t0d, t0e, t0f⟩ := trIR_sem I (h := 22) (by decide) (m := 0) (j := 7)
    (rs0.map fun r ↦ (r.α, r.β)) (initial.word ((commits h).take (initial.i + 1))) s0b eb1 (by norm_num)
    (fun k hk => ⟨(n0_4 k hk).1, lt_of_le_of_lt (n0_4 k hk).2.1 (by norm_num), (n0_4 k hk).2.1.trans hsz0b⟩)
    (fun k hk => ⟨(fdep4_bounds 0 k (by decide) (Nat.lt_trans hk (by decide))).1 0 (by decide) |>.1, (fdep4_bounds 0 k (by decide) (Nat.lt_trans hk (by decide))).2.1⟩) n0_5
    (fun k hk k' _ hk' => Or.inl (le_trans (fdep4_bounds 0 k (by decide) (Nat.lt_trans hk (by decide))).2.2.2
      (le_trans (by decide : cutoff ≤ columns1 + str4 1 * 128) (n0_4 k' hk').2.2.1)))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : tables + 14 ≤ 2 ^ 36) hsz0b) (le_trans (by decide : (tables + 16) + 14 ≤ 2 ^ 36) hsz0b)
    n0_6 hW0b hch0b
  have hLv0 : LvRun4 I 22 (first) sl1 (32774) (tables) ((tables + 16)) 0 7 (nc4 0) 256 0
      (domE 22 (by norm_num)) rs0 (initial.word ((commits h).take (initial.i + 1))) (candC 15 Tc1 o0.hi) := by
    have hchEq0 : (fun k => FDep4.ch 0 k + 0) = FDep4.ch 0 := funext fun _ => Nat.add_zero _
    have htr0 : semXIR I (first).tr sl1 =
        semXIR I (trIR 22 0 7 (buffer) (FDep4.ch 0) (tables) ((tables + 16))) s0b := by
      change semXIR I (.seq (glueIR 9 6 7 (columns1) (str4 1) (FDep4.hi 0) (columns) (str4 0))
        (.seq expand (trIR 22 0 7 (buffer) (FDep4.ch 0) (tables) ((tables + 16))))) sl1 = _
      rw [semXIR_seq, hs0a_eq, semXIR_seq, hs0b_eq]
    rw [hchEq0, ← htr0] at t0a t0b t0c t0d t0f
    refine lvRun4_post I 22 (first) sl1 s0a (by decide)
      (Out := fun x => (∀ k ≤ 7, x < buffer k ∨ buffer k + bsz 22 0 7 k ≤ x) ∧
        (x < tables ∨ tables + 14 ≤ x) ∧ (x < (tables + 16) ∨ (tables + 16) + 14 ≤ x))
      g4 (fun u i' x hx => g1 u i' x (lt_of_lt_of_le hx (by decide)))
      (fun _ _ h0 => absurd h0 (Nat.not_lt_zero _))
      t0a t0b t0c (t0d.trans eb2) (fun x hx ho => (t0f x hx (fun k _ hk => ho.1 k hk) ho.2.1 ho.2.2).trans (eb5 x hx (ho.1 0 (Nat.zero_le 7))))
      (fun x hx1 _ => ⟨fun k hk => Or.inr (le_trans (n0_4 k hk).2.2.2 hx1),
        Or.inr (le_trans (by decide : tables + 14 ≤ columns) hx1),
        Or.inr (le_trans (by decide : (tables + 16) + 14 ≤ columns) hx1)⟩) (by decide)
      (fun _ h0 => absurd h0 (Nat.not_lt_zero _))
      (fun k hk => lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (n0_4 k hk).2.1) (by norm_num))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) n0_9 (by decide) (by decide) (by decide) (Nat.zero_le _)
      (fun hL => groups0 _ (by rw [show (semXIR I (first).tr sl1).M.size = sl1.M.size from size_sem ..]; exact hszL1) t0b hL)
      n0_1 n0_2
  have hrep0 : RepT (initial.L.d) (candC 15 Tc1 o0.hi) (initial.L.cand o0.hi U1) :=
    rep_cand (ko := 14) (ℓ := 7) (h := 22) (κ' := 9) (ℓ' := 6) (h' := 20) (kq := 6) (t := 31) (c := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hRc1 o0.hi
  obtain ⟨U0, hU0, hA0, hW0, ⟨Tc0, hRc0, hCc0⟩, hI0, hO0, -⟩ :=
    mid_step4 I (first) sl1 initial (.fin lastStd)
      (mid4_par_facts).1 (mid4_par_facts).2.1 (mid4_par_facts).2.2
      rfl rfl rfl (fun w hw rs hi => hWH_E (by norm_num) w hw rs hi)
      (fun w hw rs o => den_wGlueE2Std_2L 14 7 22 9 6 20 6 31 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (wFolds WtE 7 rs w) (by rw [wFolds_fst]; exact hw.1) o)
      (fun _ => rfl) w σ (commits h) hw0 rs0 o0 hG0 htf0 U1 hU1 hA1' hW1'
      ⟨tables, (tables + 16), nc4 0, candC 15 Tc1 o0.hi, hrep0, hLv0⟩
  have hsl0Eq : sl0 = semXIR I (levelX4 22 (first)) sl1 := by
    simp only [sl0, descent, semXIR_seq, hsl1_eq]
  rw [hsl0Eq]
  have hword0 : initial.word ((commits h).take (initial.i + 1)) =
      word4K Trial.Ladder.lane 0 (0 + 7) 22 (commits h) := by
    funext u p
    simp only [initial, mid4KStd, word4K, List.getElem?_take, show 0 < 0 + 1 by decide, ↓reduceIte]
  rw [hword0] at hA0
  refine ⟨U0, hU0, hA0, hW0, hI0, hO0.trans (hO1.trans hOf), (size_sem ..).trans (by rw [← hsl1_eq, size_sem]), ?_⟩
  intro m hm r hr
  let u : Fin (0 + 7) → Bool := fun k ↦ m.testBit k
  have hu : bitsToNat u = m := bitsToNat_testBit (κ := 0 + 7) (by clear * - hm; norm_num; omega)
  have e1 : (fun k : Fin (0 + 7) ↦ (m * 32768 + r).testBit (15 + k)) = u := funext fun k ↦ by
    have hdiv : (m * 32768 + r) / 2 ^ 15 = m := by clear * - hr; omega
    rw [show 15 + (k : ℕ) = k + 15 by omega, ← Nat.testBit_div_two_pow, hdiv]
  have e2 : bitsToNat (fun k : Fin 15 ↦ (m * 32768 + r).testBit k) = r := by
    have hmod : (m * 32768 + r) % 2 ^ 15 = r := by clear * - hr; omega
    have : (fun k : Fin 15 ↦ (m * 32768 + r).testBit k) = fun k : Fin 15 ↦ r.testBit k := funext fun k ↦ by
      have hk : (k : ℕ) < 15 := k.isLt
      have htb := Nat.testBit_mod_two_pow (m * 32768 + r) 15 k
      simp only [decide_eq_true hk, Bool.true_and, hmod] at htb
      exact htb.symm
    rw [this]; exact bitsToNat_testBit (κ := 15) (by clear * - hr; omega)
  have hStrLe : 32768 ≤ initial.L.d + 1 := by decide
  have hc := hCc0 u 0 (by rw [hu]; clear * - hm; omega) r (lt_of_lt_of_le hr hStrLe)
  dsimp only [first] at hc
  rw [hu, Fin.val_zero, Nat.add_zero, coord0_E2] at hc
  rw [dec4_of_rep hRc0, e1, e2]
  have hbf : wK (rd (semXIR I (levelX4 22 (first)) sl1).M (columns + str4 0 * (2 * m) + r)) = (Tc0 u r).re := hc
  rw [← hbf, wK, BF64.toBitVec_ofBitVec]
end Packed674.ExtractChild76
end
section
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CombinedCert Lvm6.FD
open Packed674 Packed674.Machine Lvm.Nb Lvm6.Inner4Ary
open Packed674.ExtractChild76
open Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Asm Lvm6.V
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
variable {plan : Option Checked} {code : XIR} {projected : Extract}
  {vk c : Digest} {pi : Proof} {L : Log}
open Lvm6.Subfield32.Static
theorem stack_recovery (clean : ¬FullBad L) (goal : ExtractChild76.Goal vk pi L) :
    StackRecovery vk c pi L := by
  intro h read wire key sz ns det check off caps events
  obtain ⟨ev,hist,q,joint,w,σ,N,hw,hop,agree⟩ :=
    goal h read wire key sz ns det check off caps events
  refine ⟨q,joint,?_⟩
  intro hd s inv empty mem I
  rw [wire] at events sz
  obtain ⟨hf, cm⟩ := history_rows caps events hist
  have space : 2^36 ≤ s.M.size := (Nat.le_add_right XB.mem6B _).trans mem
  have hsz : ExtractChild76.logBase + L.length + L.length ≤ s.M.size := by
    have hlog : 5 * L.length ≤ (extractorInput c pi L).length := by
      have := length_logEntries L
      rw [tape_eq]; simp only [List.length_append, logWords, List.length_cons]; omega
    simp only [XB.mem6B, mpwX, ExtractChild76.logBase] at mem ⊢
    omega
  obtain ⟨rs0,o0,rs1,sc,g0,tf,g1,a1,c1,mi,mo,ms,r0,r1,ch0,hi,ch1,scalar⟩ :=
    load_opening (c := c) (w := w) (σ := σ) sz hd.2.1 hd.2.2
      (Lvm6.BipBridge.notStateHit_of_notFullBad clean) hf ⟨N,hop⟩ s inv empty hsz
  obtain ⟨U,deg,agreeU,weight,_,_,_,stored⟩ :=
    descent_sem (I := I) (rs0 := rs0) (o0 := o0) (rs1 := rs1) (sc := sc)
      cm hw g0 tf g1 a1 c1 _ mi mo (ms.symm ▸ space) r0 r1 ch0 hi ch1 scalar
  rw [agree U deg agreeU weight]
  exact stored
theorem child_sound (hs : isS pi = true) (hb : Cert.isB pi = false)
    (tag : Unified.tag pi = true)
    (ok : (Unified.verify Trial.Replay.replay76 vk c pi).runLog L = some true)
    (clean : ¬FullBad L) (goal : ExtractChild76.Goal vk pi L) :
    ∃ w, extract plan decoder code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w :=
  child_stack hs hb tag ok (stack_recovery clean goal)
end Trial.Entry.Public
end
section
set_option autoImplicit false
namespace Packed674.ExtractChild76
open Lvm6
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal
open Trial.Ladder (lane)
open Trial.Entry.Child76.Refine (weight MA_weight)
theorem lane_im (row : List K) (s : ℕ) : (lane row s).im = 0 := by
  unfold lane lane4KContig
  split_ifs <;> rfl
theorem lane_real (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (u : Fin 7 → Bool) (p : Fin (2 ^ 22)) :
    (word4K lane 0 7 22 cs u p).im = 0 := by
  unfold word4K
  cases cs[0]? with
  | none => rfl
  | some c => exact lane_im _ _
noncomputable def ballC4 (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) : Set Stack :=
  dec4 '' ↑(tupleList (domE 22 (by norm_num))
    (word4K lane 0 7 22 cs) (373500 - 7) (2 ^ 15 - 1 + 7))
noncomputable def ball4 (h : List Ev) : Set Stack :=
  ballC4 (commits h)
theorem ballC4_finite (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    (ballC4 cs).Finite :=
  Set.Finite.image _ (Finset.finite_toSet _)
theorem ballC4_card (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    (ballC4_finite cs).toFinset.card ≤ 708 := by
  rw [← Set.ncard_eq_toFinset_card _ (ballC4_finite cs)]
  unfold ballC4
  refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact (card_tupleList_le_jl _ _ _ _ (by decide)).trans (by decide)
theorem ball4_card (h : List Ev) :
    (ball4 h).Finite ∧ (ball4 h).ncard ≤ 708 := by
  refine ⟨ballC4_finite (commits h), ?_⟩
  rw [ball4, Set.ncard_eq_toFinset_card _ (ballC4_finite (commits h))]
  exact ballC4_card (commits h)
theorem ball4_append {h : List Ev} (hc : commits h ≠ []) (l : List Ev) :
    ball4 (h ++ l) = ball4 h := by
  have hw : word4K lane 0 7 22 (commits (h ++ l)) = word4K lane 0 7 22 (commits h) := by
    funext u p
    rw [commits_app]
    simp only [word4K]
    rw [List.getElem?_append_left (List.length_pos_of_ne_nil hc)]
  unfold ball4 ballC4
  rw [hw]
theorem lane_lifts4
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (U : Tup E2 (0 + 7))
    (hU : DegLE (2 ^ 15 - 1 + 7) U)
    (hag : 373500 - 7 ≤ (agree (domE 22 (by norm_num)) U (word4K lane 0 7 22 cs)).card)
    (u : Fin (0 + 7) → Bool) : U u ∈ Polynomial.lifts (algebraMap K E2) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro j
  refine coeff_mem_range_of_agree (U u) (hU u) (fun p : Fin (2 ^ 22) => K.ofBits p) (fun p q hpq => ?_)
    (agree (domE 22 (by norm_num)) U (word4K lane 0 7 22 cs)) (by norm_num at hag ⊢; omega)
    (fun x hx => ?_) j
  · exact (domE 22 (by norm_num)).injective (congrArg (algebraMap K E2) hpq)
  · rw [mem_agree] at hx
    have hux := hx u
    rw [show domE 22 (by norm_num) x = algebraMap K E2 (K.ofBits x) from rfl] at hux
    rw [hux, lane_real]
theorem algebraMap_re_lowMsgF4
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (U : Tup E2 (0 + 7))
    (hU : DegLE (2 ^ 15 - 1 + 7) U)
    (hag : 373500 - 7 ≤ (agree (domE 22 (by norm_num)) U (word4K lane 0 7 22 cs)).card)
    (u : Fin (0 + 7) → Bool) (c : Fin 15 → Bool) :
    algebraMap K E2 (lowMsgF 15 (U u) c).re = lowMsgF 15 (U u) c := by
  obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts _ |>.mp (lane_lifts4 cs U hU hag u)
  rw [← hQ, lowMsgF_map (by norm_num)]
  rfl
noncomputable def idx4 : (Fin (0 + 7) → Bool) × (Fin 15 → Bool) ≃ Fin (2 ^ 22) :=
  (Equiv.prodComm _ _).trans <| (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans <|
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).trans (bitsEquiv 22)
theorem testBit_idx4 (p : (Fin (0 + 7) → Bool) × (Fin 15 → Bool)) (i : Fin 22) :
    (idx4 p : ℕ).testBit i = Fin.append p.2 p.1 i := by
  rw [← bitsEquiv_symm_apply]
  simp only [idx4, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
  obtain ⟨u, c⟩ := p
  refine Fin.addCases (m := 15) (n := 7) (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.append_left]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_castAdd a)
  · simp only [Fin.append_right]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_natAdd b)
theorem boolPt_idx4 (p : (Fin (0 + 7) → Bool) × (Fin 15 → Bool)) :
    boolPt 22 (idx4 p) = bl p.2 ++ bl p.1 := by
  rw [Lvm6.Whir.boolPt_eq, bl, bl, ← List.ofFn_fin_append]
  congr 1; funext i
  rw [testBit_idx4]
  refine Fin.addCases (m := 15) (n := 7) (fun a => ?_) (fun b => ?_) i <;>
    simp [Fin.append_left, Fin.append_right]
theorem dec4_idx4 (U : Tup E2 (0 + 7)) (p : (Fin (0 + 7) → Bool) × (Fin 15 → Bool)) :
    dec4 U (idx4 p) = (lowMsgF 15 (U p.1) p.2).re := by
  have e1 : (fun i : Fin (0 + 7) => (idx4 p : ℕ).testBit (15 + i)) = p.1 := by
    funext i
    have := testBit_idx4 p (Fin.natAdd 15 i)
    rwa [Fin.val_natAdd, Fin.append_right] at this
  have e2 : (fun i : Fin 15 => (idx4 p : ℕ).testBit i) = p.2 := by
    funext i
    have := testBit_idx4 p (Fin.castAdd 7 i)
    rwa [Fin.val_castAdd, Fin.append_left] at this
  show (lowMsgF 15 (U fun i => (idx4 p : ℕ).testBit (15 + i)) fun i => (idx4 p : ℕ).testBit i).re = _
  rw [e1, e2]
theorem den_weight (cl : StackClaim6) (U : Tup E2 (0 + 7)) :
    WtE.den (weight cl) U = ∑ u : Fin (0 + 7) → Bool, ∑ c : Fin 15 → Bool,
      cl.1 ((bl u ++ bl c).drop 7 ++ (bl u ++ bl c).take 7) * lowMsgF 15 (U u) c := by
  show denE (m := 0 + 7) 15 (weight cl).2 U = _
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
  have hp : padN 22 (bl u ++ bl c) = bl u ++ bl c :=
    List.ext_getElem (by simp [padN, bl]) fun i h1 h2 => by
      simp only [padN, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ h2]
  simp only [weight, hp]
theorem hhold4
    (cl : StackClaim6) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (U : Tup E2 (0 + 7))
    (hU : DegLE (2 ^ 15 - 1 + 7) U)
    (hag : 373500 - 7 ≤ (agree (domE 22 (by norm_num)) U (word4K lane 0 7 22 cs)).card)
    (hW : WtE.den (weight cl) U = cl.2) : cl.Holds 22 (dec4 U) := by
  unfold StackClaim6.Holds
  rw [← hW, den_weight, ← idx4.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
  have hlen : (bl u).length = 7 := by simp [bl]
  rw [boolPt_idx4, dec4_idx4, algebraMap_re_lowMsgF4 cs U hU hag u c,
    List.drop_left' hlen, List.take_left' hlen]
end Packed674.ExtractChild76
end
