import Machine26
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
namespace Wide.Priced
open RecursionFast Finset Lvm.Nb Lvm.X
attribute [local irreducible] entryK storeM

theorem alpha_eq (I : Array Word) (s : St) (N : ℕ) (hM : Inv s.M) {base ta : ℕ}
    (hb : base < 2^64) (hta : regs ≤ ta) (ht : ta + 1536 < 2^64)
    (hBs : rd s.M rBs = toWord base) (hTr : rd s.M rTr = toWord ta) :
    rdK (semXIR I (fastAlpha N) s).M fAl =
      ∑ j ∈ range 3, rdK s.M (ta + j * 512 + base / 512 ^ j % 512) := by
  have hs := hM.1
  simp only [regs] at hs
  let ini : XIR := .blk [.const fAl 0, .const uT2 512, .const uI 9, .const rN2 3, .op .or rTa rTr rTr]
  have w0 : WF ini := by simp +decide [ini, WF, Prim.dst, fAl, uT2, uI, rN2, rTa]
  have hM0 := inv_sem I w0 hM
  have hH0 := hframe I ini s (by simp +decide [ini, Lo, regs, Prim.dst, fAl, uT2, uI, rN2, rTa])
  have r0 : rdK (semXIR I ini s).M fAl = 0 ∧ rd (semXIR I ini s).M uI = toWord 9 ∧
      rd (semXIR I ini s).M uT2 = toWord 512 ∧ rd (semXIR I ini s).M rTa = toWord ta ∧
      rd (semXIR I ini s).M rBs = toWord base ∧ rd (semXIR I ini s).M rN2 = 3 := by
    simp only [ini, semXIR, runPrims, List.foldl, Prim.run, rdK]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | (simp only [size_set, fAl, uT2, uI, rN2, rTa]; clear * - hs; omega)) only
        [rd_set_self, rd_set_ne] <;> first | rfl | exact hBs | rw [hTr, or_self_eval]
  change rdK (semXIR I (.seq ini (.loopK rC2 rN2 3 lookup9)) s).M fAl = _
  rw [semXIR_seq]
  generalize semXIR I ini s = s0 at hM0 hH0 r0
  obtain ⟨z0, i0, t0, a0, b0, n0⟩ := r0
  rw [loopK_eq I lookup9 s0 hM0 (by decide) (by decide) (by decide) n0,
    show (3 : Word).toNat = 3 by decide]
  have hE : ∀ i, i ≠ rC2 → i ≠ cTmp → rd (entryK rC2 rN2 3 s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c := rC2) (n := rN2) (K := 3) hM0 (by decide)
  let P : ℕ → St → Prop := fun j x => Inv x.M ∧ rd x.M uI = toWord 9 ∧ rd x.M uT2 = toWord 512 ∧
    rd x.M rTa = toWord (ta + j * 512) ∧ rd x.M rBs = toWord (base / 512 ^ j) ∧
    (∀ k, regs ≤ k → rd x.M k = rd s.M k) ∧
    rdK x.M fAl = ∑ i ∈ range j, rdK s.M (ta + i * 512 + base / 512 ^ i % 512)
  have step : ∀ j x, j < 3 → P j x → P (j + 1) (decS rC2 (semXIR I lookup9 x)) := by
    rintro j x hj ⟨q1,q2,q3,q4,q5,q6,q7⟩
    obtain ⟨e1,e2,e3⟩ := lookup_step I x q1 ((Nat.div_le_self _ _).trans_lt hb)
      (by omega) (by omega) q5 q4 q2 q3
    refine ⟨inv_decS (inv_sem I lookupWF q1) (by decide), ?_, ?_, ?_, ?_, fun k hk => ?_, ?_⟩
    · rw [rd_decS (by decide), frame I _ x lookupWF q1 _ (by decide) (by
        simp +decide [lookup9, Writes, Prim.dst, rBit, rBs, rTa, fAl, fG, uI]), q2]
    · rw [rd_decS (by decide), frame I _ x lookupWF q1 _ (by decide) (by
        simp +decide [lookup9, Writes, Prim.dst, rBit, rBs, rTa, fAl, fG, uT2]), q3]
    · rw [rd_decS (by decide), e3, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    · rw [rd_decS (by decide), e2, Nat.div_div_eq_div_mul, pow_succ]
    · rw [rd_decS (by simp only [rC2, regs] at *; clear * - hk; omega), hframeK I _ x lookupLow k hk, q6 k hk]
    · rw [rdK_decS _ (by decide), e1, q7, sum_range_succ, rdK_eq (q6 _ (by omega))]
  have hP0 : P 0 ⟨entryK rC2 rN2 3 s0.M, s0.o⟩ := by
    refine ⟨hME, ?_, ?_, ?_, ?_, fun k hk => ?_, ?_⟩
    · exact (hE _ (by decide) (by decide)).trans i0
    · exact (hE _ (by decide) (by decide)).trans t0
    · simpa using (hE _ (by decide) (by decide)).trans a0
    · simpa using (hE _ (by decide) (by decide)).trans b0
    · exact (hE _ (by simp only [rC2, regs] at *; clear * - hk; omega)
        (by simp only [cTmp, regs] at *; clear * - hk; omega)).trans (hH0 _ hk)
    · dsimp only
      rw [rdK_eq (hE _ (by decide) (by decide)), z0]; rfl
  exact (iterL_ind (f := semXIR I lookup9) (c := rC2) (m := 3) P step 3 0 _ (by decide) hP0).2.2.2.2.2.2

theorem fastAlpha_wAt (I : Array Word) (s : St) (N v : ℕ) (pt : ℕ → BF64)
    (hM : Inv s.M) {base ta : ℕ} (hn : N ≤ 27)
    (hb : base < 2^64) (hta : regs ≤ ta) (ht : ta + 1536 < 2^64)
    (hBs : rd s.M rBs = toWord base) (hTr : rd s.M rTr = toWord ta)
    (hT : ∀ j < 3, ∀ i < 512, rdK s.M (ta + j * 512 + i) = wAt pt N v (i * 2^(9*j))) :
    rdK (semXIR I (fastAlpha N) s).M fAl = wAt pt N v base := by
  rw [alpha_eq I s N hM hb hta ht hBs hTr, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  rw [hT 0 (by decide) _ (Nat.mod_lt _ (by decide)), hT 1 (by decide) _ (Nat.mod_lt _ (by decide)),
    hT 2 (by decide) _ (Nat.mod_lt _ (by decide))]
  exact Wide.Lookup.exact_lookup pt N v base hn

end Wide.Priced
