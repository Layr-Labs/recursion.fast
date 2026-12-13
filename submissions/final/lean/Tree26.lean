import Subfield32FDLam
import Parent26
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6500000
namespace Wide.Priced
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32 Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
theorem tLevelIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N ℓ B h : ℕ}
    {Tf : ℕ → BF64} (hN : h + 2 ≤ N) (hN64 : N ≤ 27) (hRoom : extra + 1536 * N ≤ 4096 + 2^ℓ) (hh : h < ℓ) (hB : regs ≤ B)
    (hsz : fdEnd B ℓ ≤ s.M.size) (h64 : fdEnd B ℓ < 2 ^ 64)
    (hW : ∀ v < N, ∀ b < 3, ∀ i < 512, rdK s.M (tbA B + extra + 1536 * v + b * 512 + i) = wAt point N v (i * 2^(9*b)))
    (hT : ∀ i < 2 ^ (ℓ + 1), rdK s.M (tA B ℓ + i) = Tf i) :
    (∀ i < 2 ^ (ℓ + 1), rdK (semXIR I (tLevelIR N ℓ B h) s).M (tA B ℓ + i) = Lvm6.Subfield32.FD.treeLevel N h Tf i) ∧
    (∀ y, regs ≤ y → (y < tA B ℓ ∨ (tA B ℓ + 2 ^ (ℓ + 1) ≤ y ∧ y < xA B ℓ) ∨ fdEnd B ℓ ≤ y) →
      rd (semXIR I (tLevelIR N ℓ B h) s).M y = rd s.M y) ∧
    Lvm.X.Inv (semXIR I (tLevelIR N ℓ B h) s).M := by
  have hs := hM.1
  simp only [regs] at hs hB
  have hNN := NN_le (show N ≤ 64 by omega)
  have hPP : 2 ^ (ℓ - h - 1) * 2 ^ (h + 2) = 2 ^ (ℓ + 1) := by
    rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hn2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  simp only [fdEnd, tA, xA, tbA] at hsz h64 hW hT ⊢
  rw [tLevelIR, semXIR_seq]
  set b0 : List Prim := [.const zP (toWord (tA B ℓ)), .const zN1 (toWord (2 ^ (ℓ - h - 1)))]
  have hM0 := inv_sem I (P := .blk b0) (by simp +decide [b0, WF, Prim.dst, zP, zN1]) hM
  have z0 := size_sem I (.blk b0) s
  have k0 : ∀ r, 256 ≤ r → rd (semXIR I (.blk b0) s).M r = rd s.M r := fun r hr => by
    refine rdBlk_nw I _ s ?_
    intro p' hp'; simp only [b0, List.mem_cons, List.mem_nil_iff, or_false] at hp'
    rcases hp' with rfl | rfl <;> simp only [Prim.dst, zP, zN1] <;> first | decide | exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hr)
  have hPlt : 2 ^ (ℓ - h - 1) < 2 ^ 64 := by
    have : 2 ^ (ℓ - h - 1) ≤ 2 ^ (ℓ - h - 1) * 2 ^ (h + 2) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have r0 : rd (semXIR I (.blk b0) s).M zP = toWord (B + 4096 + 4 * 2 ^ ℓ + 0 * 2 ^ (h + 2)) ∧
      rd (semXIR I (.blk b0) s).M zN1 = toWord (2 ^ (ℓ - h - 1)) := by
    rw [semBlk]; simp only [b0, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_⟩ <;>
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne]
    simp [tA]
  generalize semXIR I (.blk b0) s = s0 at hM0 z0 k0 r0
  obtain ⟨p0, n0⟩ := r0
  let Tp : ℕ → ℕ → BF64 := fun p i => if i < p * 2 ^ (h + 2) then Lvm6.Subfield32.FD.treeLevel N h Tf i else Tf i
  let R : ℕ → Mem → Prop := fun p M =>
    rd M zP = toWord (B + 4096 + 4 * 2 ^ ℓ + p * 2 ^ (h + 2)) ∧
    (∀ i < 2 ^ (ℓ + 1), rdK M (B + 4096 + 4 * 2 ^ ℓ + i) = Tp p i) ∧
    (∀ y, 256 ≤ y → (y < B + 4096 + 4 * 2 ^ ℓ ∨ (B + 4096 + 4 * 2 ^ ℓ + 2 ^ (ℓ + 1) ≤ y ∧
      y < B + 4096 + 7 * 2 ^ ℓ) ∨ B + 4096 + 11 * 2 ^ ℓ ≤ y) → rd M y = rd s.M y)
  have hR : ∀ j (M M' : Mem), (∀ i, i ≠ zC1 → i ≠ cTmp → rd M' i = rd M i) → R j M → R j M' := by
    rintro j M M' hMM ⟨r1, r2, r3⟩
    have hy : ∀ y, 256 ≤ y → y ≠ zC1 ∧ y ≠ cTmp := fun y hy => by simp only [zC1, cTmp]; (clear h64 hPlt; omega)
    refine ⟨by rw [hMM _ (by decide) (by decide), r1], fun i hi => ?_, fun y hy' hy2 => ?_⟩
    · rw [← r2 i hi]; have hv : 256 ≤ B + 4096 + 4 * 2 ^ ℓ + i :=
        Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right_of_le hB))
      exact rdK_eq (hMM _ (hy _ hv).1 (hy _ hv).2)
    · rw [hMM _ (hy _ hy').1 (hy _ hy').2, r3 y hy' hy2]
  have h0 : R 0 s0.M := ⟨p0, fun i hi => by
      simp only [Tp, Nat.zero_mul, Nat.not_lt_zero, if_false]
      rw [← hT i hi]; exact rdK_eq (k0 _ (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right_of_le hB)))), fun y hy _ => k0 y hy⟩
  have hb : ∀ p (s' : St), p < 2 ^ (ℓ - h - 1) → Lvm.X.Inv s'.M → s'.M.size = s0.M.size → R p s'.M →
      Lvm.X.Inv (semXIR I (parentBody N ℓ B h) s').M ∧ R (p + 1) (semXIR I (parentBody N ℓ B h) s').M := by
    rintro p s' hp i1 i2 ⟨r1, r2, r3⟩
    have hp' : (p + 1) * 2 ^ (h + 2) ≤ 2 ^ (ℓ + 1) := by
      rw [← hPP]; exact Nat.mul_le_mul_right _ hp
    have hq : p * 2 ^ (h + 2) + 2 ^ (h + 2) ≤ 2 ^ (ℓ + 1) := by
      have := hp'; rw [Nat.add_mul, one_mul] at this; exact this
    obtain ⟨q1, q2, q3, q4⟩ := parentBody_sem I s' i1 (N := N) (ℓ := ℓ) (B := B) (h := h) (p := p)
      (Tf := Tp p) hN hN64 hRoom hh (by simp only [regs]; (clear h64 hPlt; omega))
      (by simp only [fdEnd]; (clear h64 hPlt; omega)) (by simp only [fdEnd]; omega) hp' (by simpa [tA] using r1)
      (fun v hv b hb i hi => by
        rw [tbA, ← hW v hv b hb i hi]; exact rdK_eq (r3 _ (by omega) (by (clear h64 hPlt; omega))))
      (fun i hi => by simpa [tA] using r2 i hi)
    simp only [tA, xA, fdEnd] at q1 q2 q3
    refine ⟨q4, by simpa using q3, fun i hi => ?_, fun y hy hy2 => ?_⟩
    · simp only [Tp]
      by_cases g1 : i < p * 2 ^ (h + 2)
      · rw [ite_eq_left (Nat.lt_of_lt_of_le g1 (Nat.mul_le_mul_right _ (Nat.le_succ p))),
          rdK_eq (q2 _ (by simp only [regs]; (clear h64 hPlt; omega)) (Or.inl (by (clear h64 hPlt; omega)))), r2 i hi]
        simp only [Tp, ite_eq_left g1]
      by_cases g2 : i < (p + 1) * 2 ^ (h + 2)
      · rw [ite_eq_left g2]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 g1)
        have hj : j < 2 ^ (h + 2) := by rw [Nat.add_mul, one_mul] at g2; (clear h64 hPlt; omega)
        rw [← Nat.add_assoc, q1 j hj]
        refine Lvm6.Subfield32.FD.treeLevel_congr N h p (fun j' hj' => ?_) hj
        simp only [Tp, ite_eq_right (show ¬ (p * 2 ^ (h + 2) + j' < p * 2 ^ (h + 2)) by (clear h64 hPlt; omega))]
      · rw [ite_eq_right g2, rdK_eq (q2 _ (by simp only [regs]; (clear h64 hPlt; omega)) (Or.inr (Or.inl ⟨by (clear h64 hPlt; omega), by (clear h64 hPlt; omega)⟩))),
          r2 i hi]
        simp only [Tp, ite_eq_right g1]
    · rw [q2 y (by simp only [regs]; (clear h64 hPlt; omega)) (by
        rcases hy2 with h1 | ⟨h1, h2⟩ | h1
        · left; (clear h64 hPlt; omega)
        · right; left; constructor <;> (clear h64 hPlt; omega)
        · right; right; (clear h64 hPlt; omega)), r3 y hy hy2]
  have hfin := loopK_gen I (parentBody N ℓ B h) s0 hM0 (by decide) (by decide) (by decide) n0 hPlt R hR h0
    (fun j s' hj i1 i2 i3 => hb j s' hj i1 i2 i3)
  obtain ⟨⟨_, f2, f3⟩, f4, _⟩ := hfin
  refine ⟨fun i hi => ?_, fun y hy hy2 => ?_, f4⟩
  · rw [f2 i hi]; simp only [Tp, hPP, ite_eq_left hi]
  · simp only [regs] at hy
    exact f3 y hy hy2

theorem treeIR_sem (I : Array Word) {N ℓ B : ℕ} {S : List ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 27) (hRoom : extra + 1536 * N ≤ 4096 + 2^ℓ)
    (hB : regs ≤ B) : ∀ h ≤ ℓ, ∀ (s : St), Lvm.X.Inv s.M → fdEnd B ℓ ≤ s.M.size → fdEnd B ℓ < 2 ^ 64 →
    (∀ v < N, ∀ b < 3, ∀ i < 512, rdK s.M (tbA B + extra + 1536 * v + b * 512 + i) = wAt point N v (i * 2^(9*b))) →
    (∀ i < 2 ^ (ℓ + 1), rdK s.M (tA B ℓ + i) = Lvm6.Subfield32.FD.lam N S 0 i) →
    (∀ i < 2 ^ (ℓ + 1), rdK (semXIR I (treeIR N ℓ B h) s).M (tA B ℓ + i) = Lvm6.Subfield32.FD.lam N S h i) ∧
    (∀ y, regs ≤ y → (y < tA B ℓ ∨ (tA B ℓ + 2 ^ (ℓ + 1) ≤ y ∧ y < xA B ℓ) ∨ fdEnd B ℓ ≤ y) →
      rd (semXIR I (treeIR N ℓ B h) s).M y = rd s.M y) ∧
    Lvm.X.Inv (semXIR I (treeIR N ℓ B h) s).M ∧ (semXIR I (treeIR N ℓ B h) s).M.size = s.M.size
  | 0, _, s, hM, _, _, _, hT => ⟨hT, fun _ _ _ => rfl, hM, rfl⟩
  | h + 1, hh, s, hM, hsz, h64, hW, hT => by
    obtain ⟨t1, t2, t3, t4⟩ := treeIR_sem I hN hN64 hRoom hB h (by omega) s hM hsz h64 hW hT
    rw [treeIR, semXIR_seq]
    have hNN := NN_le (show N ≤ 64 by omega)
    simp only [regs] at hB
    obtain ⟨u1, u2, u3⟩ := tLevelIR_sem I (semXIR I (treeIR N ℓ B h) s) t3 (N := N) (ℓ := ℓ) (B := B)
      (h := h) (Tf := Lvm6.Subfield32.FD.lam N S h) (by omega) hN64 hRoom (by omega) (by simp only [regs]; omega)
      (by rw [t4]; exact hsz) h64
      (fun v hv b hb i hi => by
        rw [← hW v hv b hb i hi]
        exact rdK_eq (t2 _ (by simp only [regs, tbA]; omega) (Or.inl (by simp only [tbA, tA]; omega))))
      t1
    exact ⟨u1, fun y hy hy2 => (u2 y hy hy2).trans (t2 y hy hy2), u3, by rw [size_sem, t4]⟩

theorem hasOutF_treeIR (N ℓ B : ℕ) : ∀ h, hasOutF (treeIR N ℓ B h) = false
  | 0 => rfl
  | h + 1 => by
    simp [treeIR, hasOutF, hasOutF_treeIR N ℓ B h, tLevelIR, parentBody, copyBody, prodBody, mulK,
      bflyNIR, lvlNStep, levelNIR, pairNBody, fastAlpha, lookup9, arithIR, addK, fwdNIR, fStepN,
      flevelNIR, fpairNBody, farithIR]

end Wide.Priced
