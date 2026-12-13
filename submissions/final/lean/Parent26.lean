import Register26
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6500000
namespace Wide.Priced
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32 Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
private theorem parentBody_arith {B n c q N h : ℕ} (hcn : c ≤ n) (hpq : q + 2 * c ≤ 2 * n)
    (h64 : B + 4096 + 11 * n < 2 ^ 64) (hB : 256 ≤ B) (hN : h + 2 ≤ N) (hNN : extra + 1536 * N ≤ 4096 + n) :
    (2 * c < 2 ^ 64) ∧
    (c ≤ 2 * c) ∧
    (c < 2 ^ 64) ∧
    (B + 4096 + 7 * n + 2 * c < 2 ^ 64) ∧
    (B + 4096 + 9 * n + 2 * c < 2 ^ 64) ∧
    (B + 4096 + 4 * n + q + c < 2 ^ 64) ∧
    (B + 4096 + 4 * n + q + c + c < 2 ^ 64) ∧
    (B + 4096 + 4 * n + q + 2 * c < 2 ^ 64) ∧
    (B + 4096 + 7 * n + c < 2 ^ 64) ∧
    (B + 4096 + 9 * n + c < 2 ^ 64) ∧
    (B + 4096 + 7 * n + 2 * c ≤ B + 4096 + 11 * n) ∧
    (B + 4096 + 9 * n + 2 * c ≤ B + 4096 + 11 * n) ∧
    (B + 4096 + 7 * n + c ≤ B + 4096 + 11 * n) ∧
    (B + 4096 + 9 * n + c ≤ B + 4096 + 11 * n) ∧
    (B + 4096 + 4 * n + q + 2 * c ≤ B + 4096 + 11 * n) ∧
    (B + 4096 + 7 * n + 2 * c ≤ B + 4096 + 9 * n) ∧
    (B + 4096 + 4 * n + q + c ≤ B + 4096 + 7 * n) ∧
    (B + 4096 + 4 * n + q + c + c ≤ B + 4096 + 7 * n) ∧
    (B + 4096 + 4 * n + q + 2 * c ≤ B + 4096 + 7 * n) ∧
    (B + 4096 + 4 * n + q + 2 * c ≤ B + 4096 + 9 * n) ∧
    (B + extra + 1536 * N < 2 ^ 64) ∧
    (B + extra + 1536 * N ≤ B + 4096 + 7 * n) ∧
    (B + extra + 1536 * N ≤ B + 4096 + 9 * n) ∧
    (h + 1 ≤ N) ∧
    (∀ i < c, q + i < 2 * n) ∧
    (∀ i < c, q + c + i < 2 * n) ∧
    (∀ y, (y < B + 4096 + 4 * n + q ∨ (B + 4096 + 4 * n + (q + 2 * c) ≤ y ∧ y < B + 4096 + 7 * n) ∨ B + 4096 + 11 * n ≤ y) → y < B + 4096 + 7 * n ∨ B + 4096 + 7 * n + 2 * c ≤ y) ∧
    (∀ y, (y < B + 4096 + 4 * n + q ∨ (B + 4096 + 4 * n + (q + 2 * c) ≤ y ∧ y < B + 4096 + 7 * n) ∨ B + 4096 + 11 * n ≤ y) → y < B + 4096 + 9 * n ∨ B + 4096 + 9 * n + 2 * c ≤ y) ∧
    (∀ y, (y < B + 4096 + 4 * n + q ∨ (B + 4096 + 4 * n + (q + 2 * c) ≤ y ∧ y < B + 4096 + 7 * n) ∨ B + 4096 + 11 * n ≤ y) → y < B + 4096 + 4 * n + q ∨ B + 4096 + 4 * n + q + 2 * c ≤ y) ∧
    (∀ y, (y < B + 4096 + 4 * n + q ∨ (B + 4096 + 4 * n + (q + 2 * c) ≤ y ∧ y < B + 4096 + 7 * n) ∨ B + 4096 + 11 * n ≤ y) → y < B + 4096 + 7 * n ∨ B + 4096 + 9 * n + 2 * c ≤ y) ∧
    (∀ v < N, ∀ b < 3, ∀ i < 512, B + extra + 1536 * v + b * 512 + i < B + 4096 + 7 * n) :=
  ⟨Nat.lt_of_le_of_lt (by clear h64; omega : 2 * c ≤ B + 4096 + 11 * n) h64,
   by clear h64; omega,
   Nat.lt_of_le_of_lt (by clear h64; omega : c ≤ B + 4096 + 11 * n) h64,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + 4096 + 7 * n + 2 * c ≤ B + 4096 + 11 * n) h64,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + 4096 + 9 * n + 2 * c ≤ B + 4096 + 11 * n) h64,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + 4096 + 4 * n + q + c ≤ B + 4096 + 11 * n) h64,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + 4096 + 4 * n + q + c + c ≤ B + 4096 + 11 * n) h64,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + 4096 + 4 * n + q + 2 * c ≤ B + 4096 + 11 * n) h64,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + 4096 + 7 * n + c ≤ B + 4096 + 11 * n) h64,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + 4096 + 9 * n + c ≤ B + 4096 + 11 * n) h64,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + extra + 1536 * N ≤ B + 4096 + 11 * n) h64,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   fun i hi => by clear h64; omega,
   fun i hi => by clear h64; omega,
   fun y hy => by clear h64; omega,
   fun y hy => by clear h64; omega,
   fun y hy => by clear h64; omega,
   fun y hy => by clear h64; omega,
   fun v hv b hb i hi => by
    clear h64
    omega⟩

theorem parentBody_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N ℓ B h p : ℕ}
    {Tf : ℕ → BF64} (hN : h + 2 ≤ N) (hN64 : N ≤ 27) (hRoom : extra + 1536 * N ≤ 4096 + 2^ℓ) (hh : h < ℓ) (hB : regs ≤ B)
    (hsz : fdEnd B ℓ ≤ s.M.size) (h64 : fdEnd B ℓ < 2 ^ 64)
    (hp : (p + 1) * 2 ^ (h + 2) ≤ 2 ^ (ℓ + 1))
    (hP : rd s.M zP = toWord (tA B ℓ + p * 2 ^ (h + 2)))
    (hW : ∀ v < N, ∀ b < 3, ∀ i < 512, rdK s.M (tbA B + extra + 1536 * v + b * 512 + i) = wAt point N v (i * 2^(9*b)))
    (hT : ∀ i < 2 ^ (ℓ + 1), rdK s.M (tA B ℓ + i) = Tf i) :
    (∀ i < 2 ^ (h + 2), rdK (semXIR I (parentBody N ℓ B h) s).M (tA B ℓ + p * 2 ^ (h + 2) + i) =
      Lvm6.Subfield32.FD.treeLevel N h Tf (p * 2 ^ (h + 2) + i)) ∧
    (∀ y, regs ≤ y → (y < tA B ℓ + p * 2 ^ (h + 2) ∨
        (tA B ℓ + (p + 1) * 2 ^ (h + 2) ≤ y ∧ y < xA B ℓ) ∨ fdEnd B ℓ ≤ y) →
      rd (semXIR I (parentBody N ℓ B h) s).M y = rd s.M y) ∧
    rd (semXIR I (parentBody N ℓ B h) s).M zP = toWord (tA B ℓ + (p + 1) * 2 ^ (h + 2)) ∧
    Lvm.X.Inv (semXIR I (parentBody N ℓ B h) s).M := by
  have hs := hM.1
  simp only [regs] at hs hB

  have hc2 : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by rw [pow_succ]; ring
  have hn2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have hcn : 2 ^ (h + 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hh
  have hpq : p * 2 ^ (h + 2) + 2 ^ (h + 2) ≤ 2 ^ (ℓ + 1) := by
    have := hp; rw [Nat.add_mul, one_mul] at this; exact this
  set c := 2 ^ (h + 1) with hcdef
  set q := p * 2 ^ (h + 2) with hqdef
  have hq1 : (p + 1) * 2 ^ (h + 2) = q + 2 * c := by rw [Nat.succ_mul, ← hqdef, hc2]
  simp only [fdEnd, tA, xA, wA, tbA] at hsz h64 hP hW hT ⊢
  rw [hq1]
  rw [hc2] at hpq ⊢
  rw [hn2] at hpq hT
  obtain ⟨hc64, hcc, pc64, pX64, pW64, pA64, pB64, pA264, pXc64, pWc64, pXE, pWE, pXcE, pWcE, pAE, pXW, pAX, pBX, pA2X, pA2W, pBNN, pBNNX, pBNNW, hN1, hqi, hqci, hyX, hyW, hyA, hyXW, htX⟩ :=
    parentBody_arith hcn hpq h64 hB hN hRoom
  have hR3 : ∀ {k1 k2 : ℕ}, regs ≤ B + k1 + k2 := Nat.le_add_right_of_le (Nat.le_add_right_of_le hB)
  have hR4 : ∀ {k1 k2 k3 : ℕ}, regs ≤ B + k1 + k2 + k3 := Nat.le_add_right_of_le hR3
  have hR5 : ∀ {k1 k2 k3 k4 : ℕ}, regs ≤ B + k1 + k2 + k3 + k4 := Nat.le_add_right_of_le hR4
  have hR6 : ∀ {k1 k2 k3 k4 k5 : ℕ}, regs ≤ B + k1 + k2 + k3 + k4 + k5 := Nat.le_add_right_of_le hR5
  have hRC : ∀ {v b i : ℕ}, regs ≤ B + extra + 1536*v + b*512 + i := by simp only [regs]; intros; omega
  have htW : ∀ v < N, ∀ b < 3, ∀ i < 512, B + extra + 1536 * v + b * 512 + i < B + 4096 + 9 * 2 ^ ℓ := fun v hv b hb i hi =>
    Nat.lt_of_lt_of_le (htX v hv b hb i hi) (Nat.le_trans (Nat.le_add_right _ _) pXW)
  have hz : ∀ (M : Mem) (y : ℕ), rd M y = 0 → rdK M y = 0 := fun M y h => by rw [rdK, h]; rfl
  -- 1. the registers
  rw [parentBody, semXIR_seq, show tbA B = B from rfl]
  set b0 : List Prim := [.op .or zA zP zP, .const zD (toWord c), .op .add zB zP zD,
    .const Lvm6.FD.zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)), .const zN2 (toWord c)]
  have hM0 := inv_sem I (P := .blk b0) (by simp +decide [b0, WF, Prim.dst, zA, zD, zB, Lvm6.FD.zC, zE, zN2]) hM
  have z0 := size_sem I (.blk b0) s
  have k0 : ∀ r, (256 ≤ r ∨ r = zP) → rd (semXIR I (.blk b0) s).M r = rd s.M r := fun r hr => by
    refine rdBlk_nw I _ s ?_
    intro p' hp'; simp only [b0, List.mem_cons, List.mem_nil_iff, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;>
      rcases hr with hr | rfl <;> simp only [zA, zD, zB, Lvm6.FD.zC, zE, zN2, zP] <;> first | decide | exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hr)
  have r0 : rd (semXIR I (.blk b0) s).M zA = toWord (B + 4096 + 4 * 2 ^ ℓ + q) ∧
      rd (semXIR I (.blk b0) s).M zB = toWord (B + 4096 + 4 * 2 ^ ℓ + q + c) ∧
      rd (semXIR I (.blk b0) s).M Lvm6.FD.zC = toWord (B + 4096 + 7 * 2 ^ ℓ) ∧
      rd (semXIR I (.blk b0) s).M zE = toWord (B + 4096 + 9 * 2 ^ ℓ) ∧
      rd (semXIR I (.blk b0) s).M zN2 = toWord c := by
    rw [semBlk]; simp only [b0, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne] <;> (try simp only [xA, wA])
    · rw [hP]; exact BitVec.or_self
    · rw [hP, add_toWord]
  generalize semXIR I (.blk b0) s = s0 at hM0 z0 k0 r0
  obtain ⟨a0, b0', c0, e0, n0⟩ := r0
  have hs0 := hM0.1; simp only [regs] at hs0
  have hE0 := hsz.trans_eq z0.symm
  -- 2. copy and pad
  rw [semXIR_seq]
  obtain ⟨y1, y2, y3, y4, y5, y6, hM1⟩ := copyLoop_sem I s0 hM0 (a := B + 4096 + 4 * 2 ^ ℓ + q)
    (b := B + 4096 + 4 * 2 ^ ℓ + q + c) (x := B + 4096 + 7 * 2 ^ ℓ) (w := B + 4096 + 9 * 2 ^ ℓ)
    (c := c) pc64 hR4 hR5 hR3 hR3 ⟨pX64, pW64, pA64, pB64⟩
    ⟨le_trans pXE hE0, le_trans pWE hE0⟩ pXW (Or.inl pAX) (Or.inl pBX) a0 b0' c0 e0 n0
  have z1 := size_sem I (.loopK zC2 zN2 (toWord c) (copyBody c)) s0
  generalize semXIR I (.loopK zC2 zN2 (toWord c) (copyBody c)) s0 = s1 at y1 y2 y3 y4 y5 y6 hM1 z1
  have hs1 := hM1.1; simp only [regs] at hs1
  have hE1 := hE0.trans_eq z1.symm
  -- the children, as `K` values
  have ch0 : ∀ i < c, rdK s1.M (B + 4096 + 7 * 2 ^ ℓ + i) = Tf (q + i) := fun i hi => by
    rw [rdK_eq (y1 i hi), rdK_eq (k0 _ (Or.inl hR5)), show B + 4096 + 4 * 2 ^ ℓ + q + i =
      B + 4096 + 4 * 2 ^ ℓ + (q + i) by ring, hT _ (hqi i hi)]
  have ch1 : ∀ i < c, rdK s1.M (B + 4096 + 9 * 2 ^ ℓ + i) = Tf (q + c + i) := fun i hi => by
    rw [rdK_eq (y3 i hi), rdK_eq (k0 _ (Or.inl hR6)), show B + 4096 + 4 * 2 ^ ℓ + q + c + i =
      B + 4096 + 4 * 2 ^ ℓ + (q + c + i) by ring, hT _ (hqci i hi)]
  -- 3–8. the extensions
  have tb1 : ∀ v < N, ∀ b < 3, ∀ i < 512, rdK s1.M (B + extra + 1536 * v + b * 512 + i) = wAt point N v (i * 2^(9*b)) := fun v hv b hb i hi => by
    rw [rdK_eq (y5 _ hRC (Or.inl (htX v hv b hb i hi))), rdK_eq (k0 _ (Or.inl hRC)),
      hW v hv b hb i hi]
  rw [semXIR_seq]
  have hA1 : rd (semXIR I (.blk [.const rA0 (toWord (xA B ℓ))]) s1).M rA0 = toWord (B + 4096 + 7 * 2 ^ ℓ) := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (Nat.lt_of_lt_of_le (m := 256) (by decide) hM1.1)]; rfl
  have hM2 := inv_sem I (P := .blk [.const rA0 (toWord (xA B ℓ))]) (by simp +decide [WF, Prim.dst, rA0]) hM1
  have k2 : ∀ r, r ≠ rA0 → rd (semXIR I (.blk [.const rA0 (toWord (xA B ℓ))]) s1).M r = rd s1.M r :=
    fun r hr => rdBlk_nw I _ _ (by simp [Prim.dst]; exact Ne.symm hr)
  have z2 := size_sem I (.blk [.const rA0 (toWord (xA B ℓ))]) s1
  generalize semXIR I (.blk [.const rA0 (toWord (xA B ℓ))]) s1 = s2 at hA1 hM2 k2 z2
  have hE2 := hE1.trans_eq z2.symm
  have hrA : ∀ y, 256 ≤ y → y ≠ rA0 := fun y hy => Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hy)
  rw [semXIR_seq]
  obtain ⟨x3, f3, hM3⟩ := bflyNIR_sem I s2 hM2 hN64 (A := B + 4096 + 7 * 2 ^ ℓ) (tb := B) (ℓ := h + 1)
    (Y := fun i => Tf (q + i)) hN1 hR3 pXc64 (le_trans pXcE hE2)
    (Nat.le_add_right_of_le hB) pBNN (Or.inl pBNNX) hA1
    (fun v hv b hb i hi => by rw [rdK_eq (k2 _ (hrA _ hRC)), tb1 v hv b hb i hi])
    (fun i hi => by rw [rdK_eq (k2 _ (hrA _ hR4)), ch0 i hi])
  have g3 := frame I (bflyNIR N (h + 1) B) s2 (wf_bflyNIR N _ _) hM2 zP (by decide)
    (bflyNIR_nw_hi N _ _ (by decide))
  have a3 := frame I (bflyNIR N (h + 1) B) s2 (wf_bflyNIR N _ _) hM2 rA0 (by decide)
    (bflyNIR_nw_rA0 N _ _)
  rw [hA1] at a3
  have z3 := size_sem I (bflyNIR N (h + 1) B) s2
  generalize semXIR I (bflyNIR N (h + 1) B) s2 = s3 at x3 f3 hM3 g3 z3 a3
  have hE3 := hE2.trans_eq z3.symm
  rw [semXIR_seq]
  obtain ⟨x4, f4, hM4⟩ := fwdNIR_sem I s3 hM3 hN64 (A := B + 4096 + 7 * 2 ^ ℓ) (tb := B) (ℓ := h + 2)
    (Y := fun i => if i < c then bflyRun point N 0 (h + 1) (fun i => Tf (q + i)) i else 0)
    hN hR3 (by rw [hc2]; exact pX64) (by rw [hc2]; exact le_trans pXE hE3)
    (Nat.le_add_right_of_le hB) pBNN (Or.inl pBNNX) a3
    (fun v hv b hb i hi => by
      rw [rdK_eq (f3 _ hRC (Or.inl (htX v hv b hb i hi))), rdK_eq (k2 _ (hrA _ hRC)),
        tb1 v hv b hb i hi])
    (fun i hi => by
      rw [hc2] at hi
      by_cases hic : i < c
      · rw [ite_eq_left hic, x3 i hic]
      · have hic' := Nat.le_of_not_lt hic
        rw [ite_eq_right hic, rdK_eq (f3 _ hR4 (Or.inr (Nat.add_le_add_left hic' _))),
          rdK_eq (k2 _ (hrA _ hR4)), show B + 4096 + 7 * 2 ^ ℓ + i =
            B + 4096 + 7 * 2 ^ ℓ + c + (i - c) by rw [Nat.add_assoc _ c (i - c), Nat.add_sub_cancel' hic'],
          hz _ _ (y2 _ (Nat.sub_lt_left_of_lt_add hic' (hi.trans_eq (Nat.two_mul c))))])
  have g4 := frame I (fwdNIR N (h + 2) B) s3 (wf_fwdNIR N _ _) hM3 zP (by decide)
    (fwdNIR_nw_hi N _ _ (by decide))
  have z4 := size_sem I (fwdNIR N (h + 2) B) s3
  generalize semXIR I (fwdNIR N (h + 2) B) s3 = s4 at x4 f4 hM4 g4 z4
  have hE4 := hE3.trans_eq z4.symm
  rw [hc2] at x4 f4
  -- the second child
  rw [semXIR_seq]
  have hA5 : rd (semXIR I (.blk [.const rA0 (toWord (wA B ℓ))]) s4).M rA0 = toWord (B + 4096 + 9 * 2 ^ ℓ) := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (Nat.lt_of_lt_of_le (m := 256) (by decide) hM4.1)]; rfl
  have hM5 := inv_sem I (P := .blk [.const rA0 (toWord (wA B ℓ))]) (by simp +decide [WF, Prim.dst, rA0]) hM4
  have k5 : ∀ r, r ≠ rA0 → rd (semXIR I (.blk [.const rA0 (toWord (wA B ℓ))]) s4).M r = rd s4.M r :=
    fun r hr => rdBlk_nw I _ _ (by simp [Prim.dst]; exact Ne.symm hr)
  have z5 := size_sem I (.blk [.const rA0 (toWord (wA B ℓ))]) s4
  generalize semXIR I (.blk [.const rA0 (toWord (wA B ℓ))]) s4 = s5 at hA5 hM5 k5 z5
  have hE5 := hE4.trans_eq z5.symm
  -- the heap after the first child's extension, outside the `X` row
  have back5 : ∀ y, 256 ≤ y → (y < B + 4096 + 7 * 2 ^ ℓ ∨ B + 4096 + 7 * 2 ^ ℓ + 2 * c ≤ y) →
      rd s5.M y = rd s1.M y := fun y hy hy2 => by
    rw [k5 _ (hrA _ hy), f4 _ hy hy2, f3 _ hy
      (hy2.imp_right (le_trans (Nat.add_le_add_left hcc _))), k2 _ (hrA _ hy)]
  have tb5 : ∀ v < N, ∀ b < 3, ∀ i < 512, rdK s5.M (B + extra + 1536 * v + b * 512 + i) = wAt point N v (i * 2^(9*b)) := fun v hv b hb i hi => by
    rw [rdK_eq (back5 _ hRC (Or.inl (htX v hv b hb i hi))), tb1 v hv b hb i hi]
  rw [semXIR_seq]
  obtain ⟨x6, f6, hM6⟩ := bflyNIR_sem I s5 hM5 hN64 (A := B + 4096 + 9 * 2 ^ ℓ) (tb := B) (ℓ := h + 1)
    (Y := fun i => Tf (q + c + i)) hN1 hR3 pWc64 (le_trans pWcE hE5)
    (Nat.le_add_right_of_le hB) pBNN (Or.inl pBNNW) hA5 tb5
    (fun i hi => by rw [rdK_eq (back5 _ hR4 (Or.inr (le_trans pXW (Nat.le_add_right _ _)))), ch1 i hi])
  have g6 := frame I (bflyNIR N (h + 1) B) s5 (wf_bflyNIR N _ _) hM5 zP (by decide)
    (bflyNIR_nw_hi N _ _ (by decide))
  have a6 := frame I (bflyNIR N (h + 1) B) s5 (wf_bflyNIR N _ _) hM5 rA0 (by decide)
    (bflyNIR_nw_rA0 N _ _)
  rw [hA5] at a6
  have z6 := size_sem I (bflyNIR N (h + 1) B) s5
  generalize semXIR I (bflyNIR N (h + 1) B) s5 = s6 at x6 f6 hM6 g6 z6 a6
  have hE6 := hE5.trans_eq z6.symm
  rw [semXIR_seq]
  obtain ⟨x7, f7, hM7⟩ := fwdNIR_sem I s6 hM6 hN64 (A := B + 4096 + 9 * 2 ^ ℓ) (tb := B) (ℓ := h + 2)
    (Y := fun i => if i < c then bflyRun point N 0 (h + 1) (fun i => Tf (q + c + i)) i else 0)
    hN hR3 (by rw [hc2]; exact pW64) (by rw [hc2]; exact le_trans pWE hE6)
    (Nat.le_add_right_of_le hB) pBNN (Or.inl pBNNW) a6
    (fun v hv b hb i hi => by
      rw [rdK_eq (f6 _ hRC (Or.inl (htW v hv b hb i hi))), tb5 v hv b hb i hi])
    (fun i hi => by
      rw [hc2] at hi
      by_cases hic : i < c
      · rw [ite_eq_left hic, x6 i hic]
      · have hic' := Nat.le_of_not_lt hic
        rw [ite_eq_right hic, rdK_eq (f6 _ hR4 (Or.inr (Nat.add_le_add_left hic' _))),
          rdK_eq (back5 _ hR4 (Or.inr (le_trans pXW (Nat.le_add_right _ _)))),
          show B + 4096 + 9 * 2 ^ ℓ + i =
            B + 4096 + 9 * 2 ^ ℓ + c + (i - c) by rw [Nat.add_assoc _ c (i - c), Nat.add_sub_cancel' hic'],
          hz _ _ (y4 _ (Nat.sub_lt_left_of_lt_add hic' (hi.trans_eq (Nat.two_mul c))))])
  have g7 := frame I (fwdNIR N (h + 2) B) s6 (wf_fwdNIR N _ _) hM6 zP (by decide)
    (fwdNIR_nw_hi N _ _ (by decide))
  have z7 := size_sem I (fwdNIR N (h + 2) B) s6
  generalize semXIR I (fwdNIR N (h + 2) B) s6 = s7 at x7 f7 hM7 g7 z7
  have hE7 := hE6.trans_eq z7.symm
  rw [hc2] at x7 f7
  -- the `X` row is untouched by the second child's extension
  have xrow : ∀ i < 2 * c, rdK s7.M (B + 4096 + 7 * 2 ^ ℓ + i) = rdK s4.M (B + 4096 + 7 * 2 ^ ℓ + i) :=
    fun i hi => rdK_eq (by
      have hiW := Or.inl (b := B + 4096 + 9 * 2 ^ ℓ + 2 * c ≤ B + 4096 + 7 * 2 ^ ℓ + i)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) pXW)
      rw [f7 _ hR4 hiW, f6 _ hR4 (hiW.imp_right (le_trans (Nat.add_le_add_left hcc _))),
        k5 _ (hrA _ hR4)])
  have zP7 : rd s7.M zP = toWord (B + 4096 + 4 * 2 ^ ℓ + q) := by
    rw [g7, g6, k5 _ (by decide), g4, g3, k2 _ (by decide), y6, k0 _ (Or.inr rfl), hP]
  -- 9–10. the product
  rw [semXIR_seq]
  set b9 : List Prim := [.op .or zA zP zP, .const Lvm6.FD.zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)),
    .const zN2 (toWord (2 ^ (h + 2)))]
  have hM8 := inv_sem I (P := .blk b9) (by simp +decide [b9, WF, Prim.dst, zA, Lvm6.FD.zC, zE, zN2]) hM7
  have z8 := size_sem I (.blk b9) s7
  have hs7 := hM7.1; simp only [regs] at hs7
  have k8 : ∀ r, (256 ≤ r ∨ r = zP) → rd (semXIR I (.blk b9) s7).M r = rd s7.M r := fun r hr => by
    refine rdBlk_nw I _ _ ?_
    intro p' hp'; simp only [b9, List.mem_cons, List.mem_nil_iff, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;>
      rcases hr with hr | rfl <;> simp only [zA, Lvm6.FD.zC, zE, zN2, zP] <;> first | decide | exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hr)
  have r8 : rd (semXIR I (.blk b9) s7).M zA = toWord (B + 4096 + 4 * 2 ^ ℓ + q) ∧
      rd (semXIR I (.blk b9) s7).M Lvm6.FD.zC = toWord (B + 4096 + 7 * 2 ^ ℓ) ∧
      rd (semXIR I (.blk b9) s7).M zE = toWord (B + 4096 + 9 * 2 ^ ℓ) ∧
      rd (semXIR I (.blk b9) s7).M zN2 = toWord (2 * c) := by
    rw [semBlk]; simp only [b9, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne] <;> (try simp only [xA, wA])
    · rw [zP7]; exact BitVec.or_self
    · rw [hc2]
  generalize semXIR I (.blk b9) s7 = s8 at hM8 z8 k8 r8
  have hE8 := hE7.trans_eq z8.symm
  obtain ⟨a8, c8, e8, n8⟩ := r8
  rw [semXIR_seq, show (2 : ℕ) ^ (h + 2) = 2 * c from hc2]
  obtain ⟨p9, f9, g9, hM9⟩ := prodLoop_sem I s8 hM8 (p0 := B + 4096 + 4 * 2 ^ ℓ + q)
    (x := B + 4096 + 7 * 2 ^ ℓ) (w := B + 4096 + 9 * 2 ^ ℓ) (c := 2 * c) hc64
    hR4 hR3 hR3
    ⟨pA264, pX64, pW64⟩ (le_trans pAE hE8) (Or.inl pA2X) (Or.inl pA2W) a8 c8 e8 n8
  have z9 := size_sem I (.loopK zC2 zN2 (toWord (2 * c)) prodBody) s8
  generalize semXIR I (.loopK zC2 zN2 (toWord (2 * c)) prodBody) s8 = s9 at p9 f9 g9 hM9 z9
  -- 11. the next parent
  set b10 : List Prim := [.const zD (toWord (2 * c)), .op .add zP zP zD]
  have hM10 := inv_sem I (P := .blk b10) (by simp +decide [b10, WF, Prim.dst, zD, zP]) hM9
  have k10 : ∀ r, 256 ≤ r → rd (semXIR I (.blk b10) s9).M r = rd s9.M r := fun r hr => by
    refine rdBlk_nw I _ _ ?_
    intro p' hp'; simp only [b10, List.mem_cons, List.mem_nil_iff, or_false] at hp'
    rcases hp' with rfl | rfl <;> simp only [Prim.dst, zD, zP] <;> first | decide | exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hr)
  have hs9 := hM9.1; simp only [regs] at hs9
  refine ⟨fun i hi => ?_, fun y hy hy2 => ?_, ?_, hM10⟩
  · rw [rdK_eq (k10 _ hR5), p9 i hi, rdK_eq (k8 _ (Or.inl hR4)),
      rdK_eq (k8 _ (Or.inl hR4)), xrow i hi, x4 i hi, x7 i hi]
    have hdiv : (q + i) / 2 ^ (h + 2) = p := by
      rw [hc2, hqdef, hc2, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hi, Nat.zero_add]
    have hmod : (q + i) % 2 ^ (h + 2) = i := by
      rw [hc2, hqdef, hc2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    simp only [Lvm6.Subfield32.FD.treeLevel, hdiv, hmod, Lvm6.Subfield32.FD.ext, ← hqdef, ← hcdef]
  · simp only [regs] at hy
    have hy4 := hyW y hy2
    rw [k10 _ hy, f9 _ hy (hyA y hy2), k8 _ (Or.inl hy),
      f7 _ hy hy4, f6 _ hy (hy4.imp_right (le_trans (Nat.add_le_add_left hcc _))),
      back5 _ hy (hyX y hy2), y5 _ hy (hyXW y hy2), k0 _ (Or.inl hy)]
  · rw [semBlk]; simp only [b10, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne]
    rw [g9, k8 _ (Or.inr rfl), zP7, add_toWord]
    exact congrArg toWord (by ring)
end Wide.Priced
