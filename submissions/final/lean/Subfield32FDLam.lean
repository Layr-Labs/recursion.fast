import Subfield32FDLeaves
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.FD
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
theorem basis_hasOutF (d : Nat) : ∀ gs, hasOutF (basisCode d gs) = false
  | [] => rfl
  | g::gs => by simp [basisCode, hasOutF, basis_hasOutF d gs]
theorem basis_hasOutL (d : Nat) : ∀ gs, hasOutL (basisCode d gs) = false
  | [] => rfl
  | g::gs => by simp [basisCode, hasOutL, basis_hasOutL d gs]
private theorem parentBody_arith {B n c q N h : ℕ} (hcn : c ≤ n) (hpq : q + 2 * c ≤ 2 * n)
    (h64 : B + 4096 + 11 * n < 2 ^ 64) (hB : 256 ≤ B) (hN : h + 2 ≤ N) (hNN : N * N ≤ 4096) :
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
    (B + N * N < 2 ^ 64) ∧
    (B + N * N ≤ B + 4096 + 7 * n) ∧
    (B + N * N ≤ B + 4096 + 9 * n) ∧
    (h + 1 ≤ N) ∧
    (∀ i < c, q + i < 2 * n) ∧
    (∀ i < c, q + c + i < 2 * n) ∧
    (∀ y, (y < B + 4096 + 4 * n + q ∨ (B + 4096 + 4 * n + (q + 2 * c) ≤ y ∧ y < B + 4096 + 7 * n) ∨ B + 4096 + 11 * n ≤ y) → y < B + 4096 + 7 * n ∨ B + 4096 + 7 * n + 2 * c ≤ y) ∧
    (∀ y, (y < B + 4096 + 4 * n + q ∨ (B + 4096 + 4 * n + (q + 2 * c) ≤ y ∧ y < B + 4096 + 7 * n) ∨ B + 4096 + 11 * n ≤ y) → y < B + 4096 + 9 * n ∨ B + 4096 + 9 * n + 2 * c ≤ y) ∧
    (∀ y, (y < B + 4096 + 4 * n + q ∨ (B + 4096 + 4 * n + (q + 2 * c) ≤ y ∧ y < B + 4096 + 7 * n) ∨ B + 4096 + 11 * n ≤ y) → y < B + 4096 + 4 * n + q ∨ B + 4096 + 4 * n + q + 2 * c ≤ y) ∧
    (∀ y, (y < B + 4096 + 4 * n + q ∨ (B + 4096 + 4 * n + (q + 2 * c) ≤ y ∧ y < B + 4096 + 7 * n) ∨ B + 4096 + 11 * n ≤ y) → y < B + 4096 + 7 * n ∨ B + 4096 + 9 * n + 2 * c ≤ y) ∧
    (∀ v < N, ∀ i < N, B + N * v + i < B + 4096 + 7 * n) :=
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
   Nat.lt_of_le_of_lt (by clear h64; omega : B + N * N ≤ B + 4096 + 11 * n) h64,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   fun i hi => by clear h64; omega,
   fun i hi => by clear h64; omega,
   fun y hy => by clear h64; omega,
   fun y hy => by clear h64; omega,
   fun y hy => by clear h64; omega,
   fun y hy => by clear h64; omega,
   fun v hv i hi => by
    clear h64
    have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega⟩

private theorem wf_parentBfly (N h tb : ℕ) : WF (parentBfly N h tb) := by
  unfold parentBfly; split
  · exact NTT.wf_bfly16NIR N (h + 1) tb
  · exact wf_bflyNIR N (h + 1) tb

private theorem wf_parentFwd (N h tb : ℕ) : WF (parentFwd N h tb) := by
  unfold parentFwd; split
  · exact NTT.wf_fwd16NIR N (h + 2) tb
  · exact wf_fwdNIR N (h + 2) tb

private theorem parentBfly_nw (N h tb : ℕ) {r : ℕ} (hr : r = rA0 ∨ 187 ≤ r) :
    ¬ Writes (parentBfly N h tb) r := by
  unfold parentBfly; split
  · exact NTT.bfly16NIR_nw N (h + 1) tb hr
  · rcases hr with rfl | hr
    · exact bflyNIR_nw_rA0 N (h + 1) tb
    · exact bflyNIR_nw_hi N (h + 1) tb hr

private theorem parentFwd_nw (N h tb : ℕ) {r : ℕ} (hr : r = rA0 ∨ 187 ≤ r) :
    ¬ Writes (parentFwd N h tb) r := by
  unfold parentFwd; split
  · exact NTT.fwd16NIR_nw N (h + 2) tb hr
  · rcases hr with rfl | hr
    · exact fun hw ↦ by
        simp only [fwdNIR, fStepN, fPreN, Writes, Prim.dst, List.mem_cons, exists_eq_or_imp,
          exists_eq_left, List.mem_nil_iff, or_false] at hw
        rcases hw with hw | hw | hw | hw | hw | hw
        · simp [rA0, rKf, rTbf, rN3] at hw
        · simp [rA0, rC3] at hw
        · simp [rA0, cTmp] at hw
        · simp [rA0, rLv, uT1, rTr] at hw
        · exact flevelNIR_nw (.inl rfl) (h + 2) hw
        · simp [rA0, rKf] at hw
    · exact fwdNIR_nw_hi N (h + 2) tb hr

private theorem parentBfly_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N A tb h : ℕ} (hN : N ≤ 64)
    {Y : ℕ → BF64} (hℓ : h + 1 ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ (h + 1) < 2 ^ 64)
    (hsz : A + 2 ^ (h + 1) ≤ s.M.size) (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64)
    (hdisj : tb + N * N ≤ A ∨ A + 2 ^ (h + 1) ≤ tb) (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ (h + 1), rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ (h + 1), rdK (semXIR I (parentBfly N h tb) s).M (A + i) = bflyRun point N 0 (h + 1) Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ (h + 1) ≤ x) → rd (semXIR I (parentBfly N h tb) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I (parentBfly N h tb) s).M := by
  unfold parentBfly; split
  · exact NTT.bfly16NIR_sem I s hM hN hℓ hA hA2 hsz htb htb2 hdisj hA0 hW hY
  · exact NTT.bflyNIR_sem I s hM hN hℓ hA hA2 hsz htb htb2 hdisj hA0 hW hY

private theorem parentFwd_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N A tb h : ℕ} (hN : N ≤ 64)
    {Y : ℕ → BF64} (hℓ : h + 2 ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ (h + 2) < 2 ^ 64)
    (hsz : A + 2 ^ (h + 2) ≤ s.M.size) (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64)
    (hdisj : tb + N * N ≤ A ∨ A + 2 ^ (h + 2) ≤ tb) (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ (h + 2), rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ (h + 2), rdK (semXIR I (parentFwd N h tb) s).M (A + i) = fwdRun point N (h + 2) Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ (h + 2) ≤ x) → rd (semXIR I (parentFwd N h tb) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I (parentFwd N h tb) s).M := by
  unfold parentFwd; split
  · exact NTT.fwd16NIR_sem I s hM hN hℓ hA hA2 hsz htb htb2 hdisj hA0 hW hY
  · exact NTT.fwdNIR_sem I s hM hN hℓ hA hA2 hsz htb htb2 hdisj hA0 hW hY

theorem parentBody_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N ℓ B h p : ℕ}
    {Tf : ℕ → BF64} (hN : h + 2 ≤ N) (hN64 : N ≤ 64) (hh : h < ℓ) (hB : regs ≤ B)
    (hsz : fdEnd B ℓ ≤ s.M.size) (h64 : fdEnd B ℓ < 2 ^ 64)
    (hp : (p + 1) * 2 ^ (h + 2) ≤ 2 ^ (ℓ + 1))
    (hP : rd s.M zP = toWord (tA B ℓ + p * 2 ^ (h + 2)))
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tbA B + N * v + i) = (wRow point N v).getD i 0)
    (hT : ∀ i < 2 ^ (ℓ + 1), rdK s.M (tA B ℓ + i) = Tf i) :
    (∀ i < 2 ^ (h + 2), rdK (semXIR I (parentBodyS N ℓ B h) s).M (tA B ℓ + p * 2 ^ (h + 2) + i) =
      treeLevel N h Tf (p * 2 ^ (h + 2) + i)) ∧
    (∀ y, regs ≤ y → (y < tA B ℓ + p * 2 ^ (h + 2) ∨
        (tA B ℓ + (p + 1) * 2 ^ (h + 2) ≤ y ∧ y < xA B ℓ) ∨ fdEnd B ℓ ≤ y) →
      rd (semXIR I (parentBodyS N ℓ B h) s).M y = rd s.M y) ∧
    rd (semXIR I (parentBodyS N ℓ B h) s).M zP = toWord (tA B ℓ + (p + 1) * 2 ^ (h + 2)) ∧
    Lvm.X.Inv (semXIR I (parentBodyS N ℓ B h) s).M := by
  have hs := hM.1
  simp only [regs] at hs hB
  have hNN := NN_le hN64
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
    parentBody_arith hcn hpq h64 hB hN hNN
  have hR3 : ∀ {k1 k2 : ℕ}, regs ≤ B + k1 + k2 := Nat.le_add_right_of_le (Nat.le_add_right_of_le hB)
  have hR4 : ∀ {k1 k2 k3 : ℕ}, regs ≤ B + k1 + k2 + k3 := Nat.le_add_right_of_le hR3
  have hR5 : ∀ {k1 k2 k3 k4 : ℕ}, regs ≤ B + k1 + k2 + k3 + k4 := Nat.le_add_right_of_le hR4
  have hR6 : ∀ {k1 k2 k3 k4 k5 : ℕ}, regs ≤ B + k1 + k2 + k3 + k4 + k5 := Nat.le_add_right_of_le hR5
  have htW : ∀ v < N, ∀ i < N, B + N * v + i < B + 4096 + 9 * 2 ^ ℓ := fun v hv i hi =>
    Nat.lt_of_lt_of_le (htX v hv i hi) (Nat.le_trans (Nat.le_add_right _ _) pXW)
  have hz : ∀ (M : Mem) (y : ℕ), rd M y = 0 → rdK M y = 0 := fun M y h => by rw [rdK, h]; rfl
  -- 1. the registers
  rw [parentBodyS, semXIR_seq]
  set b0 : List Prim := [.op .or zA zP zP, .const zD (toWord c), .op .add zB zP zD,
    .const zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)), .const zN2 (toWord c)]
  have hM0 := inv_sem I (P := .blk b0) (by simp +decide [b0, WF, Prim.dst, zA, zD, zB, zC, zE, zN2]) hM
  have z0 := size_sem I (.blk b0) s
  have k0 : ∀ r, (256 ≤ r ∨ r = zP) → rd (semXIR I (.blk b0) s).M r = rd s.M r := fun r hr => by
    refine rdBlk_nw I _ s ?_
    intro p' hp'; simp only [b0, List.mem_cons, List.mem_nil_iff, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;>
      rcases hr with hr | rfl <;> simp only [zA, zD, zB, zC, zE, zN2, zP] <;> first | decide | exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hr)
  have r0 : rd (semXIR I (.blk b0) s).M zA = toWord (B + 4096 + 4 * 2 ^ ℓ + q) ∧
      rd (semXIR I (.blk b0) s).M zB = toWord (B + 4096 + 4 * 2 ^ ℓ + q + c) ∧
      rd (semXIR I (.blk b0) s).M zC = toWord (B + 4096 + 7 * 2 ^ ℓ) ∧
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
  have ch0 : ∀ i < c, rdK s1.M (B + 4096 + 7 * 2 ^ ℓ + i) = Tf (q + i) := fun i hi => by
    rw [rdK_eq (y1 i hi), rdK_eq (k0 _ (Or.inl hR5)), show B + 4096 + 4 * 2 ^ ℓ + q + i =
      B + 4096 + 4 * 2 ^ ℓ + (q + i) by ring, hT _ (hqi i hi)]
  have ch1 : ∀ i < c, rdK s1.M (B + 4096 + 9 * 2 ^ ℓ + i) = Tf (q + c + i) := fun i hi => by
    rw [rdK_eq (y3 i hi), rdK_eq (k0 _ (Or.inl hR6)), show B + 4096 + 4 * 2 ^ ℓ + q + c + i =
      B + 4096 + 4 * 2 ^ ℓ + (q + c + i) by ring, hT _ (hqci i hi)]
  have tb1 : ∀ v < N, ∀ i < N, rdK s1.M (B + N * v + i) = (wRow point N v).getD i 0 := fun v hv i hi => by
    rw [rdK_eq (y5 _ hR3 (Or.inl (htX v hv i hi))), rdK_eq (k0 _ (Or.inl hR3)), hW v hv i hi]
  -- 3. setup rA0 := xA, zN3 := 2, then unroll 2 iterations of `parentExtStep`
  rw [semXIR_seq]
  set b2 : List Prim := [.const rA0 (toWord (xA B ℓ)), .const zN3 (toWord 2)]
  have hM2a := inv_sem I (P := .blk b2) (by simp +decide [b2, WF, Prim.dst, rA0, zN3]) hM1
  have k2a : ∀ r, r ≠ rA0 → r ≠ zN3 → rd (semXIR I (.blk b2) s1).M r = rd s1.M r := fun r h1 h2 =>
    rdBlk_nw I _ _ (by simp [b2, Prim.dst, Ne.symm h1, Ne.symm h2])
  have r2a : rd (semXIR I (.blk b2) s1).M rA0 = toWord (B + 4096 + 7 * 2 ^ ℓ) ∧
      rd (semXIR I (.blk b2) s1).M zN3 = toWord 2 := by
    rw [semBlk]; simp only [b2, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_⟩ <;>
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne]
    rfl
  have z2a := size_sem I (.blk b2) s1
  generalize semXIR I (.blk b2) s1 = s2a at hM2a k2a r2a z2a
  rw [semXIR_seq, loopK_eq I (parentExtStep N ℓ B h) s2a hM2a (by decide) (by decide) (by decide) r2a.2,
    toNat_toWord (by decide : (2 : ℕ) < 2 ^ 64)]
  -- Unfold 2 iterations of `iterL`: `decS zC3 (step (decS zC3 (step s2)))`
  simp only [iterL]
  set s2 : St := ⟨entryK zC3 zN3 (toWord 2) s2a.M, s2a.o⟩
  have hM2 : Lvm.X.Inv s2.M := inv_entryK hM2a (by decide)
  have z2 : s2.M.size = s1.M.size := by simp [s2, size_entryK, z2a]
  have hE2 := hE1.trans_eq z2.symm
  have k2 : ∀ r, (256 ≤ r ∨ r = zP) → rd s2.M r = rd s1.M r := fun r hr => by
    have hne : r ≠ zC3 ∧ r ≠ cTmp ∧ r ≠ rA0 ∧ r ≠ zN3 := by
      rcases hr with hr | rfl
      · simp only [zC3, cTmp, rA0, zN3]; omega
      · simp only [zP, zC3, cTmp, rA0, zN3]; decide
    exact (entryK_frame s2a.M hne.1.symm hne.2.1.symm).trans (k2a r hne.2.2.1 hne.2.2.2)
  have hA1 : rd s2.M rA0 = toWord (B + 4096 + 7 * 2 ^ ℓ) :=
    (entryK_frame s2a.M (by decide) (by decide)).trans r2a.1
  -- Iteration 0: X child
  simp only [parentExtStep, semXIR_seq, show tbA B = B from rfl]
  obtain ⟨x3, f3, hM3⟩ := parentBfly_sem I s2 hM2 hN64 (A := B + 4096 + 7 * 2 ^ ℓ) (tb := B) (h := h)
    (Y := fun i => Tf (q + i)) hN1 hR3 pXc64 (le_trans pXcE hE2)
    hB pBNN (Or.inl pBNNX) hA1
    (fun v hv i hi => by rw [rdK_eq (k2 _ (Or.inl hR3)), tb1 v hv i hi])
    (fun i hi => by rw [rdK_eq (k2 _ (Or.inl hR4)), ch0 i hi])
  have g3 := frame I (parentBfly N h B) s2 (wf_parentBfly N h B) hM2 zP (by decide)
    (parentBfly_nw N h B (.inr (by decide)))
  have a3 := frame I (parentBfly N h B) s2 (wf_parentBfly N h B) hM2 rA0 (by decide)
    (parentBfly_nw N h B (.inl rfl))
  rw [hA1] at a3
  have z3 := size_sem I (parentBfly N h B) s2
  generalize semXIR I (parentBfly N h B) s2 = s3 at x3 f3 hM3 g3 z3 a3
  have hE3 := hE2.trans_eq z3.symm
  obtain ⟨x4, f4, hM4⟩ := parentFwd_sem I s3 hM3 hN64 (A := B + 4096 + 7 * 2 ^ ℓ) (tb := B) (h := h)
    (Y := fun i => if i < c then bflyRun point N 0 (h + 1) (fun i => Tf (q + i)) i else 0)
    hN hR3 (by rw [hc2]; exact pX64) (by rw [hc2]; exact le_trans pXE hE3)
    hB pBNN (Or.inl pBNNX) a3
    (fun v hv i hi => by
      rw [rdK_eq (f3 _ hR3 (Or.inl (htX v hv i hi))), rdK_eq (k2 _ (Or.inl hR3)), tb1 v hv i hi])
    (fun i hi => by
      rw [hc2] at hi
      by_cases hic : i < c
      · rw [if_pos hic, x3 i hic]
      · have hic' := Nat.le_of_not_lt hic
        rw [if_neg hic, rdK_eq (f3 _ hR4 (Or.inr (Nat.add_le_add_left hic' _))),
          rdK_eq (k2 _ (Or.inl hR4)), show B + 4096 + 7 * 2 ^ ℓ + i =
            B + 4096 + 7 * 2 ^ ℓ + c + (i - c) by rw [Nat.add_assoc _ c (i - c), Nat.add_sub_cancel' hic'],
          hz _ _ (y2 _ (Nat.sub_lt_left_of_lt_add hic' (hi.trans_eq (Nat.two_mul c))))])
  have g4 := frame I (parentFwd N h B) s3 (wf_parentFwd N h B) hM3 zP (by decide)
    (parentFwd_nw N h B (.inr (by decide)))
  have z4 := size_sem I (parentFwd N h B) s3
  generalize semXIR I (parentFwd N h B) s3 = s4 at x4 f4 hM4 g4 z4
  have hE4 := hE3.trans_eq z4.symm
  rw [hc2] at x4 f4
  -- Set rA0 := wA and decS zC3
  have hA5a : rd (semXIR I (.blk [.const rA0 (toWord (wA B ℓ))]) s4).M rA0 = toWord (B + 4096 + 9 * 2 ^ ℓ) := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (Nat.lt_of_lt_of_le (m := 256) (by decide) hM4.1)]; rfl
  have hM5a := inv_sem I (P := .blk [.const rA0 (toWord (wA B ℓ))]) (by simp +decide [WF, Prim.dst, rA0]) hM4
  have k5a : ∀ r, r ≠ rA0 → rd (semXIR I (.blk [.const rA0 (toWord (wA B ℓ))]) s4).M r = rd s4.M r :=
    fun r hr => rdBlk_nw I _ _ (by simp [Prim.dst]; exact Ne.symm hr)
  have z5a := size_sem I (.blk [.const rA0 (toWord (wA B ℓ))]) s4
  set s5 : St := decS zC3 (semXIR I (.blk [.const rA0 (toWord (wA B ℓ))]) s4)
  have hM5 : Lvm.X.Inv s5.M := inv_decS hM5a (by decide)
  have z5 : s5.M.size = s4.M.size := by simp [s5, size_decS, z5a]
  have hE5 := hE4.trans_eq z5.symm
  have k5 : ∀ r, (256 ≤ r ∨ r = zP) → rd s5.M r = rd s4.M r := fun r hr => by
    have hne : r ≠ zC3 ∧ r ≠ rA0 := by
      rcases hr with hr | rfl
      · simp only [zC3, rA0]; omega
      · simp only [zP, zC3, rA0]; decide
    exact (rd_decS hne.1.symm _).trans (k5a r hne.2)
  have hA5 : rd s5.M rA0 = toWord (B + 4096 + 9 * 2 ^ ℓ) := (rd_decS (by decide) _).trans hA5a
  have back5 : ∀ y, 256 ≤ y → (y < B + 4096 + 7 * 2 ^ ℓ ∨ B + 4096 + 7 * 2 ^ ℓ + 2 * c ≤ y) →
      rd s5.M y = rd s1.M y := fun y hy hy2 => by
    rw [k5 _ (Or.inl hy), f4 _ hy hy2, f3 _ hy (hy2.imp_right (le_trans (Nat.add_le_add_left hcc _))), k2 _ (Or.inl hy)]
  have tb5 : ∀ v < N, ∀ i < N, rdK s5.M (B + N * v + i) = (wRow point N v).getD i 0 := fun v hv i hi => by
    rw [rdK_eq (back5 _ hR3 (Or.inl (htX v hv i hi))), tb1 v hv i hi]
  -- Iteration 1: W child
  obtain ⟨x6, f6, hM6⟩ := parentBfly_sem I s5 hM5 hN64 (A := B + 4096 + 9 * 2 ^ ℓ) (tb := B) (h := h)
    (Y := fun i => Tf (q + c + i)) hN1 hR3 pWc64 (le_trans pWcE hE5)
    hB pBNN (Or.inl pBNNW) hA5 tb5
    (fun i hi => by rw [rdK_eq (back5 _ hR4 (Or.inr (le_trans pXW (Nat.le_add_right _ _)))), ch1 i hi])
  have g6 := frame I (parentBfly N h B) s5 (wf_parentBfly N h B) hM5 zP (by decide)
    (parentBfly_nw N h B (.inr (by decide)))
  have a6 := frame I (parentBfly N h B) s5 (wf_parentBfly N h B) hM5 rA0 (by decide)
    (parentBfly_nw N h B (.inl rfl))
  rw [hA5] at a6
  have z6 := size_sem I (parentBfly N h B) s5
  generalize semXIR I (parentBfly N h B) s5 = s6 at x6 f6 hM6 g6 z6 a6
  have hE6 := hE5.trans_eq z6.symm
  obtain ⟨x7, f7, hM7a⟩ := parentFwd_sem I s6 hM6 hN64 (A := B + 4096 + 9 * 2 ^ ℓ) (tb := B) (h := h)
    (Y := fun i => if i < c then bflyRun point N 0 (h + 1) (fun i => Tf (q + c + i)) i else 0)
    hN hR3 (by rw [hc2]; exact pW64) (by rw [hc2]; exact le_trans pWE hE6)
    hB pBNN (Or.inl pBNNW) a6
    (fun v hv i hi => by rw [rdK_eq (f6 _ hR3 (Or.inl (htW v hv i hi))), tb5 v hv i hi])
    (fun i hi => by
      rw [hc2] at hi
      by_cases hic : i < c
      · rw [if_pos hic, x6 i hic]
      · have hic' := Nat.le_of_not_lt hic
        rw [if_neg hic, rdK_eq (f6 _ hR4 (Or.inr (Nat.add_le_add_left hic' _))),
          rdK_eq (back5 _ hR4 (Or.inr (le_trans pXW (Nat.le_add_right _ _)))),
          show B + 4096 + 9 * 2 ^ ℓ + i =
            B + 4096 + 9 * 2 ^ ℓ + c + (i - c) by rw [Nat.add_assoc _ c (i - c), Nat.add_sub_cancel' hic'],
          hz _ _ (y4 _ (Nat.sub_lt_left_of_lt_add hic' (hi.trans_eq (Nat.two_mul c))))])
  have g7a := frame I (parentFwd N h B) s6 (wf_parentFwd N h B) hM6 zP (by decide)
    (parentFwd_nw N h B (.inr (by decide)))
  have z7a := size_sem I (parentFwd N h B) s6
  generalize semXIR I (parentFwd N h B) s6 = s7a at x7 f7 hM7a g7a z7a
  rw [hc2] at x7 f7
  -- Trailing `.blk [.const rA0 (wA)]` and `decS zC3` of iteration 1
  have hM7b := inv_sem I (P := .blk [.const rA0 (toWord (wA B ℓ))]) (by simp +decide [WF, Prim.dst, rA0]) hM7a
  have k7b : ∀ r, r ≠ rA0 → rd (semXIR I (.blk [.const rA0 (toWord (wA B ℓ))]) s7a).M r = rd s7a.M r :=
    fun r hr => rdBlk_nw I _ _ (by simp [Prim.dst]; exact Ne.symm hr)
  have z7b := size_sem I (.blk [.const rA0 (toWord (wA B ℓ))]) s7a
  set s7 : St := decS zC3 (semXIR I (.blk [.const rA0 (toWord (wA B ℓ))]) s7a)
  have hM7 : Lvm.X.Inv s7.M := inv_decS hM7b (by decide)
  have z7 : s7.M.size = s6.M.size := by simp [s7, size_decS, z7b, z7a]
  have hE7 := hE6.trans_eq z7.symm
  have k7 : ∀ r, (256 ≤ r ∨ r = zP) → rd s7.M r = rd s7a.M r := fun r hr => by
    have hne : r ≠ zC3 ∧ r ≠ rA0 := by
      rcases hr with hr | rfl
      · simp only [zC3, rA0]; omega
      · simp only [zP, zC3, rA0]; decide
    exact (rd_decS hne.1.symm _).trans (k7b r hne.2)
  have xrow : ∀ i < 2 * c, rdK s7.M (B + 4096 + 7 * 2 ^ ℓ + i) = rdK s4.M (B + 4096 + 7 * 2 ^ ℓ + i) :=
    fun i hi => rdK_eq (by
      have hiW := Or.inl (b := B + 4096 + 9 * 2 ^ ℓ + 2 * c ≤ B + 4096 + 7 * 2 ^ ℓ + i)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) pXW)
      rw [k7 _ (Or.inl hR4), f7 _ hR4 hiW, f6 _ hR4 (hiW.imp_right (le_trans (Nat.add_le_add_left hcc _))),
        k5 _ (Or.inl hR4)])
  have wrow : ∀ i < 2 * c, rdK s7.M (B + 4096 + 9 * 2 ^ ℓ + i) = rdK s7a.M (B + 4096 + 9 * 2 ^ ℓ + i) :=
    fun i _ => rdK_eq (k7 _ (Or.inl hR4))
  have zP7 : rd s7.M zP = toWord (B + 4096 + 4 * 2 ^ ℓ + q) := by
    rw [k7 _ (Or.inr rfl), g7a, g6, k5 _ (Or.inr rfl), g4, g3, k2 _ (Or.inr rfl), y6, k0 _ (Or.inr rfl), hP]
  -- 9–10. the product
  set b9 : List Prim := [.op .or zA zP zP, .const zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)),
    .const zN2 (toWord (2 ^ (h + 2)))]
  have hM8 := inv_sem I (P := .blk b9) (by simp +decide [b9, WF, Prim.dst, zA, zC, zE, zN2]) hM7
  have z8 := size_sem I (.blk b9) s7
  have hs7 := hM7.1; simp only [regs] at hs7
  have k8 : ∀ r, (256 ≤ r ∨ r = zP) → rd (semXIR I (.blk b9) s7).M r = rd s7.M r := fun r hr => by
    refine rdBlk_nw I _ _ ?_
    intro p' hp'; simp only [b9, List.mem_cons, List.mem_nil_iff, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;>
      rcases hr with hr | rfl <;> simp only [zA, zC, zE, zN2, zP] <;> first | decide | exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hr)
  have r8 : rd (semXIR I (.blk b9) s7).M zA = toWord (B + 4096 + 4 * 2 ^ ℓ + q) ∧
      rd (semXIR I (.blk b9) s7).M zC = toWord (B + 4096 + 7 * 2 ^ ℓ) ∧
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
  rw [show (2 : ℕ) ^ (h + 2) = 2 * c from hc2]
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
      rdK_eq (k8 _ (Or.inl hR4)), xrow i hi, wrow i hi, x4 i hi, x7 i hi]
    have hdiv : (q + i) / 2 ^ (h + 2) = p := by
      rw [hc2, hqdef, hc2, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hi, Nat.zero_add]
    have hmod : (q + i) % 2 ^ (h + 2) = i := by
      rw [hc2, hqdef, hc2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    simp only [treeLevel, hdiv, hmod, ext, ← hqdef, ← hcdef]
  · simp only [regs] at hy
    have hy4 := hyW y hy2
    rw [k10 _ hy, f9 _ hy (hyA y hy2), k8 _ (Or.inl hy), k7 _ (Or.inl hy),
      f7 _ hy hy4, f6 _ hy (hy4.imp_right (le_trans (Nat.add_le_add_left hcc _))),
      back5 _ hy (hyX y hy2), y5 _ hy (hyXW y hy2), k0 _ (Or.inl hy)]
  · rw [semBlk]; simp only [b10, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne]
    rw [g9, k8 _ (Or.inr rfl), zP7, add_toWord]
    exact congrArg toWord (by ring)

theorem ext_congr (N h : ℕ) {A A' : ℕ → BF64} (hA : ∀ j < 2 ^ (h + 1), A j = A' j) :
    ext N h A = ext N h A' := by
  unfold ext
  congr 1
  funext i
  split_ifs with hi
  · rw [bflyRun_eq point N 0 (h + 1) A hi, bflyRun_eq point N 0 (h + 1) A' hi]
    exact coeffsAt_congr N (h + 1) 0 A A' hA i hi
  · rfl

theorem treeLevel_congr (N h p : ℕ) {T T' : ℕ → BF64}
    (hT : ∀ j < 2 ^ (h + 2), T (p * 2 ^ (h + 2) + j) = T' (p * 2 ^ (h + 2) + j)) {i : ℕ}
    (hi : i < 2 ^ (h + 2)) : treeLevel N h T (p * 2 ^ (h + 2) + i) = treeLevel N h T' (p * 2 ^ (h + 2) + i) := by
  have hc2 : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by rw [pow_succ]; ring
  have hdiv : (p * 2 ^ (h + 2) + i) / 2 ^ (h + 2) = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hi, Nat.zero_add]
  simp only [treeLevel, hdiv]
  rw [ext_congr N h (A := fun j => T (p * 2 ^ (h + 2) + j)) (A' := fun j => T' (p * 2 ^ (h + 2) + j))
      (fun j hj => hT j (by omega)),
    ext_congr N h (A := fun j => T (p * 2 ^ (h + 2) + 2 ^ (h + 1) + j))
      (A' := fun j => T' (p * 2 ^ (h + 2) + 2 ^ (h + 1) + j))
      (fun j hj => by rw [Nat.add_assoc]; exact hT _ (by omega))]

theorem tLevelIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N ℓ B h : ℕ}
    {Tf : ℕ → BF64} (hN : h + 2 ≤ N) (hN64 : N ≤ 64) (hh : h < ℓ) (hB : regs ≤ B)
    (hsz : fdEnd B ℓ ≤ s.M.size) (h64 : fdEnd B ℓ < 2 ^ 64)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tbA B + N * v + i) = (wRow point N v).getD i 0)
    (hT : ∀ i < 2 ^ (ℓ + 1), rdK s.M (tA B ℓ + i) = Tf i) :
    (∀ i < 2 ^ (ℓ + 1), rdK (semXIR I (tLevelIRS N ℓ B h) s).M (tA B ℓ + i) = treeLevel N h Tf i) ∧
    (∀ y, regs ≤ y → (y < tA B ℓ ∨ (tA B ℓ + 2 ^ (ℓ + 1) ≤ y ∧ y < xA B ℓ) ∨ fdEnd B ℓ ≤ y) →
      rd (semXIR I (tLevelIRS N ℓ B h) s).M y = rd s.M y) ∧
    Lvm.X.Inv (semXIR I (tLevelIRS N ℓ B h) s).M := by
  have hs := hM.1
  simp only [regs] at hs hB
  have hNN := NN_le hN64
  have hPP : 2 ^ (ℓ - h - 1) * 2 ^ (h + 2) = 2 ^ (ℓ + 1) := by
    rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hn2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  simp only [fdEnd, tA, xA, tbA] at hsz h64 hW hT ⊢
  rw [tLevelIRS, semXIR_seq]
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
  let Tp : ℕ → ℕ → BF64 := fun p i => if i < p * 2 ^ (h + 2) then treeLevel N h Tf i else Tf i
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
      Lvm.X.Inv (semXIR I (parentBodyS N ℓ B h) s').M ∧ R (p + 1) (semXIR I (parentBodyS N ℓ B h) s').M := by
    rintro p s' hp i1 i2 ⟨r1, r2, r3⟩
    have hp' : (p + 1) * 2 ^ (h + 2) ≤ 2 ^ (ℓ + 1) := by
      rw [← hPP]; exact Nat.mul_le_mul_right _ hp
    have hq : p * 2 ^ (h + 2) + 2 ^ (h + 2) ≤ 2 ^ (ℓ + 1) := by
      have := hp'; rw [Nat.add_mul, one_mul] at this; exact this
    obtain ⟨q1, q2, q3, q4⟩ := parentBody_sem I s' i1 (N := N) (ℓ := ℓ) (B := B) (h := h) (p := p)
      (Tf := Tp p) hN hN64 hh (by simp only [regs]; (clear h64 hPlt; omega))
      (by simp only [fdEnd]; (clear h64 hPlt; omega)) (by simp only [fdEnd]; omega) hp' (by simpa [tA] using r1)
      (fun v hv i hi => by
        have : N * v + i < 4096 := by
          have := Nat.mul_le_mul_left N (show v + 1 ≤ N by (clear h64 hPlt; omega)); rw [Nat.mul_succ] at this; (clear h64 hPlt; omega)
        rw [tbA, ← hW v hv i hi]; exact rdK_eq (r3 _ (by omega) (by (clear h64 hPlt; omega))))
      (fun i hi => by simpa [tA] using r2 i hi)
    simp only [tA, xA, fdEnd] at q1 q2 q3
    refine ⟨q4, by simpa using q3, fun i hi => ?_, fun y hy hy2 => ?_⟩
    · simp only [Tp]
      by_cases g1 : i < p * 2 ^ (h + 2)
      · rw [if_pos (Nat.lt_of_lt_of_le g1 (Nat.mul_le_mul_right _ (Nat.le_succ p))),
          rdK_eq (q2 _ (by simp only [regs]; (clear h64 hPlt; omega)) (Or.inl (by (clear h64 hPlt; omega)))), r2 i hi]
        simp only [Tp, if_pos g1]
      by_cases g2 : i < (p + 1) * 2 ^ (h + 2)
      · rw [if_pos g2]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 g1)
        have hj : j < 2 ^ (h + 2) := by rw [Nat.add_mul, one_mul] at g2; (clear h64 hPlt; omega)
        rw [← Nat.add_assoc, q1 j hj]
        refine treeLevel_congr N h p (fun j' hj' => ?_) hj
        simp only [Tp, if_neg (show ¬ (p * 2 ^ (h + 2) + j' < p * 2 ^ (h + 2)) by (clear h64 hPlt; omega))]
      · rw [if_neg g2, rdK_eq (q2 _ (by simp only [regs]; (clear h64 hPlt; omega)) (Or.inr (Or.inl ⟨by (clear h64 hPlt; omega), by (clear h64 hPlt; omega)⟩))),
          r2 i hi]
        simp only [Tp, if_neg g1]
    · rw [q2 y (by simp only [regs]; (clear h64 hPlt; omega)) (by
        rcases hy2 with h1 | ⟨h1, h2⟩ | h1
        · left; (clear h64 hPlt; omega)
        · right; left; constructor <;> (clear h64 hPlt; omega)
        · right; right; (clear h64 hPlt; omega)), r3 y hy hy2]
  have hfin := loopK_gen I (parentBodyS N ℓ B h) s0 hM0 (by decide) (by decide) (by decide) n0 hPlt R hR h0
    (fun j s' hj i1 i2 i3 => hb j s' hj i1 i2 i3)
  obtain ⟨⟨_, f2, f3⟩, f4, _⟩ := hfin
  refine ⟨fun i hi => ?_, fun y hy hy2 => ?_, f4⟩
  · rw [f2 i hi]; simp only [Tp, hPP, if_pos hi]
  · simp only [regs] at hy
    exact f3 y hy hy2

theorem treeIR_sem (I : Array Word) {N ℓ B : ℕ} {S : List ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64)
    (hB : regs ≤ B) : ∀ h ≤ ℓ, ∀ (s : St), Lvm.X.Inv s.M → fdEnd B ℓ ≤ s.M.size → fdEnd B ℓ < 2 ^ 64 →
    (∀ v < N, ∀ i < N, rdK s.M (tbA B + N * v + i) = (wRow point N v).getD i 0) →
    (∀ i < 2 ^ (ℓ + 1), rdK s.M (tA B ℓ + i) = lam N S 0 i) →
    (∀ i < 2 ^ (ℓ + 1), rdK (semXIR I (treeIRS N ℓ B h) s).M (tA B ℓ + i) = lam N S h i) ∧
    (∀ y, regs ≤ y → (y < tA B ℓ ∨ (tA B ℓ + 2 ^ (ℓ + 1) ≤ y ∧ y < xA B ℓ) ∨ fdEnd B ℓ ≤ y) →
      rd (semXIR I (treeIRS N ℓ B h) s).M y = rd s.M y) ∧
    Lvm.X.Inv (semXIR I (treeIRS N ℓ B h) s).M ∧ (semXIR I (treeIRS N ℓ B h) s).M.size = s.M.size
  | 0, _, s, hM, _, _, _, hT => ⟨hT, fun _ _ _ => rfl, hM, rfl⟩
  | h + 1, hh, s, hM, hsz, h64, hW, hT => by
    obtain ⟨t1, t2, t3, t4⟩ := treeIR_sem I hN hN64 hB h (by omega) s hM hsz h64 hW hT
    rw [treeIRS, semXIR_seq]
    have hNN := NN_le hN64
    simp only [regs] at hB
    obtain ⟨u1, u2, u3⟩ := tLevelIR_sem I (semXIR I (treeIRS N ℓ B h) s) t3 (N := N) (ℓ := ℓ) (B := B)
      (h := h) (Tf := lam N S h) (by omega) hN64 (by omega) (by simp only [regs]; omega)
      (by rw [t4]; exact hsz) h64
      (fun v hv i hi => by
        have : N * v + i < 4096 := by
          have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega
        rw [← hW v hv i hi]
        exact rdK_eq (t2 _ (by simp only [regs, tbA]; omega) (Or.inl (by simp only [tbA, tA]; omega))))
      t1
    exact ⟨u1, fun y hy hy2 => (u2 y hy hy2).trans (t2 y hy hy2), u3, by rw [size_sem, t4]⟩

private theorem hasOutF_bflyRange (N ℓ k cnt : ℕ) : hasOutF (NTT.bflyRange N ℓ k cnt) = false := by
  unfold NTT.bflyRange; split
  · rfl
  · unfold NTT.lvlStepK; split <;>
      simp [hasOutF, lvlNStep, levelNIR, pairNBody, alphaNIR, alphaScanBit, arithIR, addK, mulK,
        NTT.levelBlockNIR, NTT.blockNBody, NTT.pairStepBody]

private theorem hasOutF_fwdRange (N ℓ k cnt : ℕ) : hasOutF (NTT.fwdRange N ℓ k cnt) = false := by
  unfold NTT.fwdRange; split
  · rfl
  · unfold NTT.fStepK; split <;>
      simp [hasOutF, fStepN, flevelNIR, fpairNBody, alphaNIR, alphaScanBit, farithIR, addK, mulK,
        NTT.flevelBlockNIR, NTT.fblockNBody, NTT.fpairStepBody]

private theorem hasOutF_parentBfly (N h tb : ℕ) : hasOutF (parentBfly N h tb) = false := by
  unfold parentBfly; split
  · simp [NTT.bfly16NIR, hasOutF, hasOutF_bflyRange]
  · simp [bflyNIR, lvlNStep, levelNIR, pairNBody, alphaNIR, alphaScanBit, arithIR, addK, mulK, hasOutF]

private theorem hasOutF_parentFwd (N h tb : ℕ) : hasOutF (parentFwd N h tb) = false := by
  unfold parentFwd; split
  · simp [NTT.fwd16NIR, hasOutF, hasOutF_fwdRange]
  · simp [fwdNIR, fStepN, flevelNIR, fpairNBody, alphaNIR, alphaScanBit, farithIR, addK, mulK, hasOutF]

private theorem hasOutF_treeIRS (N ℓ B : ℕ) : ∀ h, hasOutF (treeIRS N ℓ B h) = false
  | 0 => rfl
  | h + 1 => by
    simp [treeIRS, tLevelIRS, parentBodyS, parentExtStep, copyBody, prodBody, mulK,
      hasOutF, hasOutF_treeIRS N ℓ B h, hasOutF_parentBfly, hasOutF_parentFwd]

theorem lamIR_o (I : Array Word) (N ℓ m B : ℕ) (s : St) : (semXIR I (lamIR N ℓ m B) s).o = s.o := by
  refine sem_oF I _ s ?_
  simp [lamIR, hasOutF, hasOutF_treeIRS, NTT.wtabNIR, NTT.row0NIR, NTT.row0Body, rowNIR, rowNBody, mulK, invK,
    leavesIR, leafBody, dummiesIR, dummyBody, invsIR, invBody, NTT.rowFirst, copyPoint, basis_hasOutF]

theorem lamIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N ℓ B : ℕ} {S : List ℕ}
    (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hsz : fdEnd B ℓ ≤ s.M.size)
    (h64 : fdEnd B ℓ < 2 ^ 64) (hm : S.length ≤ 2 ^ ℓ) (hSn : ∀ j ∈ S, j < 2 ^ ℓ)
    (hS : ∀ i < S.length, rd s.M (sA B + i) = toWord (S.getD i 0)) :
    LamOk N ℓ B S (semXIR I (lamIR N ℓ S.length B) s).M ∧ Lvm.X.Inv (semXIR I (lamIR N ℓ S.length B) s).M ∧
    (semXIR I (lamIR N ℓ S.length B) s).o = s.o ∧
    ∀ x, regs ≤ x → (x < B ∨ (sA B ≤ x ∧ x < tA B ℓ) ∨ fdEnd B ℓ ≤ x) →
      rd (semXIR I (lamIR N ℓ S.length B) s).M x = rd s.M x := by
  have hs := hM.1
  have hB' := hB
  simp only [regs] at hs hB'
  have hNN := NN_le hN64
  have hN1 : 1 ≤ N := by (clear h64; omega)
  have hn2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have hfd : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hto := lamIR_o I N ℓ S.length B s
  refine (fun (h : _ ∧ _ ∧ _) => ⟨h.1, h.2.1, hto, h.2.2⟩) ?_
  rw [lamIR, semXIR_seq]; (try rw [semXIR_seq]); (try rw [semXIR_seq]); (try rw [semXIR_seq])
  all_goals
    obtain ⟨w1, w2, w3, w4⟩ := NTT.wtabNIR_sem I s hM hN64 hN1 (tb := tbA B) hB (by simp only [tbA]; omega)
      (by simp only [tbA]; omega)
    generalize semXIR I (NTT.wtabNIR N (tbA B)) s = s1 at w1 w2 w3 w4
    obtain ⟨l1, l2, l3⟩ := leavesIR_sem I s1 w3 hB (by rw [w4]; exact hsz) h64
    have z2 := size_sem I (leavesIR ℓ B) s1
    generalize semXIR I (leavesIR ℓ B) s1 = s2 at l1 l2 l3 z2
    have hS2 : ∀ i < S.length, rd s2.M (sA B + i) = toWord (S.getD i 0) := fun i hi => by
      rw [l2 _ (by simp only [regs, sA]; (clear h64; omega)) (Or.inl (by simp only [sA, tA]; (clear h64; omega))),
        w2 _ (by simp only [regs, sA]; (clear h64; omega)) (Or.inr (by simp only [sA, tbA]; (clear h64; omega))), hS i hi]
    obtain ⟨d1, d2, d3⟩ := dummiesIR_sem I s2 l3 hB (by rw [z2, w4]; exact hsz) h64 hm hSn hS2 l1
    have z3 := size_sem I (dummiesIR ℓ S.length B) s2
    generalize semXIR I (dummiesIR ℓ S.length B) s2 = s3 at d1 d2 d3 z3
    have tb3 : ∀ v < N, ∀ i < N, rdK s3.M (tbA B + N * v + i) = (wRow point N v).getD i 0 :=
      fun v hv i hi => by
        have : N * v + i < 4096 := by
          have := Nat.mul_le_mul_left N (show v + 1 ≤ N by (clear h64; omega)); rw [Nat.mul_succ] at this; (clear h64; omega)
        rw [rdK_eq (d2 _ (by simp only [regs, tbA]; (clear h64; omega)) (Or.inl (by simp only [tbA, tA]; (clear h64; omega)))),
          rdK_eq (l2 _ (by simp only [regs, tbA]; (clear h64; omega)) (Or.inl (by simp only [tbA, tA]; (clear h64; omega)))),
          w1 v hv i hi]
    obtain ⟨t1, t2, t3, t4⟩ := treeIR_sem I (S := S) hN hN64 hB ℓ le_rfl s3 d3
      (by rw [z3, z2, w4]; exact hsz) h64 tb3 (fun i hi => by rw [d1 i hi]; rfl)
    generalize semXIR I (treeIRS N ℓ B ℓ) s3 = s4 at t1 t2 t3 t4
    obtain ⟨v1, v2, v3⟩ := invsIR_sem I s4 t3 hB (by rw [t4, z3, z2, w4]; exact hsz) h64
  refine ⟨?_, ?_, ?_⟩
  · -- `LamOk`
    refine ⟨fun v hv i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun j hj => ?_⟩
    · have : N * v + i < 4096 := by
        have := Nat.mul_le_mul_left N (show v + 1 ≤ N by (clear h64; omega)); rw [Nat.mul_succ] at this; (clear h64; omega)
      rw [rdK_eq (v2 _ (by simp only [regs, tbA]; (clear h64; omega)) (Or.inl (by simp only [tbA, iA]; (clear h64; omega)))),
        rdK_eq (t2 _ (by simp only [regs, tbA]; (clear h64; omega)) (Or.inl (by simp only [tbA, tA]; (clear h64; omega)))),
        tb3 v hv i hi]
    · rw [v2 _ (by simp only [regs, sA]; (clear h64; omega)) (Or.inl (by simp only [sA, iA]; (clear h64; omega))),
        t2 _ (by simp only [regs, sA]; (clear h64; omega)) (Or.inl (by simp only [sA, tA]; (clear h64; omega))),
        d2 _ (by simp only [regs, sA]; (clear h64; omega)) (Or.inl (by simp only [sA, tA]; (clear h64; omega))), hS2 i hi]
    · rw [rdK_eq (v2 _ (by simp only [regs, tA]; (clear h64; omega)) (Or.inl (by simp only [tA, iA]; (clear h64; omega)))), t1 i hi]
    · rw [v1 j hj, show tA B ℓ + 2 ^ ℓ + j = tA B ℓ + (2 ^ ℓ + j) by ring, t1 _ (by (clear h64; omega))]
  · exact v3
  · intro x hx hx2
    simp only [regs] at hx
    have hx3 : x < tbA B ∨ tbA B + N * N ≤ x := by
      rcases hx2 with h1 | h1 | h1
      · left; simp only [tbA]; (clear h64; omega)
      · right; simp only [tbA, sA] at *; (clear h64; omega)
      · right; simp only [tbA, fdEnd] at *; (clear h64; omega)
    rw [v2 x (by simp only [regs]; (clear h64; omega)) (by simp only [iA, sA, tA, fdEnd] at *; (clear h64; omega)),
      t2 x (by simp only [regs]; (clear h64; omega)) (by simp only [xA, sA, tA, fdEnd] at *; (clear h64; omega)),
      d2 x (by simp only [regs]; (clear h64; omega)) (by simp only [sA, tA, fdEnd] at *; (clear h64; omega)),
      l2 x (by simp only [regs]; (clear h64; omega)) (by simp only [sA, tA, fdEnd] at *; (clear h64; omega)),
      w2 x (by simp only [regs]; (clear h64; omega)) hx3]

end Lvm6.Subfield32.FD
