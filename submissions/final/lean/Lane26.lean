import Lam26
import Subfield32FDLane
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6500000
namespace Wide.Priced
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32 Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
theorem hasOut_laneIRL (N ℓ m B : ℕ) : hasOutL (laneIR N ℓ m B) = false := by
  simp [hasOutL, laneIR, zeroGIR, zeroBodyG, Lvm6.Subfield32.FD.synIR, Lvm6.Subfield32.FD.synBody, Lvm6.Subfield32.FD.corrIR, cosIR, cosBody, mulK, invK,
    bflyNIR, lvlNStep, levelNIR, pairNBody, fastAlpha, lookup9, arithIR, addK, fwdNIR, fStepN,
    flevelNIR, fpairNBody, farithIR, mulPoint, mulIndex, copyPoint, Lvm6.Subfield32.FD.basis_hasOutL]

theorem laneFrontL (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N ℓ B : ℕ} {S : List ℕ} {y : ℕ → BF64}
    (hN : ℓ + 1 ≤ N) (hB : regs ≤ B) (hsz : fdEnd B ℓ ≤ s.M.size)
    (h64 : fdEnd B ℓ < 2 ^ 64) (hm : S.length ≤ 2 ^ ℓ) (hSn : ∀ j ∈ S, j < 2 ^ ℓ)
    (hL : LamReady N ℓ B S s.M) (hy : ∀ j < 2 ^ ℓ, rdK s.M (yA B ℓ + j) = y j) :
    (∀ j < 2 ^ ℓ, rdK (semXIR I (Lvm6.Subfield32.FD.corrIR ℓ B) (semXIR I (Lvm6.Subfield32.FD.synIR ℓ S.length B)
      (semXIR I (zeroGIR ℓ B) s))).M (gA B ℓ + j) = Lvm6.Subfield32.FD.gIn N ℓ S y j) ∧
    (∀ j < 2 ^ ℓ, rd (semXIR I (Lvm6.Subfield32.FD.corrIR ℓ B) (semXIR I (Lvm6.Subfield32.FD.synIR ℓ S.length B)
      (semXIR I (zeroGIR ℓ B) s))).M (gA B ℓ + 2 ^ ℓ + j) = 0) ∧
    (∀ x, regs ≤ x → (x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x) → rd (semXIR I (Lvm6.Subfield32.FD.corrIR ℓ B)
      (semXIR I (Lvm6.Subfield32.FD.synIR ℓ S.length B) (semXIR I (zeroGIR ℓ B) s))).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I (Lvm6.Subfield32.FD.corrIR ℓ B) (semXIR I (Lvm6.Subfield32.FD.synIR ℓ S.length B) (semXIR I (zeroGIR ℓ B) s))).M ∧
    (semXIR I (Lvm6.Subfield32.FD.corrIR ℓ B) (semXIR I (Lvm6.Subfield32.FD.synIR ℓ S.length B)
      (semXIR I (zeroGIR ℓ B) s))).M.size = s.M.size := by
  obtain ⟨L1, L2, L3, L4⟩ := hL
  have hp : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have hsz' : B + 4096 + 11 * 2 ^ ℓ ≤ s.M.size := hsz
  have h64' : B + 4096 + 11 * 2 ^ ℓ < 2 ^ 64 := h64
  have hB' : 256 ≤ B := hB
  have hG : gA B ℓ = B + 4096 + 2 * 2 ^ ℓ := rfl
  have hT : tA B ℓ = B + 4096 + 4 * 2 ^ ℓ := rfl
  have hY : yA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have hS : sA B = B + 4096 := rfl
  have outG : ∀ x, x < B + 4096 + 2 * 2 ^ ℓ → x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x :=
    fun x hx => Or.inl (by rw [hG]; exact hx)
  have outG' : ∀ x, B + 4096 + 4 * 2 ^ ℓ ≤ x → x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x :=
    fun x hx => Or.inr (by rw [hG, hp]; omega)
  obtain ⟨z1, zf1, zi1⟩ := zeroGIR_sem I s hM hB hsz h64
  have q1 := size_sem I (zeroGIR ℓ B) s
  generalize semXIR I (zeroGIR ℓ B) s = s1 at z1 zf1 zi1 q1 ⊢
  obtain ⟨y2, a2, b2, zf2, zi2⟩ := Lvm6.Subfield32.FD.synIR_sem I s1 zi1 (y := y) (L := Lvm6.Subfield32.FD.lam N S ℓ) hB
    (by rw [q1]; exact hsz) h64 hm hSn
    (fun i hi => by rw [zf1 _ (by rw [hS]; simp only [regs]; omega) (outG _ (by rw [hS]; omega)), L2 i hi])
    (fun j hj => by
      rw [rdK_eq (zf1 _ (by rw [hY]; simp only [regs]; omega) (outG _ (by rw [hY]; omega))), hy j hj])
    (fun j hj => by
      rw [rdK_eq (zf1 _ (by rw [hT]; simp only [regs]; omega) (outG' _ (by rw [hT]; omega))),
        L3 j (by omega)])
    z1
  have q2 := size_sem I (Lvm6.Subfield32.FD.synIR ℓ S.length B) s1
  generalize semXIR I (Lvm6.Subfield32.FD.synIR ℓ S.length B) s1 = s2 at y2 a2 b2 zf2 zi2 q2 ⊢
  obtain ⟨y3, zf3, zi3⟩ := Lvm6.Subfield32.FD.corrIR_sem I s2 zi2 (base := fun j => if j ∈ S then y j * Lvm6.Subfield32.FD.lam N S ℓ j else 0)
    (s0v := Lvm6.Subfield32.FD.syn0 N ℓ S y) (s1v := Lvm6.Subfield32.FD.syn1 N ℓ S y) hB (by rw [q2, q1]; exact hsz) h64 a2 b2
    (fun j hj => y2 j (by omega))
  have q3 := size_sem I (Lvm6.Subfield32.FD.corrIR ℓ B) s2
  generalize semXIR I (Lvm6.Subfield32.FD.corrIR ℓ B) s2 = s3 at y3 zf3 zi3 q3 ⊢
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun x hx hx2 => ?_, zi3, by rw [q3, q2, q1]⟩
  · rw [y3 j hj, Lvm6.Subfield32.FD.gIn]; rfl
  · have e := y2 (2 ^ ℓ + j) (by omega)
    rw [ite_eq_right (fun h => absurd (hSn _ h) (by omega))] at e
    rw [zf3 _ (by rw [hG]; simp only [regs]; omega) (Or.inr (by omega))]
    rw [← Nat.add_assoc] at e
    exact wK_eq_zeroL.1 e
  · rw [zf3 x hx (by rcases hx2 with h | h <;> [left; right] <;> omega), zf2 x hx hx2, zf1 x hx hx2]

theorem laneTailL (I : Array Word) (t : St) (ht : Lvm.X.Inv t.M) {N ℓ B : ℕ} {S : List ℕ} {y : ℕ → BF64}
    (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 27) (hRoom : extra + 1536 * N ≤ 4096 + 2^ℓ) (hB : regs ≤ B) (hsz : fdEnd B ℓ ≤ t.M.size)
    (h64 : fdEnd B ℓ < 2 ^ 64)
    (L1 : ∀ v < N, ∀ b < 3, ∀ i < 512, rdK t.M (tbA B + extra + 1536 * v + b * 512 + i) = wAt point N v (i * 2^(9*b)))
    (L4 : ∀ j < 2 ^ ℓ, rdK t.M (iA B ℓ + j) = (Lvm6.Subfield32.FD.lam N S ℓ (2 ^ ℓ + j))⁻¹)
    (g3 : ∀ j < 2 ^ ℓ, rdK t.M (gA B ℓ + j) = Lvm6.Subfield32.FD.gIn N ℓ S y j)
    (hi3 : ∀ j < 2 ^ ℓ, rd t.M (gA B ℓ + 2 ^ ℓ + j) = 0) :
    (∀ x < 2 ^ ℓ, rdK (semXIR I (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (.seq (bflyNIR N ℓ (tbA B))
      (.seq (fwdNIR N (ℓ + 1) (tbA B)) (.seq (cosIR ℓ B) (.seq (.blk [.const rA0 (toWord (gA B ℓ))])
      (bflyNIR N (ℓ + 1) (tbA B))))))) t).M (outA B ℓ + x) = Lvm6.Subfield32.FD.fd1 N ℓ S y x) ∧
    Lvm.X.Inv (semXIR I (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (.seq (bflyNIR N ℓ (tbA B))
      (.seq (fwdNIR N (ℓ + 1) (tbA B)) (.seq (cosIR ℓ B) (.seq (.blk [.const rA0 (toWord (gA B ℓ))])
      (bflyNIR N (ℓ + 1) (tbA B))))))) t).M ∧
    (∀ x, regs ≤ x → (x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x) →
      rd (semXIR I (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (.seq (bflyNIR N ℓ (tbA B))
      (.seq (fwdNIR N (ℓ + 1) (tbA B)) (.seq (cosIR ℓ B) (.seq (.blk [.const rA0 (toWord (gA B ℓ))])
      (bflyNIR N (ℓ + 1) (tbA B))))))) t).M x = rd t.M x) := by
  have hB' : 256 ≤ B := hB
  have hp : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have hsz' : B + 4096 + 11 * 2 ^ ℓ ≤ t.M.size := hsz
  have h64' : B + 4096 + 11 * 2 ^ ℓ < 2 ^ 64 := h64
  have hNN : N * N ≤ 4096 := Nat.mul_le_mul (by omega : N ≤ 64) (by omega : N ≤ 64)
  have htab : ∀ v < N, ∀ b < 3, ∀ i < 512, extra + 1536 * v + b * 512 + i < 4096 + 2^ℓ := by
    intro v hv b hb i hi; omega
  have hG : gA B ℓ = B + 4096 + 2 * 2 ^ ℓ := rfl
  have hI : iA B ℓ = B + 4096 + 6 * 2 ^ ℓ := rfl
  have hO : outA B ℓ = B + 4096 + 3 * 2 ^ ℓ := rfl
  have hTb : tbA B = B := rfl
  have outG : ∀ x, x < B + 4096 + 2 * 2 ^ ℓ → x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x :=
    fun x hx => Or.inl (by rw [hG]; exact hx)
  have outG' : ∀ x, B + 4096 + 4 * 2 ^ ℓ ≤ x → x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x :=
    fun x hx => Or.inr (by rw [hG, hp]; omega)
  have hrA : ∀ x, regs ≤ x → x ≠ rA0 := fun x hx => Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hx)
  have hTr : ∀ {v b i : ℕ}, regs ≤ tbA B + extra + 1536*v + b*512 + i := by simp only [tbA,regs]; intros; omega
  have hGr : regs ≤ gA B ℓ := by rw [hG]; exact Nat.le_add_right_of_le (Nat.le_add_right_of_le hB)
  have hGr' : ∀ {k : ℕ}, regs ≤ gA B ℓ + k := Nat.le_add_right_of_le hGr
  rw [semXIR_seq]
  have hM4 := inv_sem I (P := .blk [.const rA0 (toWord (gA B ℓ))]) (by simp +decide [WF, Prim.dst, rA0]) ht
  have e4 : ∀ x, x ≠ rA0 → rd (semXIR I (.blk [.const rA0 (toWord (gA B ℓ))]) t).M x = rd t.M x :=
    fun x hx => rdBlk_nw I _ _ (by simp [Prim.dst, Ne.symm hx])
  have hz3 := ht.1; simp only [regs] at hz3
  have a4 : rd (semXIR I (.blk [.const rA0 (toWord (gA B ℓ))]) t).M rA0 = toWord (gA B ℓ) := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    exact rd_set_self (Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))
  have q4 := size_sem I (.blk [.const rA0 (toWord (gA B ℓ))]) t
  generalize semXIR I (.blk [.const rA0 (toWord (gA B ℓ))]) t = s4 at hM4 e4 a4 q4 ⊢
  have hW4 : ∀ v < N, ∀ b < 3, ∀ i < 512, rdK s4.M (tbA B + extra + 1536 * v + b * 512 + i) = wAt point N v (i * 2^(9*b)) :=
    fun v hv b hb i hi => by
      have := htab v hv b hb i hi
      rw [rdK_eq (e4 _ (hrA _ hTr))]; exact L1 v hv b hb i hi
  rw [semXIR_seq]
  obtain ⟨n5, nf5, ni5⟩ := bflyNIR_sem (N := N) I s4 hM4 hN64 (A := gA B ℓ) (tb := tbA B) (ℓ := ℓ)
    (Y := Lvm6.Subfield32.FD.gIn N ℓ S y) (by omega) hGr (by rw [hG]; omega)
    (by rw [hG, q4]; omega) (by rw [hTb]; exact Nat.le_add_right_of_le hB) (by rw [hTb]; omega)
    (Or.inl (by rw [hTb, hG]; omega)) a4 hW4
    (fun i hi => by rw [rdK_eq (e4 _ (hrA _ hGr')), g3 i hi])
  have a5 : rd (semXIR I (bflyNIR N ℓ (tbA B)) s4).M rA0 = toWord (gA B ℓ) := by
    rw [frame I _ s4 (wf_bflyNIR N ℓ _) hM4 rA0 (by decide) (bflyNIR_nw_rA0 N ℓ _), a4]
  have q5 := size_sem I (bflyNIR N ℓ (tbA B)) s4
  generalize semXIR I (bflyNIR N ℓ (tbA B)) s4 = s5 at n5 nf5 ni5 a5 q5 ⊢
  have F5 : ∀ x, regs ≤ x → (x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x) → rd s5.M x = rd t.M x :=
    fun x hx hx2 => by
      rw [nf5 x hx (by rcases hx2 with h | h <;> [left; right] <;> omega), e4 _ (hrA x hx)]
  have hW5 : ∀ v < N, ∀ b < 3, ∀ i < 512, rdK s5.M (tbA B + extra + 1536 * v + b * 512 + i) = wAt point N v (i * 2^(9*b)) :=
    fun v hv b hb i hi => by
      have := htab v hv b hb i hi
      rw [rdK_eq (F5 _ hTr (outG _ (by rw [hTb]; omega)))]; exact L1 v hv b hb i hi
  rw [semXIR_seq]
  obtain ⟨n6, nf6, ni6⟩ := fwdNIR_sem (N := N) I s5 ni5 hN64 (A := gA B ℓ) (tb := tbA B) (ℓ := ℓ + 1)
    (Y := fun i => if i < 2 ^ ℓ then bflyRun point N 0 ℓ (Lvm6.Subfield32.FD.gIn N ℓ S y) i else 0) hN
    hGr (by rw [hG, hp]; omega)
    (by rw [hG, hp, q5, q4]; omega) (by rw [hTb]; exact Nat.le_add_right_of_le hB) (by rw [hTb]; omega)
    (Or.inl (by rw [hTb, hG]; omega)) a5 hW5
    (fun i hi => by
      by_cases h : i < 2 ^ ℓ
      · rw [ite_eq_left h, n5 i h]
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
        rw [ite_eq_right h, rdK_eq (nf5 _ hGr' (Or.inr (by omega))),
          rdK_eq (e4 _ (hrA _ hGr')), rdK, ← Nat.add_assoc,
          hi3 i' (by omega)]
        rfl)
  have q6 := size_sem I (fwdNIR N (ℓ + 1) (tbA B)) s5
  generalize semXIR I (fwdNIR N (ℓ + 1) (tbA B)) s5 = s6 at n6 nf6 ni6 q6 ⊢
  have F6 : ∀ x, regs ≤ x → (x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x) → rd s6.M x = rd t.M x :=
    fun x hx hx2 => by rw [nf6 x hx hx2, F5 x hx hx2]
  rw [semXIR_seq]
  obtain ⟨c7, cf7, ci7⟩ := cosIR_sem I s6 ni6 (E := Lvm6.Subfield32.FD.gEval N ℓ S y)
    (Li := fun j => (Lvm6.Subfield32.FD.lam N S ℓ (2 ^ ℓ + j))⁻¹) hB (by rw [q6, q5, q4]; exact hsz) h64
    (fun i hi => n6 i hi)
    (fun j hj => by rw [rdK_eq (F6 _ (by rw [hI]; simp only [regs]; omega) (outG' _ (by rw [hI]; omega))),
      L4 j hj])
  have q7 := size_sem I (cosIR ℓ B) s6
  generalize semXIR I (cosIR ℓ B) s6 = s7 at c7 cf7 ci7 q7 ⊢
  have F7 : ∀ x, regs ≤ x → (x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x) → rd s7.M x = rd t.M x :=
    fun x hx hx2 => by rw [cf7 x hx hx2, F6 x hx hx2]
  rw [semXIR_seq]
  have hM8 := inv_sem I (P := .blk [.const rA0 (toWord (gA B ℓ))]) (by simp +decide [WF, Prim.dst, rA0]) ci7
  have e8 : ∀ x, x ≠ rA0 → rd (semXIR I (.blk [.const rA0 (toWord (gA B ℓ))]) s7).M x = rd s7.M x :=
    fun x hx => rdBlk_nw I _ _ (by simp [Prim.dst, Ne.symm hx])
  have hz7 := ci7.1; simp only [regs] at hz7
  have a8 : rd (semXIR I (.blk [.const rA0 (toWord (gA B ℓ))]) s7).M rA0 = toWord (gA B ℓ) := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    exact rd_set_self (Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))
  have q8 := size_sem I (.blk [.const rA0 (toWord (gA B ℓ))]) s7
  generalize semXIR I (.blk [.const rA0 (toWord (gA B ℓ))]) s7 = s8 at hM8 e8 a8 q8 ⊢
  have hW8 : ∀ v < N, ∀ b < 3, ∀ i < 512, rdK s8.M (tbA B + extra + 1536 * v + b * 512 + i) = wAt point N v (i * 2^(9*b)) :=
    fun v hv b hb i hi => by
      have := htab v hv b hb i hi
      rw [rdK_eq (e8 _ (hrA _ hTr)),
        rdK_eq (F7 _ hTr (outG _ (by rw [hTb]; omega)))]; exact L1 v hv b hb i hi
  obtain ⟨n9, nf9, ni9⟩ := bflyNIR_sem (N := N) I s8 hM8 hN64 (A := gA B ℓ) (tb := tbA B) (ℓ := ℓ + 1)
    (Y := Lvm6.Subfield32.FD.fCos N ℓ S y) hN hGr (by rw [hG, hp]; omega)
    (by rw [hG, hp, q8, q7, q6, q5, q4]; omega) (by rw [hTb]; exact Nat.le_add_right_of_le hB) (by rw [hTb]; omega)
    (Or.inl (by rw [hTb, hG]; omega)) a8 hW8
    (fun i hi => by
      rw [rdK_eq (e8 _ (hrA _ hGr')), c7 i hi, Lvm6.Subfield32.FD.fCos]
      by_cases h : i < 2 ^ ℓ
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, Nat.add_sub_cancel' (not_lt.1 h)])
  refine ⟨fun x hx => ?_, ni9, fun x hx hx2 => ?_⟩
  · rw [hO, show B + 4096 + 3 * 2 ^ ℓ + x = gA B ℓ + (2 ^ ℓ + x) by rw [hG]; omega, n9 _ (by omega)]
    rfl
  · rw [nf9 x hx (by rw [hp] at hx2; rcases hx2 with h | h <;> [left; right] <;> omega), e8 x (hrA x hx),
      F7 x hx hx2]

theorem laneIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N ℓ B : ℕ} {S : List ℕ} {y : ℕ → BF64}
    (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 27) (hRoom : extra + 1536 * N ≤ 4096 + 2^ℓ) (hB : regs ≤ B) (hsz : fdEnd B ℓ ≤ s.M.size)
    (h64 : fdEnd B ℓ < 2 ^ 64) (hm : S.length ≤ 2 ^ ℓ) (hSn : ∀ j ∈ S, j < 2 ^ ℓ)
    (hL : LamReady N ℓ B S s.M) (hy : ∀ j < 2 ^ ℓ, rdK s.M (yA B ℓ + j) = y j) :
    (∀ x < 2 ^ ℓ, rdK (semXIR I (laneIR N ℓ S.length B) s).M (outA B ℓ + x) = Lvm6.Subfield32.FD.fd1 N ℓ S y x) ∧
    Lvm.X.Inv (semXIR I (laneIR N ℓ S.length B) s).M ∧ (semXIR I (laneIR N ℓ S.length B) s).o = s.o ∧
    ∀ x, regs ≤ x → (x < gA B ℓ ∨ tA B ℓ ≤ x) →
      rd (semXIR I (laneIR N ℓ S.length B) s).M x = rd s.M x := by
  have ho := sem_oL I _ s (hasOut_laneIRL N ℓ S.length B)
  have hB' : 256 ≤ B := hB
  have hp : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have hNN : N * N ≤ 4096 := Nat.mul_le_mul (by omega : N ≤ 64) (by omega : N ≤ 64)
  obtain ⟨g3, hi3, F3, zi3, q3⟩ := laneFrontL I s hM hN hB hsz h64 hm hSn hL hy
  have outG : ∀ x, x < B + 4096 + 2 * 2 ^ ℓ → x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x :=
    fun x hx => Or.inl (by show x < B + 4096 + 2 * 2 ^ ℓ; exact hx)
  obtain ⟨L1, L2, L3, L4⟩ := hL
  rw [laneIR, semXIR_seq, semXIR_seq, semXIR_seq]
  rw [laneIR, semXIR_seq, semXIR_seq, semXIR_seq] at ho
  generalize semXIR I (Lvm6.Subfield32.FD.corrIR ℓ B) (semXIR I (Lvm6.Subfield32.FD.synIR ℓ S.length B) (semXIR I (zeroGIR ℓ B) s)) = t
    at g3 hi3 F3 zi3 q3 ho ⊢
  have htab : ∀ v < N, ∀ b < 3, ∀ i < 512, extra + 1536 * v + b * 512 + i < 4096 + 2^ℓ := by
    intro v hv b hb i hi; omega
  obtain ⟨o1, o2, o3⟩ := laneTailL I t zi3 (S := S) (y := y) hN hN64 hRoom hB (by rw [q3]; exact hsz) h64
    (fun v hv b hb i hi => by
      have := htab v hv b hb i hi
      rw [rdK_eq (F3 _ (by show 256 ≤ B + extra + 1536 * v + b * 512 + i; omega) (outG _ (by show B + extra + 1536 * v + b * 512 + i < _; omega)))]; exact L1 v hv b hb i hi)
    (fun j hj => by
      rw [rdK_eq (F3 _ (by show 256 ≤ B + 4096 + 6 * 2 ^ ℓ + j; omega)
        (Or.inr (by show B + 4096 + 2 * 2 ^ ℓ + 2 ^ (ℓ + 1) ≤ B + 4096 + 6 * 2 ^ ℓ + j; omega))), L4 j hj])
    g3 hi3
  refine ⟨o1, o2, ho, fun x hx hx2 => ?_⟩
  rw [o3 x hx (by
    rcases hx2 with h | h
    · exact Or.inl h
    · exact Or.inr (by show B + 4096 + 2 * 2 ^ ℓ + 2 ^ (ℓ + 1) ≤ x; have : B + 4096 + 4 * 2 ^ ℓ ≤ x := h; omega)),
    F3 x hx (by
    rcases hx2 with h | h
    · exact Or.inl h
    · exact Or.inr (by show B + 4096 + 2 * 2 ^ ℓ + 2 ^ (ℓ + 1) ≤ x; have : B + 4096 + 4 * 2 ^ ℓ ≤ x := h; omega))]

end Wide.Priced
