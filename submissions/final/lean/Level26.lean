import Pair26
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
namespace Wide.Priced
open RecursionFast Finset Lvm.Nb Lvm.X Lvm6.Subfield32.Machine Lvm6.Subfield32
attribute [local irreducible] entryK storeM
variable {N : ℕ}
theorem levelNIR_nw {r : ℕ} (hr : r = rA0 ∨ r = rLv ∨ r = rTr ∨ r = rC3 ∨ r = rN3) (ℓ : ℕ) :
    ¬ Writes ((levelNIR N ℓ)) r := by
  intro h
  simp only [levelNIR, Writes] at h
  rcases h with ⟨p, hp, he⟩ | h | h | h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp [Prim.dst, rQ, rP2, rN1, rA0, rLv, rTr, rC3, rN3] at he
  · rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [rC1, rA0, rLv, rTr, rC3, rN3] at h
  · rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [cTmp, rA0, rLv, rTr, rC3, rN3] at h
  · exact pairNBody_nw (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp) h
theorem flevelNIR_nw {r : ℕ} (hr : r = rA0 ∨ r = rKf ∨ r = rTbf ∨ r = rC3 ∨ r = rN3) (ℓ : ℕ) :
    ¬ Writes ((flevelNIR N ℓ)) r := by
  intro h
  simp only [flevelNIR, Writes] at h
  rcases h with ⟨p, hp, he⟩ | h | h | h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp [Prim.dst, rQ, rP2, rN1, rA0, rKf, rTbf, rC3, rN3] at he
  · rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [rC1, rA0, rKf, rTbf, rC3, rN3] at h
  · rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [cTmp, rA0, rKf, rTbf, rC3, rN3] at h
  · exact fpairNBody_nw (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp) h
theorem levelNIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 27) {A ta ℓ l : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hl : l < ℓ) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64)
    (hsz : A + 2 ^ ℓ ≤ s.M.size) (hta : regs ≤ ta) (hta2 : ta + 1536 < 2 ^ 64)
    (hdisj : ta + 1536 ≤ A ∨ A + 2 ^ ℓ ≤ ta)
    (hLv : rd s.M rLv = toWord l) (hA0 : rd s.M rA0 = toWord A) (hTr : rd s.M rTr = toWord ta)
    (hT : ∀ b < 3, ∀ i < 512, rdK s.M (ta + b * 512 + i) = wAt point N l (i * 2^(9*b)))
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I ((levelNIR N ℓ)) s).M (A + i) = bflyLevel point N 0 l Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I ((levelNIR N ℓ)) s).M x = rd s.M x) ∧
    (semXIR I ((levelNIR N ℓ)) s).M.size = s.M.size := by
  have hs := hM.1
  simp only [regs] at hs hA hta
  have hP1 : 2 ^ (ℓ - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by (clear * - hN hℓ hl; omega))
  have hPl : l * 1 < 64 := by (clear * - hN hℓ hl; omega)
  have w0 : WF (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1)))]) := by
    simp +decide [WF, Prim.dst, rQ, rP2, rN1, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - 1)))]) s
  have hH0 := hframe I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - 1)))]) s (by simp +decide [Lo, Prim.dst, regs, rQ, rP2, rN1,
      List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true])
  have r0 : rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rQ = toWord 0 ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rP2 = toWord (2 ^ l) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rN1 = toWord (2 ^ (ℓ - 1)) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rA0 = toWord A ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rTr = toWord ta := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rQ, rP2, rN1]; (clear * - s N I A ta ℓ l hs z0; omega))) only
      [rd_set_self, rd_set_ne]
    · rfl
    · rw [hLv, show rd s.M cOne = toWord 1 from hM.2 0 (by decide), shl_toWord (by (clear * - hPl; omega))
        (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by (clear * - hPl; omega))), Nat.one_mul]
    · exact hA0
    · exact hTr
  rw [levelNIR, semXIR_seq]
  generalize semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - 1)))]) s = s0 at hM0 z0 hH0 r0
  obtain ⟨q0, p0, n0, a0, t0⟩ := r0
  rw [loopK_eq I (pairNBody N) s0 hM0 (by decide) (by decide) (by decide) n0, toNat_toWord hP1]
  have hE : ∀ i, i ≠ rC1 → i ≠ cTmp → rd (entryK rC1 rN1 (toWord (2 ^ (ℓ - 1))) s0.M) i =
      rd s0.M i := fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c := rC1) (n := rN1) (K := toWord (2 ^ (ℓ - 1))) hM0 (by decide)
  let P : ℕ → St → Prop := fun j s' => Lvm.X.Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rQ = toWord j ∧ rd s'.M rP2 = toWord (2 ^ l) ∧ rd s'.M rA0 = toWord A ∧
    rd s'.M rTr = toWord ta ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
    ∀ i < 2 ^ ℓ, rdK s'.M (A + i) =
      if pairOf l i < j then bflyLevel point N 0 l Y i else Y i
  have nwP : ∀ r, (r = rA0 ∨ r = rP2 ∨ r = rTr) → ∀ s', Lvm.X.Inv s'.M →
      rd (decS rC1 (semXIR I (pairNBody N) s')).M r = rd s'.M r := fun r hr s' hs' => by
    rw [rd_decS (by rcases hr with rfl | rfl | rfl <;> decide)]
    exact frame I _ s' (wf_pairNBody N) hs' _ (by rcases hr with rfl | rfl | rfl <;> decide)
      (pairNBody_nw (by rcases hr with rfl | rfl | rfl <;> simp))
  have step : ∀ j s', j < 2 ^ (ℓ - 1) → P j s' → P (j + 1) (decS rC1 (semXIR I (pairNBody N) s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    have hhi := hiP_lt hl hj
    have hlh := loP_lt_hiP l j
    have hT' : ∀ b < 3, ∀ i < 512, rdK s'.M (ta + b * 512 + i) = wAt point N l (i * 2^(9*b)) := fun b hb i hi => by
      rw [← hT b hb i hi]
      exact rdK_eq (i7 _ (by simp only [regs]; (clear * - hta; omega)) (by (clear * - hdisj hi hb; omega)))
    obtain ⟨e1, e2, e3, e4⟩ := pairNBody_sem I s' i1 hN (A := A)
      (pt := point)
      (by (clear * - hPl; omega)) (by simp only [regs]; omega) (by (clear * - hP1 hj; omega)) (by (clear * - hA2 hhi; omega)) (by (clear * - hsz z0 i2 hhi; omega))
      (by simp only [regs]; (clear * - hta; omega)) hta2 i3 i4 i5 i6 hT'
    have hd : ∀ x, x ≠ rC1 → rd (decS rC1 (semXIR I (pairNBody N) s')).M x =
        rd (semXIR I (pairNBody N) s').M x := fun x hx => rd_decS (Ne.symm hx) _
    have hlo' := i8 _ (by (clear * - hhi hlh; omega) : loP l j < 2 ^ ℓ)
    have hhi' := i8 _ hhi
    rw [pairOf_loP, ite_eq_right (lt_irrefl j)] at hlo'
    rw [pairOf_hiP, ite_eq_right (lt_irrefl j)] at hhi'
    refine ⟨by (try dsimp only); exact inv_decS (inv_sem I (wf_pairNBody N) i1) (by decide), by rw [size_decS, size_sem, i2], ?_,
      (nwP _ (.inr (.inl rfl)) s' i1).trans i4, (nwP _ (.inl rfl) s' i1).trans i5,
      (nwP _ (.inr (.inr rfl)) s' i1).trans i6, fun x hx hx2 => ?_, fun i hi => ?_⟩
    · rw [hd _ (by decide), e4]
    · simp only [regs] at hx
      rw [hd _ (by simp only [rC1]; (clear * - hx; omega)), e3 x (by simp only [regs]; omega) (by (clear * - hhi hlh hx2; omega))
        (by (clear * - hhi hx2; omega)), i7 x (by simp only [regs]; omega) hx2]
    · rw [rdK_eq (hd _ (by simp only [rC1, regs] at *; (clear * - hA; omega)))]
      by_cases hq : pairOf l i = j
      · rw [ite_eq_left (by (clear * - hq; omega))]
        rcases pair_cases hq with rfl | rfl
        · rw [e1, hlo', hhi', bflyLevel_lo]
        · rw [e2, hlo', hhi', bflyLevel_hi]
      · have hil : i ≠ loP l j := fun h => hq (by rw [h, pairOf_loP])
        have hih : i ≠ hiP l j := fun h => hq (by rw [h, pairOf_hiP])
        rw [rdK_eq (e3 _ (by simp only [regs]; (clear * - hA; omega)) (by (clear * - hlh hil hih; omega)) (by (clear * - hih; omega))), i8 i hi]
        by_cases hlt : pairOf l i < j
        · rw [ite_eq_left hlt, ite_eq_left (by (clear * - hlt; omega))]
        · rw [ite_eq_right hlt, ite_eq_right (by (clear * - hlh hq hil hih hlt; omega))]
  have hP0 : P 0 ⟨entryK rC1 rN1 (toWord (2 ^ (ℓ - 1))) s0.M, s0.o⟩ := by
    refine ⟨by dsimp only; exact hME, by simp only [size_entryK, z0], ?_, ?_, ?_, ?_, fun x hx _ => ?_, fun i hi => ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide), q0]
    · dsimp only; rw [hE _ (by decide) (by decide), p0]
    · dsimp only; rw [hE _ (by decide) (by decide), a0]
    · dsimp only; rw [hE _ (by decide) (by decide), t0]
    · dsimp only
      rw [hE _ (by simp only [rC1, regs] at *; (clear * - hx; omega)) (by simp only [cTmp, regs] at *; (clear * - hx; omega)),
        hH0 x hx]
    · dsimp only
      rw [ite_eq_right (Nat.not_lt_zero _), ← hY i hi]
      exact rdK_eq ((hE _ (by simp only [rC1]; (clear * - hA; omega)) (by simp only [cTmp]; (clear * - hA; omega))).trans
        (hH0 _ (by simp only [regs]; (clear * - hA; omega))))
  have := iterL_ind (f := semXIR I (pairNBody N)) (c := rC1) (m := 2 ^ (ℓ - 1)) P step (2 ^ (ℓ - 1)) 0
    _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - ℓ; omega))) hP0
  rw [Nat.zero_add] at this
  obtain ⟨-, z, -, -, -, -, f7, f8⟩ := this
  refine ⟨fun i hi => ?_, f7, z⟩
  rw [f8 i hi, ite_eq_left (pairOf_lt hl hi)]

theorem flevelNIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 27) {A ta ℓ l : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hl : l < ℓ) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64)
    (hsz : A + 2 ^ ℓ ≤ s.M.size) (hta : regs ≤ ta) (hta2 : ta + 1536 < 2 ^ 64)
    (hdisj : ta + 1536 ≤ A ∨ A + 2 ^ ℓ ≤ ta)
    (hLv : rd s.M rLv = toWord l) (hA0 : rd s.M rA0 = toWord A) (hTr : rd s.M rTr = toWord ta)
    (hT : ∀ b < 3, ∀ i < 512, rdK s.M (ta + b * 512 + i) = wAt point N l (i * 2^(9*b)))
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I ((flevelNIR N ℓ)) s).M (A + i) = fwdLevel point N l Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I ((flevelNIR N ℓ)) s).M x = rd s.M x) ∧
    (semXIR I ((flevelNIR N ℓ)) s).M.size = s.M.size := by
  have hs := hM.1
  simp only [regs] at hs hA hta
  have hP1 : 2 ^ (ℓ - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by (clear * - hN hℓ hl; omega))
  have hPl : l * 1 < 64 := by (clear * - hN hℓ hl; omega)
  have w0 : WF (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1)))]) := by
    simp +decide [WF, Prim.dst, rQ, rP2, rN1, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - 1)))]) s
  have hH0 := hframe I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - 1)))]) s (by simp +decide [Lo, Prim.dst, regs, rQ, rP2, rN1,
      List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true])
  have r0 : rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rQ = toWord 0 ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rP2 = toWord (2 ^ l) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rN1 = toWord (2 ^ (ℓ - 1)) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rA0 = toWord A ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rTr = toWord ta := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rQ, rP2, rN1]; (clear * - s N I A ta ℓ l hs z0; omega))) only
      [rd_set_self, rd_set_ne]
    · rfl
    · rw [hLv, show rd s.M cOne = toWord 1 from hM.2 0 (by decide), shl_toWord (by (clear * - hPl; omega))
        (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by (clear * - hPl; omega))), Nat.one_mul]
    · exact hA0
    · exact hTr
  rw [flevelNIR, semXIR_seq]
  generalize semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - 1)))]) s = s0 at hM0 z0 hH0 r0
  obtain ⟨q0, p0, n0, a0, t0⟩ := r0
  rw [loopK_eq I (fpairNBody N) s0 hM0 (by decide) (by decide) (by decide) n0, toNat_toWord hP1]
  have hE : ∀ i, i ≠ rC1 → i ≠ cTmp → rd (entryK rC1 rN1 (toWord (2 ^ (ℓ - 1))) s0.M) i =
      rd s0.M i := fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c := rC1) (n := rN1) (K := toWord (2 ^ (ℓ - 1))) hM0 (by decide)
  let P : ℕ → St → Prop := fun j s' => Lvm.X.Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rQ = toWord j ∧ rd s'.M rP2 = toWord (2 ^ l) ∧ rd s'.M rA0 = toWord A ∧
    rd s'.M rTr = toWord ta ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
    ∀ i < 2 ^ ℓ, rdK s'.M (A + i) = if pairOf l i < j then fwdLevel point N l Y i else Y i
  have nwP : ∀ r, (r = rA0 ∨ r = rP2 ∨ r = rTr) → ∀ s', Lvm.X.Inv s'.M →
      rd (decS rC1 (semXIR I (fpairNBody N) s')).M r = rd s'.M r := fun r hr s' hs' => by
    rw [rd_decS (by rcases hr with rfl | rfl | rfl <;> decide)]
    exact frame I _ s' (wf_fpairNBody N) hs' _ (by rcases hr with rfl | rfl | rfl <;> decide)
      (fpairNBody_nw (by rcases hr with rfl | rfl | rfl <;> simp))
  have step : ∀ j s', j < 2 ^ (ℓ - 1) → P j s' →
      P (j + 1) (decS rC1 (semXIR I (fpairNBody N) s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    have hhi := hiP_lt hl hj
    have hlh := loP_lt_hiP l j
    have hT' : ∀ b < 3, ∀ i < 512, rdK s'.M (ta + b * 512 + i) = wAt point N l (i * 2^(9*b)) := fun b hb i hi => by
      rw [← hT b hb i hi]
      exact rdK_eq (i7 _ (by simp only [regs]; (clear * - hta; omega)) (by (clear * - hdisj hi hb; omega)))
    obtain ⟨e1, e2, e3, e4⟩ := fpairNBody_sem (hN := hN) I s' i1 (A := A)
      (pt := point)
      (by (clear * - hPl; omega)) (by simp only [regs]; omega) (by (clear * - hP1 hj; omega)) (by (clear * - hA2 hhi; omega)) (by (clear * - hsz z0 i2 hhi; omega))
      (by simp only [regs]; (clear * - hta; omega)) hta2 i3 i4 i5 i6 hT'
    have hd : ∀ x, x ≠ rC1 → rd (decS rC1 (semXIR I (fpairNBody N) s')).M x =
        rd (semXIR I (fpairNBody N) s').M x := fun x hx => rd_decS (Ne.symm hx) _
    have hlo' := i8 _ (by (clear * - hhi hlh; omega) : loP l j < 2 ^ ℓ)
    have hhi' := i8 _ hhi
    rw [pairOf_loP, ite_eq_right (lt_irrefl j)] at hlo'
    rw [pairOf_hiP, ite_eq_right (lt_irrefl j)] at hhi'
    refine ⟨by (try dsimp only); exact inv_decS (inv_sem I (wf_fpairNBody N) i1) (by decide), by rw [size_decS, size_sem, i2], ?_,
      (nwP _ (.inr (.inl rfl)) s' i1).trans i4, (nwP _ (.inl rfl) s' i1).trans i5,
      (nwP _ (.inr (.inr rfl)) s' i1).trans i6, fun x hx hx2 => ?_, fun i hi => ?_⟩
    · rw [hd _ (by decide), e4]
    · simp only [regs] at hx
      rw [hd _ (by simp only [rC1]; (clear * - hx; omega)), e3 x (by simp only [regs]; omega) (by (clear * - hhi hlh hx2; omega))
        (by (clear * - hhi hx2; omega)), i7 x (by simp only [regs]; omega) hx2]
    · rw [rdK_eq (hd _ (by simp only [rC1, regs] at *; (clear * - hA; omega)))]
      by_cases hq : pairOf l i = j
      · rw [ite_eq_left (by (clear * - hq; omega))]
        rcases pair_cases hq with rfl | rfl
        · rw [e1, hlo', hhi', fwdLevel_lo]
        · rw [e2, hlo', hhi', fwdLevel_hi]
      · have hil : i ≠ loP l j := fun h => hq (by rw [h, pairOf_loP])
        have hih : i ≠ hiP l j := fun h => hq (by rw [h, pairOf_hiP])
        rw [rdK_eq (e3 _ (by simp only [regs]; (clear * - hA; omega)) (by (clear * - hlh hil hih; omega)) (by (clear * - hih; omega))), i8 i hi]
        by_cases hlt : pairOf l i < j
        · rw [ite_eq_left hlt, ite_eq_left (by (clear * - hlt; omega))]
        · rw [ite_eq_right hlt, ite_eq_right (by (clear * - hlh hq hil hih hlt; omega))]
  have hP0 : P 0 ⟨entryK rC1 rN1 (toWord (2 ^ (ℓ - 1))) s0.M, s0.o⟩ := by
    refine ⟨by dsimp only; exact hME, by simp only [size_entryK, z0], ?_, ?_, ?_, ?_, fun x hx _ => ?_, fun i hi => ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide), q0]
    · dsimp only; rw [hE _ (by decide) (by decide), p0]
    · dsimp only; rw [hE _ (by decide) (by decide), a0]
    · dsimp only; rw [hE _ (by decide) (by decide), t0]
    · dsimp only
      rw [hE _ (by simp only [rC1, regs] at *; (clear * - hx; omega)) (by simp only [cTmp, regs] at *; (clear * - hx; omega)),
        hH0 x hx]
    · dsimp only
      rw [ite_eq_right (Nat.not_lt_zero _), ← hY i hi]
      exact rdK_eq ((hE _ (by simp only [rC1]; (clear * - hA; omega)) (by simp only [cTmp]; (clear * - hA; omega))).trans
        (hH0 _ (by simp only [regs]; (clear * - hA; omega))))
  have := iterL_ind (f := semXIR I (fpairNBody N)) (c := rC1) (m := 2 ^ (ℓ - 1)) P step (2 ^ (ℓ - 1))
    0 _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - ℓ; omega))) hP0
  rw [Nat.zero_add] at this
  obtain ⟨-, z, -, -, -, -, f7, f8⟩ := this
  refine ⟨fun i hi => ?_, f7, z⟩
  rw [f8 i hi, ite_eq_left (pairOf_lt hl hi)]

end Wide.Priced
