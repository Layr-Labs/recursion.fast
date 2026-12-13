import Alpha26
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
namespace Wide.Priced
open RecursionFast Finset Lvm.Nb Lvm.X
attribute [local irreducible] entryK storeM
variable {N : ℕ}

theorem wf_fastAlpha (N : ℕ) : WF (fastAlpha N) := by
  simp +decide [fastAlpha, lookup9, WF, Writes, Prim.dst, rBit, rBs, rTa, fAl, fG, uI, uT2, rN2, rC2, cTmp, regs]

theorem loK_fastAlpha : LoK (fastAlpha N) := by
  simp +decide [fastAlpha, lookup9, LoK, Prim.dst, rBit, rBs, rTa, fAl, fG, uI, uT2, rN2, rC2, cTmp, regs]
  
theorem wf_pairNBody (N : ℕ) : WF (pairNBody N) := by
  simp +decide [pairNBody, pairPs, arithIR, fastAlpha, lookup9, addK, WF, Writes, Prim.dst, rQ,
    uX, uT1, uT2, rBs, rAL, rAH, rTa, rBit, uI, rC2, rN2, fAl, fU, fW, fH, fT, fN, fG, cTmp, regs,
    mulK_wf_iff, mulK_writes_iff]
private theorem pairNBody_nw_of {r : ℕ} (hr : r = rA0 ∨ r = rP2 ∨ r = rTr ∨ r = rLv ∨ r = rC1 ∨ r = rN1 ∨
    r = rC3 ∨ r = rN3) : ¬ Writes (pairNBody N) r := by
  have h9 : 9 ≤ r ∧ r ≠ fT := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  simp only [pairNBody, pairPs, arithIR, fastAlpha, lookup9, addK, Writes, Prim.dst,
    mulK_writes_iff h9.1 h9.2, List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff, or_false]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rQ, uX, uT1, uT2, rBs, rAL, rAH, rTa, rBit, uI, rC2, rN2, fAl, fU, fW, fH, fT, fN, fG, cTmp, rA0,
      rP2, rTr, rLv, rC1, rN1, rC3, rN3] <;> decide

theorem pairNBody_nw {r : ℕ} (hr : r = rA0 ∨ r = rP2 ∨ r = rTr ∨ r = rLv ∨ r = rC1 ∨ r = rN1 ∨
    r = rC3 ∨ r = rN3) : ¬ Writes (pairNBody N) r :=
  pairNBody_nw_of hr

/-- **One butterfly**: the pair's low and high elements become `u + α (w + u)` and `w + u`,
`α = Σ_{i<N} [bit_i(base)] T(i)`; nothing else on the heap changes; `q += 1`. -/
theorem pairNBody_sem (I : Array Word) (s : St) (hM : Inv s.M) (hN : N ≤ 27) {A ta l q : ℕ} {pt : ℕ → BF64}
    (hl : l < 64) (hA : regs ≤ A) (hq : q < 2 ^ 64) (hhi : A + hiP l q < 2 ^ 64)
    (hsz : A + hiP l q < s.M.size) (hta : regs ≤ ta) (hta2 : ta + 1536 < 2 ^ 64)
    (hQ : rd s.M rQ = toWord q) (hP2 : rd s.M rP2 = toWord (2 ^ l)) (hA0 : rd s.M rA0 = toWord A)
    (hTr : rd s.M rTr = toWord ta) (hT : ∀ j < 3, ∀ i < 512, rdK s.M (ta + j * 512 + i) = wAt pt N l (i * 2^(9*j))) :
    rdK (semXIR I (pairNBody N) s).M (A + loP l q) = rdK s.M (A + loP l q) +
      wAt pt N l (baseP l q) *
        (rdK s.M (A + hiP l q) + rdK s.M (A + loP l q)) ∧
    rdK (semXIR I (pairNBody N) s).M (A + hiP l q) =
      rdK s.M (A + hiP l q) + rdK s.M (A + loP l q) ∧
    (∀ x, regs ≤ x → x ≠ A + loP l q → x ≠ A + hiP l q →
      rd (semXIR I (pairNBody N) s).M x = rd s.M x) ∧
    rd (semXIR I (pairNBody N) s).M rQ = toWord (q + 1) := by
  have hs := hM.1
  simp only [regs] at hs hA hta
  have hlh := loP_lt_hiP l q
  have hP : 2 ^ l < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hl
  have hbase : baseP l q < 2 ^ 64 := by
    have : baseP l q ≤ loP l q := by simp [loP]
    (clear * - hA hhi hlh this; omega)

  have w1 : WF (.blk pairPs) := by
    simp +decide [pairPs, WF, Prim.dst, uT1, uX, uT2, rBs, rAL, rAH]
  obtain ⟨p1, p2, p3⟩ := pairPs_sem I s hM (A := A) hq hP hQ hP2 hA0
  have hM1 := inv_sem I w1 hM
  have z1 := size_sem I (.blk pairPs) s
  have hH1 := hframe I (.blk pairPs) s (by simp +decide [pairPs, Lo, Prim.dst, regs, uT1, uX,
    uT2, rBs, rAL, rAH])
  have q1 : rd (semXIR I (.blk pairPs) s).M rQ = toWord q := by
    rw [frame I _ s w1 hM _ (by decide) (by simp +decide [pairPs, Writes, Prim.dst, uT1, uX,
      uT2, rBs, rAL, rAH, rQ]), hQ]
  have t1 : rd (semXIR I (.blk pairPs) s).M rTr = toWord ta := by
    rw [frame I _ s w1 hM _ (by decide) (by simp +decide [pairPs, Writes, Prim.dst, uT1, uX,
      uT2, rBs, rAL, rAH, rTr]), hTr]
  rw [pairNBody, semXIR_seq]
  generalize semXIR I (.blk pairPs) s = s1 at p1 p2 p3 hM1 hH1 q1 t1 z1
  have hT1 : ∀ j < 3, ∀ i < 512, rdK s1.M (ta + j * 512 + i) = wAt pt N l (i * 2^(9*j)) := fun j hj i hi => by
    rw [← hT j hj i hi]; exact rdK_eq (hH1 _ (by simp only [regs]; (clear * - hta; omega)))

  have a2 := fastAlpha_wAt I s1 N l pt hM1 hN hbase (by simp only [regs]; (clear * - hta; omega)) hta2 p1 t1 hT1
  have hM2 := inv_sem I (wf_fastAlpha N) hM1
  have z2 := size_sem I (fastAlpha N) s1
  have hH2 := hframeK I (fastAlpha N) s1 (loK_fastAlpha (N := N))
  have nwA : ∀ r, (r = rAL ∨ r = rAH ∨ r = rQ) → rd (semXIR I (fastAlpha N) s1).M r = rd s1.M r :=
    fun r hr => frame I _ s1 (wf_fastAlpha N) hM1 _ (by rcases hr with rfl | rfl | rfl <;> decide) (by
      rcases hr with rfl | rfl | rfl <;>
      simp +decide [fastAlpha, lookup9, Writes, Prim.dst, rBit, uT2, rBs, rTa, fG, fAl, uI, rN2,
        rC2, cTmp, rAL, rAH, rQ, or_false])
  rw [semXIR_seq]
  generalize semXIR I (fastAlpha N) s1 = s2 at a2 hM2 hH2 nwA z2
  have l2 : rd s2.M rAL = toWord (A + loP l q) := (nwA _ (.inl rfl)).trans p2
  have h2 : rd s2.M rAH = toWord (A + hiP l q) := (nwA _ (.inr (.inl rfl))).trans p3
  have q2 : rd s2.M rQ = toWord q := (nwA _ (.inr (.inr rfl))).trans q1
  have hY : ∀ x, regs ≤ x → rd s2.M x = rd s.M x := fun x hx => (hH2 x hx).trans (hH1 x hx)

  obtain ⟨b1, b2⟩ := arith_sem I s2 hM2 (a := A + loP l q) (b := A + hiP l q)
    (by (clear * - hhi hlh; omega)) (by simp only [regs]; (clear * - hA; omega)) (by omega) l2 h2
  have hM3 := inv_sem I wf_arithIR hM2
  have z3 := size_sem I arithIR s2
  have hH3 := hframe I arithIR s2 lo_arithIR
  have nwB : ∀ r, (r = rAL ∨ r = rAH ∨ r = rQ) → rd (semXIR I arithIR s2).M r = rd s2.M r :=
    fun r hr => frame I _ s2 wf_arithIR hM2 _ (by rcases hr with rfl | rfl | rfl <;> decide) (by
      rcases hr with rfl | rfl | rfl <;>
      simp +decide [arithIR, addK, Writes, Prim.dst, fU, fW, fH, fT, fN, rAL, rAH, rQ,
        mulK_writes_iff, or_false])
  have eU : rdK s2.M (A + loP l q) = rdK s.M (A + loP l q) :=
    rdK_eq (hY _ (by simp only [regs]; (clear * - hA; omega)))
  have eW : rdK s2.M (A + hiP l q) = rdK s.M (A + hiP l q) :=
    rdK_eq (hY _ (by simp only [regs]; (clear * - hA; omega)))
  rw [eU, eW, a2] at b1
  rw [eU, eW] at b2
  rw [semXIR_seq]
  generalize semXIR I arithIR s2 = s3 at b1 b2 hM3 hH3 nwB z3
  have l3 : rd s3.M rAL = toWord (A + loP l q) := (nwB _ (.inl rfl)).trans l2
  have h3 : rd s3.M rAH = toWord (A + hiP l q) := (nwB _ (.inr (.inl rfl))).trans h2
  have q3 : rd s3.M rQ = toWord q := (nwB _ (.inr (.inr rfl))).trans q2

  obtain ⟨c1, c2, hM4⟩ := store_sem I s3 hM3 (p := rAL) (v := fN) (x := A + loP l q)
    (by decide) (by decide) l3 (by simp only [regs]; (clear * - hA; omega)) (by (clear * - hhi hlh; omega)) (by (clear * - hsz hlh z1 z2 z3; omega))
  have z4 := size_sem I (.store rAL fN) s3
  rw [semXIR_seq]
  generalize semXIR I (.store rAL fN) s3 = s4 at c1 c2 hM4 z4
  have hT4 : cTmp = 4 := rfl
  have hr4 : ∀ r, r < 256 → r ≠ cTmp → rd s4.M r = rd s3.M r := fun r hr h2 =>
    c2 r (by (clear * - hA hhi hr; omega)) h2
  have h4 : rd s4.M rAH = toWord (A + hiP l q) := (hr4 _ (by decide) (by decide)).trans h3
  have q4 : rd s4.M rQ = toWord q := (hr4 _ (by decide) (by decide)).trans q3
  have f4 : rdK s4.M fH = rdK s3.M fH := rdK_eq (hr4 _ (by decide) (by decide))
  obtain ⟨d1, d2, hM5⟩ := store_sem I s4 hM4 (p := rAH) (v := fH) (x := A + hiP l q)
    (by decide) (by decide) h4 (by simp only [regs]; (clear * - hA; omega)) (by omega) (by (clear * - hsz z1 z2 z3 z4; omega))
  rw [semXIR_seq]
  generalize semXIR I (.store rAH fH) s4 = s5 at d1 d2 hM5
  have hr5 : ∀ r, r < 256 → r ≠ cTmp → rd s5.M r = rd s4.M r := fun r hr h2 =>
    d2 r (by (clear * - hA hr; omega)) h2

  have e6 : ∀ x, x ≠ rQ → rd (semXIR I (.blk [.op .add rQ rQ cOne]) s5).M x = rd s5.M x :=
    fun x hx => rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact fun h => hx h.symm)
  refine ⟨?_, ?_, fun x hx x1 x2 => ?_, ?_⟩
  · rw [rdK_eq (e6 _ (by simp only [rQ]; (clear * - hA; omega))), rdK_eq (d2 _ (by (clear * - hlh; omega)) (by (clear * - hA hhi hT4; omega))),
      rdK_eq c1, b1]
  · rw [rdK_eq (e6 _ (by simp only [rQ]; (clear * - hA; omega))), rdK_eq d1, f4, b2]
  · simp only [regs] at hx
    rw [e6 _ (by simp only [rQ]; (clear * - hx; omega)), d2 _ x2 (by (clear * - hT4 hx; omega)), c2 _ x1 (by (clear * - hT4 hx; omega)),
      hH3 x (by simp only [regs]; (clear * - hx; omega)), hY x (by simp only [regs]; (clear * - hx; omega))]
  · have hs5 := hM5.1
    simp only [regs] at hs5
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rQ]; (clear * - hs5; omega)), hr5 _ (by decide) (by decide), q4,
      hr5 _ (by decide) (by decide), show rd s4.M cOne = 1 from hM4.2 0 (by decide)]
    exact add_one_toWord q
theorem wf_fpairNBody (N : ℕ) : WF (fpairNBody N) := by
  simp +decide [fpairNBody, pairPs, farithIR, fastAlpha, lookup9, addK, WF, Writes, Prim.dst,
    rQ, uX, uT1, uT2, rBs, rAL, rAH, rTa, rBit, uI, rC2, rN2, fAl, fU, fW, fH, fT, fN, fG, cTmp,
    regs, mulK_wf_iff, mulK_writes_iff]

/-- Proof help for `fpairNBody_nw` (kept separate so that `fpairNBody_nw` itself has no `_simp_` auxiliaries). -/
private theorem fpairNBody_nw_of {r : ℕ} (hr : r = rA0 ∨ r = rP2 ∨ r = rTr ∨ r = rLv ∨ r = rC1 ∨ r = rN1 ∨
    r = rC3 ∨ r = rN3 ∨ r = rKf ∨ r = rTbf) : ¬ Writes (fpairNBody N) r := by
  have h9 : 9 ≤ r ∧ r ≠ fT := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  simp only [fpairNBody, pairPs, farithIR, fastAlpha, lookup9, addK, Writes, Prim.dst,
    mulK_writes_iff h9.1 h9.2, List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff, or_false]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rQ, uX, uT1, uT2, rBs, rAL, rAH, rTa, rBit, uI, rC2, rN2, fAl, fU, fW, fH, fT, fN, fG, cTmp, rA0,
      rP2, rTr, rLv, rC1, rN1, rC3, rN3, rKf, rTbf] <;> decide

theorem fpairNBody_nw {r : ℕ} (hr : r = rA0 ∨ r = rP2 ∨ r = rTr ∨ r = rLv ∨ r = rC1 ∨ r = rN1 ∨
    r = rC3 ∨ r = rN3 ∨ r = rKf ∨ r = rTbf) : ¬ Writes (fpairNBody N) r :=
  fpairNBody_nw_of hr

/-- **One forward butterfly**: the pair's low and high elements become `u + α w` and
`u + α w + w`, `α = Σ_{i<N} [bit_i(base)] T(i)`; nothing else on the heap changes; `q += 1`. -/
theorem fpairNBody_sem (I : Array Word) (s : St) (hM : Inv s.M) (hN : N ≤ 27) {A ta l q : ℕ} {pt : ℕ → BF64}
    (hl : l < 64) (hA : regs ≤ A) (hq : q < 2 ^ 64) (hhi : A + hiP l q < 2 ^ 64)
    (hsz : A + hiP l q < s.M.size) (hta : regs ≤ ta) (hta2 : ta + 1536 < 2 ^ 64)
    (hQ : rd s.M rQ = toWord q) (hP2 : rd s.M rP2 = toWord (2 ^ l)) (hA0 : rd s.M rA0 = toWord A)
    (hTr : rd s.M rTr = toWord ta) (hT : ∀ j < 3, ∀ i < 512, rdK s.M (ta + j * 512 + i) = wAt pt N l (i * 2^(9*j))) :
    rdK (semXIR I (fpairNBody N) s).M (A + loP l q) = rdK s.M (A + loP l q) +
      wAt pt N l (baseP l q) * rdK s.M (A + hiP l q) ∧
    rdK (semXIR I (fpairNBody N) s).M (A + hiP l q) = rdK s.M (A + loP l q) +
      wAt pt N l (baseP l q) * rdK s.M (A + hiP l q) +
        rdK s.M (A + hiP l q) ∧
    (∀ x, regs ≤ x → x ≠ A + loP l q → x ≠ A + hiP l q →
      rd (semXIR I (fpairNBody N) s).M x = rd s.M x) ∧
    rd (semXIR I (fpairNBody N) s).M rQ = toWord (q + 1) := by
  have hs := hM.1
  simp only [regs] at hs hA hta
  have hlh := loP_lt_hiP l q
  have hP : 2 ^ l < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hl
  have hbase : baseP l q < 2 ^ 64 := by
    have : baseP l q ≤ loP l q := by simp [loP]
    (clear * - hA hhi hlh this; omega)

  have w1 : WF (.blk pairPs) := by
    simp +decide [pairPs, WF, Prim.dst, uT1, uX, uT2, rBs, rAL, rAH]
  obtain ⟨p1, p2, p3⟩ := pairPs_sem I s hM (A := A) hq hP hQ hP2 hA0
  have hM1 := inv_sem I w1 hM
  have z1 := size_sem I (.blk pairPs) s
  have hH1 := hframe I (.blk pairPs) s (by simp +decide [pairPs, Lo, Prim.dst, regs, uT1, uX,
    uT2, rBs, rAL, rAH])
  have q1 : rd (semXIR I (.blk pairPs) s).M rQ = toWord q := by
    rw [frame I _ s w1 hM _ (by decide) (by simp +decide [pairPs, Writes, Prim.dst, uT1, uX,
      uT2, rBs, rAL, rAH, rQ]), hQ]
  have t1 : rd (semXIR I (.blk pairPs) s).M rTr = toWord ta := by
    rw [frame I _ s w1 hM _ (by decide) (by simp +decide [pairPs, Writes, Prim.dst, uT1, uX,
      uT2, rBs, rAL, rAH, rTr]), hTr]
  rw [fpairNBody, semXIR_seq]
  generalize semXIR I (.blk pairPs) s = s1 at p1 p2 p3 hM1 hH1 q1 t1 z1
  have hT1 : ∀ j < 3, ∀ i < 512, rdK s1.M (ta + j * 512 + i) = wAt pt N l (i * 2^(9*j)) := fun j hj i hi => by
    rw [← hT j hj i hi]; exact rdK_eq (hH1 _ (by simp only [regs]; (clear * - hta; omega)))

  have a2 := fastAlpha_wAt I s1 N l pt hM1 hN hbase (by simp only [regs]; (clear * - hta; omega)) hta2 p1 t1 hT1
  have hM2 := inv_sem I (wf_fastAlpha N) hM1
  have z2 := size_sem I (fastAlpha N) s1
  have hH2 := hframeK I (fastAlpha N) s1 (loK_fastAlpha (N := N))
  have nwA : ∀ r, (r = rAL ∨ r = rAH ∨ r = rQ) → rd (semXIR I (fastAlpha N) s1).M r = rd s1.M r :=
    fun r hr => frame I _ s1 (wf_fastAlpha N) hM1 _ (by rcases hr with rfl | rfl | rfl <;> decide) (by
      rcases hr with rfl | rfl | rfl <;>
      simp +decide [fastAlpha, lookup9, Writes, Prim.dst, rBit, uT2, rBs, rTa, fG, fAl, uI, rN2,
        rC2, cTmp, rAL, rAH, rQ, or_false])
  rw [semXIR_seq]
  generalize semXIR I (fastAlpha N) s1 = s2 at a2 hM2 hH2 nwA z2
  have l2 : rd s2.M rAL = toWord (A + loP l q) := (nwA _ (.inl rfl)).trans p2
  have h2 : rd s2.M rAH = toWord (A + hiP l q) := (nwA _ (.inr (.inl rfl))).trans p3
  have q2 : rd s2.M rQ = toWord q := (nwA _ (.inr (.inr rfl))).trans q1
  have hY : ∀ x, regs ≤ x → rd s2.M x = rd s.M x := fun x hx => (hH2 x hx).trans (hH1 x hx)

  obtain ⟨b1, b2⟩ := farith_sem I s2 hM2 (a := A + loP l q) (b := A + hiP l q)
    (by (clear * - hhi hlh; omega)) (by simp only [regs]; (clear * - hA; omega)) (by omega) l2 h2
  have hM3 := inv_sem I wf_farithIR hM2
  have z3 := size_sem I farithIR s2
  have hH3 := hframe I farithIR s2 lo_farithIR
  have nwB : ∀ r, (r = rAL ∨ r = rAH ∨ r = rQ) → rd (semXIR I farithIR s2).M r = rd s2.M r :=
    fun r hr => frame I _ s2 wf_farithIR hM2 _ (by rcases hr with rfl | rfl | rfl <;> decide) (by
      rcases hr with rfl | rfl | rfl <;>
      simp +decide [farithIR, addK, Writes, Prim.dst, fU, fW, fH, fT, fN, rAL, rAH, rQ,
        mulK_writes_iff, or_false])
  have eU : rdK s2.M (A + loP l q) = rdK s.M (A + loP l q) :=
    rdK_eq (hY _ (by simp only [regs]; (clear * - hA; omega)))
  have eW : rdK s2.M (A + hiP l q) = rdK s.M (A + hiP l q) :=
    rdK_eq (hY _ (by simp only [regs]; (clear * - hA; omega)))
  rw [eU, eW, a2] at b1
  rw [eU, eW, a2] at b2
  rw [semXIR_seq]
  generalize semXIR I farithIR s2 = s3 at b1 b2 hM3 hH3 nwB z3
  have l3 : rd s3.M rAL = toWord (A + loP l q) := (nwB _ (.inl rfl)).trans l2
  have h3 : rd s3.M rAH = toWord (A + hiP l q) := (nwB _ (.inr (.inl rfl))).trans h2
  have q3 : rd s3.M rQ = toWord q := (nwB _ (.inr (.inr rfl))).trans q2

  obtain ⟨c1, c2, hM4⟩ := store_sem I s3 hM3 (p := rAL) (v := fN) (x := A + loP l q)
    (by decide) (by decide) l3 (by simp only [regs]; (clear * - hA; omega)) (by (clear * - hhi hlh; omega)) (by (clear * - hsz hlh z1 z2 z3; omega))
  have z4 := size_sem I (.store rAL fN) s3
  rw [semXIR_seq]
  generalize semXIR I (.store rAL fN) s3 = s4 at c1 c2 hM4 z4
  have hT4 : cTmp = 4 := rfl
  have hr4 : ∀ r, r < 256 → r ≠ cTmp → rd s4.M r = rd s3.M r := fun r hr h2 =>
    c2 r (by (clear * - hA hhi hr; omega)) h2
  have h4 : rd s4.M rAH = toWord (A + hiP l q) := (hr4 _ (by decide) (by decide)).trans h3
  have q4 : rd s4.M rQ = toWord q := (hr4 _ (by decide) (by decide)).trans q3
  have f4 : rdK s4.M fH = rdK s3.M fH := rdK_eq (hr4 _ (by decide) (by decide))
  obtain ⟨d1, d2, hM5⟩ := store_sem I s4 hM4 (p := rAH) (v := fH) (x := A + hiP l q)
    (by decide) (by decide) h4 (by simp only [regs]; (clear * - hA; omega)) (by omega) (by (clear * - hsz z1 z2 z3 z4; omega))
  rw [semXIR_seq]
  generalize semXIR I (.store rAH fH) s4 = s5 at d1 d2 hM5
  have hr5 : ∀ r, r < 256 → r ≠ cTmp → rd s5.M r = rd s4.M r := fun r hr h2 =>
    d2 r (by (clear * - hA hr; omega)) h2

  have e6 : ∀ x, x ≠ rQ → rd (semXIR I (.blk [.op .add rQ rQ cOne]) s5).M x = rd s5.M x :=
    fun x hx => rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact fun h => hx h.symm)
  refine ⟨?_, ?_, fun x hx x1 x2 => ?_, ?_⟩
  · rw [rdK_eq (e6 _ (by simp only [rQ]; (clear * - hA; omega))), rdK_eq (d2 _ (by (clear * - hlh; omega)) (by (clear * - hA hhi hT4; omega))),
      rdK_eq c1, b1]
  · rw [rdK_eq (e6 _ (by simp only [rQ]; (clear * - hA; omega))), rdK_eq d1, f4, b2]
  · simp only [regs] at hx
    rw [e6 _ (by simp only [rQ]; (clear * - hx; omega)), d2 _ x2 (by (clear * - hT4 hx; omega)), c2 _ x1 (by (clear * - hT4 hx; omega)),
      hH3 x (by simp only [regs]; (clear * - hx; omega)), hY x (by simp only [regs]; (clear * - hx; omega))]
  · have hs5 := hM5.1
    simp only [regs] at hs5
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rQ]; (clear * - hs5; omega)), hr5 _ (by decide) (by decide), q4,
      hr5 _ (by decide) (by decide), show rd s4.M cOne = 1 from hM4.2 0 (by decide)]
    exact add_one_toWord q

end Wide.Priced
