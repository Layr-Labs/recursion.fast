-- lvm6 X8a (F-X7b-3, IDX): level 0's `K → E2` expansion for DESCENDING `Mask54` (54 live slots,
-- 10 masked quarter-slots `{18, 19, 22, 23, 26, 27, 30, 31, 62, 63}`).
import Lvm6XDescSbL
import Lvm6WhirLanes

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

/-- **IDX's shift lemma**: W1's row read at `rowIdx s` reads word `rowIdx s - 10` of the 54-word leaf when
`10 ≤ rowIdx s` and `z` (zero) at the 10 padding indices `{0..9}` (quarter-slots `{18,19,22,23,26,27,30,31,62,63}`). -/
theorem getD_pad_shift {α : Type} (r : List α) (z : α) {s : ℕ} (_hs : s < 64) :
    (List.replicate 10 z ++ r).getD (Lvm6.Whir.rowIdx s) z =
      if 10 ≤ Lvm6.Whir.rowIdx s then r.getD (Lvm6.Whir.rowIdx s - 10) z else z := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate]
  split_ifs with h1 h2
  · omega
  · simp only [List.getElem?_replicate, h1, ↓reduceIte, Option.getD_some]
  · rfl
  · omega

/-! ## The program -/

/-- The source pointer. -/ def xS : ℕ := 190
/-- The destination pointer. -/ def xD : ℕ := 191
/-- A word. -/ def xV : ℕ := 192
/-- `2`. -/ def x2 : ℕ := 193
/-- `108`. -/ def x92 : ℕ := 194
/-- `4`. -/ def x36 : ℕ := 195
/-- The position loop's counter. -/ def xC1 : ℕ := 196
/-- Its count. -/ def xN1 : ℕ := 197
/-- The slot loop's counter. -/ def xC2 : ℕ := 198
/-- Its count. -/ def xN2 : ℕ := 199

/-- One slot: `M[xD] := M[xS]`, `xS −= 1`, `xD += x2`. -/
def expIn : XIR := .seq (sIR [.ld xV xS]) (.seq (.store xD xV) (sIR [.op .sub xS xS cOne, .op .add xD xD x2]))

/-- One contiguous segment of `K` live slots written at destination stride `step`. -/
def expSeg (K step : ℕ) : XIR :=
  .seq (sIR [.cst xN2 (toWord K), .cst x2 (toWord step)]) (.loopK xC2 xN2 (toWord K) expIn)

/-- Skip two dead `E2` slots (`4` words): `xD += x36` (`x36 = 4`). -/
def expSkip : XIR := sIR [.op .add xD xD x36]

/-- One position (DESCENDING `Mask54`): `0..17` (18), skip `18..19`, `20..21` (2), skip `22..23`,
`24..25` (2), skip `26..27`, `28..29` (2), skip `30..31`, `32..61` (30), then `xS += 108`, `xD += 4` (skip `62..63`). -/
def expOut : XIR :=
  .seq (expSeg 18 2) (.seq expSkip (.seq (expSeg 2 2) (.seq expSkip (.seq (expSeg 2 2)
    (.seq expSkip (.seq (expSeg 2 2) (.seq expSkip (.seq (expSeg 30 2)
      (sIR [.op .add xS xS x92, .op .add xD xD x36])))))))))

/-- The prologue. -/
def expPre (h base buf : ℕ) : List SOp :=
  [.cst xS (toWord (base + 53)), .cst xD (toWord buf), .cst x92 (toWord 108), .cst x36 (toWord 4),
    .cst xN1 (toWord (2 ^ h))]

/-- **Level 0's expansion**: `2^h` positions of 54 `K` words at `base` to 64 `E2` lanes at `buf`, placing zeros at
the 10 masked quarter-slots `{18, 19, 22, 23, 26, 27, 30, 31, 62, 63}`. -/
def expIR (h base buf : ℕ) : XIR :=
  .seq (zeroIR (128 * 2 ^ h) buf) (.seq (sIR (expPre h base buf)) (.loopK xC1 xN1 (toWord (2 ^ h)) expOut))

theorem cost_expIR (h base buf t : ℕ) (hh : 128 * 2 ^ h < 2 ^ 64) :
    cost (expIR h base buf) t = 35 + 2169 * 2 ^ h := by
  have h1 : 2 ^ h < 2 ^ 64 := by omega
  simp only [expIR, expOut, expSkip, expSeg, expIn, expPre, cost, cost_sIR, sCost, cost_zeroIR _ _ t hh, toNat_toWord h1,
    toNat_toWord (show 18 < 2 ^ 64 by norm_num), toNat_toWord (show 2 < 2 ^ 64 by norm_num),
    toNat_toWord (show 30 < 2 ^ 64 by norm_num)]
  ring

theorem ok_expPre (h base buf : ℕ) : ∀ o ∈ expPre h base buf, o.Ok := by
  simp +decide [expPre, SOp.Ok, regs, xS, xD, x92, x36, xN1]

theorem wf_expSeg (K step : ℕ) : WF (expSeg K step) := by
  refine ⟨wf_sIR _ (by simp +decide [SOp.Ok, regs, xN2, x2]),
    ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩⟩
  · simp +decide [expIn, Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul, xS, xD, xV, xC2, cTmp]
  · exact ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xV, xS]), by simp only [WF]; decide,
      wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xS, xD, x2, cOne])⟩

theorem wf_expSkip : WF expSkip :=
  wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xD, x36])

theorem wf_expIR (h base buf : ℕ) : WF (expIR h base buf) := by
  refine ⟨wf_zeroIR .., wf_sIR _ (ok_expPre h base buf), ⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · simp +decide [expOut, expSkip, expSeg, expIn, Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul,
      xN2, x2, xS, xD, xV, xC1, xC2, cTmp]
  · exact ⟨wf_expSeg 18 2, wf_expSkip, wf_expSeg 2 2, wf_expSkip, wf_expSeg 2 2, wf_expSkip,
      wf_expSeg 2 2, wf_expSkip, wf_expSeg 30 2,
      wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xS, x92, xD, x36])⟩

/-! ## The slot loop -/

theorem expA_run (H f : ℕ → Word) {A : ℕ} (hS : f xS = toWord A) (hA : A < 2 ^ 64) (hAr : regs ≤ A) :
    sLd H [.ld xV xS] f ∧ sRun H [.ld xV xS] f xV = H A := by
  replace hS : f 190 = toWord A := hS
  simp only [regs] at hAr
  refine ⟨?_, ?_⟩ <;> simp [sLd, sRun, SOp.LdOk, SOp.step, xV, xS, hS, toNat_toWord hA, regs] <;> omega

theorem expB_run (H f : ℕ → Word) {A D step : ℕ} (hS : f xS = toWord A) (hD : f xD = toWord D)
    (h2 : f x2 = toWord step) (h1 : f cOne = 1) (hA : A < 2 ^ 64) (hA1 : 1 ≤ A) :
    sLd H [.op .sub xS xS cOne, .op .add xD xD x2] f ∧
      sRun H [.op .sub xS xS cOne, .op .add xD xD x2] f xS = toWord (A - 1) ∧
      sRun H [.op .sub xS xS cOne, .op .add xD xD x2] f xD = toWord (D + step) := by
  replace hS : f 190 = toWord A := hS
  replace hD : f 191 = toWord D := hD
  replace h2 : f 193 = toWord step := h2
  replace h1 : f 0 = 1 := h1
  refine ⟨by simp [sLd, SOp.LdOk], ?_, ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, xS, xD, x2, cOne, hS, hD, h2, h1]
    exact sub_toWord hA hA1
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, xS, xD, x2, cOne, hS, hD, h2, h1,
      add_toWord]

/-- **The slot loop**: `M[D + step * k] := M[A − k]` for `k < K`; `xS = A − K`, `xD = D + step * K`. -/
theorem expInner_sem (I : Array Word) (s : St) (hM : Inv s.M) {K step A D : ℕ} (hS : rd s.M xS = toWord A)
    (hD : rd s.M xD = toWord D) (h2 : rd s.M x2 = toWord step) (hN : rd s.M xN2 = toWord K)
    (hK : K < 2 ^ 64) (hstep : 0 < step) (hA : A < 2 ^ 64) (hAr : regs + K ≤ A + 1) (hDr : regs ≤ D)
    (hD2 : D + step * K < 2 ^ 64) (hDs : D + step * K ≤ s.M.size)
    (hdis : A < D ∨ D + step * K + K ≤ A + 1) :
    let s' := semXIR I (.loopK xC2 xN2 (toWord K) expIn) s
    Inv s'.M ∧ s'.M.size = s.M.size ∧ rd s'.M xS = toWord (A - K) ∧ rd s'.M xD = toWord (D + step * K) ∧
      rd s'.M x92 = rd s.M x92 ∧ rd s'.M x36 = rd s.M x36 ∧ rd s'.M x2 = rd s.M x2 ∧
      (∀ k < K, rd s'.M (D + step * k) = rd s.M (A - k)) ∧
      ∀ x, regs ≤ x → (x < D ∨ D + step * K ≤ x ∨ (x - D) % step ≠ 0) → rd s'.M x = rd s.M x := by
  intro s'
  simp only [regs] at hAr hDr
  let P : ℕ → St → Prop := fun k t ↦ Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (A - k) ∧
    rd t.M xD = toWord (D + step * k) ∧ rd t.M x92 = rd s.M x92 ∧ rd t.M x36 = rd s.M x36 ∧ rd t.M x2 = rd s.M x2 ∧
    (∀ k' < k, rd t.M (D + step * k') = rd s.M (A - k')) ∧
    ∀ x, regs ≤ x → (x < D ∨ D + step * k ≤ x ∨ (x - D) % step ≠ 0) → rd t.M x = rd s.M x
  have hE0 : ∀ i, i ≠ xC2 → i ≠ cTmp → rd (entryK xC2 xN2 (toWord K) s.M) i = rd s.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK xC2 xN2 (toWord K) s.M, s.o⟩ := by
    refine ⟨inv_entryK hM (by decide), by simp only [size_entryK], ?_, ?_, ?_, ?_, ?_,
      fun k hk ↦ absurd hk (Nat.not_lt_zero _), fun x hx _ ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), hS, Nat.sub_zero]
    · rw [hE0 _ (by decide) (by decide), hD, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide)]
    · rw [hE0 _ (by decide) (by decide)]
    · rw [hE0 _ (by decide) (by decide)]
    · simp only [regs] at hx
      rw [hE0 _ (by simp only [xC2]; omega) (by simp only [cTmp]; omega)]
  have hstep' : ∀ k t, k < K → P k t → P (k + 1) (decS xC2 (semXIR I expIn t)) := by
    rintro k t hk ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    have ht := i1.1
    simp only [regs] at ht
    have hsk : step * k + step ≤ step * K := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left step hk
    obtain ⟨pa0, pa1⟩ := expA_run (rd t.M) (rd t.M) (A := A - k) i3 (by omega) (by simp only [regs]; omega)
    rw [expIn, semXIR_seq]
    obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd t.M) [.ld xV xS] t (rd t.M) i1 (by simp +decide [SOp.Ok, Trk, regs, xV, xS])
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) pa0
    have z1 := size_sIR I [.ld xV xS] t
    generalize semXIR I (sIR [.ld xV xS]) t = t1 at a1 a2 a3 z1
    have nA : ∀ r, Trk r → r ≠ xV → rd t1.M r = rd t.M r := fun r hr h ↦ by
      rw [a1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
    rw [semXIR_seq]
    obtain ⟨c1, c2, hM2⟩ := store_sem I t1 a3 (p := xD) (v := xV) (x := D + step * k) (by decide) (by decide)
      ((nA _ (trkB (by decide) (by decide)) (by decide)).trans i4) (by simp only [regs]; omega) (by omega)
      (by rw [z1, i2]; omega)
    have z2 := size_sem I (.store xD xV) t1
    generalize semXIR I (.store xD xV) t1 = t2 at c1 c2 hM2 z2
    have r2 : ∀ r, Trk r → r ≠ xV → rd t2.M r = rd t.M r := fun r hr h ↦ by
      have := hr.1
      simp only [regs] at this
      rw [c2 r (by omega) (by rcases hr.2 with h' | h' <;> simp only [cTmp] <;> omega), nA r hr h]
    obtain ⟨pb0, pb1, pb2⟩ := expB_run (rd t2.M) (rd t2.M) (A := A - k) (D := D + step * k) (step := step)
      ((r2 _ (trkB (by decide) (by decide)) (by decide)).trans i3)
      ((r2 _ (trkB (by decide) (by decide)) (by decide)).trans i4)
      (((r2 _ (trkB (by decide) (by decide)) (by decide)).trans i7).trans h2)
      (hM2.2 0 (by decide)) (by omega) (by omega)
    obtain ⟨e1, e2, e3, -⟩ := sIR_sem I (rd t2.M) [.op .sub xS xS cOne, .op .add xD xD x2] t2 (rd t2.M) hM2
      (by simp +decide [SOp.Ok, Trk, regs, xS, xD, x2, cOne]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) pb0
    have z3 := size_sIR I [.op .sub xS xS cOne, .op .add xD xD x2] t2
    generalize semXIR I (sIR [.op .sub xS xS cOne, .op .add xD xD x2]) t2 = t3 at e1 e2 e3 z3
    have hd : ∀ x, x ≠ xC2 → rd (decS xC2 t3).M x = rd t3.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    have nB : ∀ r, Trk r → r ≠ xS → r ≠ xD → rd t3.M r = rd t2.M r := fun r hr h1 h2 ↦ by
      rw [e1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
    have hH : ∀ x, regs ≤ x → x ≠ D + step * k → rd (decS xC2 t3).M x = rd t.M x := fun x hx hx' ↦ by
      simp only [regs] at hx
      rw [hd x (by simp only [xC2]; omega), e2 x (by simp only [regs]; omega),
        c2 x hx' (by simp only [cTmp]; omega), a2 x (by simp only [regs]; omega)]
    have v0 : rd (decS xC2 t3).M (D + step * k) = rd s.M (A - k) := by
      have hdis' : A - k < D ∨ D + step * k ≤ A - k ∨ (A - k - D) % step ≠ 0 := by
        rcases hdis with hdis | hdis
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
      rw [hd _ (by simp only [xC2]; omega), e2 _ (by simp only [regs]; omega), c1,
        a1 _ (trkB (by decide) (by decide)), pa1, i9 _ (by simp only [regs]; omega) hdis']
    refine ⟨inv_decS e3 (by decide), by rw [size_decS, z3, z2, z1, i2], ?_, ?_, ?_, ?_, ?_, fun k' hk' ↦ ?_,
      fun x hx hx' ↦ ?_⟩
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), pb1]; congr 1
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), pb2]; congr 1
      rw [Nat.mul_succ, Nat.add_assoc]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide), i5]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide), i6]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide), i7]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
      · have hlt : step * k' < step * k := Nat.mul_lt_mul_of_pos_left hk' hstep
        rw [hH _ (by simp only [regs]; omega) (by omega), i8 k' hk']
      · exact v0
    · have hne : x ≠ D + step * k := by
        intro heq; subst heq
        rcases hx' with h1 | h1 | h1
        · omega
        · rw [Nat.mul_succ] at h1; omega
        · rw [Nat.add_sub_cancel_left, Nat.mul_mod_right] at h1; exact h1 rfl
      have hx'' : x < D ∨ D + step * k ≤ x ∨ (x - D) % step ≠ 0 := by
        rcases hx' with h1 | h1 | h1
        · exact Or.inl h1
        · rw [Nat.mul_succ] at h1; exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr h1)
      rw [hH x hx hne, i9 x hx hx'']
  exact loopK_run I expIn P s hM (c := xC2) (n := xN2) (K := K) (by decide) (by decide) (by decide) hN hK h0 hstep'

/-- **One expansion segment**: sets `xN2 := K`, `x2 := step`, then runs `expInner_sem`. -/
theorem expSeg_sem (I : Array Word) (s : St) (hM : Inv s.M) {K step A D : ℕ} (hS : rd s.M xS = toWord A)
    (hD : rd s.M xD = toWord D) (hK : K < 2 ^ 64) (hstep : 0 < step) (hA : A < 2 ^ 64)
    (hAr : regs + K ≤ A + 1) (hDr : regs ≤ D) (hD2 : D + step * K < 2 ^ 64) (hDs : D + step * K ≤ s.M.size)
    (hdis : A < D ∨ D + step * K + K ≤ A + 1) :
    let s' := semXIR I (expSeg K step) s
    Inv s'.M ∧ s'.M.size = s.M.size ∧ rd s'.M xS = toWord (A - K) ∧ rd s'.M xD = toWord (D + step * K) ∧
      rd s'.M x92 = rd s.M x92 ∧ rd s'.M x36 = rd s.M x36 ∧
      (∀ k < K, rd s'.M (D + step * k) = rd s.M (A - k)) ∧
      ∀ x, regs ≤ x → (x < D ∨ D + step * K ≤ x ∨ (x - D) % step ≠ 0) → rd s'.M x = rd s.M x := by
  intro s'
  simp only [s', expSeg, semXIR_seq]
  obtain ⟨b1, b2, b3, -⟩ := sIR_sem I (rd s.M) [.cst xN2 (toWord K), .cst x2 (toWord step)] s (rd s.M) hM
    (by simp +decide [SOp.Ok, regs, xN2, x2]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by simp [sLd, SOp.LdOk])
  have z1 := size_sIR I [.cst xN2 (toWord K), .cst x2 (toWord step)] s
  generalize semXIR I (sIR [.cst xN2 (toWord K), .cst x2 (toWord step)]) s = t1 at b1 b2 b3 z1
  have n1 : ∀ r, Trk r → r ≠ xN2 → r ≠ x2 → rd t1.M r = rd s.M r := fun r hr h1 h2 ↦ by
    rw [b1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
  have hN1 : rd t1.M xN2 = toWord K := by
    rw [b1 _ (trkB (by decide) (by decide))]; simp [sRun, SOp.step, xN2, x2]
  have h21 : rd t1.M x2 = toWord step := by
    rw [b1 _ (trkB (by decide) (by decide))]; simp [sRun, SOp.step, xN2, x2]
  obtain ⟨g1, g2, g3, g4, g5, g6, -, g8, g9⟩ := expInner_sem I t1 b3 (K := K) (step := step) (A := A) (D := D)
    ((n1 _ (trkB (by decide) (by decide)) (by decide) (by decide)).trans hS)
    ((n1 _ (trkB (by decide) (by decide)) (by decide) (by decide)).trans hD)
    h21 hN1 hK hstep hA hAr hDr hD2 (by rw [z1]; exact hDs) hdis
  refine ⟨g1, g2.trans z1, g3, g4,
    g5.trans (n1 _ (trkB (by decide) (by decide)) (by decide) (by decide)),
    g6.trans (n1 _ (trkB (by decide) (by decide)) (by decide) (by decide)),
    fun k hk ↦ (g8 k hk).trans (b2 _ (by simp only [regs] at hAr ⊢; omega)),
    fun x hx hx' ↦ (g9 x hx hx').trans (b2 x hx)⟩

/-- **Skip two dead `E2` slots (`4` words)**: `xD += 4`, preserving all heap words and other registers. -/
theorem expSkip_sem (I : Array Word) (s : St) (hM : Inv s.M) {D : ℕ}
    (hD : rd s.M xD = toWord D) (h36 : rd s.M x36 = toWord 4) :
    let s' := semXIR I expSkip s
    Inv s'.M ∧ s'.M.size = s.M.size ∧ rd s'.M xS = rd s.M xS ∧ rd s'.M xD = toWord (D + 4) ∧
      rd s'.M x92 = rd s.M x92 ∧ rd s'.M x36 = rd s.M x36 ∧
      ∀ x, regs ≤ x → rd s'.M x = rd s.M x := by
  intro s'
  have hD' : rd s.M 191 = toWord D := hD
  have h36' : rd s.M 195 = toWord 4 := h36
  have hp : sLd (rd s.M) [.op .add xD xD x36] (rd s.M) ∧
      sRun (rd s.M) [.op .add xD xD x36] (rd s.M) xD = toWord (D + 4) := by
    refine ⟨by simp [sLd, SOp.LdOk], ?_⟩
    simp only [↓reduceIte, sRun, SOp.step, Function.update_apply, xD, x36, hD', h36', add_toWord]
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s.M) [.op .add xD xD x36] s (rd s.M) hM
    (by simp +decide [SOp.Ok, Trk, regs, xD, x36]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hp.1
  have n1 : ∀ r, Trk r → r ≠ xD → rd s'.M r = rd s.M r := fun r hr hne ↦ by
    change rd (semXIR I (sIR [.op .add xD xD x36]) s).M r = rd s.M r
    rw [a1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
  exact ⟨a3, size_sIR .., n1 _ (trkB (by decide) (by decide)) (by decide),
    (a1 _ (trkB (by decide) (by decide))).trans hp.2,
    n1 _ (trkB (by decide) (by decide)) (by decide),
    n1 _ (trkB (by decide) (by decide)) (by decide), a2⟩

/-! ## The positions -/

theorem expPre_run (H f : ℕ → Word) (h base buf : ℕ) :
    sLd H (expPre h base buf) f ∧ sRun H (expPre h base buf) f xS = toWord (base + 53) ∧
      sRun H (expPre h base buf) f xD = toWord buf ∧ sRun H (expPre h base buf) f x92 = toWord 108 ∧
      sRun H (expPre h base buf) f x36 = toWord 4 ∧ sRun H (expPre h base buf) f xN1 = toWord (2 ^ h) := by
  refine ⟨by simp [expPre, sLd, SOp.LdOk], ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, expPre, sRun, SOp.step, Function.update_apply, xS, xD, x92, x36, xN1]

theorem expC_run (H f : ℕ → Word) {A D : ℕ} (hS : f xS = toWord A) (hD : f xD = toWord D) (h92 : f x92 = toWord 108)
    (h36 : f x36 = toWord 4) :
    sLd H [.op .add xS xS x92, .op .add xD xD x36] f ∧
      sRun H [.op .add xS xS x92, .op .add xD xD x36] f xS = toWord (A + 108) ∧
      sRun H [.op .add xS xS x92, .op .add xD xD x36] f xD = toWord (D + 4) := by
  replace hS : f 190 = toWord A := hS
  replace hD : f 191 = toWord D := hD
  replace h92 : f 194 = toWord 108 := h92
  replace h36 : f 195 = toWord 4 := h36
  refine ⟨by simp [sLd, SOp.LdOk], ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, xS, xD, x92, x36, hS, hD, h92,
      h36, add_toWord]

/-- **Level 0's expansion on the machine**: lane `k < 64` of position `p` (two words at `buf + 2 (64 p + k)`) is
`(M[base + 54 p + (rowIdx k − 10)], 0)` when `10 ≤ rowIdx k` and `(0, 0)` on the 10 masked quarter-slots;
the heap outside `[buf, buf + 128·2^h)` is kept. -/
theorem expIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 54 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 128 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 128 * 2 ^ h ≤ s.M.size) (hdis : base + 54 * 2 ^ h ≤ buf ∨ buf + 128 * 2 ^ h ≤ base) :
    let s' := semXIR I (expIR h base buf) s
    Inv s'.M ∧ s'.o = s.o ∧
      (∀ p < 2 ^ h, ∀ k < 64,
        rd s'.M (buf + 2 * (64 * p + k)) =
          (if 10 ≤ Lvm6.Whir.rowIdx k then rd s.M (base + 54 * p + (Lvm6.Whir.rowIdx k - 10)) else 0) ∧
        rd s'.M (buf + 2 * (64 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  have hs := hM.1
  have hH : 2 ^ h < 2 ^ 64 := by omega
  simp only [regs] at hb hbuf hs
  have ho : s'.o = s.o :=
    sem_o I _ s (by simp [expIR, expOut, expSkip, expSeg, expIn, hasOut, hasOut_sIR, zeroIR, zeroBody])
  suffices H : Inv s'.M ∧
      (∀ p < 2 ^ h, ∀ k < 64,
        rd s'.M (buf + 2 * (64 * p + k)) =
          (if 10 ≤ Lvm6.Whir.rowIdx k then rd s.M (base + 54 * p + (Lvm6.Whir.rowIdx k - 10)) else 0) ∧
        rd s'.M (buf + 2 * (64 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x by
    exact ⟨H.1, ho, H.2.1, H.2.2⟩
  simp only [s', expIR, semXIR_seq]
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s hM (n := 128 * 2 ^ h) (dst := buf) (by omega)
    (by simp only [regs]; omega) hbuf2 hsz
  have z1 := size_sem I (zeroIR (128 * 2 ^ h) buf) s
  generalize semXIR I (zeroIR (128 * 2 ^ h) buf) s = s1 at c1 c2 c3 z1
  obtain ⟨p0, p1, p2, p4, p5, p6⟩ := expPre_run (rd s1.M) (rd s1.M) h base buf
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s1.M) (expPre h base buf) s1 (rd s1.M) c3 (ok_expPre h base buf)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p0
  have z2 := size_sIR I (expPre h base buf) s1
  have q1 := (a1 xS (trkB (by decide) (by decide))).trans p1
  have q2 := (a1 xD (trkB (by decide) (by decide))).trans p2
  have q4 := (a1 x92 (trkB (by decide) (by decide))).trans p4
  have q5 := (a1 x36 (trkB (by decide) (by decide))).trans p5
  have q6 := (a1 xN1 (trkB (by decide) (by decide))).trans p6
  generalize semXIR I (sIR (expPre h base buf)) s1 = s0 at a1 a2 a3 z2 q1 q2 q4 q5 q6
  have hS0 : ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * 2 ^ h ≤ x) → rd s0.M x = rd s.M x := fun x hx hx' ↦ by
    rw [a2 x hx, c2 x hx hx']
  have hZ0 : ∀ j < 128 * 2 ^ h, rd s0.M (buf + j) = 0 := fun j hj ↦ by
    rw [a2 _ (by simp only [regs]; omega), c1 j hj]
  let Q : ℕ → St → Prop := fun p t ↦ Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (base + 54 * p + 53) ∧
    rd t.M xD = toWord (buf + 128 * p) ∧ rd t.M x92 = toWord 108 ∧ rd t.M x36 = toWord 4 ∧
    (∀ p' < p, ∀ k < 64, rd t.M (buf + 128 * p' + 2 * k) =
      if 10 ≤ Lvm6.Whir.rowIdx k then rd s.M (base + 54 * p' + (Lvm6.Whir.rowIdx k - 10)) else 0) ∧
    ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * p ≤ x ∨ (x - buf) % 2 = 1) →
      rd t.M x = rd s0.M x
  have hE0 : ∀ i, i ≠ xC1 → i ≠ cTmp → rd (entryK xC1 xN1 (toWord (2 ^ h)) s0.M) i = rd s0.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : Q 0 ⟨entryK xC1 xN1 (toWord (2 ^ h)) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK a3 (by decide), by simp only [size_entryK, z2, z1], ?_, ?_, ?_, ?_,
      fun p' hp' ↦ absurd hp' (Nat.not_lt_zero _), fun x hx _ ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), q1, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), q2, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), q4]
    · rw [hE0 _ (by decide) (by decide), q5]
    · simp only [regs] at hx
      rw [hE0 _ (by simp only [xC1]; omega) (by simp only [cTmp]; omega)]
  have hstep : ∀ p t, p < 2 ^ h → Q p t → Q (p + 1) (decS xC1 (semXIR I expOut t)) := by
    rintro p t hp ⟨i1, i2, i3, i4, i6, i7, i8, i9⟩
    have ht := i1.1
    simp only [regs] at ht
    have hp1 : 54 * p + 54 ≤ 54 * 2 ^ h := by omega
    have hp2 : 128 * p + 128 ≤ 128 * 2 ^ h := by omega
    rw [expOut]
    repeat rw [semXIR_seq]
    -- seg 1: 0..17
    obtain ⟨g1_1, g1_2, g1_3, g1_4, g1_5, g1_6, g1_8, g1_9⟩ := expSeg_sem I t i1
      (K := 18) (step := 2) (A := base + 54 * p + 53) (D := buf + 128 * p)
      i3 i4 (by norm_num) (by norm_num) (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (expSeg 18 2) t = t1 at g1_1 g1_2 g1_3 g1_4 g1_5 g1_6 g1_8 g1_9
    rw [show base + 54 * p + 53 - 18 = base + 54 * p + 35 by omega] at g1_3
    rw [show buf + 128 * p + 2 * 18 = buf + 128 * p + 36 by omega] at g1_4
    -- skip 18..19
    obtain ⟨k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_9⟩ := expSkip_sem I t1 g1_1 g1_4 (g1_6.trans i7)
    generalize semXIR I expSkip t1 = u1 at k1_1 k1_2 k1_3 k1_4 k1_5 k1_6 k1_9
    rw [show buf + 128 * p + 36 + 4 = buf + 128 * p + 40 by omega] at k1_4
    -- seg 2: 20..21
    obtain ⟨g2_1, g2_2, g2_3, g2_4, g2_5, g2_6, g2_8, g2_9⟩ := expSeg_sem I u1 k1_1
      (K := 2) (step := 2) (A := base + 54 * p + 35) (D := buf + 128 * p + 40)
      (k1_3.trans g1_3) k1_4 (by norm_num) (by norm_num) (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (expSeg 2 2) u1 = t2 at g2_1 g2_2 g2_3 g2_4 g2_5 g2_6 g2_8 g2_9
    rw [show base + 54 * p + 35 - 2 = base + 54 * p + 33 by omega] at g2_3
    rw [show buf + 128 * p + 40 + 2 * 2 = buf + 128 * p + 44 by omega] at g2_4
    -- skip 22..23
    obtain ⟨k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_9⟩ := expSkip_sem I t2 g2_1 g2_4 (g2_6.trans (k1_6.trans (g1_6.trans i7)))
    generalize semXIR I expSkip t2 = u2 at k2_1 k2_2 k2_3 k2_4 k2_5 k2_6 k2_9
    rw [show buf + 128 * p + 44 + 4 = buf + 128 * p + 48 by omega] at k2_4
    -- seg 3: 24..25
    obtain ⟨g3_1, g3_2, g3_3, g3_4, g3_5, g3_6, g3_8, g3_9⟩ := expSeg_sem I u2 k2_1
      (K := 2) (step := 2) (A := base + 54 * p + 33) (D := buf + 128 * p + 48)
      (k2_3.trans g2_3) k2_4 (by norm_num) (by norm_num) (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (expSeg 2 2) u2 = t3 at g3_1 g3_2 g3_3 g3_4 g3_5 g3_6 g3_8 g3_9
    rw [show base + 54 * p + 33 - 2 = base + 54 * p + 31 by omega] at g3_3
    rw [show buf + 128 * p + 48 + 2 * 2 = buf + 128 * p + 52 by omega] at g3_4
    -- skip 26..27
    obtain ⟨k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_9⟩ := expSkip_sem I t3 g3_1 g3_4 (g3_6.trans (k2_6.trans (g2_6.trans (k1_6.trans (g1_6.trans i7)))))
    generalize semXIR I expSkip t3 = u3 at k3_1 k3_2 k3_3 k3_4 k3_5 k3_6 k3_9
    rw [show buf + 128 * p + 52 + 4 = buf + 128 * p + 56 by omega] at k3_4
    -- seg 4: 28..29
    obtain ⟨g4_1, g4_2, g4_3, g4_4, g4_5, g4_6, g4_8, g4_9⟩ := expSeg_sem I u3 k3_1
      (K := 2) (step := 2) (A := base + 54 * p + 31) (D := buf + 128 * p + 56)
      (k3_3.trans g3_3) k3_4 (by norm_num) (by norm_num) (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (expSeg 2 2) u3 = t4 at g4_1 g4_2 g4_3 g4_4 g4_5 g4_6 g4_8 g4_9
    rw [show base + 54 * p + 31 - 2 = base + 54 * p + 29 by omega] at g4_3
    rw [show buf + 128 * p + 56 + 2 * 2 = buf + 128 * p + 60 by omega] at g4_4
    -- skip 30..31
    obtain ⟨k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_9⟩ := expSkip_sem I t4 g4_1 g4_4 (g4_6.trans (k3_6.trans (g3_6.trans (k2_6.trans (g2_6.trans (k1_6.trans (g1_6.trans i7)))))))
    generalize semXIR I expSkip t4 = u4 at k4_1 k4_2 k4_3 k4_4 k4_5 k4_6 k4_9
    rw [show buf + 128 * p + 60 + 4 = buf + 128 * p + 64 by omega] at k4_4
    -- seg 5: 32..61
    obtain ⟨g5_1, g5_2, g5_3, g5_4, g5_5, g5_6, g5_8, g5_9⟩ := expSeg_sem I u4 k4_1
      (K := 30) (step := 2) (A := base + 54 * p + 29) (D := buf + 128 * p + 64)
      (k4_3.trans g4_3) k4_4 (by norm_num) (by norm_num) (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (expSeg 30 2) u4 = t5 at g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_8 g5_9
    have h92_5 : rd t5.M x92 = toWord 108 :=
      g5_5.trans (k4_5.trans (g4_5.trans (k3_5.trans (g3_5.trans (k2_5.trans (g2_5.trans (k1_5.trans (g1_5.trans i6))))))))
    have h36_5 : rd t5.M x36 = toWord 4 :=
      g5_6.trans (k4_6.trans (g4_6.trans (k3_6.trans (g3_6.trans (k2_6.trans (g2_6.trans (k1_6.trans (g1_6.trans i7))))))))
    -- advance xS += 108, xD += 4
    obtain ⟨e0, e1, e2⟩ := expC_run (rd t5.M) (rd t5.M) g5_3 g5_4 h92_5 h36_5
    obtain ⟨d1, d2, d3, -⟩ := sIR_sem I (rd t5.M) [.op .add xS xS x92, .op .add xD xD x36] t5 (rd t5.M) g5_1
      (by simp +decide [SOp.Ok, Trk, regs, xS, xD, x92, x36]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) e0
    have z6 := size_sIR I [.op .add xS xS x92, .op .add xD xD x36] t5
    generalize semXIR I (sIR [.op .add xS xS x92, .op .add xD xD x36]) t5 = t6 at d1 d2 d3 z6
    have hd : ∀ x, x ≠ xC1 → rd (decS xC1 t6).M x = rd t6.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    have nC : ∀ r, Trk r → r ≠ xS → r ≠ xD → rd t6.M r = rd t5.M r := fun r hr h1 h2 ↦ by
      rw [d1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
    have hT : ∀ x, regs ≤ x → rd (decS xC1 t6).M x = rd t5.M x := fun x hx ↦ by
      simp only [regs] at hx
      rw [hd x (by simp only [xC1]; omega), d2 x (by simp only [regs]; omega)]
    have hF1 : ∀ x, regs ≤ x → (x < buf + 128 * p ∨ buf + 128 * p + 36 ≤ x ∨ (x - buf) % 2 = 1) →
        rd t1.M x = rd t.M x := fun x hx hc ↦ g1_9 x hx (by omega)
    have hF2 : ∀ x, regs ≤ x → (x < buf + 128 * p + 40 ∨ buf + 128 * p + 44 ≤ x ∨ (x - buf) % 2 = 1) →
        rd t2.M x = rd t1.M x := fun x hx hc ↦ (g2_9 x hx (by omega)).trans (k1_9 x hx)
    have hF3 : ∀ x, regs ≤ x → (x < buf + 128 * p + 48 ∨ buf + 128 * p + 52 ≤ x ∨ (x - buf) % 2 = 1) →
        rd t3.M x = rd t2.M x := fun x hx hc ↦ (g3_9 x hx (by omega)).trans (k2_9 x hx)
    have hF4 : ∀ x, regs ≤ x → (x < buf + 128 * p + 56 ∨ buf + 128 * p + 60 ≤ x ∨ (x - buf) % 2 = 1) →
        rd t4.M x = rd t3.M x := fun x hx hc ↦ (g4_9 x hx (by omega)).trans (k3_9 x hx)
    have hF5 : ∀ x, regs ≤ x → (x < buf + 128 * p + 64 ∨ buf + 128 * p + 124 ≤ x ∨ (x - buf) % 2 = 1) →
        rd t5.M x = rd t4.M x := fun x hx hc ↦ (g5_9 x hx (by omega)).trans (k4_9 x hx)
    have hSrc : ∀ r < 54, rd t.M (base + 54 * p + r) = rd s.M (base + 54 * p + r) := fun r hr ↦ by
      rw [i9 _ (by simp only [regs]; omega) (by omega), hS0 _ (by simp only [regs]; omega) (by omega)]
    refine ⟨inv_decS d3 (by decide), by rw [size_decS, z6, g5_2, k4_2, g4_2, k3_2, g3_2, k2_2, g2_2, k1_2, g1_2, i2],
      ?_, ?_, ?_, ?_, fun p' hp' k hk ↦ ?_, fun x hx hx' ↦ ?_⟩
    · rw [hd _ (by decide), d1 _ (trkB (by decide) (by decide)), e1]; congr 1; omega
    · rw [hd _ (by decide), d1 _ (trkB (by decide) (by decide)), e2]; congr 1
    · rw [hd _ (by decide), nC _ (trkB (by decide) (by decide)) (by decide) (by decide), h92_5]
    · rw [hd _ (by decide), nC _ (trkB (by decide) (by decide)) (by decide) (by decide), h36_5]
    · rw [hT _ (by simp only [regs]; omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp' with hp' | hp_eq
      · rw [hF5 _ (by simp only [regs]; omega) (Or.inl (by omega)),
          hF4 _ (by simp only [regs]; omega) (Or.inl (by omega)),
          hF3 _ (by simp only [regs]; omega) (Or.inl (by omega)),
          hF2 _ (by simp only [regs]; omega) (Or.inl (by omega)),
          hF1 _ (by simp only [regs]; omega) (Or.inl (by omega)),
          i8 p' hp' k hk]
      · subst p'
        by_cases hk18 : k < 18
        · have hr : Lvm6.Whir.rowIdx k = 63 - k := by unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
          rw [hr, if_pos (by omega),
            hF5 _ (by simp only [regs]; omega) (Or.inl (by omega)),
            hF4 _ (by simp only [regs]; omega) (Or.inl (by omega)),
            hF3 _ (by simp only [regs]; omega) (Or.inl (by omega)),
            hF2 _ (by simp only [regs]; omega) (Or.inl (by omega)),
            g1_8 k hk18,
            show base + 54 * p + 53 - k = base + 54 * p + (53 - k) by omega,
            hSrc (53 - k) (by omega)]
          congr 1; omega
        · by_cases hk20 : k < 20
          · have hr : Lvm6.Whir.rowIdx k < 10 := by unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
            rw [if_neg (by omega),
              hF5 _ (by simp only [regs]; omega) (Or.inl (by omega)),
              hF4 _ (by simp only [regs]; omega) (Or.inl (by omega)),
              hF3 _ (by simp only [regs]; omega) (Or.inl (by omega)),
              hF2 _ (by simp only [regs]; omega) (Or.inl (by omega)),
              hF1 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
              i9 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
              show buf + 128 * p + 2 * k = buf + (128 * p + 2 * k) by omega,
              hZ0 (128 * p + 2 * k) (by omega)]
          · by_cases hk22 : k < 22
            · have hr : Lvm6.Whir.rowIdx k = 65 - k := by unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
              rw [hr, if_pos (by omega),
                hF5 _ (by simp only [regs]; omega) (Or.inl (by omega)),
                hF4 _ (by simp only [regs]; omega) (Or.inl (by omega)),
                hF3 _ (by simp only [regs]; omega) (Or.inl (by omega)),
                show buf + 128 * p + 2 * k = buf + 128 * p + 40 + 2 * (k - 20) by omega,
                g2_8 (k - 20) (by omega),
                k1_9 _ (by simp only [regs]; omega),
                hF1 _ (by simp only [regs]; omega) (by omega),
                show base + 54 * p + 35 - (k - 20) = base + 54 * p + (55 - k) by omega,
                hSrc (55 - k) (by omega)]
              congr 1; omega
            · by_cases hk24 : k < 24
              · have hr : Lvm6.Whir.rowIdx k < 10 := by unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
                rw [if_neg (by omega),
                  hF5 _ (by simp only [regs]; omega) (Or.inl (by omega)),
                  hF4 _ (by simp only [regs]; omega) (Or.inl (by omega)),
                  hF3 _ (by simp only [regs]; omega) (Or.inl (by omega)),
                  hF2 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                  hF1 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                  i9 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                  show buf + 128 * p + 2 * k = buf + (128 * p + 2 * k) by omega,
                  hZ0 (128 * p + 2 * k) (by omega)]
              · by_cases hk26 : k < 26
                · have hr : Lvm6.Whir.rowIdx k = 67 - k := by unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
                  rw [hr, if_pos (by omega),
                    hF5 _ (by simp only [regs]; omega) (Or.inl (by omega)),
                    hF4 _ (by simp only [regs]; omega) (Or.inl (by omega)),
                    show buf + 128 * p + 2 * k = buf + 128 * p + 48 + 2 * (k - 24) by omega,
                    g3_8 (k - 24) (by omega),
                    k2_9 _ (by simp only [regs]; omega),
                    hF2 _ (by simp only [regs]; omega) (by omega),
                    hF1 _ (by simp only [regs]; omega) (by omega),
                    show base + 54 * p + 33 - (k - 24) = base + 54 * p + (57 - k) by omega,
                    hSrc (57 - k) (by omega)]
                  congr 1; omega
                · by_cases hk28 : k < 28
                  · have hr : Lvm6.Whir.rowIdx k < 10 := by unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
                    rw [if_neg (by omega),
                      hF5 _ (by simp only [regs]; omega) (Or.inl (by omega)),
                      hF4 _ (by simp only [regs]; omega) (Or.inl (by omega)),
                      hF3 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                      hF2 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                      hF1 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                      i9 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                      show buf + 128 * p + 2 * k = buf + (128 * p + 2 * k) by omega,
                      hZ0 (128 * p + 2 * k) (by omega)]
                  · by_cases hk30 : k < 30
                    · have hr : Lvm6.Whir.rowIdx k = 69 - k := by unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
                      rw [hr, if_pos (by omega),
                        hF5 _ (by simp only [regs]; omega) (Or.inl (by omega)),
                        show buf + 128 * p + 2 * k = buf + 128 * p + 56 + 2 * (k - 28) by omega,
                        g4_8 (k - 28) (by omega),
                        k3_9 _ (by simp only [regs]; omega),
                        hF3 _ (by simp only [regs]; omega) (by omega),
                        hF2 _ (by simp only [regs]; omega) (by omega),
                        hF1 _ (by simp only [regs]; omega) (by omega),
                        show base + 54 * p + 31 - (k - 28) = base + 54 * p + (59 - k) by omega,
                        hSrc (59 - k) (by omega)]
                      congr 1; omega
                    · by_cases hk32 : k < 32
                      · have hr : Lvm6.Whir.rowIdx k < 10 := by unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
                        rw [if_neg (by omega),
                          hF5 _ (by simp only [regs]; omega) (Or.inl (by omega)),
                          hF4 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                          hF3 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                          hF2 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                          hF1 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                          i9 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                          show buf + 128 * p + 2 * k = buf + (128 * p + 2 * k) by omega,
                          hZ0 (128 * p + 2 * k) (by omega)]
                      · by_cases hk62 : k < 62
                        · have hr : Lvm6.Whir.rowIdx k = 71 - k := by unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
                          rw [hr, if_pos (by omega),
                            show buf + 128 * p + 2 * k = buf + 128 * p + 64 + 2 * (k - 32) by omega,
                            g5_8 (k - 32) (by omega),
                            k4_9 _ (by simp only [regs]; omega),
                            hF4 _ (by simp only [regs]; omega) (by omega),
                            hF3 _ (by simp only [regs]; omega) (by omega),
                            hF2 _ (by simp only [regs]; omega) (by omega),
                            hF1 _ (by simp only [regs]; omega) (by omega),
                            show base + 54 * p + 29 - (k - 32) = base + 54 * p + (61 - k) by omega,
                            hSrc (61 - k) (by omega)]
                          congr 1; omega
                        · have hr : Lvm6.Whir.rowIdx k < 10 := by unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
                          rw [if_neg (by omega),
                            hF5 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                            hF4 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                            hF3 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                            hF2 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                            hF1 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                            i9 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                            show buf + 128 * p + 2 * k = buf + (128 * p + 2 * k) by omega,
                            hZ0 (128 * p + 2 * k) (by omega)]
    · rw [hT x hx,
        hF5 x hx (by omega),
        hF4 x hx (by omega),
        hF3 x hx (by omega),
        hF2 x hx (by omega),
        hF1 x hx (by omega),
        i9 x hx (by omega)]
  have hfin := loopK_run I expOut Q s0 a3 (c := xC1) (n := xN1) (K := 2 ^ h) (by decide) (by decide)
    (by decide) q6 hH h0 hstep
  obtain ⟨f1, -, -, -, -, -, f8, f9⟩ := hfin
  refine ⟨f1, fun p hp k hk ↦ ⟨?_, ?_⟩, fun x hx hx' ↦ ?_⟩
  · rw [show buf + 2 * (64 * p + k) = buf + 128 * p + 2 * k by ring]
    exact f8 p hp k hk
  · have e := c1 (2 * (64 * p + k) + 1) (by omega)
    rw [← Nat.add_assoc] at e
    rw [f9 _ (by simp only [regs]; omega) (by omega), a2 _ (by simp only [regs]; omega), e]
  · rw [f9 x hx (by omega), hS0 x hx hx']

end Lvm6.X
