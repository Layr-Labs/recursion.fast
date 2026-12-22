-- lvm6 X8a (F-X7b-3, IDX): level 0's `K → E2` expansion, at the S4 leaf mask (24 live half-slots). A level-0 row is
-- 24 `K` words; W1 reads lane `s` of the 32-lane row `replicate 8 0 ++ row` at `rowIdx s` (IDX: word `rowIdx s - 8`
-- when `8 ≤ rowIdx s`, `getD_pad_shift`). The program `expIR` writes the position-major `E2` words `foldIR` reads:
-- lane `s` of position `p` at `buf + 2 (32 p + s)` is `(row_p[rowIdx s − 8], 0)` on the live half-slots and `0` on
-- the 8 masked ones `{9, 11, 13, 15, 21, 22, 23, 31}`.
import Lvm6XDescSbL
import Lvm6WhirLanes

/-!
# Level 0's expansion

* **`getD_pad_shift`** (IDX): `(replicate 8 z ++ r).getD (rowIdx s) z` is `r.getD (rowIdx s − 8) z` when
  `8 ≤ rowIdx s`, else `z`.
* **`expIR h base buf`**: zero `[buf, buf + 64·2^h)`, then for `p < 2^h` and each live half-slot `s`:
  `M[buf + 64 p + 2 s] := M[base + 24 p + rowIdx s − 8]` (five segments per position, the source read backwards).
  **`expIR_sem`**: the values, the frame, `Inv`; **`cost_expIR`** `= 35 + 1067·2^h`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

/-- **IDX's shift lemma**: W1's row read at `rowIdx s` reads word `rowIdx s - 8` of the 24-word leaf when
`8 ≤ rowIdx s` and `z` (zero) at the 8 padding indices `0..7` (half-slots `{31, 23, 22, 21, 15, 13, 11, 9}`). -/
theorem getD_pad_shift {α : Type} (r : List α) (z : α) {s : ℕ} (_hs : s < 32) :
    (List.replicate 8 z ++ r).getD (Lvm6.Whir.rowIdx s) z =
      if 8 ≤ Lvm6.Whir.rowIdx s then r.getD (Lvm6.Whir.rowIdx s - 8) z else z := by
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
/-- The source advance `48`. -/ def x92 : ℕ := 194
/-- `2`. -/ def x36 : ℕ := 195
/-- The position loop's counter. -/ def xC1 : ℕ := 196
/-- Its count. -/ def xN1 : ℕ := 197
/-- The slot loop's counter. -/ def xC2 : ℕ := 198
/-- Its count. -/ def xN2 : ℕ := 199

/-- One slot: `M[xD] := M[xS]`, `xS −= 1`, `xD += x2`. -/
def expIn : XIR := .seq (sIR [.ld xV xS]) (.seq (.store xD xV) (sIR [.op .sub xS xS cOne, .op .add xD xD x2]))

/-- One contiguous segment of `K` live slots written at destination stride `step`. -/
def expSeg (K step : ℕ) : XIR :=
  .seq (sIR [.cst xN2 (toWord K), .cst x2 (toWord step)]) (.loopK xC2 xN2 (toWord K) expIn)

/-- One position: 8 slots at stride 2 (`0..7`), 4 even slots at stride 4 (`8, 10, 12, 14`), 4 slots at stride 2
(`16..19`), slot `20` at stride 8 (skipping `21..23`), 7 slots at stride 2 (`24..30`), leaving
`{9, 11, 13, 15, 21, 22, 23, 31}` zero, then advancing `xS += 48`, `xD += 2`. -/
def expOut : XIR :=
  .seq (expSeg 8 2) (.seq (expSeg 4 4) (.seq (expSeg 4 2) (.seq (expSeg 1 8) (.seq (expSeg 7 2)
    (sIR [.op .add xS xS x92, .op .add xD xD x36])))))

/-- The prologue. -/
def expPre (h base buf : ℕ) : List SOp :=
  [.cst xS (toWord (base + 23)), .cst xD (toWord buf), .cst x92 (toWord 48), .cst x36 (toWord 2),
    .cst xN1 (toWord (2 ^ h))]

/-- **Level 0's expansion**: `2^h` positions of 24 `K` words at `base` to 32 `E2` lanes at `buf`, placing zeros at
the 8 masked half-slots `{9, 11, 13, 15, 21, 22, 23, 31}`. -/
def expIR (h base buf : ℕ) : XIR :=
  .seq (zeroIR (64 * 2 ^ h) buf) (.seq (sIR (expPre h base buf)) (.loopK xC1 xN1 (toWord (2 ^ h)) expOut))

theorem cost_expIR (h base buf t : ℕ) (hh : 64 * 2 ^ h < 2 ^ 64) :
    cost (expIR h base buf) t = 35 + 1067 * 2 ^ h := by
  have h1 : 2 ^ h < 2 ^ 64 := by omega
  simp only [expIR, expOut, expSeg, expIn, expPre, cost, cost_sIR, sCost, cost_zeroIR _ _ t hh, toNat_toWord h1,
    toNat_toWord (show 8 < 2 ^ 64 by norm_num), toNat_toWord (show 4 < 2 ^ 64 by norm_num),
    toNat_toWord (show 1 < 2 ^ 64 by norm_num), toNat_toWord (show 7 < 2 ^ 64 by norm_num)]
  ring

theorem ok_expPre (h base buf : ℕ) : ∀ o ∈ expPre h base buf, o.Ok := by
  simp +decide [expPre, SOp.Ok, regs, xS, xD, x92, x36, xN1]

theorem wf_expSeg (K step : ℕ) : WF (expSeg K step) := by
  refine ⟨wf_sIR _ (by simp +decide [SOp.Ok, regs, xN2, x2]),
    ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩⟩
  · simp +decide [expIn, Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul, xS, xD, xV, xC2, cTmp]
  · exact ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xV, xS]), by simp only [WF]; decide,
      wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xS, xD, x2, cOne])⟩

theorem wf_expIR (h base buf : ℕ) : WF (expIR h base buf) := by
  refine ⟨wf_zeroIR .., wf_sIR _ (ok_expPre h base buf), ⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · simp +decide [expOut, expSeg, expIn, Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul,
      xN2, x2, xS, xD, xV, xC1, xC2, cTmp]
  · exact ⟨wf_expSeg 8 2, wf_expSeg 4 4, wf_expSeg 4 2, wf_expSeg 1 8, wf_expSeg 7 2,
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

/-! ## The positions -/

theorem expPre_run (H f : ℕ → Word) (h base buf : ℕ) :
    sLd H (expPre h base buf) f ∧ sRun H (expPre h base buf) f xS = toWord (base + 23) ∧
      sRun H (expPre h base buf) f xD = toWord buf ∧ sRun H (expPre h base buf) f x92 = toWord 48 ∧
      sRun H (expPre h base buf) f x36 = toWord 2 ∧ sRun H (expPre h base buf) f xN1 = toWord (2 ^ h) := by
  refine ⟨by simp [expPre, sLd, SOp.LdOk], ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, expPre, sRun, SOp.step, Function.update_apply, xS, xD, x92, x36, xN1]

theorem expC_run (H f : ℕ → Word) {A D : ℕ} (hS : f xS = toWord A) (hD : f xD = toWord D) (h92 : f x92 = toWord 48)
    (h36 : f x36 = toWord 2) :
    sLd H [.op .add xS xS x92, .op .add xD xD x36] f ∧
      sRun H [.op .add xS xS x92, .op .add xD xD x36] f xS = toWord (A + 48) ∧
      sRun H [.op .add xS xS x92, .op .add xD xD x36] f xD = toWord (D + 2) := by
  replace hS : f 190 = toWord A := hS
  replace hD : f 191 = toWord D := hD
  replace h92 : f 194 = toWord 48 := h92
  replace h36 : f 195 = toWord 2 := h36
  refine ⟨by simp [sLd, SOp.LdOk], ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, xS, xD, x92, x36, hS, hD, h92,
      h36, add_toWord]

/-- **Level 0's expansion on the machine**: lane `k < 32` of position `p` (two words at `buf + 2 (32 p + k)`) is
`(M[base + 24 p + (rowIdx k − 8)], 0)` when `8 ≤ rowIdx k` and `(0, 0)` on the 8 masked half-slots
`{9, 11, 13, 15, 21, 22, 23, 31}`; the heap outside `[buf, buf + 64·2^h)` is kept. -/
theorem expIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 24 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 64 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 64 * 2 ^ h ≤ s.M.size) (hdis : base + 24 * 2 ^ h ≤ buf ∨ buf + 64 * 2 ^ h ≤ base) :
    let s' := semXIR I (expIR h base buf) s
    Inv s'.M ∧ s'.o = s.o ∧
      (∀ p < 2 ^ h, ∀ k < 32,
        rd s'.M (buf + 2 * (32 * p + k)) =
          (if 8 ≤ Lvm6.Whir.rowIdx k then rd s.M (base + 24 * p + (Lvm6.Whir.rowIdx k - 8)) else 0) ∧
        rd s'.M (buf + 2 * (32 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 64 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  have hs := hM.1
  have hH : 2 ^ h < 2 ^ 64 := by omega
  simp only [regs] at hb hbuf hs
  have ho : s'.o = s.o :=
    sem_o I _ s (by simp [expIR, expOut, expSeg, expIn, hasOut, hasOut_sIR, zeroIR, zeroBody])
  suffices H : Inv s'.M ∧
      (∀ p < 2 ^ h, ∀ k < 32,
        rd s'.M (buf + 2 * (32 * p + k)) =
          (if 8 ≤ Lvm6.Whir.rowIdx k then rd s.M (base + 24 * p + (Lvm6.Whir.rowIdx k - 8)) else 0) ∧
        rd s'.M (buf + 2 * (32 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 64 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x by
    exact ⟨H.1, ho, H.2.1, H.2.2⟩
  simp only [s', expIR, semXIR_seq]
  -- the zero fill
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s hM (n := 64 * 2 ^ h) (dst := buf) (by omega)
    (by simp only [regs]; omega) hbuf2 hsz
  have z1 := size_sem I (zeroIR (64 * 2 ^ h) buf) s
  generalize semXIR I (zeroIR (64 * 2 ^ h) buf) s = s1 at c1 c2 c3 z1
  -- the prologue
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
  have hS0 : ∀ x, regs ≤ x → (x < buf ∨ buf + 64 * 2 ^ h ≤ x) → rd s0.M x = rd s.M x := fun x hx hx' ↦ by
    rw [a2 x hx, c2 x hx hx']
  have hZ0 : ∀ j < 64 * 2 ^ h, rd s0.M (buf + j) = 0 := fun j hj ↦ by
    rw [a2 _ (by simp only [regs]; omega), c1 j hj]
  -- the position loop
  let Q : ℕ → St → Prop := fun p t ↦ Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (base + 24 * p + 23) ∧
    rd t.M xD = toWord (buf + 64 * p) ∧ rd t.M x92 = toWord 48 ∧ rd t.M x36 = toWord 2 ∧
    (∀ p' < p, ∀ k < 32, rd t.M (buf + 64 * p' + 2 * k) =
      if 8 ≤ Lvm6.Whir.rowIdx k then rd s.M (base + 24 * p' + (Lvm6.Whir.rowIdx k - 8)) else 0) ∧
    ∀ x, regs ≤ x → (x < buf ∨ buf + 64 * p ≤ x ∨ (x - buf) % 2 = 1) →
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
    have hp1 : 24 * p + 24 ≤ 24 * 2 ^ h := by omega
    have hp2 : 64 * p + 64 ≤ 64 * 2 ^ h := by omega
    rw [expOut, semXIR_seq]
    -- segment 1: slots 0..7
    obtain ⟨g1_1, g1_2, g1_3, g1_4, g1_5, g1_6, g1_8, g1_9⟩ := expSeg_sem I t i1
      (K := 8) (step := 2) (A := base + 24 * p + 23) (D := buf + 64 * p)
      i3 i4 (by norm_num) (by norm_num) (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (expSeg 8 2) t = t1 at g1_1 g1_2 g1_3 g1_4 g1_5 g1_6 g1_8 g1_9
    rw [show base + 24 * p + 23 - 8 = base + 24 * p + 15 by omega] at g1_3
    rw [show buf + 64 * p + 2 * 8 = buf + 64 * p + 16 by omega] at g1_4
    rw [semXIR_seq]
    -- segment 2: even slots 8, 10, 12, 14
    obtain ⟨g2_1, g2_2, g2_3, g2_4, g2_5, g2_6, g2_8, g2_9⟩ := expSeg_sem I t1 g1_1
      (K := 4) (step := 4) (A := base + 24 * p + 15) (D := buf + 64 * p + 16)
      g1_3 g1_4 (by norm_num) (by norm_num) (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (expSeg 4 4) t1 = t2 at g2_1 g2_2 g2_3 g2_4 g2_5 g2_6 g2_8 g2_9
    rw [show base + 24 * p + 15 - 4 = base + 24 * p + 11 by omega] at g2_3
    rw [show buf + 64 * p + 16 + 4 * 4 = buf + 64 * p + 32 by omega] at g2_4
    rw [semXIR_seq]
    -- segment 3: slots 16..19
    obtain ⟨g3_1, g3_2, g3_3, g3_4, g3_5, g3_6, g3_8, g3_9⟩ := expSeg_sem I t2 g2_1
      (K := 4) (step := 2) (A := base + 24 * p + 11) (D := buf + 64 * p + 32)
      g2_3 g2_4 (by norm_num) (by norm_num) (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (expSeg 4 2) t2 = t3 at g3_1 g3_2 g3_3 g3_4 g3_5 g3_6 g3_8 g3_9
    rw [show base + 24 * p + 11 - 4 = base + 24 * p + 7 by omega] at g3_3
    rw [show buf + 64 * p + 32 + 2 * 4 = buf + 64 * p + 40 by omega] at g3_4
    rw [semXIR_seq]
    -- segment 4: slot 20, then past the masked slots 21..23
    obtain ⟨g4_1, g4_2, g4_3, g4_4, g4_5, g4_6, g4_8, g4_9⟩ := expSeg_sem I t3 g3_1
      (K := 1) (step := 8) (A := base + 24 * p + 7) (D := buf + 64 * p + 40)
      g3_3 g3_4 (by norm_num) (by norm_num) (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (expSeg 1 8) t3 = t4 at g4_1 g4_2 g4_3 g4_4 g4_5 g4_6 g4_8 g4_9
    rw [show base + 24 * p + 7 - 1 = base + 24 * p + 6 by omega] at g4_3
    rw [show buf + 64 * p + 40 + 8 * 1 = buf + 64 * p + 48 by omega] at g4_4
    rw [semXIR_seq]
    -- segment 5: slots 24..30
    obtain ⟨g5_1, g5_2, g5_3, g5_4, g5_5, g5_6, g5_8, g5_9⟩ := expSeg_sem I t4 g4_1
      (K := 7) (step := 2) (A := base + 24 * p + 6) (D := buf + 64 * p + 48)
      g4_3 g4_4 (by norm_num) (by norm_num) (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (expSeg 7 2) t4 = t5 at g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_8 g5_9
    -- advance xS, xD
    obtain ⟨e0, e1, e2⟩ := expC_run (rd t5.M) (rd t5.M) g5_3 g5_4
      (g5_5.trans (g4_5.trans (g3_5.trans (g2_5.trans (g1_5.trans i6)))))
      (g5_6.trans (g4_6.trans (g3_6.trans (g2_6.trans (g1_6.trans i7)))))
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
    -- the frame of the five segments
    have F : ∀ x, regs ≤ x → (x < buf + 64 * p ∨ buf + 64 * p + 62 ≤ x ∨ (x - buf) % 2 = 1) →
        rd t5.M x = rd t.M x := fun x hx hx' ↦ by
      rw [g5_9 x hx (by omega), g4_9 x hx (by omega), g3_9 x hx (by omega), g2_9 x hx (by omega),
        g1_9 x hx (by omega)]
    refine ⟨inv_decS d3 (by decide), by rw [size_decS, z6, g5_2, g4_2, g3_2, g2_2, g1_2, i2], ?_, ?_, ?_, ?_,
      fun p' hp' k hk ↦ ?_, fun x hx hx' ↦ ?_⟩
    · rw [hd _ (by decide), d1 _ (trkB (by decide) (by decide)), e1]; congr 1 <;> omega
    · rw [hd _ (by decide), d1 _ (trkB (by decide) (by decide)), e2]; congr 1 <;> omega
    · rw [hd _ (by decide), nC _ (trkB (by decide) (by decide)) (by decide) (by decide), g5_5, g4_5, g3_5, g2_5,
        g1_5, i6]
    · rw [hd _ (by decide), nC _ (trkB (by decide) (by decide)) (by decide) (by decide), g5_6, g4_6, g3_6, g2_6,
        g1_6, i7]
    · rw [hT _ (by simp only [regs]; omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp' with hp' | hp_eq
      · rw [F _ (by simp only [regs]; omega) (Or.inl (by omega)), i8 p' hp' k hk]
      · subst p'
        have hx : regs ≤ buf + 64 * p + 2 * k := by simp only [regs]; omega
        by_cases hk8 : k < 8
        · have hr : Lvm6.Whir.rowIdx k = 31 - k := by unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
          rw [hr, if_pos (by omega)]
          rw [g5_9 _ hx (by omega), g4_9 _ hx (by omega), g3_9 _ hx (by omega), g2_9 _ hx (by omega),
            g1_8 k hk8, i9 _ (by simp only [regs]; omega) (by omega), hS0 _ (by simp only [regs]; omega) (by omega)]
          congr 1; omega
        · by_cases hk16 : k < 16
          · by_cases hev : k % 2 = 0
            · have hr : Lvm6.Whir.rowIdx k = 23 - (k - 8) / 2 := by
                unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
              rw [hr, if_pos (by omega)]
              rw [g5_9 _ hx (by omega), g4_9 _ hx (by omega), g3_9 _ hx (by omega),
                show buf + 64 * p + 2 * k = buf + 64 * p + 16 + 4 * ((k - 8) / 2) by omega,
                g2_8 ((k - 8) / 2) (by omega),
                g1_9 _ (by simp only [regs]; omega) (by omega),
                i9 _ (by simp only [regs]; omega) (by omega),
                hS0 _ (by simp only [regs]; omega) (by omega)]
              congr 1; omega
            · have hr : Lvm6.Whir.rowIdx k = 7 - (k - 9) / 2 := by
                unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
              rw [hr, if_neg (by omega)]
              rw [g5_9 _ hx (by omega), g4_9 _ hx (by omega), g3_9 _ hx (by omega), g2_9 _ hx (by omega),
                g1_9 _ hx (by omega), i9 _ hx (by omega),
                show buf + 64 * p + 2 * k = buf + (64 * p + 2 * k) by omega,
                hZ0 (64 * p + 2 * k) (by omega)]
          · by_cases hk20 : k < 20
            · have hr : Lvm6.Whir.rowIdx k = 35 - k := by
                unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
              rw [hr, if_pos (by omega)]
              rw [g5_9 _ hx (by omega), g4_9 _ hx (by omega),
                show buf + 64 * p + 2 * k = buf + 64 * p + 32 + 2 * (k - 16) by omega,
                g3_8 (k - 16) (by omega),
                g2_9 _ (by simp only [regs]; omega) (by omega),
                g1_9 _ (by simp only [regs]; omega) (by omega),
                i9 _ (by simp only [regs]; omega) (by omega),
                hS0 _ (by simp only [regs]; omega) (by omega)]
              congr 1; omega
            · by_cases hk21 : k < 21
              · have hr : Lvm6.Whir.rowIdx k = 15 := by
                  unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
                rw [hr, if_pos (by omega)]
                rw [g5_9 _ hx (by omega),
                  show buf + 64 * p + 2 * k = buf + 64 * p + 40 + 8 * 0 by omega,
                  g4_8 0 (by omega),
                  g3_9 _ (by simp only [regs]; omega) (by omega),
                  g2_9 _ (by simp only [regs]; omega) (by omega),
                  g1_9 _ (by simp only [regs]; omega) (by omega),
                  i9 _ (by simp only [regs]; omega) (by omega),
                  hS0 _ (by simp only [regs]; omega) (by omega)]
                congr 1 <;> omega
              · by_cases hk24 : k < 24
                · have hr : Lvm6.Whir.rowIdx k = 24 - k := by
                    unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
                  rw [hr, if_neg (by omega)]
                  rw [g5_9 _ hx (by omega), g4_9 _ hx (by omega), g3_9 _ hx (by omega), g2_9 _ hx (by omega),
                    g1_9 _ hx (by omega), i9 _ hx (by omega),
                    show buf + 64 * p + 2 * k = buf + (64 * p + 2 * k) by omega,
                    hZ0 (64 * p + 2 * k) (by omega)]
                · by_cases hk31 : k < 31
                  · have hr : Lvm6.Whir.rowIdx k = 38 - k := by
                      unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
                    rw [hr, if_pos (by omega)]
                    rw [show buf + 64 * p + 2 * k = buf + 64 * p + 48 + 2 * (k - 24) by omega,
                      g5_8 (k - 24) (by omega),
                      g4_9 _ (by simp only [regs]; omega) (by omega),
                      g3_9 _ (by simp only [regs]; omega) (by omega),
                      g2_9 _ (by simp only [regs]; omega) (by omega),
                      g1_9 _ (by simp only [regs]; omega) (by omega),
                      i9 _ (by simp only [regs]; omega) (by omega),
                      hS0 _ (by simp only [regs]; omega) (by omega)]
                    congr 1; omega
                  · have hr : Lvm6.Whir.rowIdx k = 0 := by
                      unfold Lvm6.Whir.rowIdx; split_ifs <;> omega
                    rw [hr, if_neg (by omega)]
                    rw [g5_9 _ hx (by omega), g4_9 _ hx (by omega), g3_9 _ hx (by omega), g2_9 _ hx (by omega),
                      g1_9 _ hx (by omega), i9 _ hx (by omega),
                      show buf + 64 * p + 2 * k = buf + (64 * p + 2 * k) by omega,
                      hZ0 (64 * p + 2 * k) (by omega)]
    · rw [hT x hx, F x hx (by omega), i9 x hx (by omega)]
  have hfin := loopK_run I expOut Q s0 a3 (c := xC1) (n := xN1) (K := 2 ^ h) (by decide) (by decide)
    (by decide) q6 hH h0 hstep
  obtain ⟨f1, -, -, -, -, -, f8, f9⟩ := hfin
  refine ⟨f1, fun p hp k hk ↦ ⟨?_, ?_⟩, fun x hx hx' ↦ ?_⟩
  · rw [show buf + 2 * (32 * p + k) = buf + 64 * p + 2 * k by ring]
    exact f8 p hp k hk
  · have e := c1 (2 * (32 * p + k) + 1) (by omega)
    rw [← Nat.add_assoc] at e
    rw [f9 _ (by simp only [regs]; omega) (by omega), a2 _ (by simp only [regs]; omega), e]
  · rw [f9 x hx (by omega), hS0 x hx hx']

end Lvm6.X
