import PackedBundle0231
import PackedBundle0224
import PackedBundle0131

section BroadPackedBundle0232
section ScopeLvm6XDescExp
-- lvm6 X8a (F-X7b-3, IDX): level 0's `K → E2` expansion. A level-0 row is 46 `K` words, word `t` = slot `45 − t`
-- (FORMAT6 §5); W1 reads lane `s` of the 64-lane row `replicate 18 0 ++ row` at `63 − s` (IDX: the same word for
-- `s < 46`, `getD_pad_shift`). The program `expIR` writes the position-major `E2` word `foldIR` reads: lane `s` of
-- position `p` at `buf + 2 (64 p + s)` is `(row_p[45 − s], 0)` for `s < 46` and `0` for the 18 padding lanes. New.


/-!
# Level 0's expansion

* **`getD_pad_shift`** (IDX): `(replicate 18 z ++ r).getD (63 − s) z = r.getD (45 − s) z` for `s < 46`.
* **`expIR h base buf`**: zero `[buf, buf + 128·2^h)`, then for `p < 2^h`, `s < 46`: `M[buf + 128 p + 2 s] :=
  M[base + 46 p + 45 − s]` (two nested `loopK`, the source read backwards). **`expIR_sem`**: the values, the frame,
  `Inv`; **`cost_expIR`** `= 37 + 1955·2^h`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

/-- **IDX's shift lemma**: W1's row read at `31 − s` is X2's row read at `31 − s`, for `s < 32`. -/
theorem getD_pad_shift {α : Type} (r : List α) (z : α) {s : ℕ} (_hs : s < 32) :
    (List.replicate 0 z ++ r).getD (31 - s) z = r.getD (31 - s) z := by
  simp

/-! ## The program -/

/-- The source pointer. -/ def xS : ℕ := 190
/-- The destination pointer. -/ def xD : ℕ := 191
/-- A word. -/ def xV : ℕ := 192
/-- `2`. -/ def x2 : ℕ := 193
/-- `92`. -/ def x92 : ℕ := 194
/-- `36`. -/ def x36 : ℕ := 195
/-- The position loop's counter. -/ def xC1 : ℕ := 196
/-- Its count. -/ def xN1 : ℕ := 197
/-- The slot loop's counter. -/ def xC2 : ℕ := 198
/-- Its count. -/ def xN2 : ℕ := 199

/-- One slot: `M[xD] := M[xS]`, `xS −= 1`, `xD += 2`. -/
def expIn : XIR := .seq (sIR [.ld xV xS]) (.seq (.store xD xV) (sIR [.op .sub xS xS cOne, .op .add xD xD x2]))

/-- One position: 32 slots, then the pointers to the next position (`xS += 64`, `xD += 0`). -/
def expOut : XIR := .seq (sIR [.cst xN2 (toWord 32)])
  (.seq (.loopK xC2 xN2 (toWord 32) expIn) (sIR [.op .add xS xS x92, .op .add xD xD x36]))

/-- The prologue. -/
def expPre (h base buf : ℕ) : List SOp := [.cst xS (toWord (base + 31)), .cst xD (toWord buf), .cst x2 (toWord 2),
  .cst x92 (toWord 64), .cst x36 (toWord 0), .cst xN1 (toWord (2 ^ h))]

/-- **Level 0's expansion**: `2^h` positions of 32 `K` words at `base` to `E2` lanes at `buf` (32 lanes each). -/
def expIR (h base buf : ℕ) : XIR :=
  .seq (zeroIR (64 * 2 ^ h) buf) (.seq (sIR (expPre h base buf)) (.loopK xC1 xN1 (toWord (2 ^ h)) expOut))

theorem cost_expIR (h base buf t : ℕ) (hh : 64 * 2 ^ h < 2 ^ 64) :
    cost (expIR h base buf) t = 37 + 1141 * 2 ^ h := by
  have h1 : 2 ^ h < 2 ^ 64 := by omega
  simp only [expIR, expOut, expIn, expPre, cost, cost_sIR, sCost, cost_zeroIR _ _ t hh, toNat_toWord h1,
    toNat_toWord (show 32 < 2 ^ 64 by norm_num)]
  ring

theorem ok_expPre (h base buf : ℕ) : ∀ o ∈ expPre h base buf, o.Ok := by
  simp +decide [expPre, SOp.Ok, regs, xS, xD, x2, x92, x36, xN1]

theorem wf_expIR (h base buf : ℕ) : WF (expIR h base buf) := by
  refine ⟨wf_zeroIR .., wf_sIR _ (ok_expPre h base buf), ⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · simp +decide [expOut, expIn, Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul, xN2, xS, xD, xV, xC1, xC2,
      cTmp]
  · refine ⟨wf_sIR _ (by simp +decide [SOp.Ok, regs, xN2]), ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩,
      wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xS, x92, xD, x36])⟩
    · simp +decide [expIn, Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul, xS, xD, xV, xC2, cTmp]
    · exact ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xV, xS]), by simp only [WF]; decide,
        wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xS, xD, x2, cOne])⟩

/-! ## The slot loop -/

theorem expA_run (H f : ℕ → Word) {A : ℕ} (hS : f xS = toWord A) (hA : A < 2 ^ 64) (hAr : regs ≤ A) :
    sLd H [.ld xV xS] f ∧ sRun H [.ld xV xS] f xV = H A := by
  replace hS : f 190 = toWord A := hS
  simp only [regs] at hAr
  refine ⟨?_, ?_⟩ <;> simp [sLd, sRun, SOp.LdOk, SOp.step, xV, xS, hS, toNat_toWord hA, regs] <;> omega

theorem expB_run (H f : ℕ → Word) {A D : ℕ} (hS : f xS = toWord A) (hD : f xD = toWord D) (h2 : f x2 = toWord 2)
    (h1 : f cOne = 1) (hA : A < 2 ^ 64) (hA1 : 1 ≤ A) :
    sLd H [.op .sub xS xS cOne, .op .add xD xD x2] f ∧
      sRun H [.op .sub xS xS cOne, .op .add xD xD x2] f xS = toWord (A - 1) ∧
      sRun H [.op .sub xS xS cOne, .op .add xD xD x2] f xD = toWord (D + 2) := by
  replace hS : f 190 = toWord A := hS
  replace hD : f 191 = toWord D := hD
  replace h2 : f 193 = toWord 2 := h2
  replace h1 : f 0 = 1 := h1
  refine ⟨by simp [sLd, SOp.LdOk], ?_, ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, xS, xD, x2, cOne, hS, hD, h2, h1]
    exact sub_toWord hA hA1
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, xS, xD, x2, cOne, hS, hD, h2, h1,
      add_toWord]

/-- **The slot loop**: `M[D + 2 s] := M[A − s]` for `s < 32`; `xS = A − 32`, `xD = D + 64`. -/
theorem expInner_sem (I : Array Word) (s : St) (hM : Inv s.M) {A D : ℕ} (hS : rd s.M xS = toWord A)
    (hD : rd s.M xD = toWord D) (h2 : rd s.M x2 = toWord 2) (hN : rd s.M xN2 = toWord 32) (hA : A < 2 ^ 64)
    (hAr : regs + 31 ≤ A) (hDr : regs ≤ D) (hD2 : D + 64 < 2 ^ 64) (hDs : D + 64 ≤ s.M.size)
    (hdis : A < D ∨ D + 64 + 31 ≤ A) :
    let s' := semXIR I (.loopK xC2 xN2 (toWord 32) expIn) s
    Inv s'.M ∧ s'.M.size = s.M.size ∧ rd s'.M xS = toWord (A - 32) ∧ rd s'.M xD = toWord (D + 64) ∧
      rd s'.M x92 = rd s.M x92 ∧ rd s'.M x36 = rd s.M x36 ∧ rd s'.M x2 = rd s.M x2 ∧
      (∀ k < 32, rd s'.M (D + 2 * k) = rd s.M (A - k)) ∧
      ∀ x, regs ≤ x → (x < D ∨ D + 64 ≤ x ∨ (x - D) % 2 = 1) → rd s'.M x = rd s.M x := by
  intro s'
  simp only [regs] at hAr hDr
  let P : ℕ → St → Prop := fun k t ↦ Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (A - k) ∧
    rd t.M xD = toWord (D + 2 * k) ∧ rd t.M x92 = rd s.M x92 ∧ rd t.M x36 = rd s.M x36 ∧ rd t.M x2 = rd s.M x2 ∧
    (∀ k' < k, rd t.M (D + 2 * k') = rd s.M (A - k')) ∧
    ∀ x, regs ≤ x → (x < D ∨ D + 2 * k ≤ x ∨ (x - D) % 2 = 1) → rd t.M x = rd s.M x
  have hE0 : ∀ i, i ≠ xC2 → i ≠ cTmp → rd (entryK xC2 xN2 (toWord 32) s.M) i = rd s.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK xC2 xN2 (toWord 32) s.M, s.o⟩ := by
    refine ⟨inv_entryK hM (by decide), by simp only [size_entryK], ?_, ?_, ?_, ?_, ?_,
      fun k hk ↦ absurd hk (Nat.not_lt_zero _), fun x hx _ ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), hS, Nat.sub_zero]
    · rw [hE0 _ (by decide) (by decide), hD, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide)]
    · rw [hE0 _ (by decide) (by decide)]
    · rw [hE0 _ (by decide) (by decide)]
    · simp only [regs] at hx
      rw [hE0 _ (by simp only [xC2]; omega) (by simp only [cTmp]; omega)]
  have hstep : ∀ k t, k < 32 → P k t → P (k + 1) (decS xC2 (semXIR I expIn t)) := by
    rintro k t hk ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    have ht := i1.1
    simp only [regs] at ht
    obtain ⟨pa0, pa1⟩ := expA_run (rd t.M) (rd t.M) (A := A - k) i3 (by omega) (by simp only [regs]; omega)
    rw [expIn, semXIR_seq]
    obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd t.M) [.ld xV xS] t (rd t.M) i1 (by simp +decide [SOp.Ok, Trk, regs, xV, xS])
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) pa0
    have z1 := size_sIR I [.ld xV xS] t
    generalize semXIR I (sIR [.ld xV xS]) t = t1 at a1 a2 a3 z1
    have nA : ∀ r, Trk r → r ≠ xV → rd t1.M r = rd t.M r := fun r hr h ↦ by
      rw [a1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
    rw [semXIR_seq]
    obtain ⟨c1, c2, hM2⟩ := store_sem I t1 a3 (p := xD) (v := xV) (x := D + 2 * k) (by decide) (by decide)
      ((nA _ (trkB (by decide) (by decide)) (by decide)).trans i4) (by simp only [regs]; omega) (by omega)
      (by rw [z1, i2]; omega)
    have z2 := size_sem I (.store xD xV) t1
    generalize semXIR I (.store xD xV) t1 = t2 at c1 c2 hM2 z2
    have r2 : ∀ r, Trk r → r ≠ xV → rd t2.M r = rd t.M r := fun r hr h ↦ by
      have := hr.1
      simp only [regs] at this
      rw [c2 r (by omega) (by rcases hr.2 with h' | h' <;> simp only [cTmp] <;> omega), nA r hr h]
    obtain ⟨pb0, pb1, pb2⟩ := expB_run (rd t2.M) (rd t2.M) (A := A - k) (D := D + 2 * k)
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
    have hH : ∀ x, regs ≤ x → x ≠ D + 2 * k → rd (decS xC2 t3).M x = rd t.M x := fun x hx hx' ↦ by
      simp only [regs] at hx
      rw [hd x (by simp only [xC2]; omega), e2 x (by simp only [regs]; omega),
        c2 x hx' (by simp only [cTmp]; omega), a2 x (by simp only [regs]; omega)]
    have v0 : rd (decS xC2 t3).M (D + 2 * k) = rd s.M (A - k) := by
      rw [hd _ (by simp only [xC2]; omega), e2 _ (by simp only [regs]; omega), c1,
        a1 _ (trkB (by decide) (by decide)), pa1, i9 _ (by simp only [regs]; omega) (by omega)]
    refine ⟨inv_decS e3 (by decide), by rw [size_decS, z3, z2, z1, i2], ?_, ?_, ?_, ?_, ?_, fun k' hk' ↦ ?_,
      fun x hx hx' ↦ ?_⟩
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), pb1]; congr 1
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), pb2]; congr 1
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide), i5]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide), i6]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide), i7]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
      · rw [hH _ (by simp only [regs]; omega) (by omega), i8 k' hk']
      · exact v0
    · rw [hH x hx (by omega), i9 x hx (by omega)]
  have hfin := loopK_run I expIn P s hM (c := xC2) (n := xN2) (K := 32) (by decide) (by decide) (by decide) hN
    (by norm_num) h0 hstep
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hfin
  exact ⟨f1, f2, f3, f4.trans (by norm_num), f5, f6, f7, f8, fun x hx hx' ↦ f9 x hx (by omega)⟩

/-! ## The positions -/

theorem expPre_run (H f : ℕ → Word) (h base buf : ℕ) :
    sLd H (expPre h base buf) f ∧ sRun H (expPre h base buf) f xS = toWord (base + 31) ∧
      sRun H (expPre h base buf) f xD = toWord buf ∧ sRun H (expPre h base buf) f x2 = toWord 2 ∧
      sRun H (expPre h base buf) f x92 = toWord 64 ∧ sRun H (expPre h base buf) f x36 = toWord 0 ∧
      sRun H (expPre h base buf) f xN1 = toWord (2 ^ h) := by
  refine ⟨by simp [expPre, sLd, SOp.LdOk], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, expPre, sRun, SOp.step, Function.update_apply, xS, xD, x2, x92, x36,
      xN1]

theorem expC_run (H f : ℕ → Word) {A D : ℕ} (hS : f xS = toWord A) (hD : f xD = toWord D) (h92 : f x92 = toWord 64)
    (h36 : f x36 = toWord 0) :
    sLd H [.op .add xS xS x92, .op .add xD xD x36] f ∧
      sRun H [.op .add xS xS x92, .op .add xD xD x36] f xS = toWord (A + 64) ∧
      sRun H [.op .add xS xS x92, .op .add xD xD x36] f xD = toWord (D + 0) := by
  replace hS : f 190 = toWord A := hS
  replace hD : f 191 = toWord D := hD
  replace h92 : f 194 = toWord 64 := h92
  replace h36 : f 195 = toWord 0 := h36
  refine ⟨by simp [sLd, SOp.LdOk], ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, xS, xD, x92, x36, hS, hD, h92,
      h36, add_toWord]

/-- **Level 0's expansion on the machine**: lane `k < 32` of position `p` (two words at `buf + 2 (32 p + k)`) is
`(M[base + 32 p + 31 − k], 0)`; the heap outside `[buf, buf + 64·2^h)` is kept. -/
theorem expIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 32 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 64 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 64 * 2 ^ h ≤ s.M.size) (hdis : base + 32 * 2 ^ h ≤ buf ∨ buf + 64 * 2 ^ h ≤ base) :
    let s' := semXIR I (expIR h base buf) s
    Inv s'.M ∧ s'.o = s.o ∧
      (∀ p < 2 ^ h, ∀ k < 32, rd s'.M (buf + 2 * (32 * p + k)) = rd s.M (base + 32 * p + 31 - k) ∧
        rd s'.M (buf + 2 * (32 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 64 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  have hs := hM.1
  have hH : 2 ^ h < 2 ^ 64 := by omega
  simp only [regs] at hb hbuf hs
  have ho : s'.o = s.o := sem_o I _ s (by simp [expIR, expOut, expIn, hasOut, hasOut_sIR, zeroIR, zeroBody])
  suffices H : Inv s'.M ∧ (∀ p < 2 ^ h, ∀ k < 32, rd s'.M (buf + 2 * (32 * p + k)) = rd s.M (base + 32 * p + 31 - k) ∧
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
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := expPre_run (rd s1.M) (rd s1.M) h base buf
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s1.M) (expPre h base buf) s1 (rd s1.M) c3 (ok_expPre h base buf)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p0
  have z2 := size_sIR I (expPre h base buf) s1
  have q1 := (a1 xS (trkB (by decide) (by decide))).trans p1
  have q2 := (a1 xD (trkB (by decide) (by decide))).trans p2
  have q3 := (a1 x2 (trkB (by decide) (by decide))).trans p3
  have q4 := (a1 x92 (trkB (by decide) (by decide))).trans p4
  have q5 := (a1 x36 (trkB (by decide) (by decide))).trans p5
  have q6 := (a1 xN1 (trkB (by decide) (by decide))).trans p6
  generalize semXIR I (sIR (expPre h base buf)) s1 = s0 at a1 a2 a3 z2 q1 q2 q3 q4 q5 q6
  have hS0 : ∀ x, regs ≤ x → (x < buf ∨ buf + 64 * 2 ^ h ≤ x) → rd s0.M x = rd s.M x := fun x hx hx' ↦ by
    rw [a2 x hx, c2 x hx hx']
  -- the position loop
  let Q : ℕ → St → Prop := fun p t ↦ Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (base + 32 * p + 31) ∧
    rd t.M xD = toWord (buf + 64 * p) ∧ rd t.M x2 = toWord 2 ∧ rd t.M x92 = toWord 64 ∧ rd t.M x36 = toWord 0 ∧
    (∀ p' < p, ∀ k < 32, rd t.M (buf + 64 * p' + 2 * k) = rd s.M (base + 32 * p' + 31 - k)) ∧
    ∀ x, regs ≤ x → (x < buf ∨ buf + 64 * p ≤ x ∨ (x - buf) % 2 = 1) →
      rd t.M x = rd s0.M x
  have hE0 : ∀ i, i ≠ xC1 → i ≠ cTmp → rd (entryK xC1 xN1 (toWord (2 ^ h)) s0.M) i = rd s0.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : Q 0 ⟨entryK xC1 xN1 (toWord (2 ^ h)) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK a3 (by decide), by simp only [size_entryK, z2, z1], ?_, ?_, ?_, ?_, ?_,
      fun p' hp' ↦ absurd hp' (Nat.not_lt_zero _), fun x hx _ ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), q1, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), q2, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), q3]
    · rw [hE0 _ (by decide) (by decide), q4]
    · rw [hE0 _ (by decide) (by decide), q5]
    · simp only [regs] at hx
      rw [hE0 _ (by simp only [xC1]; omega) (by simp only [cTmp]; omega)]
  have hstep : ∀ p t, p < 2 ^ h → Q p t → Q (p + 1) (decS xC1 (semXIR I expOut t)) := by
    rintro p t hp ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    have ht := i1.1
    simp only [regs] at ht
    rw [expOut, semXIR_seq]
    obtain ⟨b1, b2, b3, -⟩ := sIR_sem I (rd t.M) [.cst xN2 (toWord 32)] t (rd t.M) i1
      (by simp +decide [SOp.Ok, regs, xN2]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by simp [sLd, SOp.LdOk])
    have z3 := size_sIR I [.cst xN2 (toWord 32)] t
    generalize semXIR I (sIR [.cst xN2 (toWord 32)]) t = t1 at b1 b2 b3 z3
    have n1 : ∀ r, Trk r → r ≠ xN2 → rd t1.M r = rd t.M r := fun r hr hr' ↦ by
      rw [b1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
    have hN1 : rd t1.M xN2 = toWord 32 := by
      rw [b1 _ (trkB (by decide) (by decide))]; simp [sRun, SOp.step]
    rw [semXIR_seq]
    have hp1 : 32 * p + 32 ≤ 32 * 2 ^ h := by omega
    have hp2 : 64 * p + 64 ≤ 64 * 2 ^ h := by omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := expInner_sem I t1 b3 (A := base + 32 * p + 31)
      (D := buf + 64 * p) ((n1 _ (trkB (by decide) (by decide)) (by decide)).trans i3)
      ((n1 _ (trkB (by decide) (by decide)) (by decide)).trans i4)
      ((n1 _ (trkB (by decide) (by decide)) (by decide)).trans i5) hN1 (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (.loopK xC2 xN2 (toWord 32) expIn) t1 = t2 at g1 g2 g3 g4 g5 g6 g7 g8 g9
    obtain ⟨e0, e1, e2⟩ := expC_run (rd t2.M) (rd t2.M) g3 g4
      (g5.trans ((n1 _ (trkB (by decide) (by decide)) (by decide)).trans i6))
      (g6.trans ((n1 _ (trkB (by decide) (by decide)) (by decide)).trans i7))
    obtain ⟨d1, d2, d3, -⟩ := sIR_sem I (rd t2.M) [.op .add xS xS x92, .op .add xD xD x36] t2 (rd t2.M) g1
      (by simp +decide [SOp.Ok, Trk, regs, xS, xD, x92, x36]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) e0
    have z4 := size_sIR I [.op .add xS xS x92, .op .add xD xD x36] t2
    generalize semXIR I (sIR [.op .add xS xS x92, .op .add xD xD x36]) t2 = t3 at d1 d2 d3 z4
    have hd : ∀ x, x ≠ xC1 → rd (decS xC1 t3).M x = rd t3.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    have nC : ∀ r, Trk r → r ≠ xS → r ≠ xD → rd t3.M r = rd t2.M r := fun r hr h1 h2 ↦ by
      rw [d1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
    have hT : ∀ x, regs ≤ x → rd (decS xC1 t3).M x = rd t2.M x := fun x hx ↦ by
      simp only [regs] at hx
      rw [hd x (by simp only [xC1]; omega), d2 x (by simp only [regs]; omega)]
    refine ⟨inv_decS d3 (by decide), by rw [size_decS, z4, g2, z3, i2], ?_, ?_, ?_, ?_, ?_,
      fun p' hp' k hk ↦ ?_, fun x hx hx' ↦ ?_⟩
    · rw [hd _ (by decide), d1 _ (trkB (by decide) (by decide)), e1]; congr 1; omega
    · rw [hd _ (by decide), d1 _ (trkB (by decide) (by decide)), e2]; congr 1
    · rw [hd _ (by decide), nC _ (trkB (by decide) (by decide)) (by decide) (by decide), g7,
        n1 _ (trkB (by decide) (by decide)) (by decide), i5]
    · rw [hd _ (by decide), nC _ (trkB (by decide) (by decide)) (by decide) (by decide), g5,
        n1 _ (trkB (by decide) (by decide)) (by decide), i6]
    · rw [hd _ (by decide), nC _ (trkB (by decide) (by decide)) (by decide) (by decide), g6,
        n1 _ (trkB (by decide) (by decide)) (by decide), i7]
    · rw [hT _ (by simp only [regs]; omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp' with hp' | rfl
      · rw [g9 _ (by simp only [regs]; omega) (Or.inl (by omega)), b2 _ (by simp only [regs]; omega),
          i8 p' hp' k hk]
      · rw [g8 k hk, b2 _ (by simp only [regs]; omega), i9 _ (by simp only [regs]; omega) (by omega),
          hS0 _ (by simp only [regs]; omega) (by omega)]
    · rw [hT x hx, g9 x hx (by omega), b2 x hx, i9 x hx (by omega)]
  have hfin := loopK_run I expOut Q s0 a3 (c := xC1) (n := xN1) (K := 2 ^ h) (by decide) (by decide)
    (by decide) q6 hH h0 hstep
  obtain ⟨f1, -, -, -, -, -, -, f8, f9⟩ := hfin
  refine ⟨f1, fun p hp k hk ↦ ⟨?_, ?_⟩, fun x hx hx' ↦ ?_⟩
  · rw [show buf + 2 * (32 * p + k) = buf + 64 * p + 2 * k by ring]
    exact f8 p hp k hk
  · have e := c1 (2 * (32 * p + k) + 1) (by omega)
    rw [← Nat.add_assoc] at e
    rw [f9 _ (by simp only [regs]; omega) (by omega), a2 _ (by simp only [regs]; omega), e]
  · rw [f9 x hx (by omega), hS0 x hx hx']

end Lvm6.X

end ScopeLvm6XDescExp

section ScopeTerminalHorner




set_option maxRecDepth 1024

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

/-- Evaluate one complete block of novel-basis coefficients by splitting its highest index bit. -/
def novelFoldG (z : C2) (factors coeffs : List C2) : ℕ → ℕ → BM C2
  | 0, base => pure (coeffs.getD base z)
  | bits + 1, base => do
    let low ← novelFoldG z factors coeffs bits base
    let high ← novelFoldG z factors coeffs bits (base + 2 ^ bits)
    g2Mul (factors.getD bits z) high low

theorem novelAt_two_pow_add (a : K) {bits j : ℕ} (hb : bits < 64) (hj : j < 2 ^ bits) :
    novelAt (2 ^ bits + j) a = novelAt j a * normVanishingAt bits a := by
  rw [← eval_novel, Lvm6.X.novel_two_pow_add hb hj, Polynomial.eval_mul, eval_novel]
  simp [normVanishing, normVanishingAt, mul_comm, mul_left_comm, mul_assoc]

theorem hs_novelFoldG {z : C2} (hz : ev2 M z = 0) (a : K) (factors coeffs : List C2)
    (bits base : ℕ) (hb : bits ≤ 64)
    (hf : ∀ i < bits, ev2 M (factors.getD i z) = algebraMap K E2 (normVanishingAt i a)) :
    Hs c M (novelFoldG z factors coeffs bits base) fun out ↦ ev2 M out =
      ∑ j ∈ Finset.range (2 ^ bits),
        (coeffs.map (ev2 M)).getD (base + j) 0 * algebraMap K E2 (novelAt j a) := by
  induction bits generalizing base with
  | zero =>
    simp only [novelFoldG]
    apply hs_pure
    have he : novelAt 0 a = 1 := by simp [novelAt]
    rw [ev2_getDz (l := coeffs) rfl hz]
    simp [he]
  | succ bits ih =>
    have hlt : bits < 64 := by omega
    have hf' : ∀ i < bits, ev2 M (factors.getD i z) = algebraMap K E2 (normVanishingAt i a) :=
      fun i hi ↦ hf i (by omega)
    unfold novelFoldG
    refine hs_bind (ih base (by omega) hf') fun low hlo ↦
      hs_bind (ih (base + 2 ^ bits) (by omega) hf') fun high hhi ↦
      hs_mono (hs2_mul _ _ _) fun out ho ↦ ?_
    rw [ho, hlo, hhi, hf bits (by omega), pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum, add_comm]
    apply congrArg (fun y : E2 ↦ (∑ j ∈ Finset.range (2 ^ bits),
      (coeffs.map (ev2 M)).getD (base + j) 0 * algebraMap K E2 (novelAt j a)) + y)
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [novelAt_two_pow_add a hlt (Finset.mem_range.mp hj), map_mul, Nat.add_assoc]
    ring

/-- Read just the seven normalized vanishing factors needed for 68 coefficients. -/
def fpAtHorner (z : C2) (k : List C2 × List C2) (sc : List C2) (pc : Cell) : BM C2 := do
  let ws ← vChain z k.1 6 0 ⟨pc, z.re⟩
  let factors ← mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range 7)
  let lo ← novelFoldG z factors sc 6 0
  let hi ← novelFoldG z factors sc 2 64
  g2Mul (factors.getD 6 z) hi lo

theorem hs_fpAtHorner {z : C2} (hz : ev2 M z = 0) (k : List C2 × List C2)
    (hk : ConstsOK M z 7 k) (sc : List C2) (pc : Cell) :
    Hs c M (fpAtHorner z k sc pc) fun o ↦ ev2 M o = fpV 6 4 (sc.map (ev2 M)) (kv M pc) := by
  have hzk := kv_re_zero hz
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M pc)) := by
    rw [ev2_mk, hzk, vanishingAt_zero_idx]
    rfl
  unfold fpAtHorner
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ (by decide) hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun factors hfs ↦ ?_
  have hf : ∀ i < 7, ev2 M (factors.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hfs hz, getD_range_map _ _ hi]
  refine hs_bind (hs_novelFoldG hz (kv M pc) factors sc 6 0 (by decide) (fun i h ↦ hf i (by omega))) fun lo hlo ↦
    hs_bind (hs_novelFoldG hz (kv M pc) factors sc 2 64 (by decide) (fun i h ↦ hf i (by omega))) fun hi hhi ↦
    hs_mono (hs2_mul _ _ _) fun o ho ↦ ?_
  rw [ho, hlo, hhi, hf 6 (by decide), fpV, sum_range_list, sum_range_list]
  simp only [zero_add, Nat.reducePow]
  ac_rfl

def fpGenHorner (sc : List C2) (ps : List Cell) (gate : Cell) : BM (List C2) :=
  fpPreShort gate >>= fun e ↦
    mapB (fun k ↦ fpAtHorner e.1 e.2.2 sc (ps.getD k gate)) (List.range ps.length)

/-- **`FpAt` for the deployed final level.** -/
theorem fpGenHorner_ok (h kq t cc : ℕ) (hh : h ≤ 64)
    (hc : 0 < cc) (hch : cc * h ≤ 128) (ht : t ≤ (kq + 1) * cc) :
    FpAt (Whir.finE2 6 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht) (fpGenHorner) := by
  intro c M sc ps gate _
  refine hsA_of_hs (hs_bind (hs_fpPreShort gate) fun e he ↦ ?_)
  obtain ⟨hz, _, hk⟩ := he
  refine hs_mono (hs2_mapB _ (fun k ↦ fpV 6 4 (sc.map (ev2 M)) (kv M (ps.getD k gate))) _
    fun k _ ↦ hs_fpAtHorner hz e.2.2 hk sc _) fun fs hfs p hp ↦ ?_
  have hlen : ps.length = (Whir.finE2 6 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht).t := by
    simpa [posOf] using congrArg List.length hp
  rw [hfs]
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < (Whir.finE2 6 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht).t := by simpa [hlen] using h1
  have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk⟩ : ℕ) := by
    have e := congrArg (fun l ↦ l[k]?) hp
    simp only [posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some] at e
    simp only [hk, ↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by omega : k < ps.length)]
  show fpV 6 4 _ (kv M ps[k]) =
    (Whir.fpolyE 6 4 (sc.map (ev2 M)) Whir.lane0).eval (Whir.domE h hh (p ⟨k, hk⟩))
  rw [domE_apply, ← hpk, ofBits_kToNat, eval_fpolyE]

end Lvm6.QC

end ScopeTerminalHorner

section ScopeLvm6XDescGood
-- lvm6 X9 (X8a §3 item 2): the algebraic step from the builder's `GoodB` (on the machine) to X4's `goodAt d Tc W`
-- (the extractor's agreement predicate over `E2`): `encRow` is `encN` (`fwdRun_enc`), the columns and the word
-- are the `E2` coordinates (`encN_coord`, `ysF_coord`). Hence `sbSpec = agreeS (goodAt …)`. New.


/-!
# The builder's predicate is the extractor's

* **`encRow_eq`**: lane `q`'s encoding (`fwdNIR` of the zero-padded first `d + 1` column words) is
  `encN ptK (column q, first d + 1)` at every position `j < 2^ℓ`.
* **`goodB_iff_goodAt`**: with the round's word position-major at `buf` (`HoldsW`, table entry `(buf, 2·2^m)`) and
  column `2⟨u⟩ + i` holding coordinate `i` of `Tc u`, `GoodB … j ↔ goodAt d Tc W j` for `j < 2^ℓ`.
* **`sbSpec_eq_goodAt`**: hence `sbSpec … = agreeS ℓ (d + 1) (goodAt d Tc W)`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

/-- A zero-padded message's `encN` is the short message's. -/
theorem encN_pad (f : ℕ → BF64) {k n : ℕ} (hk : k ≤ n) (hf : ∀ x, k ≤ x → f x = 0) (j : ℕ) :
    encN ptK (fun x : Fin n ↦ f x) j = encN ptK (fun x : Fin k ↦ f x) j := by
  simp only [encN]
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ f x * algebraMap BF64 BF64 ((novelX ptK x).eval (ptK j))) n,
    Fin.sum_univ_eq_sum_range (fun x ↦ f x * algebraMap BF64 BF64 ((novelX ptK x).eval (ptK j))) k,
    ← Finset.sum_range_add_sum_Ico _ hk,
    Finset.sum_eq_zero (s := Ico k n) (fun x hx ↦ by rw [hf x (Finset.mem_Ico.1 hx).1, zero_mul]), add_zero]

/-- **Lane `q`'s encoding is `encN`** of its first `d + 1` column words. -/
theorem encRow_eq (M : Mem) {N ℓ colB str d q : ℕ} (hN : ℓ ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ) {j : ℕ}
    (hj : j < 2 ^ ℓ) :
    encRow M N ℓ colB str d q j = encN ptK (fun x : Fin (d + 1) ↦ rdK M (colB + str * q + x)) j := by
  let f : ℕ → BF64 := fun x ↦ if x < d + 1 then rdK M (colB + str * q + x) else 0
  have e1 : encRow M N ℓ colB str d q j = encN ptK (fun x : Fin (2 ^ ℓ) ↦ f x) j := by
    refine fwdRun_enc ptK_xor (ptK_injOn hN64) le_rfl hN (fun x : Fin (2 ^ ℓ) ↦ f x) f (fun x ↦ ?_) hj
    by_cases h : x < 2 ^ ℓ
    · rw [dif_pos h]
    · rw [dif_neg h]; exact if_neg (by omega)
  rw [e1, encN_pad f hd (fun x hx ↦ if_neg (by omega))]
  exact congrArg (fun c : Fin (d + 1) → BF64 ↦ encN ptK c j) (funext fun x ↦ if_pos x.2)

theorem coord_ext {z w : E2} (h : ∀ i : Fin 2, basisE2.coord i z = basisE2.coord i w) : z = w :=
  basisE2.ext_elem fun i ↦ by rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply]; exact h i

/-- **The builder's agreement predicate is the extractor's** at position `j < 2^ℓ`. -/
theorem goodB_iff_goodAt {M : Mem} {N ℓ colB str d tS r m buf : ℕ} {W : Wd E2 (2 ^ ℓ) m} {Tc : CT E2 m}
    (hN : ℓ ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hW : HoldsW M buf ℓ m W) (hb : tbBase M tS r = buf) (ho : tbOcc M tS r = 2 * 2 ^ m)
    (hC : ∀ (u : Fin m → Bool) (i : Fin 2), ∀ x < d + 1,
      rdK M (colB + str * (2 * bitsToNat u + i) + x) = basisE2.coord i (Tc u x))
    {j : ℕ} (hj : j < 2 ^ ℓ) :
    GoodB M N ℓ colB str d tS r j ↔ goodAt d Tc W j := by
  -- lane `2⟨u⟩ + i`: its encoding and its word are coordinate `i`
  have hE : ∀ (u : Fin m → Bool) (i : Fin 2), encRow M N ℓ colB str d (2 * bitsToNat u + i) j =
      basisE2.coord i (encN ptK (fun x : Fin (d + 1) ↦ Tc u x) j) := fun u i ↦ by
    rw [encRow_eq M hN hN64 hd hj, encN_coord basisE2]
    exact congrArg (fun c : Fin (d + 1) → BF64 ↦ encN ptK c j) (funext fun x ↦ hC u i x x.2)
  have hV : ∀ (u : Fin m → Bool) (i : Fin 2),
      rdK M (tbBase M tS r + (2 * bitsToNat u + i) + tbOcc M tS r * j) = basisE2.coord i (wAtN (W u) j) :=
    fun u i ↦ by
      have h2 := ysF_coord hW hb ho u ⟨j, hj⟩
      rw [show wAtN (W u) j = W u ⟨j, hj⟩ from dif_pos hj]
      fin_cases i
      · show rdK M (tbBase M tS r + (2 * bitsToNat u + 0) + tbOcc M tS r * j) = basisE2.coord 0 _
        rw [Nat.add_zero]; exact h2.1
      · show rdK M (tbBase M tS r + (2 * bitsToNat u + 1) + tbOcc M tS r * j) = basisE2.coord 1 _
        exact h2.2
  constructor
  · intro hg u
    refine coord_ext fun i ↦ ?_
    have hq : 2 * bitsToNat u + (i : ℕ) < tbOcc M tS r := by
      have := bitsToNat_lt u; have := i.2; rw [ho]; omega
    rw [← hE, ← hV]
    exact hg _ hq
  · intro hg q hq
    rw [ho] at hq
    have hq2 : q / 2 < 2 ^ m := by omega
    let u : Fin m → Bool := fun i ↦ (q / 2).testBit i
    have hu : bitsToNat u = q / 2 := bitsToNat_testBit hq2
    have eq : q = 2 * bitsToNat u + ((⟨q % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) : ℕ) := by
      simp only [hu, Fin.val_mk]; omega
    rw [eq, hE, hV, hg u]

open Classical in
/-- **The builder's list is the extractor's `S`**: `sbSpec = agreeS ℓ (d + 1) (goodAt d Tc W)`. -/
theorem sbSpec_eq_goodAt {M : Mem} {N ℓ colB str d tS r m buf : ℕ} {W : Wd E2 (2 ^ ℓ) m} {Tc : CT E2 m}
    (hN : ℓ ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hW : HoldsW M buf ℓ m W) (hb : tbBase M tS r = buf) (ho : tbOcc M tS r = 2 * 2 ^ m)
    (hC : ∀ (u : Fin m → Bool) (i : Fin 2), ∀ x < d + 1,
      rdK M (colB + str * (2 * bitsToNat u + i) + x) = basisE2.coord i (Tc u x)) :
    sbSpec M N ℓ colB str d tS r = agreeS ℓ (d + 1) (goodAt d Tc W) :=
  sbSpec_eq_agreeS M N ℓ colB str d tS r fun _ hj ↦ goodB_iff_goodAt hN hN64 hd hW hb ho hC hj

end Lvm6.X

end ScopeLvm6XDescGood

section ScopeLvm6XDescSbW
-- lvm6 X9 (X8a F-X8a-3): the builder `sbIR` meets `SbOkW` with `S = sbSpec`. X8a's one-piece proof timed out;
-- here it is four lemmas: the head (prologue, table, flag clear), the lane loop, the output, the assembly. New.


/-!
# The builder meets `SbOkW`

* **`sbHead_sem`**: after the prologue, `wtabNIR` and the flag clear: `q = 0`, the word's base and row stride in
  `bBase`/`bOcc`, the sources kept (`SrcEq`), the basis table (`TabOk`), every flag zero.
* **`sbLanes_sem`**: the lane loop (`loopK_runLe` over `laneB_sem`) runs `occ ≤ K` lanes: `FlagInv … occ`.
* **`sbIR_okW`**: with the listing (`scanIR_sem`) and `sbSpec_eq`, the builder meets
  `SbOkW I (sbIR …) B ℓ (sbSpec M₀ …) (PreB M₀ B ℓ r)`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

/-- The builder's head: prologue, basis table, flag clear. -/
def sbHead (N ℓ B tS : ℕ) : XIR := .seq (sIR (sbPro tS)) (.seq (wtabNIR N (tbA' B ℓ)) (zeroIR (2 ^ ℓ) (flA B ℓ)))

theorem semXIR_sbIR (I : Array Word) (N ℓ B colB str d tS K : ℕ) (s : St) :
    semXIR I (sbIR N ℓ B colB str d tS K) s = semXIR I (scanIR ℓ B d)
      (semXIR I (.loopK bC1 bOcc (toWord K) (laneB N ℓ B colB str d)) (semXIR I (sbHead N ℓ B tS) s)) := by
  simp only [sbIR, sbHead, semXIR_seq]

theorem hasOut_sbIR (N ℓ B colB str d tS K : ℕ) : hasOut (sbIR N ℓ B colB str d tS K) = false := by
  simp [sbIR, laneB, scanIR, scanBody, cmpBody, sbPro, hasOut, hasOut_sIR, mcpLoop, mcpBody, zeroIR, zeroBody,
    hasOut_wtabNIR', hasOut_fwdNIR']

/-- **The head**: `q = 0`, base and row stride loaded, sources kept, the table written, the flags zero. -/
theorem sbHead_sem (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ B tS r : ℕ} (M₀ : Mem) (hN : N ≤ 64)
    (hN1 : 1 ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ s.M.size)
    (hNN : N * N ≤ 8 * 2 ^ ℓ) (hR : rd s.M xR = toWord r) (hS : SrcEq M₀ B ℓ s.M)
    (hT1 : OutB B ℓ (tS + 2 * r)) (hT2 : OutB B ℓ (tS + 2 * r + 1)) (hT3 : tS + 2 * r + 1 < 2 ^ 64) :
    let t := semXIR I (sbHead N ℓ B tS) s
    Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M bQ = toWord 0 ∧ rd t.M bBase = toWord (tbBase M₀ tS r) ∧
      rd t.M bOcc = toWord (tbOcc M₀ tS r) ∧ SrcEq M₀ B ℓ t.M ∧ TabOk N B ℓ t.M ∧
      ∀ j < 2 ^ ℓ, rd t.M (flA B ℓ + j) = 0 := by
  intro t
  have hs := hM.1
  have eS : sA B = B + 4096 := rfl
  have eF : flA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eT : tbA' B ℓ = B + 4096 + 2 ^ ℓ + 2 * 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hL : 2 ^ ℓ < 2 ^ 64 := by omega
  simp only [regs] at hB hs
  have hT1' := hT1
  simp only [OutB, regs] at hT1'
  obtain ⟨p0, p1, p2, p3⟩ := sbPro_run (tS := tS) (rd s.M) (rd s.M) hR (hM.2 0 (by decide)) (by omega)
    (by simp only [regs]; omega)
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s.M) (sbPro tS) s (rd s.M) hM (ok_sbPro tS) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) p0
  have eB : rd s.M (r + r + tS) = toWord (tbBase M₀ tS r) := by
    rw [show r + r + tS = tS + 2 * r by ring, hS _ hT1.1 hT1.2, tbBase, toWord_toNat]
  have eO : rd s.M (r + r + tS + 1) = toWord (tbOcc M₀ tS r) := by
    rw [show r + r + tS + 1 = tS + 2 * r + 1 by ring, hS _ hT2.1 hT2.2, tbOcc, toWord_toNat]
  have hBa1 := (a1 bBase (trkB (by decide) (by decide))).trans (p1.trans eB)
  have hO1 := (a1 bOcc (trkB (by decide) (by decide))).trans (p2.trans eO)
  have hQ1 := (a1 bQ (trkB (by decide) (by decide))).trans p3
  have z1 := size_sIR I (sbPro tS) s
  simp only [t, sbHead, semXIR_seq]
  generalize semXIR I (sIR (sbPro tS)) s = s1 at a1 a2 a3 hBa1 hO1 hQ1 z1
  obtain ⟨w1, w2, w3, w4⟩ := wtabNIR_sem I s1 a3 hN hN1 (tb := tbA' B ℓ) (by simp only [regs]; omega)
    (by omega) (by omega)
  have k2 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (wtabNIR N (tbA' B ℓ)) s1).M x = rd s1.M x := fun x h1 h2 ↦
    keepHi I (wf_wtabNIR ..) (allBelow_wtabNIR ..) s1 a3 h1 h2
  generalize semXIR I (wtabNIR N (tbA' B ℓ)) s1 = s2 at w1 w2 w3 w4 k2
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s2 w3 (n := 2 ^ ℓ) (dst := flA B ℓ) hL (by simp only [regs]; omega)
    (by omega) (by omega)
  have k3 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2).M x = rd s2.M x :=
    fun x h1 h2 ↦ keepHi I (wf_zeroIR ..) (allBelow_mono (by decide) (allBelow_zeroIR ..)) s2 w3 h1 h2
  have z3 := size_sem I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2
  generalize semXIR I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2 = s3 at c1 c2 c3 k3 z3
  have g3 : ∀ x, 190 ≤ x → x < 256 → rd s3.M x = rd s1.M x := fun x h1 h2 ↦ by
    rw [k3 x (by omega) h2, k2 x (by omega) h2]
  refine ⟨c3, by rw [z3, w4, z1], ?_, ?_, ?_, fun x hx hx' ↦ ?_, fun v hv i hi ↦ ?_, fun j hj ↦ c1 j hj⟩
  · rw [g3 _ (by decide) (by decide), hQ1]
  · rw [g3 _ (by decide) (by decide), hBa1]
  · rw [g3 _ (by decide) (by decide), hO1]
  · simp only [regs] at hx
    rw [c2 x (by simp only [regs]; omega) (by omega), w2 x (by simp only [regs]; omega) (by omega),
      a2 x (by simp only [regs]; omega), hS x (by simp only [regs]; omega) hx']
  · have := w1 v hv i hi
    simp only [rdK] at this ⊢
    rw [c2 _ (by simp only [regs]; omega) (by omega), this]

/-- **The lane loop**: from the head's state, `occ ≤ K` lanes; afterwards flag `j` is zero iff every lane agrees. -/
theorem sbLanes_sem (I : Array Word) (t : St) (hM : Inv t.M) {N ℓ B colB str d tS r K : ℕ} (M₀ : Mem)
    (hN : N ≤ 64) (hℓN : ℓ ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ t.M.size)
    (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 1 ≤ 2 ^ ℓ) (hK : K < 2 ^ 64) (hoK : tbOcc M₀ tS r ≤ K)
    (hW : ∀ q < tbOcc M₀ tS r, ∀ j < 2 ^ ℓ, OutB B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ q < tbOcc M₀ tS r, (∀ x < d + 1, OutB B ℓ (colB + str * q + x)) ∧ colB + str * q + (d + 1) < 2 ^ 64)
    (hQ : rd t.M bQ = toWord 0) (hBa : rd t.M bBase = toWord (tbBase M₀ tS r))
    (hO : rd t.M bOcc = toWord (tbOcc M₀ tS r)) (hS : SrcEq M₀ B ℓ t.M) (hT : TabOk N B ℓ t.M)
    (hF : ∀ j < 2 ^ ℓ, rd t.M (flA B ℓ + j) = 0) :
    let t' := semXIR I (.loopK bC1 bOcc (toWord K) (laneB N ℓ B colB str d)) t
    Inv t'.M ∧ t'.M.size = t.M.size ∧ SrcEq M₀ B ℓ t'.M ∧
      FlagInv M₀ N ℓ B colB str d tS r (tbOcc M₀ tS r) t'.M := by
  intro t'
  have hs := hM.1
  simp only [regs] at hB hs
  let Q : ℕ → St → Prop := fun q u ↦ Inv u.M ∧ u.M.size = t.M.size ∧ rd u.M bQ = toWord q ∧
    rd u.M bBase = toWord (tbBase M₀ tS r) ∧ rd u.M bOcc = toWord (tbOcc M₀ tS r) ∧ SrcEq M₀ B ℓ u.M ∧
    TabOk N B ℓ u.M ∧ FlagInv M₀ N ℓ B colB str d tS r q u.M
  have hE0 : ∀ i, i ≠ bC1 → i ≠ cTmp → rd (entryK bC1 bOcc (toWord K) t.M) i = rd t.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hH0 : ∀ x, regs ≤ x → rd (entryK bC1 bOcc (toWord K) t.M) x = rd t.M x := fun x hx ↦
    hE0 x (by simp only [regs, bC1] at hx ⊢; omega) (by simp only [regs, cTmp] at hx ⊢; omega)
  have h0 : Q 0 ⟨entryK bC1 bOcc (toWord K) t.M, t.o⟩ := by
    refine ⟨inv_entryK hM (by decide), by simp only [size_entryK], ?_, ?_, ?_, hS.of_heap hH0,
      hT.of_heap (by simp only [regs]; omega) hH0, fun j hj ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), hQ]
    · rw [hE0 _ (by decide) (by decide), hBa]
    · rw [hE0 _ (by decide) (by decide), hO]
    · refine ⟨fun _ q' hq' ↦ absurd hq' (Nat.not_lt_zero _), fun _ ↦ ?_⟩
      rw [hH0 _ (by simp only [regs, flA, yA]; omega), hF j hj]
  have hstep : ∀ q u, q < tbOcc M₀ tS r → Q q u →
      Q (q + 1) (decS bC1 (semXIR I (laneB N ℓ B colB str d) u)) := by
    rintro q u hq ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := laneB_sem I u i1 M₀ hN hℓN (by simp only [regs]; omega) hE
      (by omega) hNN hd (hW q hq) (hC q hq).1 (hC q hq).2 i3 i4 i5 i6 i7 i8
    have hh : ∀ x, regs ≤ x → rd (decS bC1 (semXIR I (laneB N ℓ B colB str d) u)).M x =
        rd (semXIR I (laneB N ℓ B colB str d) u).M x := fun x hx ↦
      rd_decS (by simp only [regs, bC1] at hx ⊢; omega) _
    refine ⟨inv_decS l1 (by decide), by rw [size_decS, size_sem, i2], ?_, ?_, ?_, l5.of_heap hh,
      l6.of_heap (by simp only [regs]; omega) hh, l7.of_heap (by simp only [regs]; omega) hh⟩
    · rw [rd_decS (by decide), l2]
    · rw [rd_decS (by decide), l3, i4]
    · rw [rd_decS (by decide), l4, i5]
  obtain ⟨g1, g2, -, -, -, g6, -, g8⟩ := loopK_runLe I (laneB N ℓ B colB str d) Q t hM (c := bC1) (n := bOcc)
    (m := tbOcc M₀ tS r) (K := K) (by decide) (by decide) (by decide) (by decide) hO hoK hK h0 hstep
  exact ⟨g1, g2, g6, g8⟩

open Classical in
/-- **The agreement-set builder meets `SbOkW`** with `S = sbSpec M₀ …` (the first `d + 3` positions where every
lane `q < occ` encodes to the round's folded word), from `PreB M₀ B ℓ r`: the round's table entry, the folded word
and the columns lie outside the scratch, `occ ≤ K`, `d + 3 ≤ 2^ℓ`, the basis table fits the scratch. -/
theorem sbIR_okW (I : Array Word) {N ℓ B colB str d tS K r : ℕ} (M₀ : Mem) (hN : N ≤ 64) (hN1 : 1 ≤ N)
    (hℓN : ℓ ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 3 ≤ 2 ^ ℓ)
    (hK : K < 2 ^ 64) (hoK : tbOcc M₀ tS r ≤ K)
    (hT1 : OutB B ℓ (tS + 2 * r)) (hT2 : OutB B ℓ (tS + 2 * r + 1)) (hT3 : tS + 2 * r + 1 < 2 ^ 64)
    (hW : ∀ q < tbOcc M₀ tS r, ∀ j < 2 ^ ℓ, OutB B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ q < tbOcc M₀ tS r, (∀ x < d + 1, OutB B ℓ (colB + str * q + x)) ∧ colB + str * q + (d + 1) < 2 ^ 64) :
    SbOkW I (sbIR N ℓ B colB str d tS K) B ℓ (sbSpec M₀ N ℓ colB str d tS r) (PreB M₀ B ℓ r) := by
  rintro s ⟨hR, hS⟩ hM hsz
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := sbHead_sem I s hM M₀ hN hN1 hB hE hsz hNN hR hS hT1 hT2 hT3
    (N := N) (ℓ := ℓ) (tS := tS)
  have hsz1 : fdEnd B ℓ ≤ (semXIR I (sbHead N ℓ B tS) s).M.size := by rw [a2]; exact hsz
  obtain ⟨g1, g2, g6, g8⟩ := sbLanes_sem I _ a1 M₀ hN hℓN hB hE hsz1 hNN (by omega) hK hoK hW hC a3 a4 a5 a6 a7
    a8 (colB := colB) (str := str) (d := d)
  have hsz2 : fdEnd B ℓ ≤ (semXIR I (.loopK bC1 bOcc (toWord K) (laneB N ℓ B colB str d))
      (semXIR I (sbHead N ℓ B tS) s)).M.size := by rw [g2]; exact hsz1
  have hG : ∀ j < 2 ^ ℓ, rd (semXIR I (.loopK bC1 bOcc (toWord K) (laneB N ℓ B colB str d))
      (semXIR I (sbHead N ℓ B tS) s)).M (flA B ℓ + j) = 0 ↔
      (fun j ↦ @decide (GoodB M₀ N ℓ colB str d tS r j) (Classical.propDecidable _)) j = true := fun j hj ↦
    (g8 j hj).trans (@decide_eq_true_iff (GoodB M₀ N ℓ colB str d tS r j) (Classical.propDecidable _)).symm
  obtain ⟨d1, d2, d3⟩ := scanIR_sem I _ g1 _ hB hE hsz2 hd hG
  rw [sbSpec_eq, semXIR_sbIR]
  refine ⟨d2, d1, ?_, fun x hx hx' ↦ ?_⟩
  · rw [← semXIR_sbIR]; exact sem_o I _ s (hasOut_sbIR ..)
  · have hdE : sA B + (d + 3) ≤ fdEnd B ℓ := by simp only [sA, fdEnd]; omega
    rw [d3 x hx (by omega), g6 x hx hx', hS x hx hx']

/-- A lane of the builder within `2^(ℓ + 13)` (`ℓ ≤ 21`, `N = ℓ + 1`). -/
theorem laneBCost_le {ℓ d : ℕ} (hℓ : ℓ ≤ 21) (hd : d + 1 ≤ 2 ^ ℓ) : laneBCost (ℓ + 1) ℓ d + 3 ≤ 2 ^ (ℓ + 13) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · unfold laneBCost
    norm_num at hd ⊢
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    have hP : 2 ^ (k + 1 + 13) = 16384 * 2 ^ k := by rw [pow_add, pow_succ]; ring
    have hP1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hH : k + 1 - 1 = k := by omega
    unfold laneBCost
    rw [hH, hP, hP1]
    rw [hP1] at hd
    generalize 2 ^ k = H at hd ⊢
    have h1 : (67 + 14 * (k + 1 + 1)) * H ≤ 507 * H := Nat.mul_le_mul_right H (by omega)
    have h2 : (k + 1) * ((67 + 14 * (k + 1 + 1)) * H + 27) ≤ 21 * (507 * H + 27) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

/-- **The builder within X9's affine cap** (`ℓ ≤ 21`, `N = ℓ + 1`, `d + 1 ≤ 2^ℓ`): `sbCost ≤ 2^27 + K·2^(ℓ + 13)`, so
`cost (sbIR …) ≤ sbCap i n` at level `i` (`ℓ = ht6 i`) whenever its lane bound `K ≤ n`. -/
theorem sbCost_le {ℓ d K : ℕ} (hℓ : ℓ ≤ 21) (hd : d + 1 ≤ 2 ^ ℓ) :
    sbCost (ℓ + 1) ℓ d K ≤ 2 ^ 27 + K * 2 ^ (ℓ + 13) := by
  have hL := laneBCost_le hℓ hd
  have hP : 2 ^ ℓ ≤ 2097152 := (Nat.pow_le_pow_right (by norm_num) hℓ).trans (by norm_num)
  have hF : (ℓ + 1 - 1) * (1077 + 45 * (ℓ + 1)) ≤ 21 * 2067 := Nat.mul_le_mul (by omega) (by omega)
  have := Nat.mul_le_mul_left K hL
  have e : (2 : ℕ) ^ 27 = 134217728 := by norm_num
  unfold sbCost
  rw [e]
  omega

end Lvm6.X

end ScopeLvm6XDescSbW

section ScopeLvm6XDescL0
-- lvm6 X9 (X8a §3 item 3): level 0's expansion `expIR` writes W1's level-0 word position-major (`HoldsW`, the
-- `foldIR` input), lane `s` = `laneVal true (replicate 18 0 ++ row) s` (IDX's `getD_pad_shift`). New.


/-!
# Level 0's word on the machine

* **`expIR_holds`**: if the heap holds X2's level-0 rows (46 `K` words per position, word `t` of row `p` at
  `base + 46 p + t`), then after `expIR h base buf` the buffer holds, position-major over `6` lane variables, the word
  `u, p ↦ laneVal true (replicate 18 0 ++ row p) ⟨u⟩` (`HoldsW … buf h 6`).
* **`expIR_holds_wordE`**: the same for W1's `wordE true 0 6 h cs` when commitment `0` has height `h` and its row `p`
  is V1's padded row `replicate 18 0 ++ row p`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

/-- **Level 0's expansion is W1's word, position-major.** -/
theorem expIR_holds (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 32 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 64 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 64 * 2 ^ h ≤ s.M.size) (hdis : base + 32 * 2 ^ h ≤ buf ∨ buf + 64 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hrow : ∀ p < 2 ^ h, ∀ t < 32, rdK s.M (base + 32 * p + t) = (row p).getD t 0) :
    HoldsW (semXIR I (expIR h base buf) s).M buf h 5
      (fun u p ↦ Lvm6.Whir.laneVal true (List.replicate 0 0 ++ row p) (bitsToNat u)) := by
  obtain ⟨-, -, hv, -⟩ := expIR_sem I s hM hb hb2 hbuf hbuf2 hsz hdis
  intro p u
  dsimp only
  have hu : bitsToNat u < 32 := bitsToNat_lt u
  obtain ⟨e0, e1⟩ := hv p p.2 (bitsToNat u) hu
  have ea : buf + 2 * ((p : ℕ) * 2 ^ 5 + bitsToNat u) = buf + 2 * (32 * p + bitsToNat u) := by ring
  rw [rdE2, ea, Lvm6.Whir.laneVal, if_pos rfl, QuadraticAlgebra.algebraMap_eq]
  rw [getD_pad_shift _ _ hu, ← hrow p p.2 (31 - bitsToNat u) (by omega)]
  rw [show base + 32 * (p : ℕ) + 31 - bitsToNat u = base + 32 * p + (31 - bitsToNat u) by omega] at e0
  simp only [rdK, e0, e1]
  rfl

/-- **W1's level-0 word** (`wordE true 0 5 h cs`), position-major after `expIR`, when commitment `0` has height `h`
and row `p` is V1's row of X2's 32 words. -/
theorem expIR_holds_wordE (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 32 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 64 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 64 * 2 ^ h ≤ s.M.size) (hdis : base + 32 * 2 ^ h ≤ buf ∨ buf + 64 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hrow : ∀ p < 2 ^ h, ∀ t < 32, rdK s.M (base + 32 * p + t) = (row p).getD t 0)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {c : ℕ × ℕ × LeanVM.Protocol.Compile.Word}
    (hc : cs[0]? = some c) (hc1 : c.1 = h) (hcr : ∀ p < 2 ^ h, c.2.2 p = List.replicate 0 0 ++ row p) :
    HoldsW (semXIR I (expIR h base buf) s).M buf h 5 (Lvm6.Whir.wordE true 0 5 h cs) := by
  have H := expIR_holds I s hM hb hb2 hbuf hbuf2 hsz hdis row hrow
  intro p u
  rw [H p u, Lvm6.Whir.wordE, hc]
  dsimp only
  rw [hc1, Nat.mod_eq_of_lt p.2, hcr p p.2]

end Lvm6.X

end ScopeLvm6XDescL0

section ScopeLvm6XDescTr
-- lvm6 X9 (X8a §3 item 4, M4): a level's transition `trIR`: the fold chain (`foldIR` per round, buffer `k` to
-- buffer `k + 1`, W1's `foldQ` at `domE`) and the round tables the loaders (`ldF`, table `tb`) and the builder
-- (`sbIR`, table `tS`) read; `levelX_sem_tr` discharges `levelX_sem`'s transition hypothesis. New.


/-!
# A level's transition: the fold chain and the round tables

* **`foldsIR h m j bf ch`**: `j` folds, fold `k` reads buffer `bf k` (a word on `m + j − k` lane variables,
  position-major, `HoldsW`) and the challenge pair at `ch k`, and writes buffer `bf (k + 1)`.
  **`ChainW`**: buffer `k` holds the word folded by the first `k` challenges (the shape of X4's `foldsQX`).
  **`foldsIR_sem`**: `ChainW` after the chain, `Inv`, no output, the heap outside buffers `1..j` kept.
* **`wrsIR`** (stores of constants), **`tabsIR`**: round `r`'s entries (decode order: round `0` is the most folded
  word): `tb + 2r ↦ (bf (j−1−r), 2·2^(m+1+r))` (the unfolded word, for `ldF`), `tS + 2r ↦ (bf (j−r), 2·2^(m+r))` (the
  folded word, for `sbIR`). **`TabW`**, **`tabsIR_sem`**, **`TabW.entries`** (the entries as `tbBase`/`tbOcc`).
* **`trIR`** `= foldsIR ; tabsIR`; **`trIR_sem`**; **`levelX_sem_tr`**: `levelX_sem` with `L.tr = trIR …` and
  `M₀` = the heap after the transition, from `Q 0` of any state with the chain and the tables.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

attribute [local irreducible] entryK storeM

/-! ## Words under a heap frame -/

theorem rdE2_of_frame {M M' : Mem} {a : ℕ} (h0 : rd M' a = rd M a) (h1 : rd M' (a + 1) = rd M (a + 1)) :
    rdE2 M' a = rdE2 M a := by
  simp only [rdE2, rdK, h0, h1]

theorem HoldsW.of_frame {M M' : Mem} {buf h m : ℕ} {W : Wd E2 (2 ^ h) m} (hW : HoldsW M buf h m W)
    (hf : ∀ x, buf ≤ x → x < buf + 2 * 2 ^ (h + m) → rd M' x = rd M x) : HoldsW M' buf h m W := by
  intro p u
  have hu := bitsToNat_lt u
  have hp := p.isLt
  have hk : (p : ℕ) * 2 ^ m + bitsToNat u < 2 ^ (h + m) := by
    rw [pow_add]
    have : ((p : ℕ) + 1) * 2 ^ m ≤ 2 ^ h * 2 ^ m := Nat.mul_le_mul_right _ hp
    rw [Nat.add_mul, one_mul] at this
    omega
  rw [← hW p u]
  exact rdE2_of_frame (hf _ (by omega) (by omega)) (hf _ (by omega) (by omega))

/-! ## The fold chain -/

/-- **`j` folds**: buffer `bf k` (on `m + j − k` lane variables) to `bf (k + 1)`, challenge pair at `ch k`. -/
def foldsIR (h : ℕ) : (m j : ℕ) → (bf ch : ℕ → ℕ) → XIR
  | _, 0, _, _ => .blk []
  | m, j + 1, bf, ch => .seq (foldIR h (m + j) (bf 0) (bf 1) (ch 0))
      (foldsIR h m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1)))

/-- **The chain's words**: buffer `k` holds the word folded by the first `k` challenges (X4's `foldsQX`). -/
def ChainW (M : Mem) (h : ℕ) (hh : h ≤ 64) : (m j : ℕ) → (bf : ℕ → ℕ) → List (E2 × E2) →
    Wd E2 (2 ^ h) (m + j) → Prop
  | m, 0, bf, _, W => HoldsW M (bf 0) h m W
  | m, j + 1, bf, ch, W => HoldsW M (bf 0) h (m + j + 1) W ∧
      ChainW M h hh m j (fun k ↦ bf (k + 1)) ch.tail (foldQ (domE h hh) (ch.headD (0, 0)).1 (ch.headD (0, 0)).2 W)

/-- Buffer `k`'s size (words) in a chain of `j` folds down to `m` lane variables. -/
def bsz (h m j k : ℕ) : ℕ := 2 * 2 ^ (h + (m + j - k))

theorem bsz_zero (h m j : ℕ) : bsz h m (j + 1) 0 = 4 * 2 ^ (h + (m + j)) := by
  rw [bsz, show h + (m + (j + 1) - 0) = h + (m + j) + 1 by omega, pow_succ]; ring

theorem bsz_one (h m j : ℕ) : bsz h m (j + 1) 1 = 2 * 2 ^ (h + (m + j)) := by
  rw [bsz, show m + (j + 1) - 1 = m + j by omega]

theorem bsz_succ (h m j k : ℕ) : bsz h m (j + 1) (k + 1) = bsz h m j k := by
  rw [bsz, bsz, show m + (j + 1) - (k + 1) = m + j - k by omega]

theorem getD_tail' {α : Type} (l : List α) (d : α) (k : ℕ) : l.tail.getD k d = l.getD (k + 1) d := by
  cases l <;> simp

theorem headD_eq_getD {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by
  cases l <;> simp

/-- **The fold chain on the machine.** -/
theorem foldsIR_sem (I : Array Word) {h : ℕ} (hh : h ≤ 64) (m : ℕ) :
    ∀ (j : ℕ) (bf ch : ℕ → ℕ) (l : List (E2 × E2)) (W : Wd E2 (2 ^ h) (m + j)) (s : St), Inv s.M →
      m + j < 64 →
      (∀ k ≤ j, regs ≤ bf k ∧ bf k + bsz h m j k < 2 ^ 64 ∧ bf k + bsz h m j k ≤ s.M.size) →
      (∀ k < j, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64) →
      (∀ k ≤ j, ∀ k' ≤ j, k ≠ k' → bf k + bsz h m j k ≤ bf k' ∨ bf k' + bsz h m j k' ≤ bf k) →
      (∀ k < j, ∀ k', 1 ≤ k' → k' ≤ j → ch k + 4 ≤ bf k' ∨ bf k' + bsz h m j k' ≤ ch k) →
      HoldsW s.M (bf 0) h (m + j) W →
      (∀ k < j, rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2) →
      ChainW (semXIR I (foldsIR h m j bf ch) s).M h hh m j bf l W ∧ Inv (semXIR I (foldsIR h m j bf ch) s).M ∧
        (semXIR I (foldsIR h m j bf ch) s).o = s.o ∧
        (semXIR I (foldsIR h m j bf ch) s).M.size = s.M.size ∧
        ∀ x, regs ≤ x → (∀ k, 1 ≤ k → k ≤ j → x < bf k ∨ bf k + bsz h m j k ≤ x) →
          rd (semXIR I (foldsIR h m j bf ch) s).M x = rd s.M x
  | 0, bf, ch, l, W, s, hM, _, _, _, _, _, hW, _ => ⟨hW, hM, rfl, rfl, fun _ _ _ ↦ rfl⟩
  | j + 1, bf, ch, l, W, s, hM, hm, hB, hC, hD, hDC, hW, hch => by
    have hs := hM.1
    simp only [regs] at hs
    obtain ⟨b0, b0', b0s⟩ := hB 0 (by omega)
    obtain ⟨b1, b1', b1s⟩ := hB 1 (by omega)
    rw [bsz_zero] at b0' b0s
    rw [bsz_one] at b1' b1s
    obtain ⟨c0, c0'⟩ := hC 0 (by omega)
    have d01 := hD 0 (by omega) 1 (by omega) (by omega)
    rw [bsz_zero, bsz_one] at d01
    have dc := hDC 0 (by omega) 1 le_rfl (by omega)
    rw [bsz_one] at dc
    obtain ⟨hα, hβ⟩ := hch 0 (by omega)
    rw [← headD_eq_getD] at hα hβ
    -- the first fold
    have H1 := foldIR_holds I s hM hh (m := m + j) (by omega) b0 (by omega) c0 c0' b1 b1' b1s (by omega) dc hW hα hβ
    obtain ⟨-, f2, f3, f4⟩ := foldIR_sem I s hM (h := h) (m := m + j) (inB := bf 0) (outB := bf 1) (chA := ch 0)
      (by omega) b0 (by omega) c0 c0' b1 b1' b1s (by omega) dc
    have z1 := size_sem I (foldIR h (m + j) (bf 0) (bf 1) (ch 0)) s
    simp only [foldsIR, semXIR_seq]
    generalize semXIR I (foldIR h (m + j) (bf 0) (bf 1) (ch 0)) s = s1 at H1 f2 f3 f4 z1
    -- the rest
    obtain ⟨g1, g2, g3, g4, g5⟩ := foldsIR_sem I hh m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1)) l.tail _ s1 f3
      (by omega)
      (fun k hk ↦ by
        obtain ⟨x1, x2, x3⟩ := hB (k + 1) (by omega)
        rw [bsz_succ] at x2 x3
        exact ⟨x1, x2, by rw [z1]; exact x3⟩)
      (fun k hk ↦ hC (k + 1) (by omega))
      (fun k hk k' hk' hne ↦ by
        have := hD (k + 1) (by omega) (k' + 1) (by omega) (by omega)
        rwa [bsz_succ, bsz_succ] at this)
      (fun k hk k' hk1 hk' ↦ by
        have := hDC (k + 1) (by omega) (k' + 1) (by omega) (by omega)
        rwa [bsz_succ] at this)
      H1
      (fun k hk ↦ by
        obtain ⟨e1, e2⟩ := hch (k + 1) (by omega)
        have hd := hDC (k + 1) (by omega) 1 le_rfl (by omega)
        rw [bsz_one] at hd
        obtain ⟨x1, -⟩ := hC (k + 1) (by omega)
        simp only [regs] at x1
        rw [getD_tail']
        refine ⟨(rdE2_of_frame (f2 _ (by simp only [regs]; omega) (by omega))
          (f2 _ (by simp only [regs]; omega) (by omega))).trans e1,
          (rdE2_of_frame (f2 _ (by simp only [regs]; omega) (by omega))
          (f2 _ (by simp only [regs]; omega) (by omega))).trans e2⟩)
    have hfr : ∀ x, regs ≤ x → (∀ k, 1 ≤ k → k ≤ j + 1 → x < bf k ∨ bf k + bsz h m (j + 1) k ≤ x) →
        rd (semXIR I (foldsIR h m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1))) s1).M x = rd s.M x := by
      intro x hx hk
      rw [g5 x hx (fun k h1 h2 ↦ by have := hk (k + 1) (by omega) (by omega); rwa [bsz_succ] at this)]
      have := hk 1 le_rfl (by omega)
      rw [bsz_one] at this
      exact f2 x hx this
    have e2 : 2 ^ (h + (m + (j + 1))) = 2 * 2 ^ (h + (m + j)) := by
      rw [show h + (m + (j + 1)) = h + (m + j) + 1 by omega, pow_succ]; ring
    have hc : ChainW (semXIR I (foldsIR h m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1))) s1).M h hh m (j + 1) bf l
        W := by
      rw [ChainW]
      refine ⟨hW.of_frame fun x h1 h2 ↦ hfr x (by simp only [regs] at b0 ⊢; omega) fun k hk1 hk2 ↦ ?_, g1⟩
      have := hD 0 (by omega) k (by omega) (by omega)
      rw [bsz_zero] at this
      rw [e2] at h2
      omega
    exact ⟨hc, g2, g3.trans f4, g4.trans (by rw [z1]), hfr⟩

/-! ## Stores of constants -/

/-- A store register. -/ def tA : ℕ := 236
/-- A store register. -/ def tV : ℕ := 237

/-- `M[a] := v`. -/
def wrIR (a v : ℕ) : XIR := .seq (sIR [.cst tA (toWord a), .cst tV (toWord v)]) (.store tA tV)

theorem wrIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {a v : ℕ} (ha : regs ≤ a) (ha2 : a < 2 ^ 64)
    (hsz : a < s.M.size) :
    rd (semXIR I (wrIR a v) s).M a = toWord v ∧
      (∀ x, regs ≤ x → x ≠ a → rd (semXIR I (wrIR a v) s).M x = rd s.M x) ∧ Inv (semXIR I (wrIR a v) s).M ∧
      (semXIR I (wrIR a v) s).M.size = s.M.size ∧ (semXIR I (wrIR a v) s).o = s.o := by
  obtain ⟨a1, a2, a3, a4⟩ := sIR_sem I (rd s.M) [.cst tA (toWord a), .cst tV (toWord v)] s (rd s.M) hM
    (by simp +decide [SOp.Ok, regs, tA, tV]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by simp [sLd, SOp.LdOk])
  have r1 : rd (semXIR I (sIR [.cst tA (toWord a), .cst tV (toWord v)]) s).M tA = toWord a := by
    rw [a1 _ ((show Trk tA from ⟨by decide, Or.inr (by decide)⟩))]
    simp [sRun, SOp.step, Function.update_apply, tA, tV]
  have r2 : rd (semXIR I (sIR [.cst tA (toWord a), .cst tV (toWord v)]) s).M tV = toWord v := by
    rw [a1 _ ((show Trk tV from ⟨by decide, Or.inr (by decide)⟩))]
    simp [sRun, SOp.step, Function.update_apply, tA, tV]
  have z1 := size_sIR I [.cst tA (toWord a), .cst tV (toWord v)] s
  rw [wrIR, semXIR_seq]
  generalize semXIR I (sIR [.cst tA (toWord a), .cst tV (toWord v)]) s = s1 at a1 a2 a3 a4 r1 r2 z1
  obtain ⟨w1, w2, w3⟩ := store_sem I s1 a3 (p := tA) (v := tV) (x := a) (by decide) (by decide) r1 ha ha2
    (by rw [z1]; exact hsz)
  refine ⟨w1.trans r2, fun x hx hxa ↦ ?_, w3, by rw [size_sem, z1], a4⟩
  rw [w2 x hxa (by simp only [regs, cTmp] at hx ⊢; omega), a2 x hx]

/-- Stores of constants, in order. -/
def wrsIR : List (ℕ × ℕ) → XIR
  | [] => .blk []
  | (a, v) :: t => .seq (wrIR a v) (wrsIR t)

theorem wrsIR_sem (I : Array Word) : ∀ (l : List (ℕ × ℕ)) (s : St), Inv s.M →
    (∀ p ∈ l, regs ≤ p.1 ∧ p.1 < 2 ^ 64 ∧ p.1 < s.M.size) → (l.map Prod.fst).Nodup →
    (∀ p ∈ l, rd (semXIR I (wrsIR l) s).M p.1 = toWord p.2) ∧
      (∀ x, regs ≤ x → x ∉ l.map Prod.fst → rd (semXIR I (wrsIR l) s).M x = rd s.M x) ∧
      Inv (semXIR I (wrsIR l) s).M ∧ (semXIR I (wrsIR l) s).M.size = s.M.size ∧ (semXIR I (wrsIR l) s).o = s.o
  | [], s, hM, _, _ => ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ _ _ ↦ rfl, hM, rfl, rfl⟩
  | (a, v) :: t, s, hM, hl, hnd => by
    obtain ⟨ha, ha2, has⟩ := hl (a, v) List.mem_cons_self
    obtain ⟨w1, w2, w3, w4, w5⟩ := wrIR_sem I s hM (v := v) ha ha2 has
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [wrsIR, semXIR_seq]
    generalize semXIR I (wrIR a v) s = s1 at w1 w2 w3 w4 w5
    obtain ⟨b1, b2, b3, b4, b5⟩ := wrsIR_sem I t s1 w3
      (fun p hp ↦ by obtain ⟨x1, x2, x3⟩ := hl p (List.mem_cons_of_mem _ hp); exact ⟨x1, x2, by rw [w4]; exact x3⟩)
      hnd.2
    refine ⟨fun p hp ↦ ?_, fun x hx hxl ↦ ?_, b3, b4.trans w4, b5.trans w5⟩
    · rcases List.mem_cons.1 hp with e | hp'
      · subst e; rw [b2 a ha hnd.1, w1]
      · exact b1 p hp'
    · rw [List.map_cons, List.mem_cons, not_or] at hxl
      rw [b2 x hx hxl.2, w2 x hx hxl.1]

/-! ## The round tables -/

/-- Round `r`'s entries: `tb + 2r` the unfolded word (buffer `j − 1 − r`), `tS + 2r` the folded one (`j − r`). -/
def tabL (j m tb tS : ℕ) (bf : ℕ → ℕ) (r : ℕ) : List (ℕ × ℕ) :=
  [(tb + 2 * r, bf (j - 1 - r)), (tb + 2 * r + 1, 2 * 2 ^ (m + 1 + r)), (tS + 2 * r, bf (j - r)),
    (tS + 2 * r + 1, 2 * 2 ^ (m + r))]

/-- The tables of rounds `r < n`. -/
def tabsIR (j m tb tS : ℕ) (bf : ℕ → ℕ) : ℕ → XIR
  | 0 => .blk []
  | n + 1 => .seq (tabsIR j m tb tS bf n) (wrsIR (tabL j m tb tS bf n))

/-- **The tables hold rounds `r < n`.** -/
def TabW (M : Mem) (j m tb tS : ℕ) (bf : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ r < n, rd M (tb + 2 * r) = toWord (bf (j - 1 - r)) ∧ rd M (tb + 2 * r + 1) = toWord (2 * 2 ^ (m + 1 + r)) ∧
    rd M (tS + 2 * r) = toWord (bf (j - r)) ∧ rd M (tS + 2 * r + 1) = toWord (2 * 2 ^ (m + r))

theorem tabsIR_sem (I : Array Word) {j m tb tS : ℕ} {bf : ℕ → ℕ} (htb : regs ≤ tb) (htS : regs ≤ tS)
    (hd : tb + 2 * j ≤ tS ∨ tS + 2 * j ≤ tb) (h64 : tb + 2 * j < 2 ^ 64) (h64' : tS + 2 * j < 2 ^ 64) :
    ∀ n ≤ j, ∀ s : St, Inv s.M → tb + 2 * j ≤ s.M.size → tS + 2 * j ≤ s.M.size →
      TabW (semXIR I (tabsIR j m tb tS bf n) s).M j m tb tS bf n ∧ Inv (semXIR I (tabsIR j m tb tS bf n) s).M ∧
        (semXIR I (tabsIR j m tb tS bf n) s).M.size = s.M.size ∧ (semXIR I (tabsIR j m tb tS bf n) s).o = s.o ∧
        ∀ x, regs ≤ x → (x < tb ∨ tb + 2 * n ≤ x) → (x < tS ∨ tS + 2 * n ≤ x) →
          rd (semXIR I (tabsIR j m tb tS bf n) s).M x = rd s.M x
  | 0, _, s, hM, _, _ => ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), hM, rfl, rfl, fun _ _ _ _ ↦ rfl⟩
  | n + 1, hn, s, hM, hs1, hs2 => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := tabsIR_sem I htb htS hd h64 h64' n (by omega) s hM hs1 hs2
    simp only [regs] at htb htS
    simp only [tabsIR, semXIR_seq]
    generalize semXIR I (tabsIR j m tb tS bf n) s = s1 at a1 a2 a3 a4 a5
    obtain ⟨b1, b2, b3, b4, b5⟩ := wrsIR_sem I (tabL j m tb tS bf n) s1 a2
      (by simp only [tabL, List.mem_cons, List.mem_nil_iff, or_false]; rintro p (rfl | rfl | rfl | rfl) <;>
        simp only [regs] <;> omega)
      (by simp only [tabL, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
        or_false, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]; omega)
    have hnot : ∀ x, x < tb ∨ tb + 2 * (n + 1) ≤ x → x < tS ∨ tS + 2 * (n + 1) ≤ x →
        x ∉ (tabL j m tb tS bf n).map Prod.fst := fun x h1 h2 ↦ by
      simp only [tabL, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false]; omega
    refine ⟨fun r hr ↦ ?_, b3, b4.trans a3, b5.trans a4, fun x hx h1 h2 ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | hrn
      · obtain ⟨e1, e2, e3, e4⟩ := a1 r hr
        have hn1 : ∀ y, (y = tb + 2 * r ∨ y = tb + 2 * r + 1 ∨ y = tS + 2 * r ∨ y = tS + 2 * r + 1) →
            y ∉ (tabL j m tb tS bf n).map Prod.fst := fun y hy ↦ by
          simp only [tabL, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false]; omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [b2 _ (by simp only [regs]; omega) (hn1 _ (by omega)), e1]
        · rw [b2 _ (by simp only [regs]; omega) (hn1 _ (by omega)), e2]
        · rw [b2 _ (by simp only [regs]; omega) (hn1 _ (by omega)), e3]
        · rw [b2 _ (by simp only [regs]; omega) (hn1 _ (by omega)), e4]
      · rw [hrn]
        exact ⟨b1 (tb + 2 * n, bf (j - 1 - n)) (by simp [tabL]), b1 (tb + 2 * n + 1, 2 * 2 ^ (m + 1 + n))
          (by simp [tabL]), b1 (tS + 2 * n, bf (j - n)) (by simp [tabL]),
          b1 (tS + 2 * n + 1, 2 * 2 ^ (m + n)) (by simp [tabL])⟩
    · rw [b2 x hx (hnot x h1 h2), a5 x hx (by omega) (by omega)]

/-- **The tables as the loaders and the builder read them** (`tbBase`/`tbOcc`). -/
theorem TabW.entries {M : Mem} {j m tb tS n : ℕ} {bf : ℕ → ℕ} (hT : TabW M j m tb tS bf n)
    (hbf : ∀ k ≤ j, bf k < 2 ^ 64) (hmj : m + j < 63) {r : ℕ} (hr : r < n) (hrj : r < j) :
    Lvm6.X.tbBase M tb r = bf (j - 1 - r) ∧ tbOcc M tb r = 2 * 2 ^ (m + 1 + r) ∧
      Lvm6.X.tbBase M tS r = bf (j - r) ∧ tbOcc M tS r = 2 * 2 ^ (m + r) := by
  obtain ⟨e1, e2, e3, e4⟩ := hT r hr
  have p1 : 2 * 2 ^ (m + 1 + r) < 2 ^ 64 := by
    rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have p2 : 2 * 2 ^ (m + r) < 2 ^ 64 := by
    rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  simp only [Lvm6.X.tbBase, tbOcc, e1, e2, e3, e4, toNat_toWord (hbf (j - 1 - r) (by omega)),
    toNat_toWord (hbf (j - r) (by omega)), toNat_toWord p1, toNat_toWord p2, and_self]

/-! ## The transition -/

/-- **A level's transition**: the fold chain, then the round tables. -/
def trIR (h m j : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR := .seq (foldsIR h m j bf ch) (tabsIR j m tb tS bf j)

/-- **The transition on the machine**: the chain's words and the tables. -/
theorem trIR_sem (I : Array Word) {h : ℕ} (hh : h ≤ 64) {m j : ℕ} {bf ch : ℕ → ℕ} {tb tS : ℕ}
    (l : List (E2 × E2)) (W : Wd E2 (2 ^ h) (m + j)) (s : St) (hM : Inv s.M) (hm : m + j < 64)
    (hB : ∀ k ≤ j, regs ≤ bf k ∧ bf k + bsz h m j k < 2 ^ 64 ∧ bf k + bsz h m j k ≤ s.M.size)
    (hC : ∀ k < j, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64)
    (hD : ∀ k ≤ j, ∀ k' ≤ j, k ≠ k' → bf k + bsz h m j k ≤ bf k' ∨ bf k' + bsz h m j k' ≤ bf k)
    (hDC : ∀ k < j, ∀ k', 1 ≤ k' → k' ≤ j → ch k + 4 ≤ bf k' ∨ bf k' + bsz h m j k' ≤ ch k)
    (htb : regs ≤ tb) (htS : regs ≤ tS) (hd : tb + 2 * j ≤ tS ∨ tS + 2 * j ≤ tb) (h64 : tb + 2 * j < 2 ^ 64)
    (h64' : tS + 2 * j < 2 ^ 64) (hs1 : tb + 2 * j ≤ s.M.size) (hs2 : tS + 2 * j ≤ s.M.size)
    (hDT : ∀ k ≤ j, (tb + 2 * j ≤ bf k ∨ bf k + bsz h m j k ≤ tb) ∧
      (tS + 2 * j ≤ bf k ∨ bf k + bsz h m j k ≤ tS))
    (hW : HoldsW s.M (bf 0) h (m + j) W)
    (hch : ∀ k < j, rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2) :
    let s' := semXIR I (trIR h m j bf ch tb tS) s
    ChainW s'.M h hh m j bf l W ∧ TabW s'.M j m tb tS bf j ∧ Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
      ∀ x, regs ≤ x → (∀ k, 1 ≤ k → k ≤ j → x < bf k ∨ bf k + bsz h m j k ≤ x) →
        (x < tb ∨ tb + 2 * j ≤ x) → (x < tS ∨ tS + 2 * j ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  obtain ⟨a1, a2, a3, a4, a5⟩ := foldsIR_sem I hh m j bf ch l W s hM hm hB hC hD hDC hW hch
  simp only [s', trIR, semXIR_seq]
  generalize semXIR I (foldsIR h m j bf ch) s = s1 at a1 a2 a3 a4 a5
  obtain ⟨b1, b2, b3, b4, b5⟩ := tabsIR_sem I (m := m) (bf := bf) htb htS hd h64 h64' j le_rfl s1 a2
    (by rw [a4]; exact hs1) (by rw [a4]; exact hs2)
  refine ⟨?_, b1, b2, b4.trans a3, b3.trans a4, fun x hx hk h1 h2 ↦ by rw [b5 x hx h1 h2, a5 x hx hk]⟩
  -- the chain survives the tables: its buffers lie outside them
  have keep : ∀ (j' : ℕ) (bf' : ℕ → ℕ) (l' : List (E2 × E2)) (W' : Wd E2 (2 ^ h) (m + j')),
      (∀ k ≤ j', ∀ x, bf' k ≤ x → x < bf' k + bsz h m j' k →
        rd (semXIR I (tabsIR j m tb tS bf j) s1).M x = rd s1.M x) →
      ChainW s1.M h hh m j' bf' l' W' → ChainW (semXIR I (tabsIR j m tb tS bf j) s1).M h hh m j' bf' l' W' := by
    intro j'
    induction j' with
    | zero =>
      intro bf' l' W' hk hc
      rw [ChainW] at hc ⊢
      exact HoldsW.of_frame hc fun x h1 h2 ↦ hk 0 le_rfl x h1 (by simpa [bsz] using h2)
    | succ j' ih =>
      intro bf' l' W' hk hc
      rw [ChainW] at hc ⊢
      refine ⟨HoldsW.of_frame hc.1 fun x h1 h2 ↦ hk 0 (by omega) x h1 ?_, ih _ _ _ (fun k hk' x h1 h2 ↦
        hk (k + 1) (by omega) x h1 (by rwa [bsz_succ])) hc.2⟩
      rw [bsz_zero]; rw [show h + (m + j' + 1) = h + (m + j') + 1 by omega, pow_succ] at h2; omega
  refine keep j bf l W (fun k hk x h1 h2 ↦ b5 x ?_ ?_ ?_) a1
  · have := (hB k hk).1; simp only [regs] at this ⊢; omega
  · have := (hDT k hk).1; omega
  · have := (hDT k hk).2; omega

/-- **A level with the transition `trIR`** (`levelX_sem`'s transition hypothesis discharged): `M₀` is the heap after
the transition; `Q 0` follows from the chain's words and the tables. -/
theorem levelX_sem_tr (I : Array Word) (i : ℕ) (L : LevelX) (Ss : ℕ → List ℕ) (ys : ℕ → ℕ → ℕ → BF64)
    (Q : ℕ → St → Prop) (hN64 : ht6 i + 1 ≤ 64) (hBr : regs ≤ L.B) (hcol : fdEnd L.B (ht6 i) ≤ L.colB)
    (hstr : 2 ^ ht6 i ≤ L.str) (hQ : ∀ j, HeapPred (Q j)) (s : St) (hM : Inv s.M)
    {h : ℕ} (hh : h ≤ 64) {m j : ℕ} {bf ch : ℕ → ℕ} {tb tS : ℕ} (htr : L.tr = trIR h m j bf ch tb tS)
    (l : List (E2 × E2)) (W : Wd E2 (2 ^ h) (m + j)) (hm : m + j < 64)
    (hB : ∀ k ≤ j, regs ≤ bf k ∧ bf k + bsz h m j k < 2 ^ 64 ∧ bf k + bsz h m j k ≤ s.M.size)
    (hC : ∀ k < j, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64)
    (hD : ∀ k ≤ j, ∀ k' ≤ j, k ≠ k' → bf k + bsz h m j k ≤ bf k' ∨ bf k' + bsz h m j k' ≤ bf k)
    (hDC : ∀ k < j, ∀ k', 1 ≤ k' → k' ≤ j → ch k + 4 ≤ bf k' ∨ bf k' + bsz h m j k' ≤ ch k)
    (htb : regs ≤ tb) (htS : regs ≤ tS) (hd : tb + 2 * j ≤ tS ∨ tS + 2 * j ≤ tb) (h64 : tb + 2 * j < 2 ^ 64)
    (h64' : tS + 2 * j < 2 ^ 64) (hs1 : tb + 2 * j ≤ s.M.size) (hs2 : tS + 2 * j ≤ s.M.size)
    (hDT : ∀ k ≤ j, (tb + 2 * j ≤ bf k ∨ bf k + bsz h m j k ≤ tb) ∧
      (tS + 2 * j ≤ bf k ∨ bf k + bsz h m j k ≤ tS))
    (hW : HoldsW s.M (bf 0) h (m + j) W)
    (hch : ∀ k < j, rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2)
    (hQ0 : ∀ t : St, Inv t.M → ChainW t.M h hh m j bf l W → TabW t.M j m tb tS bf j → Q 0 t)
    (hgs : GroupsSem I (ht6 i + 1) (ht6 i) L.B L.colB L.str (semXIR I L.tr s).M Ss ys Q (semXIR I L.tr s).M.size
      L.gs 0) :
    Q (L.gs.map GroupX.nr).sum (semXIR I (levelX i L) s) ∧ Inv (semXIR I (levelX i L) s).M ∧
      (semXIR I (levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (levelX i L) s).M x = rd (semXIR I L.tr s).M x := by
  obtain ⟨a1, a2, a3, a4, -, -⟩ := trIR_sem I hh l W s hM hm hB hC hD hDC htb htS hd h64 h64' hs1 hs2 hDT hW hch
  rw [← htr] at a1 a2 a3 a4
  obtain ⟨b1, b2, b3, b4⟩ := levelX_sem I i L (semXIR I L.tr s).M Ss ys Q hN64 hBr hcol hstr hQ s
    ⟨a3, hQ0 _ a3 a1 a2, fun _ _ _ ↦ rfl⟩ hgs
  exact ⟨b1, b2, b3.trans a4, b4⟩

/-! ## The transition as a part (`PartOk … trCap`) -/

theorem wf_foldsIR (h : ℕ) : ∀ m j (bf ch : ℕ → ℕ), WF (foldsIR h m j bf ch)
  | _, 0, _, _ => by simp [foldsIR, WF]
  | m, j + 1, bf, ch => ⟨wf_foldIR .., wf_foldsIR h m j _ _⟩

theorem noLoopT_foldsIR (h : ℕ) : ∀ m j (bf ch : ℕ → ℕ), NoLoopT (foldsIR h m j bf ch)
  | _, 0, _, _ => by simp [foldsIR, NoLoopT]
  | m, j + 1, bf, ch => ⟨noLoopT_foldIR .., noLoopT_foldsIR h m j _ _⟩

theorem outs_foldsIR (h t : ℕ) : ∀ m j (bf ch : ℕ → ℕ), outs (foldsIR h m j bf ch) t = 0
  | _, 0, _, _ => by simp [foldsIR, outs]
  | m, j + 1, bf, ch => by simp only [foldsIR, outs, outs_foldIR, outs_foldsIR h t m j, Nat.add_zero]

theorem cost_foldsIR_le (h t : ℕ) : ∀ m j (bf ch : ℕ → ℕ), h + (m + j) < 64 →
    cost (foldsIR h m j bf ch) t ≤ 1 + j * (43 + 152 * 2 ^ (h + (m + j)))
  | _, 0, _, _, _ => by simp [foldsIR, cost, blkSteps]
  | m, j + 1, bf, ch, hj => by
    have ih := cost_foldsIR_le h t m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1)) (by omega)
    have hf := cost_foldIR h (m + j) (bf 0) (bf 1) (ch 0) t
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hp : 2 ^ (h + (m + j)) ≤ 2 ^ (h + (m + (j + 1))) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mul_le_mul_left j (show 43 + 152 * 2 ^ (h + (m + j)) ≤ 43 + 152 * 2 ^ (h + (m + (j + 1))) by omega)
    simp only [foldsIR, cost]
    rw [Nat.add_mul, one_mul]
    omega

theorem wf_wrsIR : ∀ l : List (ℕ × ℕ), WF (wrsIR l)
  | [] => by simp [wrsIR, WF]
  | (a, v) :: t => ⟨⟨wf_sIR _ (by simp +decide [SOp.Ok, regs, tA, tV]), by simp only [WF]; decide⟩, wf_wrsIR t⟩

theorem noLoopT_wrsIR : ∀ l : List (ℕ × ℕ), NoLoopT (wrsIR l)
  | [] => by simp [wrsIR, NoLoopT]
  | (a, v) :: t => ⟨⟨noLoopT_sIR _, trivial⟩, noLoopT_wrsIR t⟩

theorem outs_wrsIR (t : ℕ) : ∀ l : List (ℕ × ℕ), outs (wrsIR l) t = 0
  | [] => by simp [wrsIR, outs]
  | (a, v) :: l => by simp only [wrsIR, wrIR, outs, outs_sIR, outs_wrsIR t l, Nat.add_zero]

theorem cost_wrsIR (t : ℕ) : ∀ l : List (ℕ × ℕ), cost (wrsIR l) t = 1 + 11 * l.length
  | [] => by simp [wrsIR, cost, blkSteps]
  | (a, v) :: l => by
    simp only [wrsIR, wrIR, cost, cost_sIR, cost_wrsIR t l, List.length_cons, sCost, SOp.ir, blkSteps,
      List.length_cons, List.length_nil]
    norm_num
    ring

theorem part_tabsIR (j m tb tS : ℕ) (bf : ℕ → ℕ) (t : ℕ) : ∀ n,
    WF (tabsIR j m tb tS bf n) ∧ NoLoopT (tabsIR j m tb tS bf n) ∧ outs (tabsIR j m tb tS bf n) t = 0 ∧
      cost (tabsIR j m tb tS bf n) t = 1 + 46 * n
  | 0 => by simp [tabsIR, WF, NoLoopT, outs, cost, blkSteps]
  | n + 1 => by
    obtain ⟨a1, a2, a3, a4⟩ := part_tabsIR j m tb tS bf t n
    refine ⟨⟨a1, wf_wrsIR _⟩, ⟨a2, noLoopT_wrsIR _⟩, ?_, ?_⟩
    · simp only [tabsIR, outs, a3, outs_wrsIR, Nat.add_zero]
    · simp only [tabsIR, cost, a4, cost_wrsIR, tabL, List.length_cons, List.length_nil]
      ring

/-- **The transition within `trCap`** (`h + (m + j) ≤ 27`, `j ≤ 6`: level 0 has `21 + 6`). -/
theorem trIR_part (h m j : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hc : h + (m + j) ≤ 27) (hj : j ≤ 6) :
    PartOk (trIR h m j bf ch tb tS) trCap where
  wf := ⟨wf_foldsIR .., (part_tabsIR j m tb tS bf 0 j).1⟩
  noLoopT := ⟨noLoopT_foldsIR .., (part_tabsIR j m tb tS bf 0 j).2.1⟩
  outs t := by simp only [trIR, outs, outs_foldsIR, (part_tabsIR j m tb tS bf t j).2.2.1, Nat.add_zero]
  cost t := by
    have c1 := cost_foldsIR_le h t m j bf ch (by omega)
    have c2 := (part_tabsIR j m tb tS bf t j).2.2.2
    have hp : 2 ^ (h + (m + j)) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) hc
    have := Nat.mul_le_mul hj (show 43 + 152 * 2 ^ (h + (m + j)) ≤ 43 + 152 * 2 ^ 27 by omega)
    simp only [trIR, cost, trCap]
    have e : (2 : ℕ) ^ 38 = 274877906944 := by norm_num
    have e' : (2 : ℕ) ^ 27 = 134217728 := by norm_num
    rw [e]; rw [e'] at this
    omega

end Lvm6.X

end ScopeLvm6XDescTr

section ScopeTerminalHorner9

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

def fpPre9 (gate : Cell) : BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z 9 >>= fun k ↦
    pure (z, one, k)

theorem hs_fpPre9 (gate : Cell) :
    Hs c M (fpPre9 gate) fun e ↦ ev2 M e.1 = 0 ∧ ev2 M e.2.1 = 1 ∧
      ConstsOK M e.1 9 e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0, ev2_one' hone, hk⟩

def fpAtHorner9 (z one : C2) (k : List C2 × List C2) (sc : List C2) (pc : Cell) : BM C2 := do
  let ws ← vChain z k.1 8 0 ⟨pc, z.re⟩
  let factors ← mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range 9)
  let lo ← novelFoldG z factors sc 8 0
  let novs ← mapB (novG z one factors) (List.range 5)
  let hi ← g2Dot z ((List.range 5).map fun j ↦ (sc.getD (256 + j) z, novs.getD j z))
  g2Mul (factors.getD 8 z) hi lo

theorem hs_fpAtHorner9 {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (k : List C2 × List C2)
    (hk : ConstsOK M z 9 k) (sc : List C2) (pc : Cell) :
    Hs c M (fpAtHorner9 z one k sc pc) fun o ↦ ev2 M o = fpV 8 5 (sc.map (ev2 M)) (kv M pc) := by
  have hzk := kv_re_zero hz
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M pc)) := by
    rw [ev2_mk, hzk, vanishingAt_zero_idx]
    rfl
  unfold fpAtHorner9
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ (by decide) hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun factors hfs ↦ ?_
  have hf : ∀ i < 9, ev2 M (factors.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hfs hz, getD_range_map _ _ hi]
  refine hs_bind (hs_novelFoldG hz (kv M pc) factors sc 8 0 (by decide) (fun i h ↦ hf i (by omega))) fun lo hlo ↦
    hs_bind (hs2_mapB _ (fun j ↦ algebraMap K E2 (novelAt j (kv M pc))) _
      fun j hj ↦ hs_novG_bounded hz hone _ factors hf j (by have := List.mem_range.mp hj; norm_num; omega))
      fun novs hn ↦ hs_bind (hs2_dot z _) fun hi hhi ↦ hs_mono (hs2_mul _ _ _) fun out ho ↦ ?_
  have hnv : ∀ j < 5, ev2 M (novs.getD j z) = algebraMap K E2 (novelAt j (kv M pc)) := by
    intro j hj
    rw [ev2_getDz hn hz, getD_range_map _ _ hj]
  have hsc : ∀ j, ev2 M (sc.getD j z) = (sc.map (ev2 M)).getD j 0 := ev2_getDz (l := sc) rfl hz
  have parts : (((List.range 5).map fun j ↦ (sc.getD (256 + j) z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range 5).map fun j ↦
        (sc.map (ev2 M)).getD (256 + j) 0 * algebraMap K E2 (novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]
    rw [hsc, hnv j (List.mem_range.mp hj)]
  rw [ho, hlo, hhi, hf 8 (by decide), parts, hz, zero_add, fpV, sum_range_list]
  simp only [zero_add, Nat.reducePow]
  ac_rfl

def fpGenHorner9 (sc : List C2) (ps : List Cell) (gate : Cell) : BM (List C2) :=
  fpPre9 gate >>= fun e ↦
    mapB (fun k ↦ fpAtHorner9 e.1 e.2.1 e.2.2 sc (ps.getD k gate)) (List.range ps.length)

/-- **`FpAt` for the deployed final level.** -/
theorem fpGenHorner9_ok (h kq t cc : ℕ) (hh : h ≤ 64)
    (hc : 0 < cc) (hch : cc * h ≤ 128) (ht : t ≤ (kq + 1) * cc) :
    FpAt (Whir.finE2 8 5 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht) (fpGenHorner9) := by
  intro c M sc ps gate _
  refine hsA_of_hs (hs_bind (hs_fpPre9 gate) fun e he ↦ ?_)
  obtain ⟨hz, hone, hk⟩ := he
  refine hs_mono (hs2_mapB _ (fun k ↦ fpV 8 5 (sc.map (ev2 M)) (kv M (ps.getD k gate))) _
    fun k _ ↦ hs_fpAtHorner9 hz hone e.2.2 hk sc _) fun fs hfs p hp ↦ ?_
  have hlen : ps.length = (Whir.finE2 8 5 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht).t := by
    simpa [posOf] using congrArg List.length hp
  rw [hfs]
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < (Whir.finE2 8 5 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht).t := by simpa [hlen] using h1
  have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk⟩ : ℕ) := by
    have e := congrArg (fun l ↦ l[k]?) hp
    simp only [posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some] at e
    simp only [hk, ↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by omega : k < ps.length)]
  show fpV 8 5 _ (kv M ps[k]) =
    (Whir.fpolyE 8 5 (sc.map (ev2 M)) Whir.lane0).eval (Whir.domE h hh (p ⟨k, hk⟩))
  rw [domE_apply, ← hpk, ofBits_kToNat, eval_fpolyE]

end Lvm6.QC

end ScopeTerminalHorner9
end BroadPackedBundle0232

section BroadLvm6XBExp
-- Shape B (`A3b`, `M = 21` / `M_32 = 22`) expands each authenticated level-0 row (32 packed `u64` words =
-- 64 `u32` lanes = 256 B `2p` L0) into 64 `E2` lanes via the 79-gate `Subfield32` basis circuit (`gates.drop 77`).
-- Slot `s < 64` reads `u32` lane `63 - s` (high 32 bits of word `31 - s/2` for even `s`, low 32 bits for odd `s`),
-- encoded into `Subfield32.low ⊂ K ⊂ E2`.



set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
open Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine

attribute [local irreducible] entryK storeM

/-! ## 79-gate `Subfield32` basis circuit for 32-bit inputs (`v < 2^32`) -/

/-- The 79 gates with `bit < 32`; the first 77 gates of `Subfield32.gates` all have `bit ≥ 32` and act as the identity on `< 2^32`. -/
def gates32 : List Shear := gates.drop 77

theorem gates32_length : gates32.length = 79 := by decide

theorem gates32_bounded : ∀ g ∈ gates32, g.Good ∧ g.bit < 64 :=
  fun g hg => gates_bounded g (List.mem_of_mem_drop hg)

private theorem gates_take77_ge32 : ∀ g ∈ gates.take 77, 32 ≤ g.bit := by
  have h : (gates.take 77).all (fun g => decide (32 ≤ g.bit)) = true := by decide
  exact fun g hg => of_decide_eq_true (List.all_eq_true.mp h g hg)

private theorem change_ge32_eq {gs : List Shear} (hgs : ∀ g ∈ gs, 32 ≤ g.bit) {v : ℕ} (hv : v < 2 ^ 32) :
    change gs v = v := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    have hb : v.testBit g.bit = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (hgs g (by simp))))
    have hr : g.run v = v := by simp [Shear.run, hb]
    simp only [change, List.foldl_cons, hr]
    exact ih (fun g' hg' => hgs g' (by simp [hg'])) hv

/-- For any 32-bit integer `v < 2^32`, `change gates32 v = encode v`. -/
theorem change_gates32_eq {v : ℕ} (hv : v < 2 ^ 32) : change gates32 v = encode v := by
  have hsplit : gates = gates.take 77 ++ gates32 := (List.take_append_drop 77 gates).symm
  unfold encode
  conv_rhs => rw [hsplit]; simp only [change, List.foldl_append]
  change change gates32 v = change gates32 (change (gates.take 77) v)
  rw [change_ge32_eq gates_take77_ge32 hv]

/-! ## Extra registers (`187..189`, disjoint from `cOne = 0`, `cTmp = 4`, `basisCode` scratch `7, 8`, and `xS..xN2 = 190..199`) -/

def xW  : ℕ := 187
def xSh : ℕ := 188
def xMk : ℕ := 189

/-! ## The program -/

/-- One packed `u64` word (`2` `u32` lanes): load `xW := M[xS]`, encode `hi32 := xW >>> 32` into `M[xD]`,
`xD += 2`, encode `lo32 := xW &&& 0xFFFFFFFF` into `M[xD]`, `xS -= 1`, `xD += 2`. -/
def expInB : XIR :=
  .seq (.load xW xS)
  (.seq (.blk [.op .shr xV xW xSh])
  (.seq (basisCode xV gates32)
  (.seq (.store xD xV)
  (.seq (.blk [.op .add xD xD x2, .op .and xV xW xMk])
  (.seq (basisCode xV gates32)
  (.seq (.store xD xV)
        (.blk [.op .sub xS xS cOne, .op .add xD xD x2])))))))

/-- One position: `32` `u64` words (`64` `u32` lanes), then `xS += 64` (already `xD += 128`). -/
def expOutB : XIR :=
  .seq (.blk [.const xN2 (toWord 32)])
  (.seq (.loopK xC2 xN2 (toWord 32) expInB)
        (.blk [.op .add xS xS x92]))

/-- The prologue for `expIRB`. -/
def expPreB (h base buf : ℕ) : List Prim :=
  [.const xS (toWord (base + 31)), .const xD (toWord buf), .const x2 (toWord 2),
   .const x92 (toWord 64), .const xSh (toWord 32), .const xMk (toWord (2 ^ 32 - 1)),
   .const xN1 (toWord (2 ^ h))]

/-- **Level 0's expansion (`A3b`)**: `2^h` positions of `32` packed `u64` words at `base` into `64` `E2` lanes
at `buf` (`Subfield32.encode` on each `u32`, high 32 bits before low 32 bits, reversed word order). -/
def expIRB (h base buf : ℕ) : XIR :=
  .seq (zeroIR (128 * 2 ^ h) buf)
  (.seq (.blk (expPreB h base buf))
        (.loopK xC1 xN1 (toWord (2 ^ h)) expOutB))

private theorem hasOut_basisCode (r : ℕ) : ∀ gs, hasOut (basisCode r gs) = false
  | [] => rfl
  | _ :: gs => by simp [basisCode, hasOut, hasOut_basisCode r gs]

private theorem noLoopT_basisCode (r : ℕ) : ∀ gs, NoLoopT (basisCode r gs)
  | [] => trivial
  | _ :: gs => ⟨trivial, noLoopT_basisCode r gs⟩

private theorem outs_basisCode (r t : ℕ) : ∀ gs, outs (basisCode r gs) t = 0
  | [] => rfl
  | _ :: gs => by simp [basisCode, outs, outs_basisCode r t gs]

theorem noLoopT_expIRB (h base buf : ℕ) : NoLoopT (expIRB h base buf) := by
  simp [expIRB, expOutB, expInB, NoLoopT, noLoopT_zeroIR, noLoopT_basisCode]

theorem outs_expIRB (h base buf t : ℕ) : outs (expIRB h base buf) t = 0 := by
  simp [expIRB, expOutB, expInB, outs, outs_zeroIR, outs_basisCode]

theorem sizeIR_expIRB (h base buf : ℕ) : sizeIR (expIRB h base buf) = 1988 := by
  have hb := basis_size xV gates32
  rw [gates32_length] at hb
  simp only [expIRB, expOutB, expInB, expPreB, zeroIR, zeroBody, sizeIR, hb, blkSteps,
    List.length_cons, List.length_nil]
  norm_num

theorem cost_expIRB (h base buf t : ℕ) (hh : 128 * 2 ^ h < 2 ^ 64) :
    cost (expIRB h base buf) t = 37 + 62735 * 2 ^ h := by
  have h1 : 2 ^ h < 2 ^ 64 := by omega
  have hb := basis_cost xV t gates32
  rw [gates32_length] at hb
  simp only [expIRB, expOutB, expInB, expPreB, cost, cost_zeroIR _ _ t hh, hb, blkSteps,
    List.length_cons, List.length_nil, toNat_toWord h1, toNat_toWord (show 32 < 2 ^ 64 by norm_num)]
  norm_num
  ring

theorem wf_expInB : WF expInB :=
  ⟨by simp +decide [WF], by simp +decide [WF], basis_wf xV (by decide) gates32,
   by simp +decide [WF], by simp +decide [WF], basis_wf xV (by decide) gates32,
   by simp +decide [WF], by simp +decide [WF]⟩

theorem wf_expIRB (h base buf : ℕ) : WF (expIRB h base buf) := by
  have hnwIn : ∀ r, r = xC1 ∨ r = xC2 → ¬ Writes expInB r := by
    intro r hr
    have hnb : ¬ Writes (basisCode xV gates32) r :=
      basis_no_write xV r (by rcases hr with rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl <;> decide) (by rcases hr with rfl | rfl <;> decide) gates32
    simp only [expInB, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, not_or]
    refine ⟨by rcases hr with rfl | rfl <;> decide, by rcases hr with rfl | rfl <;> decide,
      hnb, by rcases hr with rfl | rfl <;> decide,
      ⟨by rcases hr with rfl | rfl <;> decide, by rcases hr with rfl | rfl <;> decide⟩,
      hnb, by rcases hr with rfl | rfl <;> decide,
      ⟨by rcases hr with rfl | rfl <;> decide, by rcases hr with rfl | rfl <;> decide⟩⟩
  refine ⟨wf_zeroIR .., by simp +decide [expPreB, WF, Prim.dst, xS, xD, x2, x92, xSh, xMk, xN1],
    ⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · simp only [expOutB, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_left, not_or]
    exact ⟨by decide, ⟨by decide, by decide, hnwIn xC1 (Or.inl rfl)⟩, by decide⟩
  · refine ⟨by simp +decide [WF],
      ⟨⟨by decide, by decide, by decide⟩, by decide, hnwIn xC2 (Or.inr rfl), wf_expInB⟩,
      by simp +decide [WF]⟩

/-! ## Word helpers for `hi32` and `lo32` -/

private theorem shr32_word (w : Word) : XOp.shr.eval w (toWord 32) = toWord (w.toNat / 2 ^ 32) := by
  have h := shr_toWord w.isLt (show 32 < 64 by norm_num)
  simpa only [Lvm.X.toWord_toNat] using h

private theorem and32_word (w : Word) : XOp.and.eval w (toWord (2 ^ 32 - 1)) = toWord (w.toNat % 2 ^ 32) := by
  have hmod : w.toNat % 2 ^ 32 < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by norm_num : 0 < 2 ^ 32)) (by norm_num : 2 ^ 32 ≤ 2 ^ 64)
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval, BitVec.toNat_and, toNat_toWord (show 2 ^ 32 - 1 < 2 ^ 64 by norm_num),
    Nat.and_two_pow_sub_one_eq_mod, toNat_toWord hmod]

/-! ## The inner loop (`32` packed `u64` words → `64` encoded `u32` lanes) -/

/-- **The slot loop**: for `j < 32`, `M[D + 4j] := encode (M[A - j] / 2^32)` and
`M[D + 4j + 2] := encode (M[A - j] % 2^32)`; `xS = A - 32`, `xD = D + 128`. -/
theorem expInner_semB (I : Array Word) (s : St) (hM : Inv s.M) {A D : ℕ}
    (hS : rd s.M xS = toWord A) (hD : rd s.M xD = toWord D)
    (h2 : rd s.M x2 = toWord 2) (hSh : rd s.M xSh = toWord 32) (hMk : rd s.M xMk = toWord (2 ^ 32 - 1))
    (hN : rd s.M xN2 = toWord 32) (hA : A < 2 ^ 64) (hAr : regs + 31 ≤ A) (hDr : regs ≤ D)
    (hD2 : D + 128 < 2 ^ 64) (hDs : D + 128 ≤ s.M.size) (hdis : A < D ∨ D + 128 + 31 ≤ A) :
    let s' := semXIR I (.loopK xC2 xN2 (toWord 32) expInB) s
    Inv s'.M ∧ s'.M.size = s.M.size ∧ rd s'.M xS = toWord (A - 32) ∧ rd s'.M xD = toWord (D + 128) ∧
      rd s'.M x92 = rd s.M x92 ∧ rd s'.M x2 = toWord 2 ∧ rd s'.M xSh = toWord 32 ∧
      rd s'.M xMk = toWord (2 ^ 32 - 1) ∧
      (∀ j < 32,
        rd s'.M (D + 4 * j) = toWord (encode ((rd s.M (A - j)).toNat / 2 ^ 32)) ∧
        rd s'.M (D + 4 * j + 2) = toWord (encode ((rd s.M (A - j)).toNat % 2 ^ 32))) ∧
      ∀ x, regs ≤ x → (x < D ∨ D + 128 ≤ x ∨ (x - D) % 2 = 1) → rd s'.M x = rd s.M x := by
  intro s'
  simp only [regs] at hAr hDr
  let P : ℕ → St → Prop := fun j t =>
    Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (A - j) ∧ rd t.M xD = toWord (D + 4 * j) ∧
    rd t.M x92 = rd s.M x92 ∧ rd t.M x2 = toWord 2 ∧ rd t.M xSh = toWord 32 ∧
    rd t.M xMk = toWord (2 ^ 32 - 1) ∧
    (∀ j' < j,
      rd t.M (D + 4 * j') = toWord (encode ((rd s.M (A - j')).toNat / 2 ^ 32)) ∧
      rd t.M (D + 4 * j' + 2) = toWord (encode ((rd s.M (A - j')).toNat % 2 ^ 32))) ∧
    ∀ x, regs ≤ x → (x < D ∨ D + 4 * j ≤ x ∨ (x - D) % 2 = 1) → rd t.M x = rd s.M x
  have hE0 : ∀ i, i ≠ xC2 → i ≠ cTmp → rd (entryK xC2 xN2 (toWord 32) s.M) i = rd s.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK xC2 xN2 (toWord 32) s.M, s.o⟩ := by
    refine ⟨inv_entryK hM (by decide), by simp only [size_entryK], ?_, ?_, ?_, ?_, ?_, ?_,
      fun j' hj' => absurd hj' (Nat.not_lt_zero _), fun x hx _ => ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), hS, Nat.sub_zero]
    · rw [hE0 _ (by decide) (by decide), hD, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide)]
    · rw [hE0 _ (by decide) (by decide), h2]
    · rw [hE0 _ (by decide) (by decide), hSh]
    · rw [hE0 _ (by decide) (by decide), hMk]
    · simp only [regs] at hx
      rw [hE0 _ (by simp only [xC2]; omega) (by simp only [cTmp]; omega)]
  have hstep : ∀ j t, j < 32 → P j t → P (j + 1) (decS xC2 (semXIR I expInB t)) := by
    rintro j t hj ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩
    rw [expInB, semXIR_seq]
    -- 1. `load xW xS`
    obtain ⟨l1, l2, li⟩ := load_sem I t i1 (d := xW) (p := xS) (x := A - j) (by decide) (by decide) i3 (by omega)
    have z1 : (semXIR I (.load xW xS) t).M.size = s.M.size := (size_sem ..).trans i2
    generalize semXIR I (.load xW xS) t = t1 at l1 l2 li z1
    have hW1 : rd t1.M xW = rd s.M (A - j) := l1.trans (i10 _ (by simp only [regs]; omega) (by omega))
    -- 2. `xV := xW >>> xSh`
    rw [semXIR_seq]
    have w2 : WF (.blk [.op .shr xV xW xSh]) := by simp +decide [WF]
    have i2' := inv_sem I w2 li
    have z2 : (semXIR I (.blk [.op .shr xV xW xSh]) t1).M.size = s.M.size := (size_sem ..).trans z1
    have h2V : rd (semXIR I (.blk [.op .shr xV xW xSh]) t1).M xV = toWord ((rd s.M (A - j)).toNat / 2 ^ 32) := by
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by have := li.1; simp only [xV, regs] at *; omega), hW1, l2 xSh (by decide), i7, shr32_word]
    have h2fr : ∀ y, y ≠ xV → rd (semXIR I (.blk [.op .shr xV xW xSh]) t1).M y = rd t1.M y := fun y hy =>
      rd_blk_of_not_dst I _ t1 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact hy.symm)
    generalize semXIR I (.blk [.op .shr xV xW xSh]) t1 = t2 at i2' z2 h2V h2fr
    -- 3. `basisCode xV gates32` (hi32)
    rw [semXIR_seq]
    have h3V : rd (semXIR I (basisCode xV gates32) t2).M xV = toWord (encode ((rd s.M (A - j)).toNat / 2 ^ 32)) := by
      have hdiv : (rd s.M (A - j)).toNat / 2 ^ 32 < 2 ^ 32 :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_le (rd s.M (A - j)).isLt (by norm_num : 2 ^ 64 ≤ 2 ^ 32 * 2 ^ 32))
      have hdiv64 : (rd s.M (A - j)).toNat / 2 ^ 32 < 2 ^ 64 :=
        lt_of_lt_of_le hdiv (by norm_num : 2 ^ 32 ≤ 2 ^ 64)
      rw [basis_sem xV (by decide) (by decide) gates32 gates32_bounded I t2 i2', h2V,
        toNat_toWord hdiv64, change_gates32_eq hdiv]
    have h3fr : ∀ y, (y < 5 ∨ 9 ≤ y) → y ≠ xV → rd (semXIR I (basisCode xV gates32) t2).M y = rd t2.M y :=
      fun y hy1 hy2 => basis_frame xV y (by decide) (by decide) hy1 hy2 gates32 I t2 i2'
    have i3' := inv_sem I (basis_wf xV (by decide) gates32) i2'
    have z3 : (semXIR I (basisCode xV gates32) t2).M.size = s.M.size := (size_sem ..).trans z2
    generalize semXIR I (basisCode xV gates32) t2 = t3 at h3V h3fr i3' z3
    have h3D : rd t3.M xD = toWord (D + 4 * j) := by
      rw [h3fr xD (by decide) (by decide), h2fr xD (by decide), l2 xD (by decide), i4]
    -- 4. `store xD xV` (hi32 -> `D + 4*j`)
    rw [semXIR_seq]
    obtain ⟨s4a, s4b, i4'⟩ := store_sem I t3 i3' (p := xD) (v := xV) (x := D + 4 * j) (by decide) (by decide) h3D
      (by simp only [regs]; omega) (by omega) (by rw [z3]; omega)
    have z4 : (semXIR I (.store xD xV) t3).M.size = s.M.size := (size_sem ..).trans z3
    generalize semXIR I (.store xD xV) t3 = t4 at s4a s4b i4' z4
    have h4val : rd t4.M (D + 4 * j) = toWord (encode ((rd s.M (A - j)).toNat / 2 ^ 32)) := s4a.trans h3V
    have h4R : ∀ y, 9 ≤ y → y < regs → y ≠ xV → y ≠ xW → rd t4.M y = rd t.M y := fun y hy1 hy2 hv hw => by
      simp only [regs] at hy2
      rw [s4b y (by omega) (by simp only [cTmp]; omega), h3fr y (Or.inr hy1) hv, h2fr y hv, l2 y hw]
    have h4W : rd t4.M xW = rd s.M (A - j) := by
      rw [s4b xW (by simp only [xW]; omega) (by decide), h3fr xW (by decide) (by decide),
        h2fr xW (by decide), hW1]
    -- 5. `xD += 2`, `xV := xW &&& xMk`
    rw [semXIR_seq]
    set blk5 : List Prim := [.op .add xD xD x2, .op .and xV xW xMk]
    have w5 : WF (.blk blk5) := by simp +decide [blk5, WF, Prim.dst, xD, xV]
    have i5' := inv_sem I w5 i4'
    have z5 : (semXIR I (.blk blk5) t4).M.size = s.M.size := (size_sem ..).trans z4
    have h5D : rd (semXIR I (.blk blk5) t4).M xD = toWord (D + 4 * j + 2) := by
      rw [sem_blk']; simp only [blk5, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_self (by have := i4'.1; simp only [xD, regs] at *; omega),
        h4R xD (by decide) (by decide) (by decide) (by decide), i4,
        h4R x2 (by decide) (by decide) (by decide) (by decide), i6, add_toWord]
    have h5V : rd (semXIR I (.blk blk5) t4).M xV = toWord ((rd s.M (A - j)).toNat % 2 ^ 32) := by
      rw [sem_blk']; simp only [blk5, runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by have := i4'.1; simp only [Array.size_setIfInBounds, xV, regs] at *; omega),
        rd_set_ne (by decide), rd_set_ne (by decide), h4W,
        h4R xMk (by decide) (by decide) (by decide) (by decide), i8, and32_word]
    have h5fr : ∀ y, y ≠ xD → y ≠ xV → rd (semXIR I (.blk blk5) t4).M y = rd t4.M y := fun y hd hv =>
      rd_blk_of_not_dst I _ t4 (by
        simp only [blk5, List.mem_cons, List.not_mem_nil, or_false, Prim.dst]
        rintro p (rfl | rfl)
        · exact hd.symm
        · exact hv.symm)
    generalize semXIR I (.blk blk5) t4 = t5 at i5' z5 h5D h5V h5fr
    -- 6. `basisCode xV gates32` (lo32)
    rw [semXIR_seq]
    have h6V : rd (semXIR I (basisCode xV gates32) t5).M xV = toWord (encode ((rd s.M (A - j)).toNat % 2 ^ 32)) := by
      rw [basis_sem xV (by decide) (by decide) gates32 gates32_bounded I t5 i5', h5V,
        toNat_toWord (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)),
        change_gates32_eq (Nat.mod_lt _ (by norm_num))]
    have h6fr : ∀ y, (y < 5 ∨ 9 ≤ y) → y ≠ xV → rd (semXIR I (basisCode xV gates32) t5).M y = rd t5.M y :=
      fun y hy1 hy2 => basis_frame xV y (by decide) (by decide) hy1 hy2 gates32 I t5 i5'
    have i6' := inv_sem I (basis_wf xV (by decide) gates32) i5'
    have z6 : (semXIR I (basisCode xV gates32) t5).M.size = s.M.size := (size_sem ..).trans z5
    generalize semXIR I (basisCode xV gates32) t5 = t6 at h6V h6fr i6' z6
    have h6D : rd t6.M xD = toWord (D + 4 * j + 2) := by
      rw [h6fr xD (by decide) (by decide), h5D]
    -- 7. `store xD xV` (lo32 -> `D + 4*j + 2`)
    rw [semXIR_seq]
    obtain ⟨s7a, s7b, i7'⟩ := store_sem I t6 i6' (p := xD) (v := xV) (x := D + 4 * j + 2) (by decide) (by decide) h6D
      (by simp only [regs]; omega) (by omega) (by rw [z6]; omega)
    have z7 : (semXIR I (.store xD xV) t6).M.size = s.M.size := (size_sem ..).trans z6
    generalize semXIR I (.store xD xV) t6 = t7 at s7a s7b i7' z7
    have h7val : rd t7.M (D + 4 * j + 2) = toWord (encode ((rd s.M (A - j)).toNat % 2 ^ 32)) := s7a.trans h6V
    have h7R : ∀ y, 9 ≤ y → y < regs → y ≠ xV → y ≠ xW → y ≠ xD → rd t7.M y = rd t.M y :=
      fun y hy1 hy2 hv hw hd' => by
        simp only [regs] at hy2
        rw [s7b y (by omega) (by simp only [cTmp]; omega), h6fr y (Or.inr hy1) hv, h5fr y hd' hv,
          h4R y hy1 (by simp only [regs]; omega) hv hw]
    -- 8. `xS -= 1`, `xD += 2`
    set blk8 : List Prim := [.op .sub xS xS cOne, .op .add xD xD x2]
    have w8 : WF (.blk blk8) := by simp +decide [blk8, WF, Prim.dst, xS, xD]
    have i8' := inv_sem I w8 i7'
    have z8 : (semXIR I (.blk blk8) t7).M.size = s.M.size := (size_sem ..).trans z7
    have h8S : rd (semXIR I (.blk blk8) t7).M xS = toWord (A - (j + 1)) := by
      have h1t7 : rd t7.M cOne = 1 := i7'.2 0 (by decide)
      rw [sem_blk']; simp only [blk8, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_self (by have := i7'.1; simp only [xS, regs] at *; omega),
        h7R xS (by decide) (by decide) (by decide) (by decide) (by decide), i3,
        h1t7, show (1 : Word) = toWord 1 from rfl,
        sub_toWord (by omega) (by omega), Nat.sub_sub]
    have h8D : rd (semXIR I (.blk blk8) t7).M xD = toWord (D + 4 * (j + 1)) := by
      rw [sem_blk']; simp only [blk8, runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by have := i7'.1; simp only [Array.size_setIfInBounds, xD, regs] at *; omega),
        rd_set_ne (by decide), rd_set_ne (by decide),
        s7b xD (by simp only [xD]; omega) (by decide), h6D,
        h7R x2 (by decide) (by decide) (by decide) (by decide) (by decide), i6, add_toWord,
        show D + 4 * j + 2 + 2 = D + 4 * (j + 1) by omega]
    have h8fr : ∀ y, y ≠ xS → y ≠ xD → rd (semXIR I (.blk blk8) t7).M y = rd t7.M y := fun y hs' hd' =>
      rd_blk_of_not_dst I _ t7 (by
        simp only [blk8, List.mem_cons, List.not_mem_nil, or_false, Prim.dst]
        rintro p (rfl | rfl)
        · exact hs'.symm
        · exact hd'.symm)
    generalize semXIR I (.blk blk8) t7 = t8 at i8' z8 h8S h8D h8fr
    have hd : ∀ x, x ≠ xC2 → rd (decS xC2 t8).M x = rd t8.M x := fun x hx => rd_decS (Ne.symm hx) _
    have hH : ∀ x, regs ≤ x → x ≠ D + 4 * j → x ≠ D + 4 * j + 2 → rd (decS xC2 t8).M x = rd t.M x :=
      fun x hx hx1 hx2 => by
        simp only [regs] at hx
        rw [hd x (by simp only [xC2]; omega), h8fr x (by simp only [xS]; omega) (by simp only [xD]; omega),
          s7b x hx2 (by simp only [cTmp]; omega), h6fr x (Or.inr (by omega)) (by simp only [xV]; omega),
          h5fr x (by simp only [xD]; omega) (by simp only [xV]; omega),
          s4b x hx1 (by simp only [cTmp]; omega), h3fr x (Or.inr (by omega)) (by simp only [xV]; omega),
          h2fr x (by simp only [xV]; omega), l2 x (by simp only [xW]; omega)]
    refine ⟨inv_decS i8' (by decide), by rw [size_decS, z8], ?_, ?_, ?_, ?_, ?_, ?_, fun j' hj' => ?_,
      fun x hx hxo => ?_⟩
    · rw [hd _ (by decide), h8S]
    · rw [hd _ (by decide), h8D]
    · rw [hd _ (by decide), h8fr _ (by decide) (by decide),
        h7R x92 (by decide) (by decide) (by decide) (by decide) (by decide), i5]
    · rw [hd _ (by decide), h8fr _ (by decide) (by decide),
        h7R x2 (by decide) (by decide) (by decide) (by decide) (by decide), i6]
    · rw [hd _ (by decide), h8fr _ (by decide) (by decide),
        h7R xSh (by decide) (by decide) (by decide) (by decide) (by decide), i7]
    · rw [hd _ (by decide), h8fr _ (by decide) (by decide),
        h7R xMk (by decide) (by decide) (by decide) (by decide) (by decide), i8]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | rfl
      · exact ⟨(hH _ (by simp only [regs]; omega) (by omega) (by omega)).trans (i9 j' hj').1,
          (hH _ (by simp only [regs]; omega) (by omega) (by omega)).trans (i9 j' hj').2⟩
      · refine ⟨?_, ?_⟩
        · rw [hd _ (by simp only [xC2]; omega), h8fr _ (by simp only [xS]; omega) (by simp only [xD]; omega),
            s7b _ (by omega) (by simp only [cTmp]; omega), h6fr _ (Or.inr (by omega)) (by simp only [xV]; omega),
            h5fr _ (by simp only [xD]; omega) (by simp only [xV]; omega), h4val]
        · rw [hd _ (by simp only [xC2]; omega), h8fr _ (by simp only [xS]; omega) (by simp only [xD]; omega), h7val]
    · rw [hH x hx (by omega) (by omega), i10 x hx (by omega)]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := loopK_run I expInB P s hM (c := xC2) (n := xN2) (K := 32)
    (by decide) (by decide) (by decide) hN (by norm_num) h0 hstep
  exact ⟨f1, f2, f3, f4.trans (by norm_num), f5, f6, f7, f8, f9, fun x hx hxo => f10 x hx (by omega)⟩

/-! ## The outer position loop (`2^h` positions) -/

/-- **Level 0's expansion on the machine (`A3b`)**: lane `k < 64` of position `p < 2^h`
(two words at `buf + 2 * (64 * p + k)`) holds `(encode (u32 lane 63 - k of row p), 0)`,
and the heap outside `[buf, buf + 128 * 2^h)` is untouched. -/
theorem expIRB_sem (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 32 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 128 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 128 * 2 ^ h ≤ s.M.size) (hdis : base + 32 * 2 ^ h ≤ buf ∨ buf + 128 * 2 ^ h ≤ base) :
    let s' := semXIR I (expIRB h base buf) s
    Inv s'.M ∧ s'.o = s.o ∧
      (∀ p < 2 ^ h, ∀ k < 64,
        rd s'.M (buf + 2 * (64 * p + k)) =
          toWord (encode (if k % 2 = 0
            then (rd s.M (base + 32 * p + (31 - k / 2))).toNat / 2 ^ 32
            else (rd s.M (base + 32 * p + (31 - k / 2))).toNat % 2 ^ 32)) ∧
        rd s'.M (buf + 2 * (64 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  have hs := hM.1
  have hH : 2 ^ h < 2 ^ 64 := by omega
  simp only [regs] at hb hbuf hs
  have ho : s'.o = s.o := sem_o I _ s (by
    simp [expIRB, expOutB, expInB, hasOut, zeroIR, zeroBody, hasOut_basisCode])
  suffices H : Inv s'.M ∧
      (∀ p < 2 ^ h, ∀ k < 64,
        rd s'.M (buf + 2 * (64 * p + k)) =
          toWord (encode (if k % 2 = 0
            then (rd s.M (base + 32 * p + (31 - k / 2))).toNat / 2 ^ 32
            else (rd s.M (base + 32 * p + (31 - k / 2))).toNat % 2 ^ 32)) ∧
        rd s'.M (buf + 2 * (64 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x by
    exact ⟨H.1, ho, H.2.1, H.2.2⟩
  simp only [s', expIRB, semXIR_seq]
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s hM (n := 128 * 2 ^ h) (dst := buf) (by omega)
    (by simp only [regs]; omega) hbuf2 hsz
  have z1 := size_sem I (zeroIR (128 * 2 ^ h) buf) s
  generalize semXIR I (zeroIR (128 * 2 ^ h) buf) s = s1 at c1 c2 c3 z1
  have wpre : WF (.blk (expPreB h base buf)) := by
    simp +decide [expPreB, WF, Prim.dst, xS, xD, x2, x92, xSh, xMk, xN1]
  have a3 := inv_sem I wpre c3
  have z2 := size_sem I (.blk (expPreB h base buf)) s1
  have hpre :
      rd (semXIR I (.blk (expPreB h base buf)) s1).M xS = toWord (base + 31) ∧
      rd (semXIR I (.blk (expPreB h base buf)) s1).M xD = toWord buf ∧
      rd (semXIR I (.blk (expPreB h base buf)) s1).M x2 = toWord 2 ∧
      rd (semXIR I (.blk (expPreB h base buf)) s1).M x92 = toWord 64 ∧
      rd (semXIR I (.blk (expPreB h base buf)) s1).M xSh = toWord 32 ∧
      rd (semXIR I (.blk (expPreB h base buf)) s1).M xMk = toWord (2 ^ 32 - 1) ∧
      rd (semXIR I (.blk (expPreB h base buf)) s1).M xN1 = toWord (2 ^ h) ∧
      ∀ x, regs ≤ x → rd (semXIR I (.blk (expPreB h base buf)) s1).M x = rd s1.M x := by
    have hs1 : regs ≤ s1.M.size := c3.1
    simp only [regs] at hs1
    simp only [expPreB, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, xS, xD, x2, x92, xSh, xMk, xN1]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, xS, xD, x2, x92, xSh, xMk, xN1]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, xS, xD, x2, x92, xSh, xMk, xN1]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, xS, xD, x2, x92, xSh, xMk, xN1]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, xS, xD, x2, x92, xSh, xMk, xN1]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, xS, xD, x2, x92, xSh, xMk, xN1]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, xS, xD, x2, x92, xSh, xMk, xN1]; omega))
        only [rd_set_self]
    · simp only [regs] at hx
      simp (disch := first | decide | (simp only [xS, xD, x2, x92, xSh, xMk, xN1]; omega)) only [rd_set_ne]
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, a2⟩ := hpre
  generalize semXIR I (.blk (expPreB h base buf)) s1 = s0 at a2 a3 z2 q1 q2 q3 q4 q5 q6 q7
  have hS0 : ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * 2 ^ h ≤ x) → rd s0.M x = rd s.M x := fun x hx hx' => by
    rw [a2 x hx, c2 x hx hx']
  let Q : ℕ → St → Prop := fun p t =>
    Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (base + 32 * p + 31) ∧
    rd t.M xD = toWord (buf + 128 * p) ∧ rd t.M x2 = toWord 2 ∧ rd t.M x92 = toWord 64 ∧
    rd t.M xSh = toWord 32 ∧ rd t.M xMk = toWord (2 ^ 32 - 1) ∧
    (∀ p' < p, ∀ j < 32,
      rd t.M (buf + 128 * p' + 4 * j) = toWord (encode ((rd s.M (base + 32 * p' + 31 - j)).toNat / 2 ^ 32)) ∧
      rd t.M (buf + 128 * p' + 4 * j + 2) = toWord (encode ((rd s.M (base + 32 * p' + 31 - j)).toNat % 2 ^ 32))) ∧
    ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * p ≤ x ∨ (x - buf) % 2 = 1) → rd t.M x = rd s0.M x
  have hE0 : ∀ i, i ≠ xC1 → i ≠ cTmp → rd (entryK xC1 xN1 (toWord (2 ^ h)) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : Q 0 ⟨entryK xC1 xN1 (toWord (2 ^ h)) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK a3 (by decide), by simp only [size_entryK, z2, z1], ?_, ?_, ?_, ?_, ?_, ?_,
      fun p' hp' => absurd hp' (Nat.not_lt_zero _), fun x hx _ => ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), q1, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), q2, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), q3]
    · rw [hE0 _ (by decide) (by decide), q4]
    · rw [hE0 _ (by decide) (by decide), q5]
    · rw [hE0 _ (by decide) (by decide), q6]
    · simp only [regs] at hx
      rw [hE0 _ (by simp only [xC1]; omega) (by simp only [cTmp]; omega)]
  have hstep : ∀ p t, p < 2 ^ h → Q p t → Q (p + 1) (decS xC1 (semXIR I expOutB t)) := by
    rintro p t hp ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩
    rw [expOutB, semXIR_seq]
    have w1 : WF (.blk [.const xN2 (toWord 32)]) := by simp +decide [WF]
    have b3 := inv_sem I w1 i1
    have z3 : (semXIR I (.blk [.const xN2 (toWord 32)]) t).M.size = s.M.size := (size_sem ..).trans i2
    have hN1 : rd (semXIR I (.blk [.const xN2 (toWord 32)]) t).M xN2 = toWord 32 := by
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
      exact rd_set_self (by have := i1.1; simp only [xN2, regs] at *; omega)
    have b2 : ∀ y, y ≠ xN2 → rd (semXIR I (.blk [.const xN2 (toWord 32)]) t).M y = rd t.M y := fun y hy =>
      rd_blk_of_not_dst I _ t (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact hy.symm)
    generalize semXIR I (.blk [.const xN2 (toWord 32)]) t = t1 at b3 z3 hN1 b2
    rw [semXIR_seq]
    have hp1 : 32 * p + 32 ≤ 32 * 2 ^ h := by omega
    have hp2 : 128 * p + 128 ≤ 128 * 2 ^ h := by omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := expInner_semB I t1 b3
      (A := base + 32 * p + 31) (D := buf + 128 * p)
      ((b2 xS (by decide)).trans i3) ((b2 xD (by decide)).trans i4)
      ((b2 x2 (by decide)).trans i5) ((b2 xSh (by decide)).trans i7)
      ((b2 xMk (by decide)).trans i8) hN1 (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (.loopK xC2 xN2 (toWord 32) expInB) t1 = t2 at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
    have w3 : WF (.blk [.op .add xS xS x92]) := by simp +decide [WF]
    have d3 := inv_sem I w3 g1
    have z4 : (semXIR I (.blk [.op .add xS xS x92]) t2).M.size = s.M.size := (size_sem ..).trans (g2.trans z3)
    have dS : rd (semXIR I (.blk [.op .add xS xS x92]) t2).M xS = toWord (base + 32 * (p + 1) + 31) := by
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by have := g1.1; simp only [xS, regs] at *; omega), g3, g5, b2 x92 (by decide), i6, add_toWord]
      congr 1; omega
    have d2 : ∀ y, y ≠ xS → rd (semXIR I (.blk [.op .add xS xS x92]) t2).M y = rd t2.M y := fun y hy =>
      rd_blk_of_not_dst I _ t2 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact hy.symm)
    generalize semXIR I (.blk [.op .add xS xS x92]) t2 = t3 at d3 z4 dS d2
    have hd : ∀ x, x ≠ xC1 → rd (decS xC1 t3).M x = rd t3.M x := fun x hx => rd_decS (Ne.symm hx) _
    have hT : ∀ x, regs ≤ x → rd (decS xC1 t3).M x = rd t2.M x := fun x hx => by
      simp only [regs] at hx
      rw [hd x (by simp only [xC1]; omega), d2 x (by simp only [xS]; omega)]
    refine ⟨inv_decS d3 (by decide), by rw [size_decS, z4], ?_, ?_, ?_, ?_, ?_, ?_,
      fun p' hp' j hj => ?_, fun x hx hxo => ?_⟩
    · rw [hd _ (by decide), dS]
    · rw [hd _ (by decide), d2 _ (by decide), g4, show buf + 128 * p + 128 = buf + 128 * (p + 1) by omega]
    · rw [hd _ (by decide), d2 _ (by decide), g6]
    · rw [hd _ (by decide), d2 _ (by decide), g5, b2 x92 (by decide), i6]
    · rw [hd _ (by decide), d2 _ (by decide), g7]
    · rw [hd _ (by decide), d2 _ (by decide), g8]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hp' with hp' | rfl
      · exact ⟨by
          rw [hT _ (by simp only [regs]; omega), g10 _ (by simp only [regs]; omega) (Or.inl (by omega)),
            b2 _ (by simp only [xN2]; omega), (i9 p' hp' j hj).1],
          by
          rw [hT _ (by simp only [regs]; omega), g10 _ (by simp only [regs]; omega) (Or.inl (by omega)),
            b2 _ (by simp only [xN2]; omega), (i9 p' hp' j hj).2]⟩
      · have hSrcEq : rd t1.M (base + 32 * p' + 31 - j) = rd s.M (base + 32 * p' + 31 - j) := by
          rw [b2 _ (by simp only [xN2]; omega), i10 _ (by simp only [regs]; omega) (by omega),
            hS0 _ (by simp only [regs]; omega) (by omega)]
        exact ⟨by rw [hT _ (by simp only [regs]; omega), (g9 j hj).1, hSrcEq],
          by rw [hT _ (by simp only [regs]; omega), (g9 j hj).2, hSrcEq]⟩
    · rw [hT x hx, g10 x hx (by omega), b2 x (by simp only [regs] at hx; simp only [xN2]; omega),
        i10 x hx (by omega)]
  obtain ⟨f1, -, -, -, -, -, -, -, f9, f10⟩ := loopK_run I expOutB Q s0 a3 (c := xC1) (n := xN1) (K := 2 ^ h)
    (by decide) (by decide) (by decide) q7 hH h0 hstep
  refine ⟨f1, fun p hp k hk => ⟨?_, ?_⟩, fun x hx hx' => ?_⟩
  · have hj : k / 2 < 32 := by omega
    have hidx : base + 32 * p + 31 - k / 2 = base + 32 * p + (31 - k / 2) := by omega
    by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte]
      rw [show buf + 2 * (64 * p + k) = buf + 128 * p + 4 * (k / 2) by omega,
        (f9 p hp (k / 2) hj).1, hidx]
    · simp only [he, ↓reduceIte]
      rw [show buf + 2 * (64 * p + k) = buf + 128 * p + 4 * (k / 2) + 2 by omega,
        (f9 p hp (k / 2) hj).2, hidx]
  · have e := c1 (2 * (64 * p + k) + 1) (by omega)
    rw [← Nat.add_assoc] at e
    rw [f10 _ (by simp only [regs]; omega) (by omega), a2 _ (by simp only [regs]; omega), e]
  · rw [f10 x hx (by omega), hS0 x hx hx']

end Lvm6.XB
end BroadLvm6XBExp
