-- Pure-Leaf_16 (`P17L`, version `0x04`) complete 2-level extractor (`decLeaf`):
-- `expIRLeaf` (64 K-words -> 64 E2 lanes), `tr0IRLeaf` / `tr0MLeaf`, 2-level layout `LvLeaf`
-- (`ht = [21, 19]`, `fold = [6, 6]`, `κ = [15, 9]`, `d = [32773, 517]`, 3 groups total),
-- `finLeaf` (32 lanes × 2^15 words -> `colB6`), `leafOutIR (2^17) colB6 (2^18)`,
-- structural/budget bounds (`sizeIR_decLeaf_le ≤ 135,000`, `cost_decLeaf_le ≤ 2^48 - 2^36 + 8000*t`),
-- and end-to-end soundness `decLeaf_sem` under `ExBip (schemeLeaf vk) (fun _ => .tag228)` & `¬ BadBip L`.
import Lvm6LeafXFront
import Lvm6XBridge
import Lvm6CertExt

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1500000

namespace Lvm6.Leaf.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Bip Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir Lvm6.Leaf Lvm6.Leaf.Dep
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.BipBridge (notStateHit_of_notFullBad)

attribute [local irreducible] entryK storeM

/-! ## 1. 64-lane `K → E2` level-0 expansion (`expIRLeaf`) and `tr0MLeaf` -/

/-- One position: 64 lanes, then advance pointers (`xS += 128`, `xD += 0`). -/
def expOutLeaf : XIR := .seq (sIR [.cst xN2 (toWord 64)])
  (.seq (.loopK xC2 xN2 (toWord 64) expIn) (sIR [.op .add xS xS x92, .op .add xD xD x36]))

/-- Prologue for 64-lane level-0 expansion. -/
def expPreLeaf (h base buf : ℕ) : List SOp :=
  [.cst xS (toWord (base + 63)), .cst xD (toWord buf), .cst x2 (toWord 2),
   .cst x92 (toWord 128), .cst x36 (toWord 0), .cst xN1 (toWord (2 ^ h))]

/-- Level-0 expansion of `2^h` positions × `64` `K`-words into `64` `E2` lanes (`128` words/pos). -/
def expIRLeaf (h base buf : ℕ) : XIR :=
  .seq (zeroIR (128 * 2 ^ h) buf) (.seq (sIR (expPreLeaf h base buf)) (.loopK xC1 xN1 (toWord (2 ^ h)) expOutLeaf))

theorem cost_expIRLeaf (h base buf t : ℕ) (hh : 128 * 2 ^ h < 2 ^ 64) :
    cost (expIRLeaf h base buf) t = 37 + 2261 * 2 ^ h := by
  have h1 : 2 ^ h < 2 ^ 64 := by omega
  simp only [expIRLeaf, expOutLeaf, expIn, expPreLeaf, cost, cost_sIR, sCost, cost_zeroIR _ _ t hh, toNat_toWord h1,
    toNat_toWord (show 64 < 2 ^ 64 by norm_num)]
  ring

theorem sizeIR_expIRLeaf (h base buf : ℕ) : sizeIR (expIRLeaf h base buf) = 86 := rfl

theorem ok_expPreLeaf (h base buf : ℕ) : ∀ o ∈ expPreLeaf h base buf, o.Ok := by
  simp +decide [expPreLeaf, SOp.Ok, regs, xS, xD, x2, x92, x36, xN1]

theorem wf_expIRLeaf (h base buf : ℕ) : WF (expIRLeaf h base buf) := by
  refine ⟨wf_zeroIR .., wf_sIR _ (ok_expPreLeaf h base buf), ⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · simp +decide [expOutLeaf, expIn, Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul, xN2, xS, xD, xV, xC1, xC2, cTmp]
  · refine ⟨wf_sIR _ (by simp +decide [SOp.Ok, regs, xN2]), ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩,
      wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xS, x92, xD, x36])⟩
    · simp +decide [expIn, Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul, xS, xD, xV, xC2, cTmp]
    · exact ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xV, xS]), by simp only [WF]; decide,
        wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xS, xD, x2, cOne])⟩

theorem noLoopT_expIRLeaf (h base buf : ℕ) : NoLoopT (expIRLeaf h base buf) :=
  ⟨noLoopT_zeroIR .., noLoopT_sIR _, by simp [expOutLeaf, expIn, NoLoopT, noLoopT_sIR]⟩

theorem outs_expIRLeaf (h base buf t : ℕ) : outs (expIRLeaf h base buf) t = 0 := by
  simp [expIRLeaf, expOutLeaf, expIn, outs, outs_sIR, outs_zeroIR]

theorem expInnerLeaf_sem (I : Array Word) (s : St) (hM : Inv s.M) {A D : ℕ} (hS : rd s.M xS = toWord A)
    (hD : rd s.M xD = toWord D) (h2 : rd s.M x2 = toWord 2) (hN : rd s.M xN2 = toWord 64) (hA : A < 2 ^ 64)
    (hAr : regs + 63 ≤ A) (hDr : regs ≤ D) (hD2 : D + 128 < 2 ^ 64) (hDs : D + 128 ≤ s.M.size)
    (hdis : A < D ∨ D + 128 + 63 ≤ A) :
    let s' := semXIR I (.loopK xC2 xN2 (toWord 64) expIn) s
    Inv s'.M ∧ s'.M.size = s.M.size ∧ rd s'.M xS = toWord (A - 64) ∧ rd s'.M xD = toWord (D + 128) ∧
      rd s'.M x92 = rd s.M x92 ∧ rd s'.M x36 = rd s.M x36 ∧ rd s'.M x2 = rd s.M x2 ∧
      (∀ k < 64, rd s'.M (D + 2 * k) = rd s.M (A - k)) ∧
      ∀ x, regs ≤ x → (x < D ∨ D + 128 ≤ x ∨ (x - D) % 2 = 1) → rd s'.M x = rd s.M x := by
  intro s'
  simp only [regs] at hAr hDr
  let P : ℕ → St → Prop := fun k t ↦ Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (A - k) ∧
    rd t.M xD = toWord (D + 2 * k) ∧ rd t.M x92 = rd s.M x92 ∧ rd t.M x36 = rd s.M x36 ∧ rd t.M x2 = rd s.M x2 ∧
    (∀ k' < k, rd t.M (D + 2 * k') = rd s.M (A - k')) ∧
    ∀ x, regs ≤ x → (x < D ∨ D + 2 * k ≤ x ∨ (x - D) % 2 = 1) → rd t.M x = rd s.M x
  have hE0 : ∀ i, i ≠ xC2 → i ≠ cTmp → rd (entryK xC2 xN2 (toWord 64) s.M) i = rd s.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK xC2 xN2 (toWord 64) s.M, s.o⟩ := by
    refine ⟨inv_entryK hM (by decide), by simp only [size_entryK], ?_, ?_, ?_, ?_, ?_,
      fun k hk ↦ absurd hk (Nat.not_lt_zero _), fun x hx _ ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), hS, Nat.sub_zero]
    · rw [hE0 _ (by decide) (by decide), hD, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide)]
    · rw [hE0 _ (by decide) (by decide)]
    · rw [hE0 _ (by decide) (by decide)]
    · simp only [regs] at hx
      rw [hE0 _ (by simp only [xC2]; omega) (by simp only [cTmp]; omega)]
  have hstep : ∀ k t, k < 64 → P k t → P (k + 1) (decS xC2 (semXIR I expIn t)) := by
    rintro k t hk ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    have ht := i1.1; simp only [regs] at ht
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
      have := hr.1; simp only [regs] at this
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
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
      · rw [hH _ (by simp only [regs]; omega) (by omega), i8 k' hk']
      · exact v0
    · rw [hH x hx (by omega), i9 x hx (by omega)]
  have hfin := loopK_run I expIn P s hM (c := xC2) (n := xN2) (K := 64) (by decide) (by decide) (by decide) hN
    (by norm_num) h0 hstep
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hfin
  exact ⟨f1, f2, f3, f4.trans (by norm_num), f5, f6, f7, f8, fun x hx hx' ↦ f9 x hx (by omega)⟩

theorem expPreLeaf_run (H f : ℕ → Word) (h base buf : ℕ) :
    sLd H (expPreLeaf h base buf) f ∧ sRun H (expPreLeaf h base buf) f xS = toWord (base + 63) ∧
      sRun H (expPreLeaf h base buf) f xD = toWord buf ∧ sRun H (expPreLeaf h base buf) f x2 = toWord 2 ∧
      sRun H (expPreLeaf h base buf) f x92 = toWord 128 ∧ sRun H (expPreLeaf h base buf) f x36 = toWord 0 ∧
      sRun H (expPreLeaf h base buf) f xN1 = toWord (2 ^ h) := by
  refine ⟨by simp [expPreLeaf, sLd, SOp.LdOk], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, expPreLeaf, sRun, SOp.step, Function.update_apply, xS, xD, x2, x92, x36, xN1]

theorem expCLeaf_run (H f : ℕ → Word) {A D : ℕ} (hS : f xS = toWord A) (hD : f xD = toWord D)
    (h92 : f x92 = toWord 128) (h36 : f x36 = toWord 0) :
    sLd H [.op .add xS xS x92, .op .add xD xD x36] f ∧
      sRun H [.op .add xS xS x92, .op .add xD xD x36] f xS = toWord (A + 128) ∧
      sRun H [.op .add xS xS x92, .op .add xD xD x36] f xD = toWord (D + 0) := by
  replace hS : f 190 = toWord A := hS
  replace hD : f 191 = toWord D := hD
  replace h92 : f 194 = toWord 128 := h92
  replace h36 : f 195 = toWord 0 := h36
  refine ⟨by simp [sLd, SOp.LdOk], ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, xS, xD, x92, x36, hS, hD, h92,
      h36, add_toWord]

theorem expIRLeaf_sem (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 64 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 128 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 128 * 2 ^ h ≤ s.M.size) (hdis : base + 64 * 2 ^ h ≤ buf ∨ buf + 128 * 2 ^ h ≤ base) :
    let s' := semXIR I (expIRLeaf h base buf) s
    Inv s'.M ∧ s'.o = s.o ∧
      (∀ p < 2 ^ h, ∀ k < 64, rd s'.M (buf + 2 * (64 * p + k)) = rd s.M (base + 64 * p + 63 - k) ∧
        rd s'.M (buf + 2 * (64 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  have hs := hM.1; have hH : 2 ^ h < 2 ^ 64 := by omega
  simp only [regs] at hb hbuf hs
  have ho : s'.o = s.o := sem_o I _ s (by simp [expIRLeaf, expOutLeaf, expIn, hasOut, hasOut_sIR, zeroIR, zeroBody])
  suffices H : Inv s'.M ∧ (∀ p < 2 ^ h, ∀ k < 64, rd s'.M (buf + 2 * (64 * p + k)) = rd s.M (base + 64 * p + 63 - k) ∧
      rd s'.M (buf + 2 * (64 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x from
    ⟨H.1, ho, H.2.1, H.2.2⟩
  simp only [s', expIRLeaf, semXIR_seq]
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s hM (n := 128 * 2 ^ h) (dst := buf) (by omega)
    (by simp only [regs]; omega) hbuf2 hsz
  have z1 := size_sem I (zeroIR (128 * 2 ^ h) buf) s
  generalize semXIR I (zeroIR (128 * 2 ^ h) buf) s = s1 at c1 c2 c3 z1
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := expPreLeaf_run (rd s1.M) (rd s1.M) h base buf
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s1.M) (expPreLeaf h base buf) s1 (rd s1.M) c3 (ok_expPreLeaf h base buf)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p0
  have z2 := size_sIR I (expPreLeaf h base buf) s1
  have q1 := (a1 xS (trkB (by decide) (by decide))).trans p1
  have q2 := (a1 xD (trkB (by decide) (by decide))).trans p2
  have q3 := (a1 x2 (trkB (by decide) (by decide))).trans p3
  have q4 := (a1 x92 (trkB (by decide) (by decide))).trans p4
  have q5 := (a1 x36 (trkB (by decide) (by decide))).trans p5
  have q6 := (a1 xN1 (trkB (by decide) (by decide))).trans p6
  generalize semXIR I (sIR (expPreLeaf h base buf)) s1 = s0 at a1 a2 a3 z2 q1 q2 q3 q4 q5 q6
  have hS0 : ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * 2 ^ h ≤ x) → rd s0.M x = rd s.M x := fun x hx hx' ↦ by
    rw [a2 x hx, c2 x hx hx']
  let Q : ℕ → St → Prop := fun p t ↦ Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (base + 64 * p + 63) ∧
    rd t.M xD = toWord (buf + 128 * p) ∧ rd t.M x2 = toWord 2 ∧ rd t.M x92 = toWord 128 ∧ rd t.M x36 = toWord 0 ∧
    (∀ p' < p, ∀ k < 64, rd t.M (buf + 128 * p' + 2 * k) = rd s.M (base + 64 * p' + 63 - k)) ∧
    ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * p ≤ x ∨ (x - buf) % 2 = 1) → rd t.M x = rd s0.M x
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
    · simp only [regs] at hx; rw [hE0 _ (by simp only [xC1]; omega) (by simp only [cTmp]; omega)]
  have hstep : ∀ p t, p < 2 ^ h → Q p t → Q (p + 1) (decS xC1 (semXIR I expOutLeaf t)) := by
    rintro p t hp ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    have ht := i1.1; simp only [regs] at ht
    rw [expOutLeaf, semXIR_seq]
    obtain ⟨b1, b2, b3, -⟩ := sIR_sem I (rd t.M) [.cst xN2 (toWord 64)] t (rd t.M) i1
      (by simp +decide [SOp.Ok, regs, xN2]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by simp [sLd, SOp.LdOk])
    have z3 := size_sIR I [.cst xN2 (toWord 64)] t
    generalize semXIR I (sIR [.cst xN2 (toWord 64)]) t = t1 at b1 b2 b3 z3
    have n1 : ∀ r, Trk r → r ≠ xN2 → rd t1.M r = rd t.M r := fun r hr hr' ↦ by
      rw [b1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
    have hN1 : rd t1.M xN2 = toWord 64 := by
      rw [b1 _ (trkB (by decide) (by decide))]; simp [sRun, SOp.step]
    rw [semXIR_seq]
    have hp1 : 64 * p + 64 ≤ 64 * 2 ^ h := by omega
    have hp2 : 128 * p + 128 ≤ 128 * 2 ^ h := by omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := expInnerLeaf_sem I t1 b3 (A := base + 64 * p + 63)
      (D := buf + 128 * p) ((n1 _ (trkB (by decide) (by decide)) (by decide)).trans i3)
      ((n1 _ (trkB (by decide) (by decide)) (by decide)).trans i4)
      ((n1 _ (trkB (by decide) (by decide)) (by decide)).trans i5) hN1 (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (.loopK xC2 xN2 (toWord 64) expIn) t1 = t2 at g1 g2 g3 g4 g5 g6 g7 g8 g9
    obtain ⟨e0, e1, e2⟩ := expCLeaf_run (rd t2.M) (rd t2.M) g3 g4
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
      simp only [regs] at hx; rw [hd x (by simp only [xC1]; omega), d2 x (by simp only [regs]; omega)]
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
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp' with hp' | rfl
      · rw [g9 _ (by simp only [regs]; omega) (Or.inl (by omega)), b2 _ (by simp only [regs]; omega), i8 p' hp' k hk]
      · rw [g8 k hk, b2 _ (by simp only [regs]; omega), i9 _ (by simp only [regs]; omega) (by omega),
          hS0 _ (by simp only [regs]; omega) (by omega)]
    · rw [hT x hx, g9 x hx (by omega), b2 x hx, i9 x hx (by omega)]
  have hfin := loopK_run I expOutLeaf Q s0 a3 (c := xC1) (n := xN1) (K := 2 ^ h) (by decide) (by decide)
    (by decide) q6 hH h0 hstep
  obtain ⟨f1, -, -, -, -, -, -, f8, f9⟩ := hfin
  refine ⟨f1, fun p hp k hk ↦ ⟨?_, ?_⟩, fun x hx hx' ↦ ?_⟩
  · rw [show buf + 2 * (64 * p + k) = buf + 128 * p + 2 * k by ring]; exact f8 p hp k hk
  · have e := c1 (2 * (64 * p + k) + 1) (by omega)
    rw [← Nat.add_assoc] at e
    rw [f9 _ (by simp only [regs]; omega) (by omega), a2 _ (by simp only [regs]; omega), e]
  · rw [f9 x hx (by omega), hS0 x hx hx']

theorem expIRLeaf_holds_wordE (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 64 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 128 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 128 * 2 ^ h ≤ s.M.size) (hdis : base + 64 * 2 ^ h ≤ buf ∨ buf + 128 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hrow : ∀ p < 2 ^ h, ∀ t < 64, rdK s.M (base + 64 * p + t) = (row p).getD t 0)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {c : ℕ × ℕ × LeanVM.Protocol.Compile.Word}
    (hc : cs[0]? = some c) (hc1 : c.1 = h) (hcr : ∀ p < 2 ^ h, c.2.2 p = List.replicate 0 0 ++ row p) :
    HoldsW (semXIR I (expIRLeaf h base buf) s).M buf h 6 (Lvm6.Leaf.Dep.wordE64 true 0 6 h cs) := by
  obtain ⟨-, -, hv, -⟩ := expIRLeaf_sem I s hM hb hb2 hbuf hbuf2 hsz hdis
  intro p u
  have hu : bitsToNat u < 64 := bitsToNat_lt u
  obtain ⟨e0, e1⟩ := hv p p.2 (bitsToNat u) hu
  have ea : buf + 2 * ((p : ℕ) * 2 ^ 6 + bitsToNat u) = buf + 2 * (64 * p + bitsToNat u) := by ring
  rw [Lvm6.X.rdE2, ea, Lvm6.Leaf.Dep.wordE64, hc]
  dsimp only
  rw [hc1, Nat.mod_eq_of_lt p.2, hcr p p.2, Lvm6.Leaf.Dep.laneVal64, ite_eq_left rfl, QuadraticAlgebra.algebraMap_eq]
  simp only [List.replicate_zero, List.nil_append]
  rw [show base + 64 * (p : ℕ) + 63 - bitsToNat u = base + 64 * p + (63 - bitsToNat u) by omega] at e0
  have hr := hrow p p.2 (63 - bitsToNat u) (by omega)
  simp only [rdK] at hr ⊢
  rw [e0, e1, hr]; rfl

/-- Level-0 transition (`expIRLeaf ; trIR h 0 6`). -/
def tr0IRLeaf (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (expIRLeaf h base (bf 0)) (trIR h 0 6 bf ch tb tS)

/-- Level-0 transition with glue from level 1. -/
def tr0MLeaf (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' 6 colB' str' hA colB str) (tr0IRLeaf h base bf ch tb tS)

theorem tr0IRLeaf_sem (I : Array Word) {h : ℕ} (hh : h ≤ 64) {base : ℕ} {bf ch : ℕ → ℕ} {tb tS : ℕ}
    (l : List (E2 × E2)) (s : St) (hM : Inv s.M)
    (hb : regs ≤ base) (hb2 : base + 64 * 2 ^ h < 2 ^ 64)
    (hdis0 : base + 64 * 2 ^ h ≤ bf 0 ∨ bf 0 + 128 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hrow : ∀ p < 2 ^ h, ∀ t < 64, rdK s.M (base + 64 * p + t) = (row p).getD t 0)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {c : ℕ × ℕ × LeanVM.Protocol.Compile.Word}
    (hc : cs[0]? = some c) (hc1 : c.1 = h) (hcr : ∀ p < 2 ^ h, c.2.2 p = List.replicate 0 0 ++ row p)
    (hB : ∀ k ≤ 6, regs ≤ bf k ∧ bf k + bsz h 0 6 k < 2 ^ 64 ∧ bf k + bsz h 0 6 k ≤ s.M.size)
    (hC : ∀ k < 6, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64)
    (hD : ∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → bf k + bsz h 0 6 k ≤ bf k' ∨ bf k' + bsz h 0 6 k' ≤ bf k)
    (hDC : ∀ k < 6, ∀ k' ≤ 6, ch k + 4 ≤ bf k' ∨ bf k' + bsz h 0 6 k' ≤ ch k)
    (htb : regs ≤ tb) (htS : regs ≤ tS) (hd : tb + 2 * 6 ≤ tS ∨ tS + 2 * 6 ≤ tb) (h64 : tb + 2 * 6 < 2 ^ 64)
    (h64' : tS + 2 * 6 < 2 ^ 64) (hs1 : tb + 2 * 6 ≤ s.M.size) (hs2 : tS + 2 * 6 ≤ s.M.size)
    (hDT : ∀ k ≤ 6, (tb + 2 * 6 ≤ bf k ∨ bf k + bsz h 0 6 k ≤ tb) ∧ (tS + 2 * 6 ≤ bf k ∨ bf k + bsz h 0 6 k ≤ tS))
    (hch : ∀ k < 6, Lvm6.X.rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ Lvm6.X.rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2) :
    let s' := semXIR I (tr0IRLeaf h base bf ch tb tS) s
    ChainW s'.M h hh 0 6 bf l (Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) h cs) ∧ TabW s'.M 6 0 tb tS bf 6 ∧ Inv s'.M ∧
      s'.o = s.o ∧ s'.M.size = s.M.size ∧
      ∀ x, regs ≤ x → (∀ k ≤ 6, x < bf k ∨ bf k + bsz h 0 6 k ≤ x) →
        (x < tb ∨ tb + 2 * 6 ≤ x) → (x < tS ∨ tS + 2 * 6 ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  have e0 : bsz h 0 6 0 = 128 * 2 ^ h := by rw [bsz, show h + (0 + 6 - 0) = h + 6 by omega, pow_add]; ring
  obtain ⟨b0, b0', b0s⟩ := hB 0 (by omega)
  rw [e0] at b0' b0s
  obtain ⟨e1, e2, -, e4⟩ := expIRLeaf_sem I s hM hb hb2 b0 b0' b0s hdis0
  have hW := expIRLeaf_holds_wordE I s hM hb hb2 b0 b0' b0s hdis0 row hrow hc hc1 hcr
  have hsz1 : (semXIR I (expIRLeaf h base (bf 0)) s).M.size = s.M.size := size_sem ..
  have hch1 : ∀ k < 6, Lvm6.X.rdE2 (semXIR I (expIRLeaf h base (bf 0)) s).M (ch k) = (l.getD k (0, 0)).1 ∧
      Lvm6.X.rdE2 (semXIR I (expIRLeaf h base (bf 0)) s).M (ch k + 2) = (l.getD k (0, 0)).2 := fun k hk => by
    obtain ⟨c1, c2⟩ := hC k hk
    have hdc := hDC k hk 0 (by omega); rw [e0] at hdc
    rw [rdE2_of_frame (e4 _ c1 (by omega)) (e4 _ (by omega) (by omega)),
      rdE2_of_frame (e4 _ (by omega) (by omega)) (e4 _ (by omega) (by omega))]
    exact hch k hk
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := trIR_sem I hh (m := 0) (j := 6) l (Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) h cs)
    (semXIR I (expIRLeaf h base (bf 0)) s) e1 (by norm_num)
    (fun k hk => ⟨(hB k hk).1, (hB k hk).2.1, hsz1.symm ▸ (hB k hk).2.2⟩)
    hC hD (fun k hk k' _ hk' => hDC k hk k' hk') htb htS hd h64 h64' (hsz1.symm ▸ hs1) (hsz1.symm ▸ hs2) hDT hW hch1
  refine ⟨t1, t2, t3, t4.trans e2, t5.trans hsz1, fun x hx hbf htb' htS' => ?_⟩
  rw [show s' = semXIR I (trIR h 0 6 bf ch tb tS) (semXIR I (expIRLeaf h base (bf 0)) s) from semXIR_seq ..,
    t6 x hx (fun k hk1 hk2 => hbf k hk2) htb' htS', e4 x hx (by have := hbf 0 (by omega); rwa [← e0])]

theorem tr0MLeaf_part (κ' ℓ' colB' str' hA colB str base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ)
    (hκ : κ' ≤ 16) (hℓ' : ℓ' ≤ 6) :
    PartOk (tr0MLeaf κ' ℓ' colB' str' hA colB str 21 base bf ch tb tS) (2 ^ 39) := by
  have hn : 2 ^ κ' ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hg := glueIR_part κ' ℓ' 6 colB' str' hA colB str (by omega) (by norm_num)
  have tw := part_tabsIR 6 0 tb tS bf 0 6
  refine ⟨⟨hg.wf, wf_expIRLeaf .., wf_foldsIR .., tw.1⟩, ⟨hg.noLoopT, noLoopT_expIRLeaf .., noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [tr0MLeaf, tr0IRLeaf, trIR, outs, hg.outs, outs_expIRLeaf, outs_foldsIR, (part_tabsIR 6 0 tb tS bf t 6).2.2.1,
      Nat.add_zero]
  · have e1 := cost_expIRLeaf 21 base (bf 0) t (by norm_num)
    have c1 := cost_foldsIR_le 21 t 0 6 bf ch (by norm_num)
    have c2 := (part_tabsIR 6 0 tb tS bf t 6).2.2.2
    have cg := hg.cost t
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 16 by omega)
    simp only [tr0MLeaf, tr0IRLeaf, trIR, cost]
    norm_num at hmul c1 e1 cg ⊢
    omega

theorem sizeIR_tr0MLeaf_le (κ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) :
    sizeIR (tr0MLeaf κ' 6 colB' str' hA colB str h base bf ch tb tS) ≤ 12500 := by
  simp only [tr0MLeaf, tr0IRLeaf, trIR, sizeIR, sizeIR_glueIR, sizeIR_expIRLeaf, sizeIR_foldsIR, sizeIR_tabsIR]
  norm_num

/-! ## 2. Two-level descent layout (`LvLeaf`, `finLeaf`, `descLeaf`, `decLeaf`) -/

/-- Level `i`'s message variables (`15, 9`). -/
def kapL : ℕ → ℕ
  | 0 => 15
  | _ => 9

/-- Level `i`'s degree `2^κ - 1 + 6` (`32773, 517`). -/
def dL (i : ℕ) : ℕ := 2 ^ kapL i - 1 + 6

/-- Boundary below which level 1 never writes (`wBL 1 + 128 * 2^19 = 335,544,320`). -/
def bDepL : ℕ := 335544320

/-- Buffers of level `i` (`k = 0..6`), strictly disjoint and inside `2^31`. -/
def bfL : ℕ → ℕ → ℕ
  | 0, k => [536870912, 805306368, 939524096, 1006632960, 1040187392, 1056964608, 1065353216].getD k 0
  | _, k => [268435456, 335544320, 369098752, 385875968, 394264576, 398458880, 400556032].getD k 0

def tbL : ℕ → ℕ
  | 0 => 1069547520
  | _ => 401604608

def tSL (i : ℕ) : ℕ := tbL i + 16

def BL : ℕ → ℕ
  | 0 => 1069547648
  | _ => 401604672

def colBL : ℕ → ℕ
  | 0 => 1140850688
  | _ => 419430400

def strL (i : ℕ) : ℕ := 2 ^ htL i

theorem htL_eq_ht6 (i : ℕ) (hi : i < 2) : htL i = ht6 i := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl

/-- A group of level `i` at Pure-Leaf_16. -/
def grpL (i nr n K : ℕ) : GroupX :=
  ⟨sbIR (htL i + 1) (htL i) (BL i) (colBL i) (strL i) (dL i) (tSL i) K, ldF (tbL i) (BL i) (htL i),
    nr, n, dL i + 3⟩

/-- Level `i`'s groups: 2 groups on level 0 (`3×16 + 3×128`), 1 group on level 1 (`6×128`). -/
def gsL : ℕ → List GroupX
  | 0 => [grpL 0 3 16 8, grpL 0 3 128 64]
  | _ => [grpL 1 6 128 64]

def ncL (_ r : ℕ) : ℕ := 2 * 2 ^ r

/-- The two descent levels of Pure-Leaf_16. -/
def LvLeaf (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0MLeaf 9 6 (colBL 1) (strL 1) (F.hi 0) (colBL 0) (strL 0) 21 (wBL 0) (bfL 0) (F.ch 0) (tbL 0) (tSL 0),
      gsL 0, BL 0, colBL 0, strL 0⟩
  | _ => ⟨trF 9 6 F.s (colBL 1) (strL 1) 19 (bfL 1) (F.ch 1) (tbL 1) (tSL 1), gsL 1, BL 1, colBL 1, strL 1⟩

/-- Lane stride `2^15 = 32,768` for Pure-Leaf_16 (`M = 21, fold_0 = 6`). -/
def strideLeaf : ℕ := 32768

/-- Copy `k` lanes of `2^15` words to `colB6 + m * 2^15`. -/
def finIRLeaf (src : ℕ → ℕ) : ℕ → XIR
  | 0 => .blk []
  | k + 1 => .seq (finIRLeaf src k) (mcpIR strideLeaf (src k) 1 (colB6 + k * strideLeaf))

/-- Level-0 map of Pure-Leaf_16: first 32 lanes (`m < 32`, real part `col 2m`) hold all tree slots `0..3`. -/
def finLeafX : XIR := finIRLeaf (fun m ↦ colBL 0 + strL 0 * (2 * m)) 32

/-- Two-level descent of Pure-Leaf_16: level 1, then level 0, then `finLeafX`. -/
def descLeaf : XIR :=
  .seq (levelX 1 (LvLeaf FDepLeaf 1)) (.seq (levelX 0 (LvLeaf FDepLeaf 0)) finLeafX)

/-- Full Pure-Leaf_16 (`0x04`) extractor branch (`frontIRLeaf ; fillIRLeaf ; descLeaf ; leafOutIR`). -/
def decLeaf : XIR :=
  .seq frontIRLeaf (.seq (.seq fillIRLeaf descLeaf) (leafOutIR (2 ^ 17) colB6 (2 ^ 18)))

/-! ## 3. Structural, size, and cost bounds for `decLeaf` -/

theorem finIRLeaf_part (src : ℕ → ℕ) : ∀ k, k ≤ 32 → PartOk (finIRLeaf src k) (k * (17 + 13 * strideLeaf) + 1)
  | 0, _ => ⟨by simp [finIRLeaf, WF], by simp [finIRLeaf, NoLoopT], fun _ ↦ by simp [finIRLeaf, outs],
      fun _ ↦ by simp [finIRLeaf, cost, blkSteps]⟩
  | k + 1, hk => by
    have ih := finIRLeaf_part src k (by omega)
    refine ⟨⟨ih.wf, wf_mcpIR ..⟩, ⟨ih.noLoopT, noLoopT_mcpIR ..⟩, fun t ↦ ?_, fun t ↦ ?_⟩
    · simp only [finIRLeaf, outs, ih.outs, outs_mcpIR, Nat.add_zero]
    · have h1 := ih.cost t
      simp only [finIRLeaf, cost, cost_mcpIR _ _ _ _ t (show strideLeaf < 2 ^ 64 by simp only [strideLeaf]; norm_num)]
      nlinarith

theorem sizeIR_finIRLeaf (src : ℕ → ℕ) : ∀ k, sizeIR (finIRLeaf src k) = 1 + 31 * k
  | 0 => rfl
  | k + 1 => by
    simp only [finIRLeaf, sizeIR, sizeIR_finIRLeaf src k]
    rw [show sizeIR (mcpIR strideLeaf (src k) 1 (colB6 + k * strideLeaf)) = 30 from rfl]
    ring

theorem finIRLeaf_sem (I : Array Word) (src : ℕ → ℕ)
    (hsrc : ∀ m < 32, regs ≤ src m ∧ src m + strideLeaf < 2 ^ 64 ∧
      (src m + strideLeaf ≤ colB6 ∨ colB6 + 32 * strideLeaf ≤ src m)) :
    ∀ k ≤ 32, ∀ s : St, Inv s.M → colB6 + 32 * strideLeaf ≤ s.M.size →
      (∀ m < k, ∀ r < strideLeaf, rd (semXIR I (finIRLeaf src k) s).M (colB6 + m * strideLeaf + r) = rd s.M (src m + r)) ∧
      (∀ x, regs ≤ x → (x < colB6 ∨ colB6 + k * strideLeaf ≤ x) → rd (semXIR I (finIRLeaf src k) s).M x = rd s.M x) ∧
      Inv (semXIR I (finIRLeaf src k) s).M ∧ (semXIR I (finIRLeaf src k) s).o = s.o
  | 0, _, s, hM, _ => by
    have e : semXIR I (finIRLeaf src 0) s = s := by simp [finIRLeaf, semXIR, runPrims]
    rw [e]; exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ _ ↦ rfl, hM, rfl⟩
  | k + 1, hk, s, hM, hsz => by
    obtain ⟨a1, a2, a3, a4⟩ := finIRLeaf_sem I src hsrc k (by omega) s hM hsz
    obtain ⟨r1, r2, r3⟩ := hsrc k (by omega)
    have z1 := size_sem I (finIRLeaf src k) s
    have eS : strideLeaf = 32768 := rfl
    have eC : colB6 = 67108864 := rfl
    have hreg : regs = 256 := rfl
    have hk1 : k * strideLeaf + strideLeaf ≤ 32 * strideLeaf := by
      have := Nat.mul_le_mul_right strideLeaf hk; rwa [Nat.add_mul, Nat.one_mul] at this
    simp only [finIRLeaf, semXIR_seq]
    generalize semXIR I (finIRLeaf src k) s = s1 at a1 a2 a3 a4 z1
    obtain ⟨c1, c2, c3⟩ := mcpIR_sem I s1 a3 (n := strideLeaf) (src := src k) (str := 1)
      (dst := colB6 + k * strideLeaf) (by rw [eS]; norm_num) (by omega) (by norm_num) (by omega)
      (by omega) (by omega) (fun i hi ↦ by omega) (fun i _ ↦ by omega)
    have c4 := sem_o I (mcpIR strideLeaf (src k) 1 (colB6 + k * strideLeaf)) s1 (hasOut_mcpIR _ _ _ _)
    refine ⟨fun m hm r hr ↦ ?_, fun x hx hxo ↦ ?_, c3, c4.trans a4⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · have hmk : (m + 1) * strideLeaf ≤ k * strideLeaf := Nat.mul_le_mul_right _ hm
        rw [Nat.add_mul, Nat.one_mul] at hmk
        rw [c2 _ (by omega) (Or.inl (by omega)), a1 m hm r hr]
      · rw [c1 r hr, Nat.one_mul, a2 _ (by omega) (by omega)]
    · rw [c2 x hx (hxo.elim (fun h ↦ Or.inl (by omega)) (fun h ↦ Or.inr (by nlinarith))),
        a2 x hx (hxo.elim Or.inl (fun h ↦ Or.inr (by nlinarith)))]

/-- Custom `GroupOk`-style structural/cost lemma for a group at height `ht6 i` (without `lns i` cap). -/
private theorem groupX_struct_cost {i : ℕ} (hi : i < 2) (B colB str : ℕ) (g : GroupX) (K : ℕ)
    (hsb : g.sb = sbIR (ht6 i + 1) (ht6 i) B colB str (dL i) (tSL i) K)
    (hld : g.ld = ldF (tbL i) B (ht6 i)) (hm : g.m = dL i + 3) (hK : K ≤ g.n) (hK64 : K < 2 ^ 64)
    (hnr : g.nr ≤ 6) (hn : g.n ≤ 128) :
    WF (groupX (ht6 i + 1) (ht6 i) B colB str g) ∧ NoLoopT (groupX (ht6 i + 1) (ht6 i) B colB str g) ∧
    (∀ t, outs (groupX (ht6 i + 1) (ht6 i) B colB str g) t = 0) ∧
    ∀ t, cost (groupX (ht6 i + 1) (ht6 i) B colB str g) t ≤
      g.nr * (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 27 + 23) +
      g.nr * g.n * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i + 2 ^ (ht6 i + 13)) + 10 := by
  have h21 := ht6_le i
  have hd : dL i + 3 ≤ 2 ^ ht6 i := by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide +kernel
  have hp : 2 ^ ht6 i ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) h21
  have hsbP : LoopPart g.sb (sbCap i g.n) := by
    rw [hsb]
    refine ⟨⟨wf_sbIR .., noLoopT_sbIR .., fun t ↦ outs_sbIR .., fun t ↦ ?_⟩, allBelow_sbIR ..⟩
    have e21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
    have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    rw [cost_sbIR _ _ _ _ _ _ _ _ t (by omega) (lt_of_le_of_lt hp (by norm_num)) (by omega) hK64]
    have h1 := sbCost_le (K := K) h21 (show dL i + 1 ≤ 2 ^ ht6 i by omega)
    have h2 := Nat.mul_le_mul_right (2 ^ (ht6 i + 13)) hK
    simp only [sbCap]; omega
  have hldP : LoopPart g.ld ldCap := by
    rw [hld]; exact ⟨ldF_part _ _ h21, allBelow_ldF ..⟩
  obtain ⟨hwf, hnl, hout⟩ := groupX_struct (N := ht6 i + 1) (ℓ := ht6 i) (B := B) (colB := colB) (str := str) hsbP hldP
  refine ⟨hwf, hnl, hout, fun t ↦ ?_⟩
  have hnr64 : g.nr < 2 ^ 64 := by omega
  have hn64 : g.n < 2 ^ 64 := by omega
  have hmm : g.m ≤ 2 ^ ht6 i := by rw [hm]; exact hd
  rw [cost_groupX _ _ _ _ _ t g hnr64,
    cost_roundL _ _ _ _ _ t g le_rfl (by omega) (by omega) (by omega) hn64]
  have hX : cost g.ld t + laneCost (ht6 i + 1) (ht6 i) g.m + 25 + 13 * 2 ^ ht6 i ≤
      laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i := by
    have := hldP.cost t; have := laneCost_mono (N := ht6 i + 1) (ℓ := ht6 i) hmm; omega
  have hR : cost g.sb t + lamCost (ht6 i + 1) (ht6 i) g.m + 20 +
      g.n * (cost g.ld t + laneCost (ht6 i + 1) (ht6 i) g.m + 25 + 13 * 2 ^ ht6 i) + 3 ≤
      (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 27 + 23) +
        g.n * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i + 2 ^ (ht6 i + 13)) := by
    have := Nat.mul_le_mul_left g.n hX; have := hsbP.cost t
    have := Nat.mul_add g.n (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i)
      (2 ^ (ht6 i + 13))
    have := lamCost_mono (N := ht6 i + 1) (ℓ := ht6 i) hmm; simp only [sbCap] at *; omega
  calc 10 + g.nr * (cost g.sb t + lamCost (ht6 i + 1) (ht6 i) g.m + 20 +
        g.n * (cost g.ld t + laneCost (ht6 i + 1) (ht6 i) g.m + 25 + 13 * 2 ^ ht6 i) + 3)
      ≤ 10 + g.nr * ((lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 27 + 23) +
        g.n * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i + 2 ^ (ht6 i + 13))) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hR) _
    _ = _ := by ring

private theorem add6_le {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) :
    a1 + (1 + (a2 + 1 + 1) + 1) + 1 +
      (a3 + (1 + (a4 + (a5 + 1 + 1) + 1) + 1) + 1 + a6 + 1) + 1 ≤
      b1 + b3 + b2 + b4 + b5 + b6 + 20 := by
  omega

theorem descLeaf_struct_cost :
    WF descLeaf ∧ NoLoopT descLeaf ∧ (∀ t, outs descLeaf t = 0) ∧
    (∀ t, cost descLeaf t ≤ 2 ^ 46) := by
  have ht1 : PartOk (LvLeaf FDepLeaf 1).tr trCap := trF_part 9 6 FDepLeaf.s (colBL 1) (strL 1) 19 (bfL 1)
    (FDepLeaf.ch 1) (tbL 1) (tSL 1) (by decide) (by decide) (by decide)
  have ht0 : PartOk (LvLeaf FDepLeaf 0).tr (2 ^ 39) := tr0MLeaf_part 9 6 (colBL 1) (strL 1) (FDepLeaf.hi 0)
    (colBL 0) (strL 0) (wBL 0) (bfL 0) (FDepLeaf.ch 0) (tbL 0) (tSL 0) (by decide) (by decide)
  have hg1 := groupX_struct_cost (i := 1) (by decide) (BL 1) (colBL 1) (strL 1) (grpL 1 6 128 64) 64
    rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  have hg0a := groupX_struct_cost (i := 0) (by decide) (BL 0) (colBL 0) (strL 0) (grpL 0 3 16 8) 8
    rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  have hg0b := groupX_struct_cost (i := 0) (by decide) (BL 0) (colBL 0) (strL 0) (grpL 0 3 128 64) 64
    rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  have hf := finIRLeaf_part (fun m ↦ colBL 0 + strL 0 * (2 * m)) 32 le_rfl
  refine ⟨?_, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact ⟨⟨ht1.wf, by simp +decide [WF], hg1.1, by simp [groupsX, WF]⟩,
      ⟨ht0.wf, by simp +decide [WF], hg0a.1, hg0b.1, by simp [groupsX, WF]⟩, hf.wf⟩
  · exact ⟨⟨ht1.noLoopT, trivial, hg1.2.1, trivial⟩,
      ⟨ht0.noLoopT, trivial, hg0a.2.1, hg0b.2.1, trivial⟩, hf.noLoopT⟩
  · have e1 : outs (levelX 1 (LvLeaf FDepLeaf 1)) t = outs (LvLeaf FDepLeaf 1).tr t +
        (0 + (outs (groupX (ht6 1 + 1) (ht6 1) (BL 1) (colBL 1) (strL 1) (grpL 1 6 128 64)) t + 0)) := rfl
    have e0 : outs (levelX 0 (LvLeaf FDepLeaf 0)) t = outs (LvLeaf FDepLeaf 0).tr t +
        (0 + (outs (groupX (ht6 0 + 1) (ht6 0) (BL 0) (colBL 0) (strL 0) (grpL 0 3 16 8)) t +
          (outs (groupX (ht6 0 + 1) (ht6 0) (BL 0) (colBL 0) (strL 0) (grpL 0 3 128 64)) t + 0))) := rfl
    have ef : outs finLeafX t = 0 := hf.outs t
    show outs (levelX 1 (LvLeaf FDepLeaf 1)) t + (outs (levelX 0 (LvLeaf FDepLeaf 0)) t + outs finLeafX t) = 0
    rw [e1, e0, ht1.outs, ht0.outs, hg1.2.2.1, hg0a.2.2.1, hg0b.2.2.1, ef]
  · have c1 := ht1.cost t; have c0 := ht0.cost t; have cf := hf.cost t
    have cg1 := hg1.2.2.2 t; have cg0a := hg0a.2.2.2 t; have cg0b := hg0b.2.2.2 t
    have hnum : trCap + 2 ^ 39 +
        (6 * (lamCost (ht6 1 + 1) (ht6 1) (2 ^ ht6 1) + 2 ^ 27 + 23) +
         6 * 128 * (laneCost (ht6 1 + 1) (ht6 1) (2 ^ ht6 1) + ldCap + 25 + 13 * 2 ^ ht6 1 + 2 ^ (ht6 1 + 13)) + 10) +
        (3 * (lamCost (ht6 0 + 1) (ht6 0) (2 ^ ht6 0) + 2 ^ 27 + 23) +
         3 * 16 * (laneCost (ht6 0 + 1) (ht6 0) (2 ^ ht6 0) + ldCap + 25 + 13 * 2 ^ ht6 0 + 2 ^ (ht6 0 + 13)) + 10) +
        (3 * (lamCost (ht6 0 + 1) (ht6 0) (2 ^ ht6 0) + 2 ^ 27 + 23) +
         3 * 128 * (laneCost (ht6 0 + 1) (ht6 0) (2 ^ ht6 0) + ldCap + 25 + 13 * 2 ^ ht6 0 + 2 ^ (ht6 0 + 13)) + 10) +
        (32 * (17 + 13 * strideLeaf) + 1) + 20 ≤ 2 ^ 46 := by
      decide +kernel
    change cost (levelX 1 (LvLeaf FDepLeaf 1)) t + (cost (levelX 0 (LvLeaf FDepLeaf 0)) t + cost finLeafX t + 1) + 1 ≤ _
    have el1 : cost (levelX 1 (LvLeaf FDepLeaf 1)) t = cost (LvLeaf FDepLeaf 1).tr t +
        (1 + (cost (groupX (ht6 1 + 1) (ht6 1) (BL 1) (colBL 1) (strL 1) (grpL 1 6 128 64)) t + 1 + 1) + 1) + 1 := rfl
    have el0 : cost (levelX 0 (LvLeaf FDepLeaf 0)) t = cost (LvLeaf FDepLeaf 0).tr t +
        (1 + (cost (groupX (ht6 0 + 1) (ht6 0) (BL 0) (colBL 0) (strL 0) (grpL 0 3 16 8)) t +
          (cost (groupX (ht6 0 + 1) (ht6 0) (BL 0) (colBL 0) (strL 0) (grpL 0 3 128 64)) t + 1 + 1) + 1) + 1) + 1 := rfl
    rw [el1, el0]
    simp only [grpL] at cg1 cg0a cg0b
    exact (add6_le c1 cg1 c0 cg0a cg0b cf).trans hnum

private theorem sizeIR_sbIR_leaf_le (i K : ℕ) (hi : i < 2) :
    sizeIR (sbIR (htL i + 1) (htL i) (BL i) (colBL i) (strL i) (dL i) (tSL i) K) ≤ 1800 := by
  have h1 := sizeIR_sbIR_le (htL i + 1) (htL i) (BL i) (colBL i) (strL i) (dL i) (tSL i) K
  have h2 : sizeIR (wtabNIR (htL i + 1) (tbA' (BL i) (htL i))) ≤ 1200 ∧
      sizeIR (fwdNIR (htL i + 1) (htL i) (tbA' (BL i) (htL i))) ≤ 200 := by
    interval_cases i
    · exact ⟨by decide +kernel, by decide +kernel⟩
    · exact ⟨by decide +kernel, by decide +kernel⟩
  omega

private theorem sizeIR_grpL_le (i nr n K : ℕ) (hi : i < 2) :
    sizeIR (groupX (ht6 i + 1) (ht6 i) (BL i) (colBL i) (strL i) (grpL i nr n K)) ≤ 20000 := by
  rw [sizeIR_groupX]
  have hsb : sizeIR (grpL i nr n K).sb ≤ 1800 := sizeIR_sbIR_leaf_le i K hi
  have hld : sizeIR (grpL i nr n K).ld = 42 := sizeIR_ldF ..
  have hlam := sizeIR_lamIR_le i (grpL i nr n K).m (BL i)
  have hln := sizeIR_laneIR_le i (grpL i nr n K).m (BL i)
  omega

theorem sizeIR_descLeaf_le : sizeIR descLeaf ≤ 76000 := by
  have htr1 : sizeIR (LvLeaf FDepLeaf 1).tr ≤ trSz :=
    sizeIR_trF_le 9 6 FDepLeaf.s (colBL 1) (strL 1) 19 (bfL 1) (FDepLeaf.ch 1) (tbL 1) (tSL 1) (by decide)
  have htr0 : sizeIR (LvLeaf FDepLeaf 0).tr ≤ 6000 := by
    show sizeIR (tr0MLeaf 9 6 (colBL 1) (strL 1) (FDepLeaf.hi 0) (colBL 0) (strL 0) 21 (wBL 0)
      (bfL 0) (FDepLeaf.ch 0) (tbL 0) (tSL 0)) ≤ 6000
    simp only [tr0MLeaf, tr0IRLeaf, trIR, sizeIR, sizeIR_glueIR, sizeIR_expIRLeaf, sizeIR_foldsIR, sizeIR_tabsIR]
    norm_num
  have hg1 := sizeIR_grpL_le 1 6 128 64 (by decide)
  have hg0a := sizeIR_grpL_le 0 3 16 8 (by decide)
  have hg0b := sizeIR_grpL_le 0 3 128 64 (by decide)
  have hfin : sizeIR finLeafX = 993 := by rw [finLeafX, sizeIR_finIRLeaf]
  have hlv1 : ∀ (tr : XIR) (g : GroupX), sizeIR (levelX 1 ⟨tr, [g], BL 1, colBL 1, strL 1⟩) =
      sizeIR tr + (1 + (sizeIR (groupX (ht6 1 + 1) (ht6 1) (BL 1) (colBL 1) (strL 1) g) + 1 + 1) + 1) + 1 := by
    intro tr g
    rw [levelX, groupsX, groupsX, sizeIR_seq, sizeIR_seq, sizeIR_seq]
    rfl
  have hlv0 : ∀ (tr : XIR) (g1 g2 : GroupX), sizeIR (levelX 0 ⟨tr, [g1, g2], BL 0, colBL 0, strL 0⟩) =
      sizeIR tr + (1 + (sizeIR (groupX (ht6 0 + 1) (ht6 0) (BL 0) (colBL 0) (strL 0) g1) +
        (sizeIR (groupX (ht6 0 + 1) (ht6 0) (BL 0) (colBL 0) (strL 0) g2) + 1 + 1) + 1) + 1) + 1 := by
    intro tr g1 g2
    rw [levelX, groupsX, groupsX, groupsX, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq]
    rfl
  have hsz : sizeIR descLeaf =
      (sizeIR (LvLeaf FDepLeaf 1).tr + (1 + (sizeIR (groupX (ht6 1 + 1) (ht6 1) (BL 1) (colBL 1) (strL 1)
        (grpL 1 6 128 64)) + 1 + 1) + 1) + 1) +
      ((sizeIR (LvLeaf FDepLeaf 0).tr + (1 + (sizeIR (groupX (ht6 0 + 1) (ht6 0) (BL 0) (colBL 0) (strL 0)
        (grpL 0 3 16 8)) + (sizeIR (groupX (ht6 0 + 1) (ht6 0) (BL 0) (colBL 0) (strL 0)
        (grpL 0 3 128 64)) + 1 + 1) + 1) + 1) + 1) + sizeIR finLeafX + 1) + 1 := by
    rw [descLeaf, sizeIR_seq, sizeIR_seq]
    have e1 : levelX 1 (LvLeaf FDepLeaf 1) = levelX 1 ⟨(LvLeaf FDepLeaf 1).tr, [grpL 1 6 128 64], BL 1, colBL 1, strL 1⟩ := rfl
    have e0 : levelX 0 (LvLeaf FDepLeaf 0) = levelX 0 ⟨(LvLeaf FDepLeaf 0).tr, [grpL 0 3 16 8, grpL 0 3 128 64], BL 0, colBL 0, strL 0⟩ := rfl
    rw [e1, hlv1, e0, hlv0]
  rw [hsz, hfin]
  simp only [trSz] at htr1
  generalize sizeIR (LvLeaf FDepLeaf 1).tr = T1 at htr1 ⊢
  generalize sizeIR (LvLeaf FDepLeaf 0).tr = T0 at htr0 ⊢
  generalize sizeIR (groupX (ht6 1 + 1) (ht6 1) (BL 1) (colBL 1) (strL 1) (grpL 1 6 128 64)) = G1 at hg1 ⊢
  generalize sizeIR (groupX (ht6 0 + 1) (ht6 0) (BL 0) (colBL 0) (strL 0) (grpL 0 3 16 8)) = G0a at hg0a ⊢
  generalize sizeIR (groupX (ht6 0 + 1) (ht6 0) (BL 0) (colBL 0) (strL 0) (grpL 0 3 128 64)) = G0b at hg0b ⊢
  omega

theorem sizeIR_decLeaf_le : sizeIR decLeaf ≤ 152000 := by
  have hf := sizeIR_frontIRLeaf_le
  have hfl := sizeIR_fillIRLeaf
  have hd := sizeIR_descLeaf_le
  have hout : sizeIR (leafOutIR (2 ^ 17) colB6 (2 ^ 18)) = 50 := sizeIR_leafOutIR ..
  have hsz : sizeIR decLeaf = sizeIR frontIRLeaf + ((sizeIR fillIRLeaf + sizeIR descLeaf + 1) +
      sizeIR (leafOutIR (2 ^ 17) colB6 (2 ^ 18)) + 1) + 1 := by
    rw [decLeaf, sizeIR_seq, sizeIR_seq, sizeIR_seq]
  rw [hsz, hout]
  generalize sizeIR frontIRLeaf = F at hf ⊢
  generalize sizeIR fillIRLeaf = L at hfl ⊢
  generalize sizeIR descLeaf = D at hd ⊢
  omega

theorem wf_decLeaf : WF decLeaf :=
  ⟨wf_frontIRLeaf, ⟨wf_fillIRLeaf, descLeaf_struct_cost.1⟩, wf_leafOutIR ..⟩

theorem safe_decLeaf (c : Digest) (π : Proof) (L : Log) (hs : π.size = pzLeaf)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    Safe (extractorInput c π L).toArray (extractorInput c π L).length decLeaf :=
  .seq (safe_frontIRLeaf c π L hs hq ht)
    (.seq (.seq (safe_of_noLoopT noLoopT_fillIRLeaf) (safe_of_noLoopT descLeaf_struct_cost.2.1))
      (safe_of_noLoopT (noLoopT_leafOutIR ..)))

theorem outs_decLeaf (t : ℕ) : outs decLeaf t ≤ outCap := by
  have h1 := outs_leafOutIR (2 ^ 17) colB6 (2 ^ 18) t (by norm_num)
  have hseq : ∀ a b, outs (.seq a b) t = outs a t + outs b t := fun _ _ => rfl
  rw [decLeaf, hseq, hseq, hseq, outs_frontIRLeaf, outs_fillIRLeaf, descLeaf_struct_cost.2.2.1, h1]
  simp only [outCap]; omega

theorem cost_decLeaf_le (t : ℕ) : cost decLeaf t ≤ 2 ^ 48 - 2 ^ 36 + 8000 * t := by
  have h1 := cost_frontIRLeaf_le t
  have h2 := cost_fillIRLeaf t
  have h3 := descLeaf_struct_cost.2.2.2 t
  have h4 := cost_leafOutIR (2 ^ 17) colB6 (2 ^ 18) t (by norm_num)
  have hseq : ∀ a b, cost (.seq a b) t = cost a t + cost b t + 1 := fun _ _ => rfl
  have e : cost decLeaf t = cost frontIRLeaf t + ((cost fillIRLeaf t + cost descLeaf t + 1) +
      cost (leafOutIR (2 ^ 17) colB6 (2 ^ 18)) t + 1) + 1 := by
    rw [decLeaf, hseq, hseq, hseq]
  rw [e, h4]
  have h48 : (2 : ℕ) ^ 48 - 2 ^ 36 = 281406257233920 := by norm_num
  rw [h48]; omega

/-! ## 4. Descent induction (`chainLeaf`, `machLeaf`, `finOutLeaf`) and end-to-end `decLeaf_sem` -/

theorem numLeaf1 :
    (∀ k ≤ 6, regs ≤ bfL 1 k ∧ bfL 1 k + bsz 19 0 6 k ≤ 2 ^ 31 ∧ wBL 0 ≤ bfL 1 k) ∧
    (∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → bfL 1 k + bsz 19 0 6 k ≤ bfL 1 k' ∨ bfL 1 k' + bsz 19 0 6 k' ≤ bfL 1 k) ∧
    (∀ k ≤ 6, 1 ≤ k → bDepL ≤ bfL 1 k ∧ bfL 1 k + bsz 19 0 6 k ≤ colBL 1) ∧
    (∀ k ≤ 6, (tbL 1 + 12 ≤ bfL 1 k ∨ bfL 1 k + bsz 19 0 6 k ≤ tbL 1) ∧
      (tSL 1 + 12 ≤ bfL 1 k ∨ bfL 1 k + bsz 19 0 6 k ≤ tSL 1)) ∧
    bDepL ≤ tbL 1 ∧ tbL 1 + 12 ≤ tSL 1 ∧ tSL 1 + 12 ≤ colBL 1 ∧ bDepL ≤ BL 1 ∧
    colBL 1 + strL 1 * 128 ≤ 2 ^ 31 ∧ bfL 1 0 = wBL 1 ∧
    wBL 1 + 2 * 2 ^ (19 + 6) ≤ bDepL ∧ fdEnd (BL 1) 19 ≤ colBL 1 ∧
    tSL 1 + 13 < BL 1 ∧ 2 ^ 9 + 6 ≤ strL 1 := by
  decide +kernel

theorem numLeaf0 :
    (∀ k ≤ 6, regs ≤ bfL 0 k ∧ bfL 0 k + bsz 21 0 6 k ≤ 2 ^ 31 ∧ bDepL ≤ bfL 0 k ∧
      colBL 1 + strL 1 * 128 ≤ bfL 0 k ∧ bfL 0 k + bsz 21 0 6 k ≤ colBL 0) ∧
    (∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → bfL 0 k + bsz 21 0 6 k ≤ bfL 0 k' ∨ bfL 0 k' + bsz 21 0 6 k' ≤ bfL 0 k) ∧
    (∀ k ≤ 6, (tbL 0 + 12 ≤ bfL 0 k ∨ bfL 0 k + bsz 21 0 6 k ≤ tbL 0) ∧
      (tSL 0 + 12 ≤ bfL 0 k ∨ bfL 0 k + bsz 21 0 6 k ≤ tSL 0)) ∧
    colBL 1 + strL 1 * 128 ≤ tbL 0 ∧ tbL 0 + 12 ≤ tSL 0 ∧ tSL 0 + 12 ≤ colBL 0 ∧
    tSL 0 + 13 < BL 0 ∧ fdEnd (BL 0) 21 ≤ colBL 0 ∧ colBL 0 + strL 0 * 128 ≤ 2 ^ 31 ∧
    2 ^ 15 + 6 ≤ strL 0 ∧ wBL 0 + 64 * 2 ^ 21 ≤ bDepL := by
  decide +kernel

theorem grpsOKLeaf {i : ℕ} (hi : i < 2) {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 31 ≤ sz)
    (hT : TabW M₀ 6 0 (tbL i) (tSL i) (bfL i) 6)
    (hL : ∀ r < 6, (sbList M₀ (ht6 i + 1) (ht6 i) (dL i) (tSL i) r
      (colsL M₀ (ht6 i + 1) (ht6 i) (dL i) (tbL i) (tSL i) C₀ r)).length = dL i + 3) :
    GrpsOK M₀ (ht6 i + 1) (ht6 i) (BL i) (colBL i) (strL i) (dL i) (tbL i) (tSL i) C₀ (ncL i) sz (gsL i) 0 := by
  have hbf : ∀ k ≤ 6, bfL i k < 2 ^ 64 := fun k hk ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 6 → (sbList M₀ (ht6 i + 1) (ht6 i) (dL i) (tSL i) (r + j)
      (colsL M₀ (ht6 i + 1) (ht6 i) (dL i) (tbL i) (tSL i) C₀ (r + j))).length = dL i + 3 :=
    fun r j h ↦ hL (r + j) h
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [gsL, GrpsOK]
    refine ⟨?_, ?_, trivial⟩
    · refine grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ by simp only [grpL] at hj; interval_cases j <;> decide +kernel)
        (fun j hj ↦ hL' 0 j (by simp only [grpL] at hj; omega))
    · refine grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ by simp only [grpL] at hj; interval_cases j <;> decide +kernel)
        (fun j hj ↦ hL' (0 + 3) j (by simp only [grpL] at hj; omega))
  · simp only [gsL, GrpsOK]
    refine ⟨grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
      (fun j hj ↦ by simp only [grpL] at hj; interval_cases j <;> decide +kernel)
      (fun j hj ↦ hL' 0 j (by simp only [grpL] at hj; omega)), trivial⟩

theorem rep_startLeaf_1 (s : List E2) :
    RepT (dL 1) (fun _ x ↦ s.getD x 0) (finLeaf.Fv.fpoly s) :=
  rep_fpoly (κ := 9) (ℓ := 6) (by norm_num) (by norm_num) s

theorem rep_startLeaf_0 {Tc : CT E2 (0 + 6)} {U : Lvm6.Whir.Tup E2 (0 + 6)}
    (hR : RepT (2 ^ 9 - 1 + 6) Tc U) (hi : List E2) :
    RepT (dL 0) (candC 15 Tc hi) (midLeaf0.L.cand hi U) :=
  rep_cand (ko := 14) (ℓ := 6) (h := 21) (κ' := 9) (ℓ' := 6) (h' := 19) (kq := 6) (t := 38) (c := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR hi

theorem holdsW_rowsLeaf1 {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)}
    (hi : 1 < cs.length) (hc1 : (cs.getD 1 default).1 = 19)
    (hrow : ∀ p < 2 ^ 19, ∀ t < 128, rdK M (wBL 1 + 128 * p + t) = ((cs.getD 1 default).2.2 p).getD t 0) :
    HoldsW M (wBL 1) 19 (0 + 6) (finLeaf.word (cs.take (finLeaf.i + 1))) := by
  intro p u
  have hu : bitsToNat u < 64 := bitsToNat_lt u
  have e : (cs.take 2)[1]? = some (cs.getD 1 default) := by
    rw [List.getElem?_take, ite_eq_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hp := p.isLt
  have a0 := hrow p hp (2 * bitsToNat u) (by omega)
  have a1 := hrow p hp (2 * bitsToNat u + 1) (by omega)
  show Lvm6.X.rdE2 M (wBL 1 + 2 * (↑p * 2 ^ 6 + bitsToNat u)) = wordE false 1 6 19 (cs.take 2) u p
  simp only [wordE, e, laneVal, Bool.false_eq_true, ite_false, hc1, Nat.mod_eq_of_lt hp]
  rw [show wBL 1 + 2 * (↑p * 2 ^ 6 + bitsToNat u) = wBL 1 + 128 * ↑p + 2 * bitsToNat u by ring,
    Lvm6.X.rdE2, ← a0, ← a1,
    show wBL 1 + 128 * (p : ℕ) + (2 * bitsToNat u + 1) = wBL 1 + 128 * p + 2 * bitsToNat u + 1 by omega]

theorem rows0_bridgeLeaf {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} (h0 : 0 < cs.length)
    (hc1 : (cs.getD 0 default).1 = 21)
    (hrow : ∀ p < 2 ^ 21, ∀ t < 64, rdK M (wBL 0 + 64 * p + t) = ((cs.getD 0 default).2.2 p).getD t 0) :
    ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 21 ∧
      (∀ p < 2 ^ 21, c.2.2 p = List.replicate 0 0 ++ row p) ∧
      Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 [c] = Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 cs ∧
      ∀ p < 2 ^ 21, ∀ t < 64, rdK M (wBL 0 + 64 * p + t) = (row p).getD t 0 := by
  let row : ℕ → List BF64 := fun p ↦ (cs.getD 0 default).2.2 p
  refine ⟨row, (21, (cs.getD 0 default).2.1, fun p ↦ List.replicate 0 0 ++ row p), rfl, fun _ _ ↦ rfl, ?_, hrow⟩
  have e : cs[0]? = some (cs.getD 0 default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]; rfl
  funext u p
  simp only [Lvm6.Leaf.Dep.wordE64, List.getElem?_cons_zero, e, Lvm6.Leaf.Dep.laneVal64,
    ite_true, hc1, List.replicate_zero, List.nil_append]
  rfl

theorem pick6_eq_decLeafS {h : List Ev} {cl : StackClaim6} {U : Lvm6.Whir.Tup E2 (0 + 6)}
    (hp : IDLeaf.pinned h) (ht : ∀ q ∈ IDLeaf.ball h, cl.Holds 21 q → q ∈ IDLeaf.cands h)
    (hU : DegLE (2 ^ 15 - 1 + 6) U)
    (hA : 271553 - 6 ≤ (agree (domE 21 (by norm_num)) U (Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 (commits h))).card)
    (hW : WtE.den (w₀Leaf cl) U = cl.2) :
    pick6 IDLeaf h = decLeafS U := by
  have hb : decLeafS U ∈ IDLeaf.ball h := ⟨U, ⟨hU, hA⟩, rfl⟩
  have hc : decLeafS U ∈ IDLeaf.cands h := ht _ hb (hholdLeaf cl (commits h) U hU hA hW)
  unfold pick6
  rw [dite_eq_left ⟨decLeafS U, hc⟩]
  exact IDLeaf.pinned_sub h hp (Classical.choose_spec (⟨decLeafS U, hc⟩ : (IDLeaf.cands h).Nonempty)) hc

theorem decLeafS_of_rep {Tc : CT E2 (0 + 6)} {U : Lvm6.Whir.Tup E2 (0 + 6)} (hR : RepT (dL 0) Tc U) (x : ℕ) :
    decLeafS U x = (Tc (fun i ↦ x.testBit (15 + i)) (bitsToNat fun i : Fin 15 ↦ x.testBit i)).re := by
  have hR' : ∀ u, U u = ∑ j : Fin (2 ^ 15 - 1 + 6 + 1), Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2) := hR
  set u : Fin (0 + 6) → Bool := fun i ↦ x.testBit (15 + i)
  have hs : ∑ j ∈ Finset.range (2 ^ 15 + 6), Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2) =
      ∑ j ∈ Finset.range (2 ^ 15 + 6), Polynomial.C (Tc u j) * Lvm6.Whir.novelF j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [novM_eq_novelF (F := E2) (lt_of_lt_of_le (Finset.mem_range.1 hj) (by norm_num))]
  simp only [decLeafS]
  rw [hR' u, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2)) (2 ^ 15 - 1 + 6 + 1),
    show 2 ^ 15 - 1 + 6 + 1 = 2 ^ 15 + 6 by norm_num, hs, lowMsgF_sum_novelF (by norm_num) (by norm_num)]

private theorem fdepLeaf_ch_bounds (i k : ℕ) (hi : i < 2) (hk : k < 6) :
    regs ≤ FDepLeaf.ch i k ∧ FDepLeaf.ch i k + 4 < 2 ^ 64 ∧
    FDepLeaf.ch i k + 4 ≤ wBL 0 ∧ FDepLeaf.ch i k + 4 ≤ bDepL ∧
    FDepLeaf.ch i k + 4 ≤ colBL 1 ∧ FDepLeaf.ch i k + 4 ≤ colBL 0 := by
  simp only [FDepLeaf, regs, wBL, bDepL, colBL]
  omega

private theorem fdepLeaf_ch_cells (i k : ℕ) (hi : i < 2) (hk : k < 6) :
    (regs ≤ FDepLeaf.ch i k ∧ FDepLeaf.ch i k < colBL 1 ∧ FDepLeaf.ch i k < colBL 0 ∧ FDepLeaf.ch i k < bDepL) ∧
    (regs ≤ FDepLeaf.ch i k + 1 ∧ FDepLeaf.ch i k + 1 < colBL 1 ∧ FDepLeaf.ch i k + 1 < colBL 0 ∧ FDepLeaf.ch i k + 1 < bDepL) ∧
    (regs ≤ FDepLeaf.ch i k + 2 ∧ FDepLeaf.ch i k + 2 < colBL 1 ∧ FDepLeaf.ch i k + 2 < colBL 0 ∧ FDepLeaf.ch i k + 2 < bDepL) ∧
    (regs ≤ FDepLeaf.ch i k + 3 ∧ FDepLeaf.ch i k + 3 < colBL 1 ∧ FDepLeaf.ch i k + 3 < colBL 0 ∧ FDepLeaf.ch i k + 3 < bDepL) := by
  have h := fdepLeaf_ch_bounds i k hi hk
  omega

private theorem fdepLeaf_hi_cells (k : ℕ) (hk : k < 6) :
    (regs ≤ FDepLeaf.hi 0 + 2 * k ∧ FDepLeaf.hi 0 + 2 * k < bDepL) ∧
    (regs ≤ FDepLeaf.hi 0 + 2 * k + 1 ∧ FDepLeaf.hi 0 + 2 * k + 1 < bDepL) := by
  simp only [FDepLeaf, regs, bDepL]; omega

theorem decLeaf_sem {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : ExBip (schemeLeaf vk) (fun _ => .tag228) (fun _ x h => (x, h)) c π L = some (x, h))
    (hs : π.size = pzLeaf)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (hfb : ¬ FullBad L) (hp17 : ¬ BadP17 L) (hp : IDLeaf.pinned h) {cl : StackClaim6} (hma : cl.Multiaffine 21)
    (htie : ∀ q ∈ IDLeaf.ball h, cl.Holds 21 q → q ∈ IDLeaf.cands h) (hgw : GWLeaf cl h)
    (s₀ : St) (hM₀ : Inv s₀.M) (hO₀ : s₀.o = #[]) (hsz₀ : bXLeaf + L.length + L.length ≤ s₀.M.size) :
    decodeWit (semXIR (extractorInput c π L).toArray decLeaf s₀).o.toList =
      some (.leaf (blocksOfAt 17 (pick6 IDLeaf h))) := by
  set I := (extractorInput c π L).toArray
  obtain ⟨N₀, -, h1, hsem⟩ := hgw
  have hLabels : P17ProjInj L := p17ProjInj_of_not_badP17 hp17
  obtain ⟨hc, hcm, hfor⟩ := front_hist_leaf_bip (nodup_snd_of_not_fullBad hfb) hE
  obtain ⟨m1, m2, msz, m3, m4⟩ := front_sem_leaf hLabels hs hq ht (notStateHit_of_notFullBad hfb) s₀ hM₀ hO₀ hsz₀
  generalize hsf_eq : frontStLeafAt I s₀ = sf at m1 m2 msz m3 m4
  have hszF : 2 ^ 31 ≤ sf.M.size := by rw [msz]; simp only [bXLeaf] at hsz₀; omega
  obtain ⟨f1, f2, f3, f4, fsz⟩ := cpsIR_sem I 33554432 67108864 fillTabLeaf sf m1 (by omega)
    fill_ok_leaf.1 fill_ok_leaf.2.1
  generalize hsfl_eq : semXIR I (cpsIR fillTabLeaf) sf = sfl at f1 f2 f3 f4 fsz
  have hszFl : 2 ^ 31 ≤ sfl.M.size := by rw [fsz]; exact hszF
  have hfr : ∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) → rd sfl.M y = rd sf.M y := fun y hy hy' =>
    f2 y hy (notin_dstsLeaf hy')
  have hRows : RowsDLeaf sfl.M h := by
    refine ⟨by rw [hcm]; simp, fun i hi => ?_⟩
    have hg : (commits h).getD i default =
        (htL i, zpL i + occL i, fun p => List.replicate (zpL i) 0 ++ rowsLeafT i L (capLeaf π i) p) := by
      rw [hcm, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [hg]
    refine ⟨rfl, rfl, fun p t htz => by simp [zpL] at htz, fun p hp t htt => ?_⟩
    have hw : 134217728 ≤ wBL i := by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide
    unfold rdK
    rw [hfr _ (by simp only [regs]; omega) (Or.inr (by omega))]
    change rdK sf.M (wBL i + occL i * p + t) = _
    rw [m3 i hi p hp t htt]; simp [zpL]
  have hSeg : FrontSegLeaf sfl.M h :=
    frontSeg_of_leaf (fun {_ _} hr {_} he => req_smp_leaf rfl hfor f1 m4 hr he)
      (fun {_ _} hr {_} he => req_rd_leaf rfl rfl hs hfor f1 hr he)
  have hN := n0_eq_leaf hfor h1
  rw [hN] at hsem
  -- Run the 2-level induction (`fin_step` at level 1, `mid_step` at level 0)
  obtain ⟨k0, k1⟩ := ladLeaf_ok
  have hw0 : midLeaf0.WOK (w₀Leaf cl) := ⟨rfl, MA_w₀Leaf cl hma⟩
  obtain ⟨rs0, a0, b0, e0, hr0, hG0, o0, c0, l1, f0, ho0, htf0, hs1⟩ := hsem
  obtain ⟨rs1, a1, b1, e1, hr1, hG1, sc, c1, d1, f1', hsc, hA1, hC1⟩ := hs1
  obtain ⟨hc0, hc1, hhi0, hsc0⟩ := hSeg rs0 o0 l1 rs1 sc ⟨a0, c0, by rw [e0, f0], hr0, ho0⟩
    ⟨a1, c1, d1, by rw [e1, f1'], hr1, hsc⟩
  have hw1 := k0.hglue _ hw0 rs0 o0
  obtain ⟨n1_1, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14⟩ := numLeaf1
  obtain ⟨n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11⟩ := numLeaf0
  -- Level 1 (`fin_step`)
  have h1lt : 1 < (commits h).length := by rw [hRows.1]; decide
  have hW1 : HoldsW sfl.M (wBL 1) 19 (0 + 6) (finLeaf.word (commits h |>.take (finLeaf.i + 1))) :=
    holdsW_rowsLeaf1 h1lt (hRows.2 1 (by decide)).1 (by simpa [htL, occL, zpL] using (hRows.2 1 (by decide)).2.2.2)
  obtain ⟨st1, st2, st3, st4⟩ := startIR_cols I sfl f3 (κ := 9) (ℓ := 6) (sA := FDepLeaf.s) (colB := colBL 1)
    (str := strL 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : colBL 1 + 2 * strL 1 ≤ 2 ^ 31) hszFl)
    (Or.inr (by decide)) hsc0
  generalize hs1a_eq : semXIR I (startIR 9 6 FDepLeaf.s (colBL 1) (strL 1)) sfl = s1a at st1 st2 st3 st4
  have hsz1a : 2 ^ 31 ≤ s1a.M.size := by rw [← hs1a_eq, size_sem]; exact hszFl
  have hW1a : HoldsW s1a.M (bfL 1 0) 19 (0 + 6) (finLeaf.word ((commits h).take (finLeaf.i + 1))) := by
    rw [n1_10]; exact hW1.of_frame fun x hx1 hx2 => st2 x (le_trans (by decide : regs ≤ wBL 1) hx1)
      (Or.inl (lt_of_lt_of_le hx2 (by decide : wBL 1 + 2 * (2 ^ 19 * 2 ^ (0 + 6)) ≤ colBL 1)))
  have hch1a : ∀ k < 6, Lvm6.X.rdE2 s1a.M (FDepLeaf.ch 1 k) = ((rs1.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      Lvm6.X.rdE2 s1a.M (FDepLeaf.ch 1 k + 2) = ((rs1.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk => by
    obtain ⟨c0, c1, c2, c3⟩ := fdepLeaf_ch_cells 1 k (by decide) hk
    rw [rdE2_of_frame (st2 _ c0.1 (Or.inl c0.2.1)) (st2 _ c1.1 (Or.inl c1.2.1)),
      rdE2_of_frame (st2 _ c2.1 (Or.inl c2.2.1)) (st2 _ c3.1 (Or.inl c3.2.1))]
    exact hc1 k hk
  obtain ⟨t1a, t1b, t1c, t1d, t1e, t1f⟩ := trIR_sem I (h := 19) (by decide) (m := 0) (j := 6)
    (rs1.map fun r ↦ (r.α, r.β)) _ s1a st3 (by norm_num)
    (fun k hk => ⟨(n1_1 k hk).1, lt_of_le_of_lt (n1_1 k hk).2.1 (by norm_num), (n1_1 k hk).2.1.trans hsz1a⟩)
    (fun k hk => ⟨(fdepLeaf_ch_bounds 1 k (by decide) hk).1, (fdepLeaf_ch_bounds 1 k (by decide) hk).2.1⟩) n1_2
    (fun k hk k' _ hk' => Or.inl (le_trans (fdepLeaf_ch_bounds 1 k (by decide) hk).2.2.1 (n1_1 k' hk').2.2))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : tbL 1 + 2 * 6 ≤ 2 ^ 31) hsz1a) (le_trans (by decide : tSL 1 + 2 * 6 ≤ 2 ^ 31) hsz1a)
    n1_4 hW1a hch1a
  have hLv1 : LvRun I 1 (LvLeaf FDepLeaf 1) sfl 19 (dL 1) (tbL 1) (tSL 1) 0 6 (ncL 1) 128 bDepL
      (domE 19 (by norm_num)) rs1 (finLeaf.word ((commits h).take (finLeaf.i + 1))) (fun _ x ↦ sc.getD x 0) := by
    have htr1 : semXIR I (LvLeaf FDepLeaf 1).tr sfl =
        semXIR I (trIR 19 0 6 (bfL 1) (FDepLeaf.ch 1) (tbL 1) (tSL 1)) s1a := by
      change semXIR I (trF 9 6 FDepLeaf.s (colBL 1) (strL 1) 19 (bfL 1) (FDepLeaf.ch 1) (tbL 1) (tSL 1)) sfl = _
      rw [trF, semXIR_seq, hs1a_eq]
    rw [← htr1] at t1a t1b t1c t1d t1f
    refine lvRun_post I 1 (LvLeaf FDepLeaf 1) sfl s1a rfl (by decide)
      (Out := fun x => (∀ k, 1 ≤ k → k ≤ 6 → x < bfL 1 k ∨ bfL 1 k + bsz 19 0 6 k ≤ x) ∧
        (x < tbL 1 ∨ tbL 1 + 12 ≤ x) ∧ (x < tSL 1 ∨ tSL 1 + 12 ≤ x))
      st4 (fun u i' x hx => st1 u i' x (by unfold dL kapL at hx; omega))
      (fun x hx hlo => st2 x hx (Or.inl (lt_of_lt_of_le hlo (by decide : bDepL ≤ colBL 1))))
      t1a t1b t1c t1d (fun x hx ho => t1f x hx ho.1 ho.2.1 ho.2.2)
      (fun x hx1 hx2 => ⟨fun k hk1 hk2 => Or.inr (le_trans (n1_3 k hk2 hk1).2 hx1),
        Or.inr (le_trans (by decide : tbL 1 + 12 ≤ colBL 1) hx1),
        Or.inr (le_trans (by decide : tSL 1 + 12 ≤ colBL 1) hx1)⟩) (by decide)
      (fun x hx => ⟨fun k hk1 hk2 => Or.inl (lt_of_lt_of_le hx (n1_3 k hk2 hk1).1),
        Or.inl (lt_of_lt_of_le hx n1_5), Or.inl (lt_of_lt_of_le hx (by decide : bDepL ≤ tSL 1))⟩)
      (fun k hk => lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (n1_1 k hk).2.1) (by norm_num))
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) n1_12 (by decide) (by decide) (by decide) n1_8
      (fun hL => grpsOKLeaf (i := 1) (by decide) _ (by rw [show (semXIR I (LvLeaf FDepLeaf 1).tr sfl).M.size = sfl.M.size from size_sem ..]; exact hszFl) t1b hL)
      (by decide) (by decide)
  obtain ⟨U1, hU1, hA1', hW1', hR1, hI1, hO1, hF1⟩ := fin_step I 1 (LvLeaf FDepLeaf 1) sfl finLeaf k1 (fun _ ↦ rfl)
    (by show 1 ≤ 2 ^ 9 - 1 + 6; norm_num) _ _ (commits h) hw1 rs1 sc hG1 hA1 hC1 ⟨tbL 1, tSL 1, ncL 1, _, rep_startLeaf_1 sc, hLv1⟩
  -- Level 0 (`mid_step`)
  obtain ⟨Tc1, hRc1, hCc1⟩ := hR1
  generalize hsl1_eq : semXIR I (levelX 1 (LvLeaf FDepLeaf 1)) sfl = sl1 at hCc1 hI1 hO1 hF1
  have hszL1 : 2 ^ 31 ≤ sl1.M.size := by rw [← hsl1_eq, size_sem]; exact hszFl
  have hhi0' : SclOK sl1.M (FDepLeaf.hi 0) 6 o0.hi := fun k hk => by
    obtain ⟨h0, h1⟩ := fdepLeaf_hi_cells k hk
    rw [rdE2_of_frame (hF1 _ h0.1 h0.2) (hF1 _ h1.1 h1.2)]; exact hhi0 k hk
  obtain ⟨g1, g2, g3, g4⟩ := glueIR_cols I sl1 hI1 (κ' := 9) (ℓ' := 6) (ℓ := 6) (colB' := colBL 1) (str' := strL 1)
    (hA := FDepLeaf.hi 0) (colB := colBL 0) (str := strL 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : colBL 0 + 2 * strL 0 ≤ 2 ^ 31) hszL1)
    (Or.inr (by decide)) (Or.inr (by decide))
    (fun u i' x hx => hCc1 u i' (by have := bitsToNat_lt u; omega) x (by show x < 2 ^ 9 - 1 + 6 + 1; omega)) hhi0'
  generalize hs0a_eq : semXIR I (glueIR 9 6 6 (colBL 1) (strL 1) (FDepLeaf.hi 0) (colBL 0) (strL 0)) sl1 = s0a at g1 g2 g3 g4
  have hsz0a : 2 ^ 31 ≤ s0a.M.size := by rw [← hs0a_eq, size_sem]; exact hszL1
  have h0lt : 0 < (commits h).length := by rw [hRows.1]; decide
  obtain ⟨row0, c0, hc0_1, hc0_r, hc0_w, hrow0⟩ := rows0_bridgeLeaf h0lt (hRows.2 0 (by decide)).1
    (by simpa [htL, occL, zpL] using (hRows.2 0 (by decide)).2.2.2)
  have hrow0a : ∀ p < 2 ^ 21, ∀ t < 64, rdK s0a.M (wBL 0 + 64 * p + t) = (row0 p).getD t 0 := fun p hp t ht => by
    have hlt : wBL 0 + 64 * p + t < bDepL := by
      have : 64 * p + t < 64 * 2 ^ 21 := by omega
      rw [Nat.add_assoc]
      exact lt_of_lt_of_le (Nat.add_lt_add_left this _) n0_11
    have hreg : regs ≤ wBL 0 + 64 * p + t :=
      le_trans (by decide : regs ≤ wBL 0) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    unfold rdK
    rw [g2 _ hreg (Or.inl (lt_of_lt_of_le hlt (by decide : bDepL ≤ colBL 0))), hF1 _ hreg hlt]
    exact hrow0 p hp t ht
  have hch0a : ∀ k < 6, Lvm6.X.rdE2 s0a.M (FDepLeaf.ch 0 k) = ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      Lvm6.X.rdE2 s0a.M (FDepLeaf.ch 0 k + 2) = ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk => by
    obtain ⟨c0, c1, c2, c3⟩ := fdepLeaf_ch_cells 0 k (by decide) hk
    rw [rdE2_of_frame ((g2 _ c0.1 (Or.inl c0.2.2.1)).trans (hF1 _ c0.1 c0.2.2.2))
        ((g2 _ c1.1 (Or.inl c1.2.2.1)).trans (hF1 _ c1.1 c1.2.2.2)),
      rdE2_of_frame ((g2 _ c2.1 (Or.inl c2.2.2.1)).trans (hF1 _ c2.1 c2.2.2.2))
        ((g2 _ c3.1 (Or.inl c3.2.2.1)).trans (hF1 _ c3.1 c3.2.2.2))]
    exact hc0 k hk
  obtain ⟨t0a, t0b, t0c, t0d, t0e, t0f⟩ := tr0IRLeaf_sem I (h := 21) (by decide) (base := wBL 0) (bf := bfL 0)
    (ch := FDepLeaf.ch 0) (tb := tbL 0) (tS := tSL 0) (rs0.map fun r ↦ (r.α, r.β)) s0a g3 (by decide) (by decide)
    (Or.inl (by decide)) row0 hrow0a (cs := [c0]) (c := c0) rfl hc0_1 hc0_r
    (fun k hk => ⟨(n0_1 k hk).1, lt_of_le_of_lt (n0_1 k hk).2.1 (by norm_num), (n0_1 k hk).2.1.trans hsz0a⟩)
    (fun k hk => ⟨(fdepLeaf_ch_bounds 0 k (by decide) hk).1, (fdepLeaf_ch_bounds 0 k (by decide) hk).2.1⟩) n0_2
    (fun k hk k' hk' => Or.inl (le_trans (fdepLeaf_ch_bounds 0 k (by decide) hk).2.2.2.1 (n0_1 k' hk').2.2.1))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : tbL 0 + 2 * 6 ≤ 2 ^ 31) hsz0a) (le_trans (by decide : tSL 0 + 2 * 6 ≤ 2 ^ 31) hsz0a)
    n0_3 hch0a
  rw [hc0_w] at t0a
  have hLv0 : LvRun I 0 (LvLeaf FDepLeaf 0) sl1 21 (dL 0) (tbL 0) (tSL 0) 0 6 (ncL 0) 64 0
      (domE 21 (by norm_num)) rs0 (midLeaf0.word ((commits h).take (midLeaf0.i + 1))) (candC 15 Tc1 o0.hi) := by
    have hweq : midLeaf0.word ((commits h).take (midLeaf0.i + 1)) =
        Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 (commits h) := by
      have hi0 : midLeaf0.i = 0 := ladLeaf_i
      rw [hi0]
      funext u p
      show Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 ((commits h).take 1) u p =
        Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 (commits h) u p
      simp only [Lvm6.Leaf.Dep.wordE64, List.getElem?_take, show 0 < 1 by decide, ite_true]
    rw [hweq]
    have htr0 : semXIR I (LvLeaf FDepLeaf 0).tr sl1 =
        semXIR I (tr0IRLeaf 21 (wBL 0) (bfL 0) (FDepLeaf.ch 0) (tbL 0) (tSL 0)) s0a := by
      change semXIR I (tr0MLeaf 9 6 (colBL 1) (strL 1) (FDepLeaf.hi 0) (colBL 0) (strL 0) 21 (wBL 0)
        (bfL 0) (FDepLeaf.ch 0) (tbL 0) (tSL 0)) sl1 = _
      rw [tr0MLeaf, semXIR_seq, hs0a_eq]
    rw [← htr0] at t0a t0b t0c t0d t0f
    refine lvRun_post I 0 (LvLeaf FDepLeaf 0) sl1 s0a rfl (by decide)
      (Out := fun x => (∀ k ≤ 6, x < bfL 0 k ∨ bfL 0 k + bsz 21 0 6 k ≤ x) ∧
        (x < tbL 0 ∨ tbL 0 + 12 ≤ x) ∧ (x < tSL 0 ∨ tSL 0 + 12 ≤ x))
      g4 (fun u i' x hx => g1 u i' x (by unfold dL kapL at hx; omega))
      (fun _ _ h0 => absurd h0 (Nat.not_lt_zero _))
      t0a t0b t0c t0d (fun x hx ho => t0f x hx ho.1 ho.2.1 ho.2.2)
      (fun x hx1 hx2 => ⟨fun k hk => Or.inr (le_trans (n0_1 k hk).2.2.2.2 hx1),
        Or.inr (le_trans (by decide : tbL 0 + 12 ≤ colBL 0) hx1),
        Or.inr (le_trans (by decide : tSL 0 + 12 ≤ colBL 0) hx1)⟩) (by decide) (fun _ h0 => absurd h0 (Nat.not_lt_zero _))
      (fun k hk => lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (n0_1 k hk).2.1) (by norm_num))
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) n0_8 (by decide) (by decide) (by decide) (Nat.zero_le _)
      (fun hL => grpsOKLeaf (i := 0) (by decide) _ (by rw [show (semXIR I (LvLeaf FDepLeaf 0).tr sl1).M.size = sl1.M.size from size_sem ..]; exact hszL1) t0b hL)
      (by decide) (by decide)
  obtain ⟨U0, hU0, hA0, hW0, ⟨Tc0, hRc0, hCc0⟩, hI0, hO0, -⟩ := mid_step I 0 (LvLeaf FDepLeaf 0) sl1 midLeaf0 (.fin finLeaf)
    k0 (fun _ ↦ rfl) (by show 1 ≤ 2 ^ 15 - 1 + 6; norm_num) (w₀Leaf cl) cl.2 (commits h) hw0 rs0 o0 hG0 htf0
    U1 hU1 hA1' hW1' ⟨tbL 0, tSL 0, ncL 0, candC 15 Tc1 o0.hi, rep_startLeaf_0 hRc1 o0.hi, hLv0⟩
  -- `finLeafX` -> `colB6` -> `leafOutIR`
  generalize hsl0_eq : semXIR I (levelX 0 (LvLeaf FDepLeaf 0)) sl1 = sl0 at hCc0 hI0 hO0
  have hszL0 : 2 ^ 31 ≤ sl0.M.size := by rw [← hsl0_eq, size_sem]; exact hszL1
  have hsrc : ∀ m < 32, regs ≤ colBL 0 + strL 0 * (2 * m) ∧ colBL 0 + strL 0 * (2 * m) + strideLeaf < 2 ^ 64 ∧
      (colBL 0 + strL 0 * (2 * m) + strideLeaf ≤ colB6 ∨ colB6 + 32 * strideLeaf ≤ colBL 0 + strL 0 * (2 * m)) :=
    fun m hm => by simp only [regs, colBL, strL, htL, strideLeaf, colB6]; omega
  obtain ⟨fi1, -, fi3, fi4⟩ := finIRLeaf_sem I (fun m ↦ colBL 0 + strL 0 * (2 * m)) hsrc 32 le_rfl sl0 hI0
    ((by decide : colB6 + 32 * strideLeaf ≤ 2 ^ 31).trans hszL0)
  generalize hsfin_eq : semXIR I (finIRLeaf (fun m ↦ colBL 0 + strL 0 * (2 * m)) 32) sl0 = sfin at fi1 fi3 fi4
  obtain ⟨lo1, -, -⟩ := leafOutIR_sem I sfin fi3 (n := 2 ^ 17) (colB := colB6) (S := 2 ^ 18)
    (by simp [regs, colB6]) (by simp [colB6])
  have hdec : semXIR I decLeaf s₀ = semXIR I (leafOutIR (2 ^ 17) colB6 (2 ^ 18)) sfin := by
    rw [decLeaf, descLeaf, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
    have e1 : semXIR I frontIRLeaf s₀ = sf := hsf_eq
    have e2 : semXIR I fillIRLeaf sf = sfl := by rw [fillIRLeaf, hsfl_eq]
    rw [e1, e2, hsl1_eq, hsl0_eq, finLeafX, hsfin_eq]
  have hO_fin : sfin.o.toList = [] := by
    rw [show sfin.o = #[] from fi4.trans (hO0.trans (hO1.trans (f4.trans m2)))]
  rw [hdec, lo1, hO_fin, List.nil_append]
  have hd0 : midLeaf0.L.d = dL 0 := ladLeaf_d
  have hcol0 : (LvLeaf FDepLeaf 0).colB = colBL 0 := rfl
  have hstr0 : (LvLeaf FDepLeaf 0).str = strL 0 := rfl
  rw [hd0] at hRc0 hCc0
  rw [hcol0, hstr0] at hCc0
  have hcols : xs6 (2 ^ 17) (fun m r => rd sfin.M (colB6 + m * 2 ^ 18 + r)) = blocksOfAt 17 (decLeafS U0) := by
    rw [← xs6_colsOf 17 (decLeafS U0)]
    unfold xs6
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < 2 ^ 17 := List.mem_range.mp hi
    have hcell : ∀ s < 4, rd sfin.M (colB6 + s * 2 ^ 18 + (2 ^ 17 + i)) = colsOf 17 (decLeafS U0) s (2 ^ 17 + i) := by
      intro s hs4
      set xw := 2 ^ 17 + i + 2 ^ 18 * s
      set m := xw / 32768
      set r := xw % 32768
      have hm32 : m < 32 := by omega
      have hr32 : r < strideLeaf := Nat.mod_lt _ (by decide)
      have haddr : colB6 + s * 2 ^ 18 + (2 ^ 17 + i) = colB6 + m * strideLeaf + r := by
        simp only [strideLeaf]; omega
      rw [haddr, fi1 m hm32 r hr32]
      let u : Fin (0 + 6) → Bool := fun k ↦ m.testBit k
      have hu : bitsToNat u = m := bitsToNat_testBit (κ := 0 + 6) (by norm_num; omega)
      have e1 : (fun k : Fin (0 + 6) ↦ xw.testBit (15 + k)) = u := funext fun k ↦ by
        rw [show 15 + (k : ℕ) = k + 15 by omega, ← Nat.testBit_div_two_pow]
      have e2 : bitsToNat (fun k : Fin 15 ↦ xw.testBit k) = r := by
        have : (fun k : Fin 15 ↦ xw.testBit k) = fun k : Fin 15 ↦ r.testBit k := funext fun k ↦ by
          have : xw % 2 ^ 15 = r := rfl
          conv_rhs => rw [← this]
          rw [Nat.testBit_mod_two_pow, decide_eq_true k.isLt, Bool.true_and]
        rw [this]; exact bitsToNat_testBit (by simp [strideLeaf] at hr32; omega)
      have hc := hCc0 u 0 (by rw [hu]; omega) r (by simp [dL, kapL, strideLeaf] at hr32 ⊢; omega)
      dsimp only at hc
      rw [hu, Fin.val_zero, Nat.add_zero, coord0_E2] at hc
      have hlane : rd sl0.M (colBL 0 + strL 0 * (2 * m) + r) = (K.lane (decLeafS U0 xw)).toBitVec := by
        rw [decLeafS_of_rep hRc0, e1, e2]
        have hbf : wK (rd sl0.M (colBL 0 + strL 0 * (2 * m) + r)) = (Tc0 u r).re := hc
        rw [← hbf, wK, K.lane, BF64.toBitVec_ofBitVec]
      exact hlane
    refine congrArg digW ?_
    unfold blkW
    dsimp only
    rw [hcell 0 (by decide), hcell 1 (by decide), hcell 2 (by decide), hcell 3 (by decide)]
  have hA0' : 271553 - 6 ≤ (agree (domE 21 (by norm_num)) U0 (Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 (commits h))).card := by
    have hweq : midLeaf0.word ((commits h).take (midLeaf0.i + 1)) =
        Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 (commits h) := by
      have hi0 : midLeaf0.i = 0 := ladLeaf_i
      rw [hi0]
      funext u p
      show Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 ((commits h).take 1) u p =
        Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 (commits h) u p
      simp only [Lvm6.Leaf.Dep.wordE64, List.getElem?_take, show 0 < 1 by decide, ite_true]
    have hdom0 : midLeaf0.L.dom = domE 21 (by norm_num) := ladLeaf_dom
    rw [← hdom0, ← hweq]
    exact hA0
  have hU0' : DegLE (2 ^ 15 - 1 + 6) U0 := by
    have hd0 : midLeaf0.L.d = 2 ^ 15 - 1 + 6 := ladLeaf_d
    rwa [← hd0]
  rw [hcols, ← pick6_eq_decLeafS hp htie hU0' hA0' hW0]
  exact decodeWit_witWords _ (by simp [Wit.Fits, length_blocksOfAt])

end Lvm6.Leaf.X
