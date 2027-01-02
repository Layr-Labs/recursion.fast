import ExtractChild76Goal
namespace Packed674.ExtractChild76
open Lvm6.Inner4Ary.XDesc
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Phases
  Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel
  Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Out
  Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Q (decode6)
open Lvm6.BipBridge (notStateHit_of_notFullBad)
open scoped ENNReal
attribute [local irreducible] entryK storeM
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
open _root_.Trial.Ladder (initial lane)
private theorem chunk_sem (I : Array Word) (s : St) (hM : Inv s.M) {A D : ℕ}
    (hS : rd s.M xS = toWord A) (hD : rd s.M xD = toWord D) (h2 : rd s.M x2 = toWord 2)
    (h36 : rd s.M x36 = toWord 8) (hA : A < 2 ^ 64) (hAr : regs + 4 ≤ A + 1)
    (hDr : regs ≤ D) (hD2 : D + 16 < 2 ^ 64) (hDs : D + 16 ≤ s.M.size)
    (hdis : A < D ∨ D + 12 ≤ A + 1) :
    let s' := semXIR I chunk s
    Inv s'.M ∧ s'.M.size = s.M.size ∧ rd s'.M xS = toWord (A - 4) ∧ rd s'.M xD = toWord (D + 16) ∧
      rd s'.M x92 = rd s.M x92 ∧ rd s'.M x36 = toWord 8 ∧ rd s'.M x2 = toWord 2 ∧
      (∀ k < 4, rd s'.M (D + 2 * k) = rd s.M (A - k)) ∧
      ∀ x, regs ≤ x → (x < D ∨ D + 8 ≤ x ∨ (x - D) % 2 = 1) → rd s'.M x = rd s.M x := by
  intro s'
  simp only [s', chunk, semXIR_seq]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := expInnerK_sem I 4 (by decide) s hM hS hD h2 hA hAr hDr
    (by omega) (by omega) (by omega)
  generalize semXIR I (expInnerK 4) s = t1 at g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hstep : sLd (rd t1.M) [.op .add xD xD x36] (rd t1.M) ∧
      sRun (rd t1.M) [.op .add xD xD x36] (rd t1.M) xD = toWord (D + 16) := by
    have hD1 : rd t1.M 191 = toWord (D + 8) := g4
    have h36' : rd t1.M 195 = toWord 8 := g6.trans h36
    refine ⟨by simp [sLd, SOp.LdOk], ?_⟩
    simp only [↓reduceIte, sRun, SOp.step, Function.update_apply, xD, x36, hD1, h36', add_toWord]
  obtain ⟨d1, d2, d3, -⟩ := sIR_sem I (rd t1.M) [.op .add xD xD x36] t1 (rd t1.M) g1
    (by simp +decide [SOp.Ok, Trk, regs, xD, x36]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hstep.1
  have zd := size_sIR I [.op .add xD xD x36] t1
  have nD : ∀ r, Trk r → r ≠ xD → rd (semXIR I (sIR [.op .add xD xD x36]) t1).M r = rd t1.M r := fun r hr hne ↦ by
    rw [d1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
  refine ⟨d3, zd.trans g2, (nD _ (trkB (by decide) (by decide)) (by decide)).trans g3,
    (d1 _ (trkB (by decide) (by decide))).trans hstep.2,
    (nD _ (trkB (by decide) (by decide)) (by decide)).trans g5,
    ((nD _ (trkB (by decide) (by decide)) (by decide)).trans g6).trans h36,
    ((nD _ (trkB (by decide) (by decide)) (by decide)).trans g7).trans h2,
    fun k hk => by rw [d2 _ (by simp only [regs] at hDr ⊢; omega), g8 k hk],
    fun x hx hx' => by rw [d2 x hx, g9 x hx hx']⟩
def leaf : XIR :=
  .seq (expInnerK 32)
  (.seq chunk
  (.seq chunk
  (.seq chunk
  (.seq chunk
        (sIR [.op .add xS xS x92])))))
def leafIdx (s : ℕ) : Option ℕ :=
  if s < 32 then some s
  else if s < 64 then
    let q := (s - 32) / 8
    let r := (s - 32) % 8
    if r < 4 then some (32 + 4 * q + r) else none
  else none
private def skip : List SOp := [.cst x36 30, .op .add xD xD x36, .cst x36 8]
private def prefixIR : XIR := .seq (expInnerK 49) (sIR skip)
private theorem prefix_sem (I : Array Word) (s : St) (hM : Inv s.M) {A D : ℕ}
    (hS : rd s.M xS = toWord A) (hD : rd s.M xD = toWord D) (h2 : rd s.M x2 = toWord 2)
    (hA : A < 2 ^ 64) (hAr : regs + 49 ≤ A + 1)
    (hDr : regs ≤ D) (hD2 : D + 128 < 2 ^ 64) (hDs : D + 128 ≤ s.M.size)
    (hdis : A < D ∨ D + 147 ≤ A + 1) :
    let s' := semXIR I prefixIR s
    Inv s'.M ∧ s'.M.size = s.M.size ∧ rd s'.M xS = toWord (A - 49) ∧ rd s'.M xD = toWord (D + 128) ∧
      rd s'.M x92 = rd s.M x92 ∧ rd s'.M x36 = toWord 8 ∧ rd s'.M x2 = toWord 2 ∧
      (∀ k < 49, rd s'.M (D + 2 * k) = rd s.M (A - k)) ∧
      ∀ x, regs ≤ x → (x < D ∨ D + 98 ≤ x ∨ (x - D) % 2 = 1) → rd s'.M x = rd s.M x := by
  intro s'
  simp only [s', prefixIR, semXIR_seq]
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9⟩ := expInnerK_sem I 49 (by decide) s hM hS hD h2 hA hAr hDr
    (by omega) (by omega) (by omega)
  generalize semXIR I (expInnerK 49) s = t1 at g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hstep : sLd (rd t1.M) skip (rd t1.M) ∧
      sRun (rd t1.M) skip (rd t1.M) xD = toWord (D + 128) ∧
      sRun (rd t1.M) skip (rd t1.M) x36 = toWord 8 := by
    have hD1 : rd t1.M 191 = toWord (D + 98) := g4
    refine ⟨by simp [skip,sLd,SOp.LdOk], ?_, ?_⟩ <;>
      simp only [skip, ↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, xD, x36, hD1]
    change XOp.add.eval (toWord (D + 98)) (toWord 30) = _
    rw [add_toWord]
    rfl
  obtain ⟨d1,d2,d3,-⟩ := sIR_sem I (rd t1.M) skip t1 (rd t1.M) g1
    (by simp +decide [skip,SOp.Ok,Trk,regs,xD,x36]) (fun _ _ => rfl) (fun _ _ => rfl) hstep.1
  have nD : ∀ r, Trk r → r ≠ xD → r ≠ x36 → rd (semXIR I (sIR skip) t1).M r = rd t1.M r :=
    fun r hr hd hc => by rw [d1 r hr, sRun_frame _ _ _ _ (by simp [skip,SOp.dst]; omega)]
  refine ⟨d3, (size_sIR I skip t1).trans g2,
    (nD _ (trkB (by decide) (by decide)) (by decide) (by decide)).trans g3,
    (d1 _ (trkB (by decide) (by decide))).trans hstep.2.1,
    (nD _ (trkB (by decide) (by decide)) (by decide) (by decide)).trans g5,
    (d1 _ (trkB (by decide) (by decide))).trans hstep.2.2,
    ((nD _ (trkB (by decide) (by decide)) (by decide) (by decide)).trans g7).trans h2,
    fun k hk => by rw [d2 _ (by simp only [regs] at hDr ⊢; omega), g8 k hk],
    fun x hx hx' => by rw [d2 x hx, g9 x hx hx']⟩
private def rowIR := XIR.seq prefixIR leaf
def slot (m : Mem) (start k : ℕ) : Word :=
  if k < 49 then rd m (start + (96-k))
  else if k < 64 then 0
  else match leafIdx (k-64) with
    | some idx => rd m (start + (47-idx))
    | none => 0
def pre (h base buf : ℕ) : List SOp :=
  [.cst xS (toWord (base + 96)), .cst xD (toWord buf), .cst x2 (toWord 2),
   .cst x92 (toWord 194), .cst x36 (toWord 8), .cst xN1 (toWord (2 ^ h))]
def expandAt (h base buf : ℕ) : XIR :=
  .seq (zeroIR (256 * 2 ^ h) buf) (.seq (sIR (pre h base buf)) (.loopK xC1 xN1 (toWord (2 ^ h)) rowIR))
theorem expandAt_sem (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs + 1 ≤ base)
    (hb2 : base + 97 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 256 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 256 * 2 ^ h ≤ s.M.size) (hdis : base + 97 * 2 ^ h ≤ buf ∨ buf + 256 * 2 ^ h ≤ base) :
    let s' := semXIR I (expandAt h base buf) s
    Inv s'.M ∧ s'.o = s.o ∧
      (∀ p < 2 ^ h, ∀ k < 128,
        rd s'.M (buf + 2 * (128 * p + k)) =
          slot s.M (base + 97 * p) k ∧
        rd s'.M (buf + 2 * (128 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 256 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  have hs := hM.1; have hH : 2 ^ h < 2 ^ 64 := by omega
  simp only [regs] at hb hbuf hs
  have ho : s'.o = s.o := sem_o I _ s (by simp [expandAt, rowIR, prefixIR, leaf, chunk, hasOut, hasOut_sIR, hasOut_expInnerK, zeroIR, zeroBody])
  suffices H : Inv s'.M ∧
      (∀ p < 2 ^ h, ∀ k < 128,
        rd s'.M (buf + 2 * (128 * p + k)) =
          slot s.M (base + 97 * p) k ∧
        rd s'.M (buf + 2 * (128 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 256 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x from
    ⟨H.1, ho, H.2.1, H.2.2⟩
  simp only [s', expandAt, semXIR_seq]
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s hM (n := 256 * 2 ^ h) (dst := buf) (by omega)
    (by simp only [regs]; omega) hbuf2 hsz
  have z1 := size_sem I (zeroIR (256 * 2 ^ h) buf) s
  generalize semXIR I (zeroIR (256 * 2 ^ h) buf) s = s1 at c1 c2 c3 z1
  have hpre : sLd (rd s1.M) (pre h base buf) (rd s1.M) ∧
      sRun (rd s1.M) (pre h base buf) (rd s1.M) xS = toWord (base + 96) ∧
      sRun (rd s1.M) (pre h base buf) (rd s1.M) xD = toWord buf ∧
      sRun (rd s1.M) (pre h base buf) (rd s1.M) x2 = toWord 2 ∧
      sRun (rd s1.M) (pre h base buf) (rd s1.M) x92 = toWord 194 ∧
      sRun (rd s1.M) (pre h base buf) (rd s1.M) x36 = toWord 8 ∧
      sRun (rd s1.M) (pre h base buf) (rd s1.M) xN1 = toWord (2 ^ h) := by
    refine ⟨by simp [pre, sLd, SOp.LdOk], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [↓reduceIte, Nat.reduceEqDiff, pre, sRun, SOp.step, Function.update_apply, xS, xD, x2, x92, x36, xN1]
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s1.M) (pre h base buf) s1 (rd s1.M) c3
    (by simp +decide [pre, SOp.Ok, regs, xS, xD, x2, x92, x36, xN1]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hpre.1
  have z2 := size_sIR I (pre h base buf) s1
  have q1 := (a1 xS (trkB (by decide) (by decide))).trans hpre.2.1
  have q2 := (a1 xD (trkB (by decide) (by decide))).trans hpre.2.2.1
  have q3 := (a1 x2 (trkB (by decide) (by decide))).trans hpre.2.2.2.1
  have q4 := (a1 x92 (trkB (by decide) (by decide))).trans hpre.2.2.2.2.1
  have q5 := (a1 x36 (trkB (by decide) (by decide))).trans hpre.2.2.2.2.2.1
  have q6 := (a1 xN1 (trkB (by decide) (by decide))).trans hpre.2.2.2.2.2.2
  generalize semXIR I (sIR (pre h base buf)) s1 = s0 at a2 a3 z2 q1 q2 q3 q4 q5 q6
  have hS0 : ∀ x, regs ≤ x → (x < buf ∨ buf + 256 * 2 ^ h ≤ x) → rd s0.M x = rd s.M x := fun x hx hx' ↦ by
    rw [a2 x hx, c2 x hx hx']
  have hZ0 : ∀ j < 256 * 2 ^ h, rd s0.M (buf + j) = 0 := fun j hj ↦ by
    rw [a2 _ (by simp only [regs]; omega), c1 j hj]
  let Q : ℕ → St → Prop := fun p t ↦ Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (base + 97 * p + 96) ∧
    rd t.M xD = toWord (buf + 256 * p) ∧ rd t.M x2 = toWord 2 ∧ rd t.M x92 = toWord 194 ∧ rd t.M x36 = toWord 8 ∧
    (∀ p' < p, ∀ k < 128,
      rd t.M (buf + 256 * p' + 2 * k) =
        slot s.M (base + 97 * p') k ∧
      rd t.M (buf + 256 * p' + 2 * k + 1) = 0) ∧
    ∀ x, regs ≤ x → (x < buf ∨ buf + 256 * p ≤ x) → rd t.M x = rd s0.M x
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
  have hstep : ∀ p t, p < 2 ^ h → Q p t → Q (p + 1) (decS xC1 (semXIR I rowIR t)) := by
    rintro p t hp ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    have ht := i1.1; simp only [regs] at ht
    rw [rowIR, semXIR_seq, leaf, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
    have hp1 : 97 * p + 97 ≤ 97 * 2 ^ h := by omega
    have hp2 : 256 * p + 256 ≤ 256 * 2 ^ h := by omega
    obtain ⟨j1,j2,j3,j4,j5,j6,j7,j8,j9⟩ := prefix_sem I t i1
      (A := base + 97*p + 96) (D := buf + 256*p) i3 i4 i5
      (by omega) (by simp only [regs]; omega) (by simp only [regs]; omega)
      (by omega) (by omega) (by omega)
    generalize semXIR I prefixIR t = tj at j1 j2 j3 j4 j5 j6 j7 j8 j9
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := expInnerK_sem I 32 (by decide) tj j1
      (A := base + 97*p + 47) (D := buf + 256*p + 128)
      (j3.trans (congrArg toWord (by omega))) j4 j7 (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (expInnerK 32) tj = t1 at a1 a2 a3 a4 a5 a6 a7 a8 a9
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := chunk_sem I t1 a1
      (A := base + 97 * p + 15) (D := buf + 256 * p + 192) (a3.trans (congrArg toWord (by omega)))
      (a4.trans (congrArg toWord (by omega))) (a7.trans j7) (a6.trans j6) (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I chunk t1 = t2 at b1 b2 b3 b4 b5 b6 b7 b8 b9
    obtain ⟨c1', c2', c3', c4', c5', c6', c7', c8', c9'⟩ := chunk_sem I t2 b1
      (A := base + 97 * p + 11) (D := buf + 256 * p + 208) (b3.trans (congrArg toWord (by omega)))
      (b4.trans (congrArg toWord (by omega))) b7 b6 (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I chunk t2 = t3 at c1' c2' c3' c4' c5' c6' c7' c8' c9'
    obtain ⟨d1', d2', d3', d4', d5', d6', d7', d8', d9'⟩ := chunk_sem I t3 c1'
      (A := base + 97 * p + 7) (D := buf + 256 * p + 224) (c3'.trans (congrArg toWord (by omega)))
      (c4'.trans (congrArg toWord (by omega))) c7' c6' (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I chunk t3 = t4 at d1' d2' d3' d4' d5' d6' d7' d8' d9'
    obtain ⟨e1', e2', e3', e4', e5', e6', e7', e8', e9'⟩ := chunk_sem I t4 d1'
      (A := base + 97 * p + 3) (D := buf + 256 * p + 240) (d3'.trans (congrArg toWord (by omega)))
      (d4'.trans (congrArg toWord (by omega))) d7' d6' (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I chunk t4 = t5 at e1' e2' e3' e4' e5' e6' e7' e8' e9'
    have h92_5 : rd t5.M x92 = toWord 194 := (e5'.trans (d5'.trans (c5'.trans (b5.trans (a5.trans (j5.trans i6))))))
    have hstepS : sLd (rd t5.M) [.op .add xS xS x92] (rd t5.M) ∧
        sRun (rd t5.M) [.op .add xS xS x92] (rd t5.M) xS = toWord (base + 97 * (p + 1) + 96) := by
      have hS5 : rd t5.M 190 = toWord (base + 97 * p + 3 - 4) := e3'
      have h92' : rd t5.M 194 = toWord 194 := h92_5
      refine ⟨by simp [sLd, SOp.LdOk], ?_⟩
      simp only [↓reduceIte, sRun, SOp.step, Function.update_apply, xS, x92, hS5, h92', add_toWord]
      congr 1; omega
    obtain ⟨f1', f2', f3', -⟩ := sIR_sem I (rd t5.M) [.op .add xS xS x92] t5 (rd t5.M) e1'
      (by simp +decide [SOp.Ok, Trk, regs, xS, x92]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hstepS.1
    have zf := size_sIR I [.op .add xS xS x92] t5
    generalize semXIR I (sIR [.op .add xS xS x92]) t5 = t6 at f1' f2' f3' zf
    have hd : ∀ x, x ≠ xC1 → rd (decS xC1 t6).M x = rd t6.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    have nS : ∀ r, Trk r → r ≠ xS → rd t6.M r = rd t5.M r := fun r hr hne ↦ by
      rw [f1' r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
    have hT : ∀ x, regs ≤ x → rd (decS xC1 t6).M x = rd t5.M x := fun x hx ↦ by
      simp only [regs] at hx; rw [hd x (by simp only [xC1]; omega), f2' x (by simp only [regs]; omega)]
    have hfrS : ∀ x, regs ≤ x → (x < buf ∨ buf + 256 * 2 ^ h ≤ x) →
        rd t4.M x = rd s.M x ∧ rd t3.M x = rd s.M x ∧ rd t2.M x = rd s.M x ∧ rd t1.M x = rd s.M x ∧ rd t.M x = rd s.M x := fun x hx hxo => by
      have ht0 : rd t.M x = rd s.M x := (i9 x hx (by omega)).trans (hS0 x hx hxo)
      have ht1 : rd t1.M x = rd s.M x := (a9 x hx (by omega)).trans ((j9 x hx (by omega)).trans ht0)
      have ht2 : rd t2.M x = rd s.M x := (b9 x hx (by omega)).trans ht1
      have ht3 : rd t3.M x = rd s.M x := (c9' x hx (by omega)).trans ht2
      have ht4 : rd t4.M x = rd s.M x := (d9' x hx (by omega)).trans ht3
      exact ⟨ht4, ht3, ht2, ht1, ht0⟩
    refine ⟨inv_decS f3' (by decide), by rw [size_decS, zf, e2', d2', c2', b2, a2, j2, i2], ?_, ?_, ?_, ?_, ?_,
      fun p' hp' k hk ↦ ?_, fun x hx hx' ↦ ?_⟩
    · rw [hd _ (by decide), f1' _ (trkB (by decide) (by decide)), hstepS.2]
    · exact (hd _ (by decide)).trans ((nS _ (trkB (by decide) (by decide)) (by decide)).trans (e4'.trans (congrArg toWord (by omega))))
    · rw [hd _ (by decide), nS _ (trkB (by decide) (by decide)) (by decide), e7']
    · rw [hd _ (by decide), nS _ (trkB (by decide) (by decide)) (by decide), h92_5]
    · rw [hd _ (by decide), nS _ (trkB (by decide) (by decide)) (by decide), e6']
    · rw [hT _ (by simp only [regs]; omega), hT _ (by simp only [regs]; omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp' with hp' | hpeq
      · have hprev : ∀ y, y < buf + 256 * p → regs ≤ y → rd t5.M y = rd t.M y := fun y hy hrg =>
          (e9' y hrg (Or.inl (by omega))).trans <| (d9' y hrg (Or.inl (by omega))).trans <|
            (c9' y hrg (Or.inl (by omega))).trans <| (b9 y hrg (Or.inl (by omega))).trans <|
              (a9 y hrg (Or.inl (by omega))).trans (j9 y hrg (Or.inl (by omega)))
        rw [hprev _ (by omega) (by simp only [regs]; omega), hprev _ (by omega) (by simp only [regs]; omega)]
        exact i8 p' hp' k hk
      · rw [hpeq]
        constructor
        · unfold slot
          split_ifs with h98 h128
          · rw [e9' _ (by simp only [regs]; omega) (by omega),
              d9' _ (by simp only [regs]; omega) (by omega),
              c9' _ (by simp only [regs]; omega) (by omega),
              b9 _ (by simp only [regs]; omega) (by omega),
              a9 _ (by simp only [regs]; omega) (by omega),
              j8 k h98, show base + 97*p + 96 - k = base + 97*p + (96-k) by omega]
            exact (hfrS _ (by simp only [regs]; omega) (by omega)).2.2.2.2
          · rw [e9' _ (by simp only [regs]; omega) (by omega),
              d9' _ (by simp only [regs]; omega) (by omega),
              c9' _ (by simp only [regs]; omega) (by omega),
              b9 _ (by simp only [regs]; omega) (by omega),
              a9 _ (by simp only [regs]; omega) (by omega),
              j9 _ (by simp only [regs]; omega) (by omega),
              i9 _ (by simp only [regs]; omega) (Or.inr (by omega)),
              show buf + 256*p + 2*k = buf + (256*p + 2*k) by omega, hZ0 _ (by omega)]
          · let m := k - 64
            have hm : m < 64 := by omega
            rw [show buf + 256*p + 2*k = buf + 256*p + 128 + 2*m by omega]
            by_cases hk64 : m < 32
            · simp only [show k - 64 = m from rfl, leafIdx, hk64, ↓reduceIte]
              rw [e9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                d9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                c9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                b9 _ (by simp only [regs]; omega) (Or.inl (by omega)),
                a8 m hk64, show base + 97 * p + 47 - m = base + 97 * p + (47 - m) by omega]
              rw [j9 _ (by simp only [regs]; omega) (by omega)]
              exact (hfrS _ (by simp only [regs]; omega) (by omega)).2.2.2.2
            · have hk128 : m < 64 := hm
              simp only [show k - 64 = m from rfl, leafIdx, hk64, hk128, ↓reduceIte]
              set q := (m - 32) / 8
              set r := (m - 32) % 8
              have hq4 : q < 4 := by omega
              by_cases hr8 : r < 4
              · simp only [hr8, ↓reduceIte]
                have hkEq : m = 32 + 8 * q + r := by omega
                rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with hq | hq | hq | hq <;> rw [hq] at hkEq ⊢
                · rw [e9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                    d9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                    c9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                    show buf + 256 * p + 128 + 2 * m = (buf + 256 * p + 192) + 2 * r by omega,
                    b8 r hr8, show base + 97 * p + 15 - r = base + 97 * p + (47 - (32 + 4 * 0 + r)) by omega]
                  exact (hfrS _ (by simp only [regs]; omega) (by omega)).2.2.2.1
                · rw [e9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                    d9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                    show buf + 256 * p + 128 + 2 * m = (buf + 256 * p + 208) + 2 * r by omega,
                    c8' r hr8, show base + 97 * p + 11 - r = base + 97 * p + (47 - (32 + 4 * 1 + r)) by omega]
                  exact (hfrS _ (by simp only [regs]; omega) (by omega)).2.2.1
                · rw [e9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                    show buf + 256 * p + 128 + 2 * m = (buf + 256 * p + 224) + 2 * r by omega,
                    d8' r hr8, show base + 97 * p + 7 - r = base + 97 * p + (47 - (32 + 4 * 2 + r)) by omega]
                  exact (hfrS _ (by simp only [regs]; omega) (by omega)).2.1
                · rw [show buf + 256 * p + 128 + 2 * m = (buf + 256 * p + 240) + 2 * r by omega,
                    e8' r hr8, show base + 97 * p + 3 - r = base + 97 * p + (47 - (32 + 4 * 3 + r)) by omega]
                  exact (hfrS _ (by simp only [regs]; omega) (by omega)).1
              · simp only [hr8, ↓reduceIte]
                have hkEq : m = 32 + 8 * q + r := by omega
                rw [e9' _ (by simp only [regs]; omega) (by omega),
                  d9' _ (by simp only [regs]; omega) (by omega),
                  c9' _ (by simp only [regs]; omega) (by omega),
                  b9 _ (by simp only [regs]; omega) (by omega),
                  a9 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                  j9 _ (by simp only [regs]; omega) (by omega),
                  i9 _ (by simp only [regs]; omega) (Or.inr (by omega)),
                  show buf + 256 * p + 128 + 2 * m = buf + (256 * p + 128 + 2 * m) by omega, hZ0 _ (by omega)]
        · rw [e9' _ (by simp only [regs]; omega) (by omega),
            d9' _ (by simp only [regs]; omega) (by omega),
            c9' _ (by simp only [regs]; omega) (by omega),
            b9 _ (by simp only [regs]; omega) (by omega),
            a9 _ (by simp only [regs]; omega) (by omega),
            j9 _ (by simp only [regs]; omega) (by omega),
            i9 _ (by simp only [regs]; omega) (Or.inr (by omega)),
            show buf + 256 * p + 2 * k + 1 = buf + (256 * p + 2 * k + 1) by omega, hZ0 _ (by omega)]
    · rw [hT x hx, e9' x hx (by omega), d9' x hx (by omega), c9' x hx (by omega),
        b9 x hx (by omega), a9 x hx (by omega), j9 x hx (by omega), i9 x hx (by omega)]
  obtain ⟨f1, -, -, -, -, -, -, f8, f9⟩ := loopK_run I rowIR Q s0 a3 (c := xC1) (n := xN1) (K := 2 ^ h)
    (by decide) (by decide) (by decide) q6 hH h0 hstep
  refine ⟨f1, fun p hp k hk ↦ ?_, fun x hx hx' ↦ (f9 x hx hx').trans (hS0 x hx hx')⟩
  rw [show buf + 2 * (128 * p + k) = buf + 256 * p + 2 * k by ring]
  exact f8 p hp k hk
private theorem row_eq (I : Array Word) : semXIR I expandRow = semXIR I rowIR := by
  funext s
  simp only [expandRow, rowIR, prefixIR, skip, leaf, semXIR_seq]
private theorem expand_eq (I : Array Word) (s : St) :
    semXIR I expand s = semXIR I (expandAt 22 rows (buffer 0)) s := by
  unfold expand expandAt pre
  simp only [semXIR_seq]
  conv_lhs => rw [semXIR, row_eq]
  conv_rhs => rw [semXIR]
  rfl
private theorem slot_read (M : Mem) (start : ℕ) (r : List K)
    (read : ∀ t < 97, rdK M (start + t) = r.getD t 0) (k : ℕ) :
    (⟨wK (slot M start k), 0⟩ : E2) = lane r k := by
  have good : ∀ i < 97, (⟨wK (rd M (start + i)), 0⟩ : E2) = algebraMap K E2 (r.getD i 0) :=
    fun i hi => by rw [← read _ hi]; rfl
  unfold slot lane lane4KContig
  by_cases hk : k < 49
  · simp only [hk, show k < 97 by omega, ↓reduceIte]
    exact good _ (by omega)
  by_cases h : k < 64
  · simp only [h,hk,↓reduceIte]; rfl
  simp only [h,hk,↓reduceIte,leafIdx]
  by_cases h' : k < 96
  · simp only [h', show k - 64 < 32 by omega, show k - 64 < 48 by omega, ↓reduceIte]
    exact good _ (by omega)
  simp only [h',show ¬ k - 64 < 32 by omega, ↓reduceIte]
  by_cases h'' : k < 128
  · simp only [h'', show k - 64 < 64 by omega, ↓reduceIte, decide_true, Bool.true_and,
      decide_eq_true_eq, show k - 64 - 32 = k - 96 by omega, show (k - 96) % 8 = k % 8 by omega]
    by_cases hr : k % 8 < 4
    · simp only [hr,show (k - 96) / 8 * 4 + k % 8 < 16 by omega, ↓reduceIte]
      rw [show 47 - (32 + 4 * ((k - 96) / 8) + k % 8) = 15 - ((k - 96) / 8 * 4 + k % 8) by omega]
      exact good _ (by omega)
    · simp only [hr, ↓reduceIte]; rfl
  · simp only [h'', show ¬ k - 64 < 64 by omega, ↓reduceIte, decide_false, Bool.false_and,
      Bool.false_eq_true]
    rfl
theorem expand_sem (I : Array Word) (s : St) (hM : Inv s.M) (hsz : 2^36 ≤ s.M.size)
    (w : LeanVM.Protocol.Compile.Word)
    (read : ∀ p < 2^22, ∀ k < 97, rdK s.M (rows + 97*p + k) = (w p).getD k 0)
    (c1 : ℕ × ℕ × LeanVM.Protocol.Compile.Word) :
    let t := semXIR I expand s
    Inv t.M ∧ t.o = s.o ∧ t.M.size = s.M.size ∧
    HoldsW t.M (buffer 0) 22 (0+7) (initial.word ([(22,97,w),c1].take 1)) ∧
    ∀ x, regs ≤ x → (x < buffer 0 ∨ buffer 0 + 256 * 2^22 ≤ x) → rd t.M x = rd s.M x := by
  rw [expand_eq]
  obtain ⟨inv,out,values,frame⟩ := expandAt_sem I s hM (h := 22) (base := rows) (buf := buffer 0)
    (by decide) (by decide) (by decide) (by decide) (le_trans (by decide) hsz) (Or.inl (by decide))
  refine ⟨inv,out,size_sem ..,?_,frame⟩
  intro p v
  obtain ⟨a,b⟩ := values p p.2 (bitsToNat v) (bitsToNat_lt v)
  show Lvm6.X.rdE2 _ (buffer 0 + 2 * (↑p * 2^7 + bitsToNat v)) =
    word4K lane 0 (0+7) 22 ([(22,97,w),c1].take 1) v p
  simp only [word4K, List.take_succ_cons, List.take_zero, List.getElem?_cons_zero,
    Nat.mod_eq_of_lt p.2]
  rw [show buffer 0 + 2 * (↑p * 2^7 + bitsToNat v) =
    buffer 0 + 2 * (128 * ↑p + bitsToNat v) by ring, Lvm6.X.rdE2,rdK,rdK,a,b]
  exact slot_read _ _ _ (read p p.2) (bitsToNat v)
end Packed674.ExtractChild76
