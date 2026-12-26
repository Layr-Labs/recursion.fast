import Lvm6Inner4XFront

namespace Packed674.Unified.Machine
open Lvm6.Inner4Ary.XFront
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000


open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir Lvm6.Inner4Ary
  Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.XSpec
open LeanVM.Parameters LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile hiding Proof Bytes Word

attribute [local irreducible] entryK storeM


open private Lvm6.Inner4Ary.XFront.cr4_cap_sem from Lvm6Inner4XFront
open private Lvm6.Inner4Ary.XFront.cr4_leaf_sem from Lvm6Inner4XFront
open private Lvm6.Inner4Ary.XFront.cr4_nodeLoop from Lvm6Inner4XFront
open private Lvm6.Inner4Ary.XFront.word4Of_eq_wK from Lvm6Inner4XFront

theorem read_aligned {bX pL capW wB co ht lb : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hht : ht = 22 ∨ ht = 20) (hlb : lb % 8 = 0 ∧ lb / 8 < 2 ^ 60)
    (hwB : regs ≤ wB) (hwBEnd : wB + (lb / 8) * 2 ^ ht ≤ bX)
    (hco8 : co % 8 = 0) (hcoEnd : co + 2048 ≤ π.size) (hcapW : capW = 5 + co / 8)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length ≤ s.M.size)
    (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) :
    let s' := semXIR (crTape c π L) (read4IR bX pL capW wB ht lb) s
    (∀ p < 2 ^ ht, ∀ t < lb / 8,
      rdK s'.M (wB + (lb / 8) * p + t) = (word4Of L (π.extract co (co + 2048)) ht lb p).getD t 0) ∧
    Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
    ∀ y, regs ≤ y → (y < wB ∨ wB + (lb / 8) * 2 ^ ht ≤ y) → rd s'.M y = rd s.M y := by
  set I := crTape c π L
  set rem := (ht - 6) / 2
  set occ := lb / 8
  have hlb8 : lb = 8 * occ := by unfold occ; omega
  have hrem2 : 2 * rem < 64 := by rcases hht with rfl | rfl <;> decide
  have hoccLt : occ < 2 ^ 60 := hlb.2
  have hcapLt : capW + 4 * 64 < 2 ^ 64 := by
    have := hD.hs; omega
  -- Prove one position `cr4Pos`
  have hpos1 : ∀ (p : ℕ) (sp : St), p < 2 ^ ht → Inv sp.M → bX + L.length ≤ sp.M.size →
      (∀ a < L.length, rd sp.M (bX + a) = Xi a) →
      rd sp.M crP = toWord p → rd sp.M crWA = toWord (wB + occ * p) →
      let sp' := semXIR I (cr4Pos bX pL capW rem lb occ) sp
      (∀ t < occ, rdK sp'.M (wB + occ * p + t) = (word4Of L (π.extract co (co + 2048)) ht lb p).getD t 0) ∧
      Inv sp'.M ∧ sp'.o = sp.o ∧ sp'.M.size = sp.M.size ∧
      rd sp'.M crP = toWord (p + 1) ∧ rd sp'.M crWA = toWord (wB + occ * (p + 1)) ∧
      ∀ y, regs ≤ y → (y < wB + occ * p ∨ wB + occ * (p + 1) ≤ y) → rd sp'.M y = rd sp.M y := by
    intro p sp hp hMp hszp hXsp hPp hWAp
    have hpLt : p < 2 ^ 62 := by rcases hht with rfl | rfl <;> omega
    have hremLt : rem < 2 ^ 64 := by omega
    have hpow : 2 ^ (2 * rem) = 4 ^ rem := by rw [pow_mul]; rfl
    -- Step 1: cap root load
    dsimp only
    simp only [cr4Pos, semXIR_seq]
    have hwfCap : WF (.blk (cr4CapPs capW rem)) := by
      simp +decide only [cr4CapPs, WF, Prim.dst, crK, crB, crTA, List.mem_cons, List.mem_nil_iff,
        forall_eq_or_imp, forall_eq, or_false, and_true]
    have hCapA : rd (semXIR I (.blk (cr4CapPs capW rem)) sp).M crTA = toWord (capW + 4 * (p / 4 ^ rem)) := by
      have hsp := hMp.1; simp only [regs] at hsp
      simp only [cr4CapPs, semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, crK, crB, crTA]; omega)) only [rd_set_self, rd_set_ne]
      have hidx64 : p / 4 ^ rem < 64 := by rcases hht with rfl | rfl <;> (simp only [rem] at *; omega)
      rw [hPp, shr_toWord (by omega) hrem2, hpow,
        show (2 : Word) = toWord 2 from rfl, shl_toWord (by decide) (by omega), add_toWord]
      congr 1; omega
    have hfr1 : ∀ y, regs ≤ y → rd (semXIR I (.blk (cr4CapPs capW rem)) sp).M y = rd sp.M y :=
      hframe I _ sp (by simp +decide [cr4CapPs, Lo, Prim.dst, regs, crK, crB, crTA])
    have hP1 : rd (semXIR I (.blk (cr4CapPs capW rem)) sp).M crP = toWord p :=
      (frame I _ sp hwfCap hMp crP (by decide) (by simp +decide [cr4CapPs, Writes, Prim.dst, crK, crB, crTA, crP])).trans hPp
    have hWA1 : rd (semXIR I (.blk (cr4CapPs capW rem)) sp).M crWA = toWord (wB + occ * p) :=
      (frame I _ sp hwfCap hMp crWA (by decide) (by simp +decide [cr4CapPs, Writes, Prim.dst, crK, crB, crTA, crWA])).trans hWAp
    have hM1 := inv_sem I hwfCap hMp
    have hO1 : (semXIR I (.blk (cr4CapPs capW rem)) sp).o = sp.o := sem_o I _ sp (by simp [hasOut])
    have hS1 : (semXIR I (.blk (cr4CapPs capW rem)) sp).M.size = sp.M.size := size_sem ..
    generalize semXIR I (.blk (cr4CapPs capW rem)) sp = s1 at hCapA hfr1 hP1 hWA1 hM1 hO1 hS1 ⊢
    have hidx64 : p / 4 ^ rem < 64 := by rcases hht with rfl | rfl <;> (simp only [rem] at *; omega)
    have hQ2 := cr_ld4_sem I s1 hM1 (a := capW + 4 * (p / 4 ^ rem)) (by omega) hCapA
    rw [Lvm6.Inner4Ary.XFront.cr4_cap_sem hD hco8 hcoEnd hcapW hht hp] at hQ2
    have hM2 := inv_sem I cr_wf_ld4 hM1
    have hO2 : (semXIR I crLd4 s1).o = s1.o := sem_o I crLd4 s1 (by simp [crLd4, hasOut])
    have hS2 : (semXIR I crLd4 s1).M.size = s1.M.size := size_sem ..
    have hfr2 : ∀ y, regs ≤ y → rd (semXIR I crLd4 s1).M y = rd sp.M y := fun y hy =>
      (hframe I crLd4 s1 cr_lo_ld4 y hy).trans (hfr1 y hy)
    have hP2 : rd (semXIR I crLd4 s1).M crP = toWord p :=
      (frame I crLd4 s1 cr_wf_ld4 hM1 crP (by decide)
        (by simp +decide [crLd4, Writes, rQ0, rQ1, rQ2, rQ3, crTA, crP])).trans hP1
    have hWA2 : rd (semXIR I crLd4 s1).M crWA = toWord (wB + occ * p) :=
      (frame I crLd4 s1 cr_wf_ld4 hM1 crWA (by decide)
        (by simp +decide [crLd4, Writes, rQ0, rQ1, rQ2, rQ3, crTA, crWA])).trans hWA1
    generalize semXIR I crLd4 s1 = s2 at hQ2 hM2 hO2 hS2 hfr2 hP2 hWA2 ⊢
    -- Step 2: init crOk = 1, crNH = rem
    have hwfInit : WF (.blk [.const crOk 1, .const crNH (toWord rem)]) := by
      simp +decide [WF, Prim.dst, crOk, crNH]
    have hM3 := inv_sem I hwfInit hM2
    have hO3 : (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).o = s2.o := rfl
    have hS3 : (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M.size = s2.M.size := size_sem ..
    have hfr3 : ∀ y, regs ≤ y → rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M y = rd sp.M y := fun y hy =>
      (hframe I _ s2 (by simp +decide [Lo, Prim.dst, regs, crOk, crNH]) y hy).trans (hfr2 y hy)
    have hOk3 : rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M crOk = 1 := by
      have hs2 : 256 ≤ s2.M.size := hM2.1
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_self (by simp only [crOk]; omega)]
    have hNH3 : rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M crNH = toWord rem := by
      have hs2 : 256 ≤ s2.M.size := hM2.1
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      exact rd_set_self (by simp only [size_set, crNH]; omega)
    have hQ3 : [rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M rQ0,
        rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M rQ1,
        rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M rQ2,
        rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M rQ3] =
        packBytes (Lvm.FS.win (π.extract co (co + 2048)) (32 * (p / 4 ^ rem))).toList := by
      have f : ∀ r, r = rQ0 ∨ r = rQ1 ∨ r = rQ2 ∨ r = rQ3 →
          rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M r = rd s2.M r := fun r hr =>
        frame I _ s2 hwfInit hM2 r (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl <;> simp +decide [Writes, Prim.dst, crOk, crNH, rQ0, rQ1, rQ2, rQ3])
      rw [f _ (.inl rfl), f _ (.inr (.inl rfl)), f _ (.inr (.inr (.inl rfl))), f _ (.inr (.inr (.inr rfl)))]
      exact hQ2
    have hP3 : rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M crP = toWord p :=
      (frame I _ s2 hwfInit hM2 crP (by decide) (by simp +decide [Writes, Prim.dst, crOk, crNH, crP])).trans hP2
    have hWA3 : rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M crWA = toWord (wB + occ * p) :=
      (frame I _ s2 hwfInit hM2 crWA (by decide) (by simp +decide [Writes, Prim.dst, crOk, crNH, crWA])).trans hWA2
    generalize semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2 = s3 at hM3 hO3 hS3 hfr3 hOk3 hNH3 hQ3 hP3 hWA3 ⊢
    -- Step 3: 4-ary walk loop (`Lvm6.Inner4Ary.XFront.cr4_nodeLoop`)
    have hHc3e_raw : rd (entryK crHc crNH (toWord rem) s3.M) crHc = toWord rem :=
      entryK_count hM3 (by decide) (by decide) (by decide) hNH3
    have hEnt : semXIR I (.loopK crHc crNH (toWord rem) (cr4Node bX pL)) s3 =
        iterL (semXIR I (cr4Node bX pL)) crHc rem ⟨entryK crHc crNH (toWord rem) s3.M, s3.o⟩ := by
      simp only [semXIR, hHc3e_raw, toNat_toWord hremLt]
    rw [hEnt]
    have hM3e : Inv (⟨entryK crHc crNH (toWord rem) s3.M, s3.o⟩ : St).M := inv_entryK hM3 (by decide)
    have hO3e : (⟨entryK crHc crNH (toWord rem) s3.M, s3.o⟩ : St).o = s3.o := rfl
    have hS3e : (⟨entryK crHc crNH (toWord rem) s3.M, s3.o⟩ : St).M.size = s3.M.size := size_entryK ..
    have hE0 : ∀ r, r ≠ crHc → r ≠ cTmp → rd (⟨entryK crHc crNH (toWord rem) s3.M, s3.o⟩ : St).M r = rd s3.M r := fun r h1 h2 =>
      entryK_frame _ (Ne.symm h1) (Ne.symm h2)
    have hHc3e : rd (⟨entryK crHc crNH (toWord rem) s3.M, s3.o⟩ : St).M crHc = toWord rem := hHc3e_raw
    generalize (⟨entryK crHc crNH (toWord rem) s3.M, s3.o⟩ : St) = s3e at hM3e hO3e hS3e hE0 hHc3e ⊢
    set v0 := walkDown4S L rem (Lvm.FS.win (π.extract co (co + 2048)) (32 * (p / 4 ^ rem))) (p % 4 ^ rem)
    obtain ⟨nV, nM, nO, nS, nP, nWA, nH⟩ := Lvm6.Inner4Ary.XFront.cr4_nodeLoop hbX hbX2 hpL hD hX hpLt rem s3e
      (some (Lvm.FS.win (π.extract co (co + 2048)) (32 * (p / 4 ^ rem)))) hrem2 hM3e
      (fun a ha => by rw [hE0 _ (by simp only [crHc, regs] at hbX ⊢; omega) (by simp only [cTmp, regs] at hbX ⊢; omega),
        hfr3 _ (by omega), hXsp a ha])
      (by rw [hE0 _ (by decide) (by decide), hP3]) hHc3e
      ⟨by rw [hE0 _ (by decide) (by decide), hOk3], by
        rw [hE0 _ (by decide) (by decide), hE0 _ (by decide) (by decide),
            hE0 _ (by decide) (by decide), hE0 _ (by decide) (by decide)]; exact hQ3⟩
    generalize iterL (semXIR I (cr4Node bX pL)) crHc rem s3e = s4 at nV nM nO nS nP nWA nH ⊢
    have hfr4 : ∀ y, regs ≤ y → rd s4.M y = rd sp.M y := fun y hy => by
      rw [nH y hy, hE0 y (by simp only [crHc, regs] at hy ⊢; omega) (by simp only [cTmp, regs] at hy ⊢; omega), hfr3 y hy]
    -- Step 4: leaf lookup (`Lvm6.Inner4Ary.XFront.cr4_leaf_sem`)
    obtain ⟨lM, lO, lS, lP, lWA, lH, lRes⟩ := Lvm6.Inner4Ary.XFront.cr4_leaf_sem (lb := lb) hbX hbX2 hpL (by omega) hD hX s4 nM
      (fun a ha => by rw [hfr4 _ (by omega), hXsp a ha]) v0 nV
    generalize semXIR I (cr4Leaf bX pL lb) s4 = s5 at lM lO lS lP lWA lH lRes ⊢
    have hfr5 : ∀ y, regs ≤ y → rd s5.M y = rd sp.M y := fun y hy => (lH y hy).trans (hfr4 y hy)
    have hsz5 : bX + L.length ≤ s5.M.size := by
      rw [lS, nS, hS3e, hS3, hS2, hS1]; exact hszp
    have hWA5 : rd s5.M crWA = toWord (wB + occ * p) := lWA.trans (nWA.trans ((hE0 _ (by decide) (by decide)).trans hWA3))
    have hP5 : rd s5.M crP = toWord p := lP.trans nP
    -- Step 5: copy `occ` words (`cr_copyLoop`)
    have hcp : ∀ (ql : ℕ) (xW : Word), ql < 2 ^ 64 → rd s5.M crQe = toWord ql → rd s5.M crX = xW →
        let s6 := semXIR I (cr4Copy occ) s5
        (∀ t < occ, rd s6.M (wB + occ * p + t) = crCpW I xW ql t) ∧
        Inv s6.M ∧ s6.o = s5.o ∧ s6.M.size = s5.M.size ∧
        rd s6.M crP = toWord p ∧ rd s6.M crWA = toWord (wB + occ * (p + 1)) ∧
        ∀ y, regs ≤ y → (y < wB + occ * p ∨ wB + occ * (p + 1) ≤ y) → rd s6.M y = rd sp.M y := by
      intro ql xW hql hQe5 hX5
      rw [cr4Copy, semXIR_seq]
      have hwfP : WF (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)]) := by
        simp +decide [WF, Prim.dst, crTA, cr8, crNw]
      set s5a := semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)]) s5
      have hM5a := inv_sem I hwfP lM
      have h15 : rd s5.M cOne = 1 := lM.2 0 (by decide)
      have hs5 := lM.1; simp only [regs] at hs5
      have hTA5a : rd s5a.M crTA = xW + toWord (1 + 0) := by
        simp only [s5a, semXIR, runPrims, List.foldl, Prim.run]
        simp (disch := first | decide | (simp only [size_set, crTA, cr8, crNw]; omega)) only [rd_set_self, rd_set_ne]
        rw [hX5, h15]; rfl
      have h85a : rd s5a.M cr8 = toWord (8 * 0) := by
        simp only [s5a, semXIR, runPrims, List.foldl, Prim.run]
        simp (disch := first | decide | (simp only [size_set, crTA, cr8, crNw]; omega)) only [rd_set_self, rd_set_ne]
        rfl
      have hNw5a : rd s5a.M crNw = toWord occ := by
        simp only [s5a, semXIR, runPrims, List.foldl, Prim.run]
        exact rd_set_self (by simp only [size_set, crNw]; omega)
      have f5a : ∀ r, r = crWA ∨ r = crQe ∨ r = crP → rd s5a.M r = rd s5.M r := fun r hr =>
        frame I _ s5 hwfP lM r (by rcases hr with rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl <;> simp +decide [Writes, Prim.dst, crTA, cr8, crNw, crWA, crQe, crP])
      have hfr5a : ∀ y, regs ≤ y → rd s5a.M y = rd sp.M y := fun y hy =>
        (hframe I _ s5 (by simp +decide [Lo, Prim.dst, regs, crTA, cr8, crNw]) y hy).trans (hfr5 y hy)
      have hCw5e : rd (entryK crCw crNw (toWord occ) s5a.M) crCw = toWord occ :=
        entryK_count hM5a (by decide) (by decide) (by decide) hNw5a
      simp only [semXIR, hCw5e, toNat_toWord (by omega : occ < 2 ^ 64)]
      set s5e : St := ⟨entryK crCw crNw (toWord occ) s5a.M, s5a.o⟩
      have hE5 : ∀ r, r ≠ crCw → r ≠ cTmp → rd s5e.M r = rd s5a.M r := fun r h1 h2 =>
        entryK_frame _ (Ne.symm h1) (Ne.symm h2)
      have hEndP : wB + occ * p + occ ≤ wB + occ * 2 ^ ht := by
        have : occ * p + occ = occ * (p + 1) := by ring
        have : p + 1 ≤ 2 ^ ht := by omega
        have := Nat.mul_le_mul_left occ this; omega
      obtain ⟨c1, c2, c3, c4, c5⟩ := cr_copyLoop I (x := xW) (ql := ql) (a := wB + occ * p) (nw := occ)
        hql (by omega) (by omega) hoccLt occ 0 s5e (by omega) (inv_entryK hM5a (by decide))
        (by rw [show s5e.M.size = s5a.M.size from size_entryK .., size_sem]; omega)
        (by rw [hE5 _ (by decide) (by decide), f5a _ (.inl rfl), hWA5, Nat.add_zero])
        (by rw [hE5 _ (by decide) (by decide), hTA5a])
        (by rw [hE5 _ (by decide) (by decide), h85a])
        (by rw [hE5 _ (by decide) (by decide), f5a _ (.inr (.inl rfl)), hQe5])
      have hO6 : (iterL (semXIR I crCopyBody) crCw occ s5e).o = s5.o := by
        have h : ∀ m (t : St), (iterL (semXIR I crCopyBody) crCw m t).o = t.o := fun m => by
          induction m with
          | zero => intro t; rfl
          | succ m ih =>
            intro t; simp only [iterL]; rw [ih]; exact sem_o I crCopyBody t (by simp [crCopyBody, hasOut])
        exact h occ s5e
      have hS6 : (iterL (semXIR I crCopyBody) crCw occ s5e).M.size = s5.M.size := by
        have h : ∀ m (t : St), (iterL (semXIR I crCopyBody) crCw m t).M.size = t.M.size := fun m => by
          induction m with
          | zero => intro t; rfl
          | succ m ih => intro t; simp only [iterL]; rw [ih, size_decS, size_sem]
        rw [h occ s5e, show s5e.M.size = s5a.M.size from size_entryK .., size_sem]
      refine ⟨fun t ht => c1 t (Nat.zero_le _) (by omega), c3, hO6, hS6,
        c5.trans ((hE5 _ (by decide) (by decide)).trans ((f5a _ (.inr (.inr rfl))).trans hP5)),
        by rw [c4, Nat.zero_add, show wB + occ * p + occ = wB + occ * (p + 1) by ring],
        fun y hy hyo => ?_⟩
      rw [c2 y hy (by rw [Nat.add_zero]; rcases hyo with h | h; exact Or.inl h; exact Or.inr (by rw [Nat.mul_add, Nat.mul_one] at h; omega)),
        hE5 y (by simp only [crCw, regs] at hy ⊢; omega) (by simp only [cTmp, regs] at hy ⊢; omega), hfr5a y hy]
    -- Combine copy + `p += 1`!
    have hfinish : (∀ t < occ, rdK (semXIR I (cr4Copy occ) s5).M (wB + occ * p + t) =
          (word4Of L (π.extract co (co + 2048)) ht lb p).getD t 0) ∧
        Inv (semXIR I (cr4Copy occ) s5).M ∧ (semXIR I (cr4Copy occ) s5).o = s5.o ∧
        (semXIR I (cr4Copy occ) s5).M.size = s5.M.size ∧
        rd (semXIR I (cr4Copy occ) s5).M crP = toWord p ∧
        rd (semXIR I (cr4Copy occ) s5).M crWA = toWord (wB + occ * (p + 1)) ∧
        ∀ y, regs ≤ y → (y < wB + occ * p ∨ wB + occ * (p + 1) ≤ y) →
          rd (semXIR I (cr4Copy occ) s5).M y = rd sp.M y := by
      have hwEq : ∀ t < occ, (word4Of L (π.extract co (co + 2048)) ht lb p).getD t 0 =
          match v0.bind (findA4 L) with
          | some q => if q.size = lb then wK ((packBytes q.data.toList).getD t 0) else 0
          | none => 0 := fun t ht => Lvm6.Inner4Ary.XFront.word4Of_eq_wK hp hlb8 ht v0 rfl
      cases hvb : v0.bind (findA4 L) with
      | none =>
        rw [hvb] at lRes
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcp 0 (rd s5.M crX) (by decide) lRes rfl
        refine ⟨fun t ht => ?_, c2, c3, c4, c5, c6, c7⟩
        rw [hwEq t ht, hvb, rdK, c1 t ht, crCpW_zero]; rfl
      | some q =>
        rw [hvb] at lRes; dsimp only at lRes
        by_cases hq : q.size = lb
        · rw [if_pos hq] at lRes
          obtain ⟨k, hkL, rfl, hQe5, hX5⟩ := lRes
          obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcp lb (toWord (posE4 pL L k)) (by omega) hQe5 hX5
          refine ⟨fun t ht => ?_, c2, c3, c4, c5, c6, c7⟩
          rw [hwEq t ht, hvb]; dsimp only
          rw [if_pos hq, rdK, c1 t ht, ← hq, cr_cpW_entry hD hkL t]
          simp [crLeafW, xQb]
        · rw [if_neg hq] at lRes
          obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcp 0 (rd s5.M crX) (by decide) lRes rfl
          refine ⟨fun t ht => ?_, c2, c3, c4, c5, c6, c7⟩
          rw [hwEq t ht, hvb]; dsimp only
          rw [if_neg hq, rdK, c1 t ht, crCpW_zero]; rfl
    have f1 := hfinish.1
    have f2 := hfinish.2.1
    have f3 := hfinish.2.2.1
    have f4 := hfinish.2.2.2.1
    have f5 := hfinish.2.2.2.2.1
    have f6 := hfinish.2.2.2.2.2.1
    have f7 := hfinish.2.2.2.2.2.2
    generalize semXIR I (cr4Copy occ) s5 = s6 at f1 f2 f3 f4 f5 f6 f7 ⊢
    have hwfInc : WF (.blk [.op .add crP crP cOne]) := by simp +decide [WF, Prim.dst, crP]
    have hfrInc : ∀ y, regs ≤ y → rd (semXIR I (.blk [.op .add crP crP cOne]) s6).M y = rd s6.M y :=
      hframe I _ s6 (by simp +decide [Lo, Prim.dst, regs, crP])
    have hs6 := f2.1; simp only [regs] at hs6
    have h16 : rd s6.M cOne = 1 := f2.2 0 (by decide)
    refine ⟨fun t ht => by rw [rdK, hfrInc _ (by omega)]; exact f1 t ht,
      inv_sem I hwfInc f2,
      by rw [show (semXIR I (.blk [.op .add crP crP cOne]) s6).o = s6.o from rfl, f3, lO, nO, hO3e, hO3, hO2, hO1],
      by rw [size_sem, f4, lS, nS, hS3e, hS3, hS2, hS1],
      by simp only [semXIR, runPrims, List.foldl, Prim.run, f5, h16]; rw [rd_set_self (by simp only [crP]; omega)]; exact add_one_toWord p,
      (frame I _ s6 hwfInc f2 crWA (by decide) (by simp +decide [Writes, Prim.dst, crP, crWA])).trans f6,
      fun y hy hyo => (hfrInc y hy).trans (f7 y hy hyo)⟩
  -- Position loop `iterL` over `m` positions
  have hloop : ∀ (m j : ℕ) (sj : St), j + m ≤ 2 ^ ht → Inv sj.M → bX + L.length ≤ sj.M.size →
      (∀ a < L.length, rd sj.M (bX + a) = Xi a) →
      rd sj.M crP = toWord j → rd sj.M crWA = toWord (wB + occ * j) →
      let s' := iterL (semXIR I (cr4Pos bX pL capW rem lb occ)) crCp m sj
      (∀ p, j ≤ p → p < j + m → ∀ t < occ,
        rdK s'.M (wB + occ * p + t) = (word4Of L (π.extract co (co + 2048)) ht lb p).getD t 0) ∧
      Inv s'.M ∧ s'.o = sj.o ∧ s'.M.size = sj.M.size ∧
      ∀ y, regs ≤ y → (y < wB + occ * j ∨ wB + occ * (j + m) ≤ y) → rd s'.M y = rd sj.M y := by
    intro m; induction m with
    | zero =>
      intro j sj _ hMj _ _ _ _
      exact ⟨fun p h1 h2 => by omega, hMj, rfl, rfl, fun _ _ _ => rfl⟩
    | succ m ih =>
      intro j sj hjm hMj hszj hXsj hPj hWAj
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hpos1 j sj (by omega) hMj hszj hXsj hPj hWAj
      set sj1 := decS crCp (semXIR I (cr4Pos bX pL capW rem lb occ) sj)
      have hdk : ∀ r, r ≠ crCp → rd sj1.M r = rd (semXIR I (cr4Pos bX pL capW rem lb occ) sj).M r :=
        fun r hr => rd_decS (Ne.symm hr) _
      have hXsj1 : ∀ a < L.length, rd sj1.M (bX + a) = Xi a := fun a ha => by
        rw [hdk _ (by simp only [crCp, regs] at hbX ⊢; omega),
          p7 _ (by omega) (Or.inr (by
            have : occ * (j + 1) ≤ occ * 2 ^ ht := Nat.mul_le_mul_left occ (by omega)
            omega)), hXsj a ha]
      obtain ⟨d1, d2, d3, d4, d5⟩ := ih (j + 1) sj1 (by omega) (inv_decS p2 (by decide))
        (by rw [size_decS, p4]; exact hszj) hXsj1 (by rw [hdk _ (by decide), p5]) (by rw [hdk _ (by decide), p6])
      refine ⟨fun p h1 h2 t ht' => ?_, d2, d3.trans p3, d4.trans ((size_decS ..).trans p4), fun y hy hyo => ?_⟩
      · simp only [iterL]
        by_cases hpj : p = j
        · subst hpj
          have hltJ : wB + occ * p + t < wB + occ * (p + 1) := by
            have : occ * (p + 1) = occ * p + occ := by ring
            omega
          unfold rdK
          rw [d5 (wB + occ * p + t) (by omega) (Or.inl hltJ),
            hdk (wB + occ * p + t) (by simp only [crCp, regs] at hwB ⊢; omega)]
          exact p1 t ht'
        · exact d1 p (by omega) (by omega) t ht'
      · simp only [iterL]
        have hcond1 : y < wB + occ * (j + 1) ∨ wB + occ * (j + 1 + m) ≤ y := by
          rcases hyo with h | h
          · exact Or.inl (by have hmul : occ * (j + 1) = occ * j + occ := by ring
                             omega)
          · exact Or.inr (by rw [show j + 1 + m = j + (m + 1) by omega]; exact h)
        have hcond2 : y < wB + occ * j ∨ wB + occ * (j + 1) ≤ y := by
          rcases hyo with h | h
          · exact Or.inl h
          · exact Or.inr (by
              have : occ * (j + 1) ≤ occ * (j + (m + 1)) := Nat.mul_le_mul_left occ (by omega)
              omega)
        rw [d5 y hy hcond1, hdk y (by simp only [crCp, regs] at hy ⊢; omega), p7 y hy hcond2]
  -- Assemble `read4IR`
  rw [read4IR, semXIR_seq]
  have hwfP : WF (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord (2 ^ ht))]) := by
    simp +decide [WF, Prim.dst, crP, crWA, crNp]
  set s0 := semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord (2 ^ ht))]) s
  have hM0 := inv_sem I hwfP hM
  have hs := hM.1; simp only [regs] at hs
  have hfr0 : ∀ y, regs ≤ y → rd s0.M y = rd s.M y :=
    hframe I _ s (by simp +decide [Lo, Prim.dst, regs, crP, crWA, crNp])
  have hP0 : rd s0.M crP = toWord 0 := by
    simp only [s0, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, crP, crWA, crNp]; omega)) only [rd_set_self, rd_set_ne]; rfl
  have hWA0 : rd s0.M crWA = toWord (wB + occ * 0) := by
    simp only [s0, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, crP, crWA, crNp]; omega)) only [rd_set_self, rd_set_ne]
    simp
  have hNp0 : rd s0.M crNp = toWord (2 ^ ht) := by
    simp only [s0, semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [size_set, crNp]; omega)
  have h2ht : 2 ^ ht < 2 ^ 64 := by rcases hht with rfl | rfl <;> decide
  have hCp0e : rd (entryK crCp crNp (toWord (2 ^ ht)) s0.M) crCp = toWord (2 ^ ht) :=
    entryK_count hM0 (by decide) (by decide) (by decide) hNp0
  simp only [semXIR, hCp0e, toNat_toWord h2ht]
  set s0e : St := ⟨entryK crCp crNp (toWord (2 ^ ht)) s0.M, s0.o⟩
  have hE0 : ∀ r, r ≠ crCp → r ≠ cTmp → rd s0e.M r = rd s0.M r := fun r h1 h2 =>
    entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  obtain ⟨r1, r2, r3, r4, r5⟩ := hloop (2 ^ ht) 0 s0e (by omega) (inv_entryK hM0 (by decide))
    (by rw [show s0e.M.size = s0.M.size from size_entryK .., size_sem]; exact hsz)
    (fun a ha => by rw [hE0 _ (by simp only [crCp, regs] at hbX ⊢; omega) (by simp only [cTmp, regs] at hbX ⊢; omega),
      hfr0 _ (by omega), hXs a ha])
    (by rw [hE0 _ (by decide) (by decide), hP0])
    (by rw [hE0 _ (by decide) (by decide), hWA0])
  refine ⟨fun p hp t ht' => r1 p (Nat.zero_le _) (by omega) t ht', r2, r3,
    r4.trans ((size_entryK ..).trans (size_sem ..)), fun y hy hyo => ?_⟩
  rw [r5 y hy (by simpa using hyo),
    hE0 y (by simp only [crCp, regs] at hy ⊢; omega) (by simp only [cTmp, regs] at hy ⊢; omega), hfr0 y hy]

end Packed674.Unified.Machine
