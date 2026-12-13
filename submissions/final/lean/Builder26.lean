import BuildLane26
import Subfield32GlueXDescSbW
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6500000
namespace Wide.Priced
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32 Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
open Lvm6.X Lvm6.Subfield32.X
theorem wfTables (N B : ℕ) : WF (tables N B) := by
  refine ⟨Lvm6.Subfield32.Frame.wf_wtabNIR .., ?_, by decide, by decide, ?_, wfRow N⟩
  · simp +decide [WF, Prim.dst, rTr, rA0, rN3]
  · have h : ¬ Writes (fillOne N) rC3 := nwOne (by simp)
    simp +decide [fillRow,Writes,Prim.dst,rQ,rN1,fU,Lvm.X.fW,rC3,rC1,cTmp,uX,rTr] at *
    exact h

theorem belowTables (N B : ℕ) : AllBelow 187 (tables N B) := by
  refine ⟨Lvm6.Subfield32.Frame.allBelow_wtabNIR .., ?_⟩
  simp +decide [AllBelow,fillRow,fillOne,alphaNIR,alphaBody,Prim.dst,rTr,rLv,rN3,rC3,uI,rTa,rN2,
    rC2,Lvm.X.fG,fU,Lvm.X.fW,fH,fAl,fN,uT1,rAH,cTmp,rA0,rQ,rN1,uX,rBs,rC1,rBit]
def PreWide (M₀ : Mem) (B ℓ r : ℕ) (s : St) : Prop := rd s.M xR = toWord r ∧ Outside M₀ B ℓ s.M
def CacheScan (I : Array Word) (N : ℕ) (sb : XIR) (B ℓ : ℕ) (S : List ℕ) (Pre : St → Prop) : Prop :=
  ∀ s : St, Pre s → Inv s.M → fdEnd B ℓ ≤ s.M.size →
    (∀ i < S.length, rd (semXIR I sb s).M (sA B + i) = toWord (S.getD i 0)) ∧
    Inv (semXIR I sb s).M ∧ hasCache (semXIR I sb s).M N B ∧ (semXIR I sb s).o = s.o ∧
    ∀ x, regs ≤ x → (x < B ∨ fdEnd B ℓ ≤ x) → rd (semXIR I sb s).M x = rd s.M x
def sbHead (N ℓ B tS : ℕ) : XIR := .seq (sIR (sbPro tS)) (.seq (tables N B) (zeroIR (2 ^ ℓ) (flA B ℓ)))

theorem semXIR_sbIR (I : Array Word) (N ℓ B colB str d tS K : ℕ) (s : St) :
    semXIR I (sbIR N ℓ B colB str d tS K) s = semXIR I (scanIR ℓ B d)
      (semXIR I (.loopK Lvm6.X.bC1 bOcc (toWord K) (laneB N ℓ B colB str d)) (semXIR I (sbHead N ℓ B tS) s)) := by
  simp only [sbIR, sbHead, semXIR_seq, tbA]

theorem hasOut_sbIR (N ℓ B colB str d tS K : ℕ) : hasOut (sbIR N ℓ B colB str d tS K) = false := by
  simp [sbIR, laneB, scanIR, scanBody, cmpBody, sbPro, hasOut, hasOut_sIR, mcpLoop, mcpBody, zeroIR, zeroBody,
    tables, fillRow, fillOne, alphaNIR, alphaBody, Lvm6.Subfield32.Frame.hasOut_wtabNIR', fwdNIR, fStepN, flevelNIR, fpairNBody, farithIR, fastAlpha, lookup9, Lvm.X.addK, Lvm.X.mulK]

theorem sbHead_sem (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ B tS r : ℕ} (M₀ : Mem) (hN : N ≤ 27) (hRoom : extra + 1536 * N ≤ 4096 + 2^ℓ)
    (hN1 : 1 ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ s.M.size)
    (hNN : N * N ≤ 8 * 2 ^ ℓ) (hR : rd s.M xR = toWord r) (hS : Outside M₀ B ℓ s.M)
    (hT1 : externalCell B ℓ (tS + 2 * r)) (hT2 : externalCell B ℓ (tS + 2 * r + 1)) (hT3 : tS + 2 * r + 1 < 2 ^ 64) :
    let t := semXIR I (sbHead N ℓ B tS) s
    Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M bQ = toWord 0 ∧ rd t.M bBase = toWord (tbBase M₀ tS r) ∧
      rd t.M bOcc = toWord (tbOcc M₀ tS r) ∧ Outside M₀ B ℓ t.M ∧ cacheAt N B ℓ t.M ∧
      ∀ j < 2 ^ ℓ, rd t.M (flA B ℓ + j) = 0 := by
  intro t
  have hs := hM.1
  have eS : sA B = B + 4096 := rfl
  have eF : flA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hL : 2 ^ ℓ < 2 ^ 64 := by omega
  simp only [regs] at hB hs
  have hT1' := hT1
  simp only [externalCell, regs] at hT1'
  obtain ⟨p0, p1, p2, p3⟩ := sbPro_run (tS := tS) (rd s.M) (rd s.M) hR (hM.2 0 (by decide)) (by omega)
    (by simp only [regs]; omega)
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s.M) (sbPro tS) s (rd s.M) hM (ok_sbPro tS) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) p0
  have eB : rd s.M (r + r + tS) = toWord (tbBase M₀ tS r) := by
    rw [show r + r + tS = tS + 2 * r by ring, hS _ hT1.1 hT1.2, tbBase, Lvm6.X.toWord_toNat]
  have eO : rd s.M (r + r + tS + 1) = toWord (tbOcc M₀ tS r) := by
    rw [show r + r + tS + 1 = tS + 2 * r + 1 by ring, hS _ hT2.1 hT2.2, tbOcc, Lvm6.X.toWord_toNat]
  have hBa1 := (a1 bBase (trkB (by decide) (by decide))).trans (p1.trans eB)
  have hO1 := (a1 bOcc (trkB (by decide) (by decide))).trans (p2.trans eO)
  have hQ1 := (a1 bQ (trkB (by decide) (by decide))).trans p3
  have z1 := size_sIR I (sbPro tS) s
  simp only [t, sbHead, semXIR_seq]
  generalize semXIR I (sIR (sbPro tS)) s = s1 at a1 a2 a3 hBa1 hO1 hQ1 z1
  obtain ⟨w1, w2, w3, w4⟩ := tables_sem I s1 a3 hN hN1 (tb := B) (by simp only [regs]; omega)
    (by omega) (by omega)
  have k2 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (tables N B) s1).M x = rd s1.M x := fun x h1 h2 ↦
    keepHi I (wfTables ..) (belowTables ..) s1 a3 h1 h2
  generalize semXIR I (tables N B) s1 = s2 at w1 w2 w3 w4 k2
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s2 w3 (n := 2 ^ ℓ) (dst := flA B ℓ) hL (by simp only [regs]; omega)
    (by omega) (by omega)
  have k3 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2).M x = rd s2.M x :=
    fun x h1 h2 ↦ keepHi I (wf_zeroIR ..) (allBelow_mono (by decide) (allBelow_zeroIR ..)) s2 w3 h1 h2
  have z3 := size_sem I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2
  generalize semXIR I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2 = s3 at c1 c2 c3 k3 z3
  have g3 : ∀ x, 190 ≤ x → x < 256 → rd s3.M x = rd s1.M x := fun x h1 h2 ↦ by
    rw [k3 x (by omega) h2, k2 x (by omega) h2]
  refine ⟨c3, by rw [z3, w4, z1], ?_, ?_, ?_, fun x hx hx' ↦ ?_, fun v hv b hb i hi ↦ ?_, fun j hj ↦ c1 j hj⟩
  · rw [g3 _ (by decide) (by decide), hQ1]
  · rw [g3 _ (by decide) (by decide), hBa1]
  · rw [g3 _ (by decide) (by decide), hO1]
  · simp only [regs] at hx
    rw [c2 x (by simp only [regs]; omega) (by omega), w2 x (by simp only [regs]; omega) (by omega),
      a2 x (by simp only [regs]; omega), hS x (by simp only [regs]; omega) hx']
  · have := w1 v hv b hb i hi
    simp only [rdK] at this ⊢
    rw [c2 _ (by simp only [regs]; omega) (by omega), this]

theorem sbLanes_sem (I : Array Word) (t : St) (hM : Inv t.M) {N ℓ B colB str d tS r K : ℕ} (M₀ : Mem)
    (hN : N ≤ 27) (hRoom : extra + 1536 * N ≤ 4096 + 2^ℓ) (hℓN : ℓ ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ t.M.size)
    (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 1 ≤ 2 ^ ℓ) (hK : K < 2 ^ 64) (hoK : tbOcc M₀ tS r ≤ K)
    (hW : ∀ q < tbOcc M₀ tS r, ∀ j < 2 ^ ℓ, externalCell B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ q < tbOcc M₀ tS r, (∀ x < d + 1, externalCell B ℓ (colB + str * q + x)) ∧ colB + str * q + (d + 1) < 2 ^ 64)
    (hQ : rd t.M bQ = toWord 0) (hBa : rd t.M bBase = toWord (tbBase M₀ tS r))
    (hO : rd t.M bOcc = toWord (tbOcc M₀ tS r)) (hS : Outside M₀ B ℓ t.M) (hT : cacheAt N B ℓ t.M)
    (hF : ∀ j < 2 ^ ℓ, rd t.M (flA B ℓ + j) = 0) :
    let t' := semXIR I (.loopK Lvm6.X.bC1 bOcc (toWord K) (laneB N ℓ B colB str d)) t
    Inv t'.M ∧ t'.M.size = t.M.size ∧ Outside M₀ B ℓ t'.M ∧ cacheAt N B ℓ t'.M ∧
      Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r (tbOcc M₀ tS r) t'.M := by
  intro t'
  have hs := hM.1
  simp only [regs] at hB hs
  let Q : ℕ → St → Prop := fun q u ↦ Inv u.M ∧ u.M.size = t.M.size ∧ rd u.M bQ = toWord q ∧
    rd u.M bBase = toWord (tbBase M₀ tS r) ∧ rd u.M bOcc = toWord (tbOcc M₀ tS r) ∧ Outside M₀ B ℓ u.M ∧
    cacheAt N B ℓ u.M ∧ Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r q u.M
  have hE0 : ∀ i, i ≠ Lvm6.X.bC1 → i ≠ cTmp → rd (entryK Lvm6.X.bC1 bOcc (toWord K) t.M) i = rd t.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hH0 : ∀ x, regs ≤ x → rd (entryK Lvm6.X.bC1 bOcc (toWord K) t.M) x = rd t.M x := fun x hx ↦
    hE0 x (by simp only [regs, Lvm6.X.bC1] at hx ⊢; omega) (by simp only [regs, cTmp] at hx ⊢; omega)
  have h0 : Q 0 ⟨entryK Lvm6.X.bC1 bOcc (toWord K) t.M, t.o⟩ := by
    refine ⟨inv_entryK hM (by decide), by simp only [size_entryK], ?_, ?_, ?_, hS.of_heap hH0,
      cacheAt.of_heap hT (by simp only [regs]; omega) hH0, fun j hj ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), hQ]
    · rw [hE0 _ (by decide) (by decide), hBa]
    · rw [hE0 _ (by decide) (by decide), hO]
    · refine ⟨fun _ q' hq' ↦ absurd hq' (Nat.not_lt_zero _), fun _ ↦ ?_⟩
      rw [hH0 _ (by simp only [regs, flA, yA]; omega), hF j hj]
  have hstep : ∀ q u, q < tbOcc M₀ tS r → Q q u →
      Q (q + 1) (decS Lvm6.X.bC1 (semXIR I (laneB N ℓ B colB str d) u)) := by
    rintro q u hq ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := laneB_sem I u i1 M₀ hN hRoom hℓN (by simp only [regs]; omega) hE
      (by omega) hNN hd (hW q hq) (hC q hq).1 (hC q hq).2 i3 i4 i5 i6 i7 i8
    have hh : ∀ x, regs ≤ x → rd (decS Lvm6.X.bC1 (semXIR I (laneB N ℓ B colB str d) u)).M x =
        rd (semXIR I (laneB N ℓ B colB str d) u).M x := fun x hx ↦
      rd_decS (by simp only [regs, Lvm6.X.bC1] at hx ⊢; omega) _
    refine ⟨inv_decS l1 (by decide), by rw [size_decS, size_sem, i2], ?_, ?_, ?_, l5.of_heap hh,
      cacheAt.of_heap l6 (by simp only [regs]; omega) hh, l7.of_heap (by simp only [regs]; omega) hh⟩
    · rw [rd_decS (by decide), l2]
    · rw [rd_decS (by decide), l3, i4]
    · rw [rd_decS (by decide), l4, i5]
  obtain ⟨g1, g2, -, -, -, g6, g7, g8⟩ := loopK_runLe I (laneB N ℓ B colB str d) Q t hM (c := Lvm6.X.bC1) (n := bOcc)
    (m := tbOcc M₀ tS r) (K := K) (by decide) (by decide) (by decide) (by decide) hO hoK hK h0 hstep
  exact ⟨g1, g2, g6, g7, g8⟩

open Classical in

theorem sbIR_okW (I : Array Word) {N ℓ B colB str d tS K r : ℕ} (M₀ : Mem) (hN : N ≤ 27) (hRoom : extra + 1536 * N ≤ 4096 + 2^ℓ) (hN1 : 1 ≤ N)
    (hℓN : ℓ ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 3 ≤ 2 ^ ℓ) (hsmall : 4096 + d + 3 ≤ extra)
    (hK : K < 2 ^ 64) (hoK : tbOcc M₀ tS r ≤ K)
    (hT1 : externalCell B ℓ (tS + 2 * r)) (hT2 : externalCell B ℓ (tS + 2 * r + 1)) (hT3 : tS + 2 * r + 1 < 2 ^ 64)
    (hW : ∀ q < tbOcc M₀ tS r, ∀ j < 2 ^ ℓ, externalCell B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ q < tbOcc M₀ tS r, (∀ x < d + 1, externalCell B ℓ (colB + str * q + x)) ∧ colB + str * q + (d + 1) < 2 ^ 64) :
    CacheScan I N (sbIR N ℓ B colB str d tS K) B ℓ (Lvm6.Subfield32.X.sbSpec M₀ N ℓ colB str d tS r) (PreWide M₀ B ℓ r) := by
  rintro s ⟨hR, hS⟩ hM hsz
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := sbHead_sem I s hM M₀ hN hRoom hN1 hB hE hsz hNN hR hS hT1 hT2 hT3
    (N := N) (ℓ := ℓ) (tS := tS)
  have hsz1 : fdEnd B ℓ ≤ (semXIR I (sbHead N ℓ B tS) s).M.size := by rw [a2]; exact hsz
  obtain ⟨g1, g2, g6, g7, g8⟩ := sbLanes_sem I _ a1 M₀ hN hRoom hℓN hB hE hsz1 hNN (by omega) hK hoK hW hC a3 a4 a5 a6 a7
    a8 (colB := colB) (str := str) (d := d)
  have hsz2 : fdEnd B ℓ ≤ (semXIR I (.loopK Lvm6.X.bC1 bOcc (toWord K) (laneB N ℓ B colB str d))
      (semXIR I (sbHead N ℓ B tS) s)).M.size := by rw [g2]; exact hsz1
  have hG : ∀ j < 2 ^ ℓ, rd (semXIR I (.loopK Lvm6.X.bC1 bOcc (toWord K) (laneB N ℓ B colB str d))
      (semXIR I (sbHead N ℓ B tS) s)).M (flA B ℓ + j) = 0 ↔
      (fun j ↦ @decide (Lvm6.Subfield32.X.GoodB M₀ N ℓ colB str d tS r j) (Classical.propDecidable _)) j = true := fun j hj ↦
    (g8 j hj).trans (@decide_eq_true_iff (Lvm6.Subfield32.X.GoodB M₀ N ℓ colB str d tS r j) (Classical.propDecidable _)).symm
  obtain ⟨d1, d2, d3⟩ := scanIR_sem I _ g1 _ hB hE hsz2 hd hG
  rw [Lvm6.Subfield32.X.sbSpec_eq, semXIR_sbIR]
  refine ⟨d2, d1, ?_, ?_, fun x hx hx' ↦ ?_⟩
  · exact hasCache.preserved g7 hB (Or.inl (by simp only [sA]; omega)) d3
  · rw [← semXIR_sbIR]; exact sem_o I _ s (hasOut_sbIR ..)
  · have hdE : sA B + (d + 3) ≤ fdEnd B ℓ := by simp only [sA, fdEnd]; omega
    rw [d3 x hx (by simp only [sA] at *; omega), g6 x hx hx', hS x hx hx']

end Wide.Priced
