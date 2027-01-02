import S2Index
import Batteries.Tactic.OpenPrivate

section ScopePackedExtInitFrame

open private Packed674.S2.Bip2L.stepIRT_sem Packed674.S2.Bip2L.passIR4T_sem from S2Index

namespace Packed674.S2.Bip2L
open Lvm.Bip
open RecursionFast Lvm.X Multiproof.TruncatedMerkle
open Lvm6.Params17BS (mchgBytes mchgWidthCode mchgWidthValid logCapBits)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

-- Specialize the invariant of idxIR4TDyn_eq_and_bounds to an arbitrary
-- heap cell below the two merge buffers. Its value need not be a pointer.
theorem idxIR4T_below {bX cell pL : ℕ} (hpR : regs ≤ cell) (hpB : cell < bX)
    (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hs : 5 + (π.size + 7) / 8 = pL)
    (_hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size)
    : Lvm.X.rd (semXIR (extractorInput c π L).toArray (idxIR4T bX pL) s).M cell =
        Lvm.X.rd s.M cell := by
  set I := (extractorInput c π L).toArray with hI
  have hbX : regs ≤ bX := by omega
  have hend := tape_entries_end4 c π L hs
  have h5 : 5 * L.length ≤ entryOff L L.length := by
    have := length_logEntries L; rwa [entries_length, ← entryOff_length] at this
  have hn : I.getD pL 0 = toWord L.length := by rw [hI, getD_toArray]; exact tape_getD_posL4 c π L hs
  have hn2 : L.length < 2 ^ 62 := by (clear * - hs ht hend h5; omega)
  have hWalkPL : Lvm.X.rd (semXIR I (walkIR4 bX pL) s).M cell = Lvm.X.rd s.M cell := by
    -- `walkIR4 bX pL` only stores at `bX + k` for `k < L.length`, never at `cell < bX`
    have hprePL : Lvm.X.rd (semXIR I (walkPre4 bX pL) s).M cell = Lvm.X.rd s.M cell := by
      rw [hframe I _ s (by simp +decide [walkPre4, readAt, Lo, Prim.dst, regs, rP, rXA, rA, rN]) cell hpR]
    have hpreXA : Lvm.X.rd (semXIR I (walkPre4 bX pL) s).M rXA = toWord bX := by
      have hs0 := hM.1; simp only [regs] at hs0
      simp only [walkPre4, readAt, semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
      rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_self (by simp only [size_set, rXA]; omega)]; rfl
    have hpreN : Lvm.X.rd (semXIR I (walkPre4 bX pL) s).M rN = toWord L.length := by
      rw [walkPre4, rd_seq_readAt I _ s (by simp +decide [WF, Prim.dst, rP, rXA]) hM (by decide) (by omega), hn]
    have hMw0 := inv_sem I (P := walkPre4 bX pL) (by simp +decide [walkPre4, readAt, WF, Prim.dst, rP, rXA, rA, rN]) hM
    have hz0 : (semXIR I (walkPre4 bX pL) s).M.size = s.M.size := size_sem ..
    rw [walkIR4, semXIR_seq]
    generalize semXIR I (walkPre4 bX pL) s = s0 at hprePL hpreXA hpreN hMw0 hz0
    have hs0 := hMw0.1; simp only [regs] at hs0
    have hloop : ∀ (m : ℕ) (st : St) (k : ℕ), Inv st.M → st.M.size = s.M.size →
        Lvm.X.rd st.M rXA = toWord (bX + k) → k + m ≤ L.length → Lvm.X.rd st.M cell = Lvm.X.rd s.M cell →
        Lvm.X.rd (iterL (semXIR I walkBody) rCW m st).M cell = Lvm.X.rd s.M cell := by
      intro m; induction m with
      | zero => intro _ _ _ _ _ _ h; exact h
      | succ m ih =>
        intro st k hMs hstz hXA hkm hP'
        have hloB : Lo (.seq (.input rQL rP) (.blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5,
            .op .add rP rP rKc, .op .add rXA rXA cOne]))) := by
          simp +decide [Lo]
        have hPL' : Lvm.X.rd (semXIR I walkBody st).M cell = Lvm.X.rd st.M cell := by
          rw [walkBody, semXIR_seq, hframe I _ _ hloB cell hpR]
          have hst := rd_storeM (a := rXA) (v := rP) hMs hXA (by omega) (by omega) (by rw [hstz]; omega)
            (by decide) (by decide) (i := cell) (by simp only [regs, cTmp] at hpR ⊢; omega)
          simpa [semXIR, show cell ≠ bX + k by omega] using hst
        have hwfB : WF walkBody := by simp +decide [walkBody, ceil8Ps, WF, rQL, rT1, rT2, rKc, rP, rXA]
        have hMs' := inv_sem I hwfB hMs
        have hXA' : Lvm.X.rd (semXIR I walkBody st).M rXA = toWord (bX + (k + 1)) := by
          have h1 : Lvm.X.rd (storeM st.M rXA rP) rXA = toWord (bX + k) := by
            have hst := rd_storeM (a := rXA) (v := rP) hMs hXA (by omega) (by omega) (by rw [hstz]; omega)
              (by decide) (by decide) (i := rXA) (by decide)
            rw [hst, ite_eq_right (by simp only [regs, rXA] at hbX ⊢; omega), hXA]
          have hMst : Inv (storeM st.M rXA rP) := inv_sem I (P := .store rXA rP) (by simp +decide [WF]) hMs
          let tailB : XIR := .seq (.input rQL rP) (.blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5, .op .add rP rP rKc]))
          have hwfT : WF tailB := by simp +decide [tailB, ceil8Ps, WF, Prim.dst, rQL, rT1, rT2, rKc, rP]
          have hXA_t : Lvm.X.rd (semXIR I tailB ⟨storeM st.M rXA rP, st.o⟩).M rXA = toWord (bX + k) :=
            (frame I tailB _ hwfT hMst rXA (by decide)
              (by simp +decide [tailB, Writes])).trans h1
          have hMt := inv_sem I hwfT (s := ⟨storeM st.M rXA rP, st.o⟩) hMst
          have hst_t := hMt.1; have hc1t : Lvm.X.rd (semXIR I tailB ⟨storeM st.M rXA rP, st.o⟩).M cOne = 1 := hMt.2 0 (by decide)
          simp only [regs] at hst_t
          have heqB : semXIR I walkBody st =
              semXIR I (.blk [.op .add rXA rXA cOne]) (semXIR I tailB ⟨storeM st.M rXA rP, st.o⟩) := by
            simp only [walkBody, tailB, semXIR_seq, semXIR, runPrims, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [heqB]
          simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run,
            rd_set_self (show rXA < (semXIR I tailB ⟨storeM st.M rXA rP, st.o⟩).M.size by change 77 < _; omega),
            hXA_t, hc1t, add_one_toWord, Nat.add_assoc]
        simp only [iterL]
        exact ih (decS rCW (semXIR I walkBody st)) (k + 1)
          (inv_decS hMs' (by decide)) (by rw [size_decS, size_sem, hstz])
          (by rw [rd_decS (by decide), hXA']) (by omega)
          (by rw [rd_decS (by simp only [rCW, regs] at hpR ⊢; omega), hPL', hP'])
    simp only [semXIR, rd_entryT (show rCW < s0.M.size by unfold rCW; omega), hpreN,
      toNat_toWord (show L.length < 2 ^ 64 by omega)]
    exact hloop L.length ⟨entryT rCW rN s0.M, s0.o⟩ 0
      (inv_of_frame hMw0 (size_entryT ..) (fun i hi => entryT_frame _ (by unfold rCW; omega)))
      (by rw [size_entryT, hz0])
      (by rw [entryT_frame _ (by decide), hpreXA]; rfl) (by omega)
      (by rw [entryT_frame _ (by simp only [rCW, regs] at hpR ⊢; omega), hprePL])
  have hPassPL : ∀ (sP : St) (S D w : ℕ), Inv sP.M → bX ≤ D → D + L.length < 2 ^ 64 →
      Lay S D L.length w sP.M.size →
      Lvm.X.rd sP.M rSrc = toWord S → Lvm.X.rd sP.M rDst = toWord D → Lvm.X.rd sP.M rW2 = toWord w →
      Lvm.X.rd sP.M rN = toWord L.length → Lvm.X.rd sP.M cell = Lvm.X.rd s.M cell →
      Lvm.X.rd (semXIR I (passIR4T pL) sP).M cell = Lvm.X.rd s.M cell := by
    intro sP S D w hMP hDbX hD64 hLayP hSrcP hDstP hWP hNP hPLP
    have hlo0 : Lo (passPre4 pL) := by simp +decide [passPre4, readAt, Lo, Prim.dst, regs, rI, rIE, rJ, rJE, rKk, rA, rNS]
    have hwf0 : WF (passPre4 pL) := by simp +decide [passPre4, readAt, WF, Prim.dst, rI, rIE, rJ, rJE, rKk, rA, rNS]
    have hM0 := inv_sem I hwf0 hMP
    have hPL0 : Lvm.X.rd (semXIR I (passPre4 pL) sP).M cell = Lvm.X.rd s.M cell := by rw [hframe I _ sP hlo0 cell hpR, hPLP]
    have hcnt0 : Lvm.X.rd (semXIR I (passPre4 pL) sP).M rNS = toWord L.length := by
      rw [passPre4, rd_seq_readAt I _ sP (by simp +decide [WF]) hMP (by decide) (by omega), hn]
    have hR0 : Regs (semXIR I (passPre4 pL) sP).M S D L.length w ⟨0, 0, 0, 0, 0, 0, fun a => Lvm.X.rd sP.M (D + a)⟩ := by
      have hsP := hMP.1; simp only [regs] at hsP
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [passPre4, readAt, semXIR, runPrims, List.foldl, Prim.run] <;>
      simp (disch := first | decide | (simp only [size_set, rI, rIE, rJ, rJE, rKk, rNS, rA]; omega)) only [rd_set_self, rd_set_ne] <;>
      first | exact hWP | exact hNP | exact hSrcP | exact hDstP | rfl
    have hH0 := hframe I _ sP hlo0
    have hz0 := size_sem I (passPre4 pL) sP
    have hloSw : Lo (.blk swapPs) := by simp +decide [Lo]
    rw [passIR4T, semXIR_seq, hframe I _ _ hloSw cell hpR, semXIR_seq]
    generalize semXIR I (passPre4 pL) sP = s0 at hM0 hPL0 hcnt0 hR0 hH0 hz0
    have hs0 := hM0.1; simp only [regs] at hs0
    have e : semXIR I (.loopT rCS rNS ⟨0, 1, 5⟩ stepIRT) s0 =
        iterL (semXIR I stepIRT) rCS L.length ⟨entryT rCS rNS s0.M, s0.o⟩ := by
      simp only [semXIR, rd_entryT (show rCS < s0.M.size by unfold rCS; omega), hcnt0,
        toNat_toWord (show L.length < 2 ^ 64 by omega)]
    rw [e]
    have hRel0 : Lvm.X.Rel S D L.length w (fun a => Lvm.X.rd sP.M (S + a)) (entryT rCS rNS s0.M)
        ⟨0, 0, 0, 0, 0, 0, fun a => Lvm.X.rd sP.M (D + a)⟩ :=
      Lvm.X.Rel.set (M := s0.M) ⟨hM0, hR0, fun a _ => hH0 _ (le_trans hLayP.rS (by omega)),
        fun a _ => hH0 _ (le_trans hLayP.rD (by omega)), by simp [Bnd]⟩ (by decide) (by decide) (by decide) hLayP.rS hLayP.rD _
    have hloop : ∀ (m : ℕ) (st : St) (σ : MS), Lay S D L.length w st.M.size →
        Lvm.X.Rel S D L.length w (fun a => Lvm.X.rd sP.M (S + a)) st.M σ → σ.k + m = L.length →
        Lvm.X.rd st.M cell = Lvm.X.rd s.M cell →
        Lvm.X.rd (iterL (semXIR I stepIRT) rCS m st).M cell = Lvm.X.rd s.M cell := by
      intro m; induction m with
      | zero => intro _ _ _ _ _ h; exact h
      | succ m ih =>
        intro st σ hL' hR' hm' hP'
        obtain ⟨h1, h2⟩ := Packed674.S2.Bip2L.stepIRT_sem I st hL' hR' (by omega)
        have hstepPL : Lvm.X.rd (semXIR I stepIRT st).M cell = Lvm.X.rd s.M cell := by
          have hlo1 : Lo (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) :=
            ⟨lo_blockIR, lo_flagsIR, lo_chooseIRT, by simp +decide [advIR, Lo, rAd, rI, rJ]⟩
          have hwf1 : WF (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) :=
            ⟨wf_blockIR, wf_flagsIR, wf_chooseIRT, by simp +decide [advIR, WF, rAd, rI, rJ]⟩
          have hM1 := inv_sem I hwf1 hR'.inv
          have hH1 := hframe I _ st hlo1 cell hpR
          have hsz1 : (semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st).M.size = st.M.size := size_sem ..
          have hDst1 : Lvm.X.rd (semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st).M rDst = toWord D := by
            have hnw : ¬ Writes (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) rDst :=
              not_or.mpr ⟨by simp +decide [blockIR, minPs, Writes, rG, rH, rI, rIE, rJ, rJE, rV, rT1, rT2, rKc, rDst],
                not_or.mpr ⟨by simp +decide [flagsIR, Writes, rG, rH, rI, rIE, rJ, rJE, rDst],
                  not_or.mpr ⟨nw_chooseIRT rDst (by simp [regL]), by simp +decide [advIR, Writes, rAd, rI, rJ, rDst]⟩⟩⟩
            exact (frame I _ st hwf1 hR'.inv rDst (by decide) hnw).trans hR'.rg.D
          have hKk1 : Lvm.X.rd (semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st).M rKk = toWord σ.k := by
            have hnw : ¬ Writes (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) rKk :=
              not_or.mpr ⟨by simp +decide [blockIR, minPs, Writes, rG, rH, rI, rIE, rJ, rJE, rV, rT1, rT2, rKc, rKk],
                not_or.mpr ⟨by simp +decide [flagsIR, Writes, rG, rH, rI, rIE, rJ, rJE, rKk],
                  not_or.mpr ⟨nw_chooseIRT rKk (by simp [regL]), by simp +decide [advIR, Writes, rAd, rI, rJ, rKk]⟩⟩⟩
            exact (frame I _ st hwf1 hR'.inv rKk (by decide) hnw).trans hR'.rg.k
          have hst : semXIR I stepIRT st =
              semXIR I tailIR (semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st) := by
            simp only [stepIRT, semXIR_seq]
          rw [hst]
          generalize semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st = s1 at hM1 hH1 hsz1 hDst1 hKk1
          let pre : XIR := .seq (.load rV rAd) (.blk [.op .add rAd rDst rKk, .op .add rKk rKk cOne])
          have hlo2 : Lo pre := by simp +decide [pre, Lo, Prim.dst, regs, rAd, rKk]
          have hwf2 : WF pre := by simp +decide [pre, WF, Prim.dst, rAd, rKk]
          have hM2 := inv_sem I hwf2 hM1
          have hAd2 : Lvm.X.rd (semXIR I pre s1).M rAd = toWord (D + σ.k) := by
            have hs1 := hM1.1; simp only [regs] at hs1
            simp only [pre, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
            simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hDst1, hKk1, add_toWord]
          have hH2 := hframe I pre s1 hlo2 cell hpR
          have hsz2 : (semXIR I pre s1).M.size = st.M.size := (size_sem I pre s1).trans hsz1
          rw [show semXIR I tailIR s1 = semXIR I (.store rAd rV) (semXIR I pre s1) from by simp [tailIR, pre, semXIR_seq]]
          change Lvm.X.rd (storeM (semXIR I pre s1).M rAd rV) cell = Lvm.X.rd s.M cell
          have hstM := rd_storeM (a := rAd) (v := rV) hM2 hAd2 (le_trans hL'.rD (by omega)) (by omega)
            (by rw [hsz2]; have := hL'.sD; omega) (by decide) (by decide)
            (i := cell) (by simp only [regs, cTmp] at hpR ⊢; omega)
          rw [hstM, ite_eq_right (by omega), hH2, hH1, hP']
        simp only [iterL]
        exact ih _ _ (by rw [size_decS, size_sem]; exact hL') (h1.decS hL'.rS hL'.rD) (by rw [h2]; omega)
          (by rw [rd_decS (by simp only [rCS, regs] at hpR ⊢; omega), hstepPL])
    exact hloop L.length ⟨entryT rCS rNS s0.M, s0.o⟩ _ (by rw [size_entryT, hz0]; exact hLayP) hRel0 (by simp)
      (by rw [entryT_frame _ (by simp only [rCS, regs] at hpR ⊢; omega), hPL0])
  -- Induct over the 64 merge passes (abstracting `sW`, `sS`, `T` cleanly to avoid `whnf` unfolding `walkIR4`/`passIR4T`)
  have hMW : Inv (semXIR I (walkIR4 bX pL) s).M := inv_sem I (wf_walkIR4 bX pL) hM
  have hWsz : (semXIR I (walkIR4 bX pL) s).M.size = s.M.size := size_sem ..
  have hP0 : WF (sortPre4 bX pL) := by simp +decide [sortPre4, readAt, WF, Prim.dst, rN, rA, rW2, rSrc, rDst, rNP]
  have hlo0 : Lo (sortPre4 bX pL) := by simp +decide [Lo, sortPre4, readAt, Prim.dst, regs, rN, rA, rW2, rSrc, rDst, rNP]
  have sortFrame : ∀ (sW : St), Inv sW.M → sW.M.size = s.M.size → Lvm.X.rd sW.M cell = Lvm.X.rd s.M cell →
      Lvm.X.rd (semXIR I (sortIR4T bX pL) sW).M cell = Lvm.X.rd s.M cell := by
    intro sW hMW' hWsz' hWalkPL'
    have h0 : Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rN = toWord L.length ∧
        Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rW2 = toWord 1 ∧
        Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rSrc = toWord bX ∧
        Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rDst = toWord (bX + L.length) ∧
        Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rNP = 64 := by
      have hN := rd_readAt I sW hMW' (d := rN) (pos := pL) (by decide) (by omega)
      have hM' := inv_sem I (P := readAt rN pL) (by simp +decide [readAt, WF, Prim.dst, rN, rA]) hMW'
      rw [hn] at hN; rw [sortPre4, semXIR_seq]
      generalize semXIR I (readAt rN pL) sW = s' at hN hM'
      have hs' := hM'.1; simp only [regs] at hs'
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | (simp only [size_set, rN, rW2, rSrc, rDst, rNP]; omega)) only [rd_set_self, rd_set_ne]
      · exact hN
      · rfl
      · rfl
      · rw [hN]; exact add_toWord _ _
    have hM0 := inv_sem I hP0 hMW'
    have hPL0 : Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M cell = Lvm.X.rd s.M cell := by
      rw [hframe I _ sW hlo0 cell hpR, hWalkPL']
    have hz0 : (semXIR I (sortPre4 bX pL) sW).M.size = s.M.size := by rw [size_sem, hWsz']
    have hLay : ∀ p, Lay (baseX4 bX L.length p) (baseX4 bX L.length (p + 1)) L.length (wseq L.length p) s.M.size := fun p => by
      have := wseq_le L.length p
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, this, wseq_pos (p := p)⟩ <;>
        unfold baseX4 <;> simp only [regs] at hbX ⊢ <;> split_ifs <;> omega
    have hPI_gen : ∀ (T : St), Inv T.M → T.M.size = s.M.size →
        Lvm.X.rd T.M rSrc = toWord (baseX4 bX L.length 0) →
        Lvm.X.rd T.M rDst = toWord (baseX4 bX L.length 1) →
        Lvm.X.rd T.M rW2 = toWord (wseq L.length 0) →
        Lvm.X.rd T.M rN = toWord L.length →
        Lvm.X.rd T.M cell = Lvm.X.rd s.M cell →
        ∀ p, Inv (iterL (semXIR I (passIR4T pL)) rCP p T).M ∧
          (iterL (semXIR I (passIR4T pL)) rCP p T).M.size = s.M.size ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rSrc = toWord (baseX4 bX L.length p) ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rDst = toWord (baseX4 bX L.length (p + 1)) ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rW2 = toWord (wseq L.length p) ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rN = toWord L.length ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M cell = Lvm.X.rd s.M cell := by
      intro T hMT hszT hSrcT hDstT hWT hNT hPLT p
      induction p with
      | zero => exact ⟨hMT, hszT, hSrcT, hDstT, hWT, hNT, hPLT⟩
      | succ p ih =>
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih
        rw [iterL_succ']
        generalize iterL (semXIR I (passIR4T pL)) rCP p T = cur at i1 i2 i3 i4 i5 i6 i7 ⊢
        have hL := hLay p; rw [← i2] at hL
        obtain ⟨j1, j2, j3, j4, j5, -⟩ := Packed674.S2.Bip2L.passIR4T_sem (bX := bX) hpL I cur i1 hL hn i3 i4 i5 i6
        have hDge : bX ≤ baseX4 bX L.length (p + 1) := by unfold baseX4; split_ifs <;> omega
        have hD64 : baseX4 bX L.length (p + 1) + L.length < 2 ^ 64 := by unfold baseX4; split_ifs <;> omega
        have hPLNext := hPassPL cur _ _ _ i1 hDge hD64 hL i3 i4 i5 i6 i7
        refine ⟨inv_decS j1 (by decide),
          by rw [size_decS, size_sem, i2], ?_, ?_, ?_, ?_, ?_⟩
        · rw [rd_decS (by decide), j2]
        · exact (rd_decS (by decide) _).trans (j3.trans (congrArg toWord (baseX4_two bX L.length p).symm))
        · exact (rd_decS (by decide) _).trans (j4.trans (by simp only [wseq]))
        · rw [rd_decS (by decide), j5]
        · rw [rd_decS (by simp only [rCP, regs] at hpR ⊢; omega), hPLNext]
    unfold sortIR4T
    rw [semXIR_seq]
    generalize semXIR I (sortPre4 bX pL) sW = sS at h0 hM0 hPL0 hz0
    obtain ⟨n0, w0, S0, D0, P0⟩ := h0
    have hE : ∀ i, i ≠ rCP → i ≠ cTmp → Lvm.X.rd (entryK rCP rNP 64 sS.M) i = Lvm.X.rd sS.M i :=
      fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
    have hME : Inv (entryK rCP rNP 64 sS.M) :=
      inv_of_frame hM0 (size_entryK ..) fun i hi => hE i (by simp only [rCP]; omega) (by simp only [cTmp]; omega)
    have hPI := hPI_gen ⟨entryK rCP rNP 64 sS.M, sS.o⟩ hME (by rw [size_entryK, hz0])
      (by rw [hE _ (by decide) (by decide), S0]; simp [baseX4])
      (by rw [hE _ (by decide) (by decide), D0]; rfl)
      (by rw [hE _ (by decide) (by decide), w0]; rfl)
      (by rw [hE _ (by decide) (by decide), n0])
      (by rw [hE _ (by simp only [rCP, regs] at hpR ⊢; omega) (by simp only [cTmp, regs] at hpR ⊢; omega), hPL0])
    simp only [semXIR, entryK64 hM0 P0]
    exact (hPI 64).2.2.2.2.2.2
  rw [idxIR4T,semXIR_seq]
  exact sortFrame _ hMW hWsz hWalkPL

end Packed674.S2.Bip2L

end ScopePackedExtInitFrame
