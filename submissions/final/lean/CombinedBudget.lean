import Subfield32Desc
import CompactBCert

section
-- Subfield32Budget
section
-- Subfield32Static
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace Lvm6.Subfield32.Static
open Lvm.X Lvm6.FD

def writesB : XIR → Nat → Bool
  | .blk p, i => p.any fun q => q.dst == i
  | .load d _, i | .input d _, i => i == d
  | .store .., i => i == cTmp
  | .out _, _ => false
  | .seq p q, i | .ite _ p q, i => writesB p i || writesB q i
  | .loopK c _ _ p, i => i == c || i == cTmp || writesB p i
  | .loopT c _ _ p, i => i == c || writesB p i

theorem writesB_iff (p : XIR) (i : Nat) : writesB p i = true ↔ Writes p i := by
  induction p <;> simp_all [writesB, Writes, or_assoc]

def wellFormed : XIR → Bool
  | .blk ps => ps.all fun p => decide (4 ≤ p.dst)
  | .load d _ | .input d _ => decide (4 ≤ d)
  | .store a _ => a != cTmp
  | .out _ => true
  | .seq p q | .ite _ p q => wellFormed p && wellFormed q
  | .loopK c n _ b | .loopT c n _ b =>
    decide (4 < c ∧ n ≠ c ∧ n ≠ cTmp) && decide (c < regs) && !writesB b c && wellFormed b

theorem wellFormed_iff (p : XIR) : wellFormed p = true ↔ WF p := by
  induction p <;> simp_all [wellFormed, WF, ← writesB_iff, and_assoc]

def fixed : XIR → Bool
  | .seq p q | .ite _ p q => fixed p && fixed q
  | .loopK _ _ _ p => fixed p
  | .loopT .. => false
  | _ => true

theorem fixed_iff (p : XIR) : fixed p = true ↔ NoLoopT p := by
  induction p <;> simp_all [fixed, NoLoopT]

theorem cost_fixed (p : XIR) (t : Nat) (h : NoLoopT p) : cost p t = cost p 0 := by
  induction p <;> simp_all [cost, NoLoopT]

theorem outs_zero (p : XIR) (t : Nat) (h : hasOutF p = false) : outs p t = 0 := by
  induction p <;> simp_all [outs, hasOutF]

end Lvm6.Subfield32.Static

end

set_option autoImplicit false
set_option maxRecDepth 800000
set_option maxHeartbeats 5500000
namespace Lvm6.Subfield32
open RecursionFast Lvm.X Lvm6.CompactB Lvm6.Subfield32.Static
/-- F-p2: the copies have no output (as `Lvm6.X.hasOut_cpsIR`). -/
theorem hasOutF_cpsIR : ∀ tab, Lvm6.FD.hasOutF (Lvm6.X.cpsIR tab) = false
  | [] => rfl
  | e :: es => by
    rcases e with ⟨b, _, _⟩
    cases b <;> simp [Lvm6.X.cpsIR, Lvm6.X.cp1IR, Lvm6.FD.hasOutF, hasOutF_cpsIR es]

/-- F-p2: the five facts of the descent without the fill block (`sizeIR` is `306,039`); the bounds leave room for a
fill block of `21 * 596 + 4` statements and steps. -/
theorem descB_checked :
    wellFormed (Desc.descB Lvm6.X.FDep) = true ∧ fixed (Desc.descB Lvm6.X.FDep) = true ∧
    Lvm6.FD.hasOutF (Desc.descB Lvm6.X.FDep) = false ∧ cost (Desc.descB Lvm6.X.FDep) 0 ≤ 199999999987479 ∧
    sizeIR (Desc.descB Lvm6.X.FDep) ≤ 332479 := by decide +kernel

/-- Check the five closed facts together so the kernel can reuse the expanded decoder. -/
theorem descent_checked :
    wellFormed Desc.descBcC = true ∧ fixed Desc.descBcC = true ∧
    Lvm6.FD.hasOutF Desc.descBcC = false ∧ cost Desc.descBcC 0 ≤ 200000000000000 ∧
    sizeIR Desc.descBcC ≤ 345000 := by
  -- F-p2: the fill block by the generic `cpsIR` lemmas (its table is not evaluated), the rest by `descB_checked`.
  have e : Desc.descBcC = .seq (Lvm6.X.cpsIR fillTabBC) (Desc.descB Lvm6.X.FDep) := rfl
  have sw : ∀ p q, wellFormed (.seq p q) = (wellFormed p && wellFormed q) := fun _ _ => rfl
  have sf : ∀ p q, fixed (.seq p q) = (fixed p && fixed q) := fun _ _ => rfl
  have sh : ∀ p q, Lvm6.FD.hasOutF (.seq p q) = (Lvm6.FD.hasOutF p || Lvm6.FD.hasOutF q) := fun _ _ => rfl
  have sc : ∀ p q, cost (.seq p q) 0 = cost p 0 + cost q 0 + 1 := fun _ _ => rfl
  have ss : ∀ p q, sizeIR (.seq p q) = sizeIR p + sizeIR q + 1 := fun _ _ => rfl
  have hc := Lvm6.X.cost_cpsIR 0 fillTabBC
  have hs := Lvm6.X.sizeIR_cpsIR fillTabBC
  rw [fillTabBC_facts.2.2] at hc hs
  obtain ⟨d1, d2, d3, d4, d5⟩ := descB_checked
  rw [e, sw, sf, sh, sc, ss, (wellFormed_iff _).mpr (Lvm6.X.wf_cpsIR _), (fixed_iff _).mpr (Lvm6.X.noLoopT_cpsIR _),
    hasOutF_cpsIR, d1, d2, d3]
  exact ⟨rfl, rfl, rfl, by omega, by omega⟩

theorem descent_ok : Lvm6.XB.DescOkGB Desc.descBcC where
  wf := (wellFormed_iff _).mp descent_checked.1
  noLoopT := (fixed_iff _).mp descent_checked.2.1
  outs t := outs_zero _ t descent_checked.2.2.1
  cost t := by
    rw [cost_fixed _ _ ((fixed_iff _).mp descent_checked.2.1)]
    exact descent_checked.2.2.2.1

end Lvm6.Subfield32

end

-- Extractor obligations (`decOkBC_main`), `progCap` size bound (`sizeU2C`), and computation proof
-- (`computesU2C`) for the 2-branch compact extractor (`P17` fallback + `EV544-C5-232221` compact Shape B).

set_option autoImplicit false
set_option maxRecDepth 500000

namespace Lvm6.CombinedCert

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm.Bip (idxIR4TDyn wf_idxIR4TDyn idxIR4TDyn_eq_and_bounds)
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (DD)
open scoped NNReal ENNReal

abbrev descBcC := Lvm6.Subfield32.Desc.descBcC

theorem descOkGBcC : XB.DescOkGB Lvm6.CombinedCert.descBcC := Lvm6.Subfield32.descent_ok

theorem decOkBC_main : DecOkBC (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) where
  wf := ⟨wf_frontAllBC, Lvm6.CombinedCert.descOkGBcC.wf, wf_nodeOutIRBC⟩
  bounds c π L s hπ hq ht hInv hMem := by
    have hπ64 : π.size < 2 ^ 64 := lt_of_le_of_lt hπ (by simp only [outCap]; norm_num)
    let I := (extractorInput c π L).toArray
    have hI4 : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
    obtain ⟨hMc, hzc, -, -, hFlag⟩ := sizeCheckBC_sem I s hInv hπ64 hI4
    have hMemC : XB.mem6B + mpwX * (extractorInput c π L).length ≤ (semXIR I sizeCheckBC s).M.size := by
      rw [hzc]; exact hMem
    have hbFront : BoundsOk I (extractorInput c π L).length frontAllBC s := by
      rw [frontAllBC, boundsOk_seq]
      refine ⟨boundsOk_of_noLoopT' noLoop_sizeCheckBC _, ?_⟩
      rw [boundsOk_ite]
      generalize semXIR I sizeCheckBC s = sC at hMc hMemC hFlag ⊢
      by_cases hsz : isSizeBC π.size = true
      · have hFlag' : rd sC.M rIsSz ≠ 0 := by rw [hFlag, if_pos hsz]; decide
        rw [if_neg hFlag']
        have hSz : SizeBC π.size := (isSizeBC_iff _).mp hsz
        have hπ7 : π.size + 7 < 2 ^ 64 := by
          have := hSz.2; unfold pzBC shortFrontBytes payloadBytes at this; omega
        have hpL60 : posL π.size ≤ 2 ^ 60 := by
          have := hSz.2; unfold posL pzBC shortFrontBytes payloadBytes at *; omega
        have hpLRoom : pLSlot < sC.M.size := by
          have : pLSlot < XB.mem6B := by unfold pLSlot denseBase XB.mem6B; decide
          omega
        obtain ⟨hM0, hz0, -, hPL0⟩ := dynPLIR_sem I sC hMc hpLRoom hπ7 hI4
        have hPL0v : rd (semXIR I dynPLIR sC).M pLSlot = toWord (posL π.size) := by
          simpa using hPL0 pLSlot (by decide)
        let s0 := semXIR I dynPLIR sC
        have hlog := log_le_input c π L
        have hszB : bXB + L.length + L.length ≤ s0.M.size := by
          change bXB + L.length + L.length ≤ (semXIR I dynPLIR sC).M.size
          rw [hz0]; simp only [XB.mem6B, bXB, mpwX] at hMemC ⊢; omega
        obtain ⟨-, hbIdx⟩ := idxIR4TDyn_eq_and_bounds (bX := bXB) (pLAddr := pLSlot) (pL := posL π.size)
          (by decide) (by unfold pLSlot denseBase bXB; omega) (by unfold bXB; decide) hpL60
          c π L rfl hq ht s0 hM0 hszB hPL0v
        let s1 := semXIR I (idxIR4TDyn bXB pLSlot) s0
        have hM1 : Inv s1.M := inv_sem I (wf_idxIR4TDyn bXB pLSlot) hM0
        have hz1 : s1.M.size = sC.M.size := (size_sem ..).trans hz0
        let s2 := semXIR I recoverPrefixB s1
        have hM2 : Inv s2.M := inv_sem I wf_recoverPrefixB hM1
        have hz2 : s2.M.size = sC.M.size := (size_sem ..).trans hz1
        obtain ⟨hM3, hz3, -, hPL3⟩ := dynPLIR_sem I s2 hM2 (by rw [hz2]; exact hpLRoom) hπ7 hI4
        let s3 := semXIR I dynPLIR s2
        have hPL3v : rd s3.M pLSlot = toWord (posL π.size) := by simpa [s3] using hPL3 pLSlot (by decide)
        let s4 := semXIR I resetDenseB s3
        have hM4 : Inv s4.M := inv_sem I wf_resetDenseB hM3
        have hsz4 : chEnd ≤ s4.M.size := by
          have : chEnd ≤ XB.mem6B := by decide
          have hz4 : s4.M.size = sC.M.size := (size_sem ..).trans (hz3.trans hz2)
          omega
        have hPL4 : rd s4.M pLSlot = toWord (posL π.size) :=
          (resetHeapB I s3 pLSlot (by decide)).trans hPL3v
        have hmodel := virtualOf_model c π L s4 hSz.1 hM4 (resetScratchB I s3 hM3)
        have htabLen : tabBC.length ≤ 8192 := by rw [tabBC_length, chainOKB.2.1]; norm_num
        have hcb := bounds_denseChainDyn c π L nChB tabBC htabLen hSz.1 hq ht s4 hmodel hsz4 hPL4
        rw [frontBodyBC]
        exact ⟨boundsOk_of_noLoopT' noLoop_dynPLIR _, hbIdx, boundsOk_of_noLoopT' noLoop_recoverPrefixB _,
          boundsOk_of_noLoopT' noLoop_dynPLIR _, boundsOk_of_noLoopT' noLoop_resetDenseB _,
          hcb, boundsOk_of_noLoopT' noLoopT_readsIRBCDyn _⟩
      · rw [if_pos (by rw [hFlag, if_neg hsz])]; trivial
    rw [decBOfC]
    exact ⟨hbFront,
      boundsOk_of_noLoopT' Lvm6.CombinedCert.descOkGBcC.noLoopT _, boundsOk_of_noLoopT' noLoopT_nodeOutIRBC _⟩
  cost t := by
    have hf := cost_frontAllBC_le t
    have hd := Lvm6.CombinedCert.descOkGBcC.cost t
    have hout := cost_nodeOutIRBC t
    have e : cost (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) t =
        cost frontAllBC t + (cost Lvm6.CombinedCert.descBcC t + cost nodeOutIRBC t + 1) + 1 := rfl
    rw [e]
    have h48 : (2 : Nat) ^ 48 - 2 ^ 36 = 281406257233920 := by norm_num
    rw [h48]
    generalize cost frontAllBC t = cf at hf ⊢
    generalize cost Lvm6.CombinedCert.descBcC t = cd at hd ⊢
    generalize cost nodeOutIRBC t = co at hout ⊢
    omega
  outs t := by
    have h1 := outs_nodeOutIRBC t
    have h0 : outs frontAllBC t = 0 := outs_frontAllBC t
    simp only [decBOfC, outs, h0, Lvm6.CombinedCert.descOkGBcC.outs, outCap]
    omega

theorem sizeIR_nodeOutIRBC_tight : sizeIR nodeOutIRBC ≤ 100000 := outputSizes.1

theorem sizeIR_decBC : sizeIR (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) ≤ 716000 := by
  have h1 := sizeIR_frontAllBC
  have h2 : sizeIR Lvm6.CombinedCert.descBcC ≤ 345000 := Lvm6.Subfield32.descent_checked.2.2.2.2
  have h3 := sizeIR_nodeOutIRBC_tight
  rw [decBOfC, sizeIR_seq, sizeIR_seq]
  generalize sizeIR frontAllBC = a at h1 ⊢
  generalize sizeIR Lvm6.CombinedCert.descBcC = b at h2 ⊢
  generalize sizeIR nodeOutIRBC = c at h3 ⊢
  omega

set_option maxHeartbeats 3000000 in
theorem sizeIR_descX6D_tight : sizeIR (descX6 (LvD FDep) finX) ≤ 143000 := by decide +kernel

theorem sizeIR_layeredOut_tight : sizeIR Multiproof.SmallCaps.layeredOut ≤ 100000 := outputSizes.2

theorem sizeIR_dec6F_DD_tight : sizeIR (dec6F DD) ≤ 326000 := by
  have hn : nCh6 P17 = 1046 := nCh6_P17
  have hc : sizeIR (chain6At P17 pL6F) ≤ 42700 := by
    rw [chain6At, sizeIR_chainIR, tab6_length, hn]
    have hs : sizeIR sd6 ≤ 11 := by simp only [sd6, sizeIR, blkSteps, List.length_cons, List.length_nil]; norm_num
    generalize sizeIR sd6 = D at hs ⊢
    omega
  have h2 : sizeIR DD = sizeIR fillIR + sizeIR (descX6 (LvD FDep) finX) + 1 := sizeIR_seq _ _
  have h2a := sizeIR_fillIR
  have h2b := sizeIR_descX6D_tight
  have ho := sizeIR_layeredOut_tight
  rw [dec6F, frontIR6F, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_readsIR6F, sizeIR_idxIR6F]
  generalize sizeIR (chain6At P17 pL6F) = C at hc ⊢
  generalize sizeIR DD = b at h2 ⊢
  generalize sizeIR fillIR = fl at h2 h2a
  generalize sizeIR (descX6 (LvD FDep) finX) = dx at h2 h2b
  generalize sizeIR Multiproof.SmallCaps.layeredOut = lo at ho ⊢
  omega

theorem sizeU2C :
    (extXU2C DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)).body.size ≤ progCap := by
  refine sizeU2C_gen ?_
  have h1 := sizeIR_dec6F_DD_tight
  have h5 := Lvm6.CombinedCert.sizeIR_decBC
  generalize sizeIR (dec6F DD) = a at h1 ⊢
  generalize sizeIR (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) = decb at h5 ⊢
  omega

theorem computesU2C (A : Digest → Digest → Signed → Bool) :
    Computes (extXU2C DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC))
      (EXU2C A DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)) XB.fuel6B := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := haltsU2C X.descOk6_FDep Lvm6.CombinedCert.decOkBC_main c π L h1 h2 h3
  have hwf := wf_extIRU2C (wf_dec6F X.descOk6_FDep) Lvm6.CombinedCert.decOkBC_main.wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, XB.mem6B]; norm_num) hwf ho
  by_cases hS : isS π = true
  · rw [EXU2C, if_pos hS, if_pos ⟨h1, h2, h3⟩, Eden, ← hd]
  · rw [EXU2C, if_neg hS, ← edenU2C_W _ _ c π L (lt_of_le_of_lt h1 (by simp only [outCap]; norm_num))
      (by simpa using hS), Eden, ← hd]

end Lvm6.CombinedCert
