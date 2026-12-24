import ShortFrontReadValue
import ShortFrontMachine

namespace ShortFrontAligned
open RecursionFast Lvm.X

private theorem wf_tapeRead (d pos : Nat) (h : 4 ≤ d) : WF (readAt d pos) := by
  simp +decide [WF, readAt, Prim.dst, rA, h]

private theorem maskWord_reads (I : Array Word) (s : St) (width : Nat) (inv : Inv s.M) :
    Lvm.X.rd (semXIR I (maskWord width rE) s).M rE =
      Lvm.X.rd s.M rE &&& toWord (256 ^ width - 1) := by
  have reg := inv.1
  change 256 ≤ s.M.size at reg
  simp only [maskWord, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
  simp (disch := first | decide | (simp only [size_set, rDenseTmp, rE]; omega)) only
    [rd_set_self, rd_set_ne, XOp.eval]

private theorem alignPair_reads (I : Array Word) (s : St) (off : Nat)
    (inv : Inv s.M) (ho : 0 < off) (hm : off < 8) :
    Lvm.X.rd (semXIR I (alignPair rE off) s).M rE =
      (Lvm.X.rd s.M rE >>> (8 * off)) + (Lvm.X.rd s.M rDenseAux <<< (64 - 8 * off)) := by
  have reg := inv.1
  change 256 ≤ s.M.size at reg
  have hs : 8 * off < 64 := by omega
  have ht : 64 - 8 * off < 64 := by omega
  have hlow : (toWord (8 * off)).toNat % 64 = 8 * off := by
    rw [toNat_toWord (by omega), Nat.mod_eq_of_lt hs]
  have hhigh : (toWord (64 - 8 * off)).toNat % 64 = 64 - 8 * off := by
    rw [toNat_toWord (by omega), Nat.mod_eq_of_lt ht]
  simp only [alignPair, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
  simp (disch := first | decide | (simp only [size_set, rDenseTmp, rDenseAux, rE]; omega)) only
    [rd_set_self, rd_set_ne, XOp.eval, hlow, hhigh]

private theorem joinedWord_reads (I : Array Word) (s : St) (pos : Nat)
    (inv : Inv s.M) (fit : 5 + pos / 8 + 1 < 2^64) :
    Lvm.X.rd (semXIR I (joinedWord (pos % 8) (5 + pos / 8) rE) s).M rE =
      (if pos % 8 = 0 then I.getD (5 + pos / 8) 0
       else (I.getD (5 + pos / 8) 0 >>> (8 * (pos % 8))) +
         (I.getD (5 + pos / 8 + 1) 0 <<< (64 - 8 * (pos % 8)))) := by
  let tw := 5 + pos / 8
  let off := pos % 8
  let first : XIR := readAt rE tw
  let start := semXIR I first s
  have tfit : tw < 2^64 := by unfold tw; omega
  have orig := rd_readAt I s inv (d := rE) (pos := tw) (by decide) tfit
  have inv0 : Inv start.M := inv_sem _ (wf_tapeRead _ _ (by decide)) inv
  unfold joinedWord
  dsimp only
  by_cases aligned : off = 0
  · rw [if_pos aligned, if_pos aligned, orig]
  · rw [if_neg aligned, if_neg aligned, semXIR_seq, semXIR_seq]
    let second := semXIR I (readAt rDenseAux (tw + 1)) start
    have inv1 : Inv second.M := inv_sem _ (wf_tapeRead _ _ (by decide)) inv0
    have keep : Lvm.X.rd second.M rE = Lvm.X.rd start.M rE := by
      unfold second
      apply frame I _ start (wf_tapeRead _ _ (by decide)) inv0 rE (by decide)
      simp +decide [readAt, Writes, Prim.dst, rA, rDenseAux, rE]
    have aux := rd_readAt I start inv0 (d := rDenseAux) (pos := tw + 1) (by decide) fit
    rw [alignPair_reads I second off inv1 (Nat.pos_of_ne_zero aligned) (Nat.mod_lt pos (by decide)),
      keep, orig, aux]

theorem recoverWord_reads (I : Array Word) (s : St) (pos width : Nat)
    (inv : Inv s.M) (fit : 5 + pos / 8 + 1 < 2^64) :
    Lvm.X.rd (semXIR I (recoverWord pos width rE) s).M rE = restoredValue I pos width := by
  let join := joinedWord (pos % 8) (5 + pos / 8) rE
  have wf : WF join := by
    unfold join joinedWord
    dsimp only
    split <;> simp +decide [readAt, alignPair, WF, Prim.dst, rDenseTmp, rDenseAux, rA, rE]
  have hp := joinedWord_reads I s pos inv fit
  unfold recoverWord restoredValue
  dsimp only
  by_cases full : width = 8
  · rw [if_pos full, full, mask_word_eight, hp]
  · rw [if_neg full, semXIR_seq, maskWord_reads I _ width (inv_sem _ wf inv), hp]

end ShortFrontAligned
