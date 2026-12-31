import ShortFrontChainModel
import LvmXDecCost

namespace ShortFrontAligned
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X

theorem wf_denseCntBody : WF denseCntBody := by
  exact ⟨wf_denseInput _ _ (by decide), by
    simp +decide [ceil8Ps, WF, Prim.dst, rP, rQL, rT1, rT2, rKc]⟩

theorem wf_denseCnt (p : Nat) : WF (denseCnt p) := by
  unfold denseCnt denseReadAt
  refine ⟨⟨⟨?_, ?_, wf_denseInput _ _ (by decide)⟩, ⟨by decide, by decide, by decide⟩,
    by decide, ?_, wf_denseCntBody⟩, ?_⟩
  · simp +decide [WF, Prim.dst, rP]
  · simp +decide [WF, Prim.dst, rA]
  · simp +decide [denseCntBody, denseInput, ceil8Ps, Writes, Prim.dst, rCW,
      rP, rQL, rT1, rT2, rKc, rDensePos, rDenseTmp, rDenseAux]
  · simp +decide [WF, Prim.dst, rKd, rCn5]

theorem wf_denseWord (N : Nat) : WF (denseWord N) := by
  simp +decide [denseWord, denseQuery, denseInput, lenIR, ansIR, ansPs, setSPs, lastIR,
    recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext, ceil8Ps, WF, Prim.dst,
    rWd, rWp, rEo, rQw, rMt, rTl, rTh, rTo, rPi, rZ, rKj, rAd4, rE, rS0,
    rS1, rS2, rS3, rKd, rMk5, rKc, rT2, cTmp, rDensePos, rDenseTmp, rDenseAux]

theorem not_writes_denseWord_rCC (N : Nat) : ¬ Writes (denseWord N) Lvm.X.rCC := by
  simp +decide [denseWord, denseQuery, denseInput, lenIR, ansIR, ansPs, setSPs, lastIR,
    recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext, ceil8Ps, Writes, Prim.dst,
    rWd, rWp, rEo, rQw, rMt, rTl, rTh, rTo, rPi, rZ, rKj, rAd4, rE, rS0, rS1,
    rS2, rS3, rKd, rMk5, rKc, rT2, cTmp, Lvm.X.rCC, rDensePos, rDenseTmp, rDenseAux]

theorem wf_denseChain (p n : Nat) (table : List Word) : WF (denseChain p n table sd6) := by
  refine ⟨⟨wf_denseCnt p, wf_storesIR _ _, wf_sd6, ?_⟩,
    ⟨by decide, by decide, by decide⟩, by decide, not_writes_denseWord_rCC n, wf_denseWord n⟩
  simp +decide [startPs, WF, Prim.dst, rWp, rEo, rPi, rTl, rTh, rTo, rMt]

private theorem denseStores_noOut : ∀ (b : ℕ) (ws : List Word), hasOut (storesIR b ws) = false
  | _, [] => rfl
  | b, _ :: ws => by simp only [storesIR, hasOut, denseStores_noOut (b + 1) ws, Bool.or_false]

theorem hasOut_denseChain (p n : Nat) (table : List Word) : hasOut (denseChain p n table sd6) = false := by
  simp [denseChain, denseCnt, denseCntBody, denseReadAt, denseWord, denseInput, denseQuery,
    hasOut, denseStores_noOut, lenIR, ansIR, lastIR, recIR, recPre, st4IR, nextIR, nextPre,
    stNext, sd6]

theorem outs_denseChain (p n : Nat) (table : List Word) (t : Nat) :
    outs (denseChain p n table sd6) t = 0 := by
  simp [denseChain, denseCnt, denseCntBody, denseReadAt, denseWord, denseInput, denseQuery,
    outs, outs_storesIR, lenIR, ansIR, lastIR, recIR, recPre, st4IR, nextIR, nextPre, stNext, sd6]

theorem cost_denseChain_le (p n : Nat) (table : List Word) (t : Nat) :
    cost (denseChain p n table sd6) t ≤ 128 + 9 * table.length + 240 * t := by
  simp only [denseChain, denseCnt, denseCntBody, denseReadAt, denseWord, denseInput, denseQuery,
    lenIR, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext,
    ceil8Ps, startPs, sd6, cost, cost_storesIR, blkSteps, List.length_cons, List.length_nil,
    List.length_append, Aff.eval, Nat.one_mul, Nat.div_one]
  norm_num; omega

theorem size_denseChain_le (p n : Nat) (table : List Word) :
    sizeIR (denseChain p n table sd6) ≤ 512 + 10 * table.length := by
  simp only [denseChain, denseCnt, denseCntBody, denseReadAt, denseWord, denseInput, denseQuery,
    lenIR, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext,
    ceil8Ps, startPs, sd6, sizeIR, size_storesIR, blkSteps, List.length_cons, List.length_nil,
    List.length_append, Aff.eval]
  norm_num; omega

end ShortFrontAligned
