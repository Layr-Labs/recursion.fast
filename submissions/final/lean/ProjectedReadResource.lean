import ProjectedReadCols
set_option maxRecDepth 1200

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.X

theorem wf_walkPath (bX pL : Nat) (mode : Bool) (D : Nat) : WF (walkPath bX pL mode D) := by
  induction D generalizing mode with
  | zero => simp [walkPath, WF]
  | succ n ih => simp +decide [walkPath, WF, Prim.dst, crHc, wf_readNode, ih]

theorem nw_walkPath_counter (bX pL : Nat) (mode : Bool) (D : Nat) :
    ¬ Writes (walkPath bX pL mode D) crCp := by
  induction D generalizing mode with
  | zero => simp [walkPath, Writes]
  | succ n ih =>
    have hl := nw_readLook mode bX pL (show 117 ≤ crCp by decide)
    simp +decide [walkPath, Writes, Prim.dst, readNode, crGet, crChkPs, crChildPs, crLd4,
      trimRegister, crAd, crX, crQn, crTA, crB, crOk, rQ0, rQ1, rQ2, rQ3, crHc, crK, crCp]
    exact ⟨hl, ih true⟩

theorem wf_projectedReadIR (bX pL capW wB nPos D z occ : Nat) :
    WF (projectedReadIR bX pL capW wB nPos D z occ) := by
  have hl := nw_readLook (decide (0 < D)) bX pL (show 117 ≤ crCp by decide)
  simp +decide [projectedReadIR, projectedPos, crLd4, crCapGPs, readLeaf, crGet,
    crCopyBody, crCopyG, crZeroG, crZeroBody, WF, Writes, Prim.dst, crP, crOk, crX, crQn,
    crB, crTA, crWA, cr8, crMk, crCw, crNw, crCp, crNp, crV, crK, crQe, crAd, rQ0, rQ1, rQ2, rQ3,
    cTmp, regs, wf_readLook, wf_walkPath]
  exact ⟨nw_walkPath_counter bX pL false D, hl⟩

theorem noLoop_readLook (mode : Bool) (bX pL : Nat) : NoLoopT (readLook mode bX pL) := by
  cases mode <;> simp [readLook, lookIR4, lookProjectedIR, lookPre4, bsBody4, ansLtIR, cmpTWord,
    eqTWord, foundIR4, foundProjectedIR, eqProjectedWord, aposIR, readAt, NoLoopT]

theorem noLoop_walkPath (bX pL : Nat) (mode : Bool) (D : Nat) : NoLoopT (walkPath bX pL mode D) := by
  induction D generalizing mode with
  | zero => simp [walkPath, NoLoopT]
  | succ n ih => simp [walkPath, readNode, crLd4, crGet, trimRegister, NoLoopT, noLoop_readLook, ih]

theorem noLoop_projectedReadIR (bX pL capW wB nPos D z occ : Nat) :
    NoLoopT (projectedReadIR bX pL capW wB nPos D z occ) := by
  simp [projectedReadIR, projectedPos, crLd4, crGet, readLeaf, crCopyBody, crCopyG, crZeroG,
    crZeroBody, NoLoopT, noLoop_walkPath, noLoop_readLook]

theorem outs_readLook (mode : Bool) (bX pL t : Nat) : outs (readLook mode bX pL) t = 0 := by
  cases mode <;> simp [readLook, lookIR4, lookProjectedIR, lookPre4, bsBody4, ansLtIR, cmpTWord,
    eqTWord, foundIR4, foundProjectedIR, eqProjectedWord, aposIR, readAt, outs]

theorem outs_walkPath (bX pL : Nat) (mode : Bool) (D t : Nat) : outs (walkPath bX pL mode D) t = 0 := by
  induction D generalizing mode with
  | zero => simp [walkPath, outs]
  | succ n ih => simp [walkPath, readNode, crLd4, crGet, trimRegister, outs, outs_readLook, ih]

theorem outs_projectedReadIR (bX pL capW wB nPos D z occ t : Nat) :
    outs (projectedReadIR bX pL capW wB nPos D z occ) t = 0 := by
  simp [projectedReadIR, projectedPos, crLd4, crGet, readLeaf, crCopyBody, crCopyG, crZeroG,
    crZeroBody, outs, outs_walkPath, outs_readLook]


theorem sizes_readNode (bX pL : Nat) (mode : Bool) :
    sizeIR (readNode mode bX pL) = (if mode then 246 else 240) := by
  cases mode <;> rfl

theorem costs_readLook (bX pL t : Nat) (mode : Bool) :
    cost (readLook mode bX pL) t = (if mode then 6492 else 6486) := by
  cases mode
  · exact cr_cost_look bX pL t
  · simp only [readLook, if_true, lookProjectedIR, lookPre4, foundProjectedIR, eqProjectedWord,
      bsBody4, ansLtIR, cmpTWord, eqTWord, aposIR, ceil8Ps, readAt, cost, blkSteps,
      List.length_append, List.length_cons, List.length_nil]
    decide

theorem costs_readNode (bX pL t : Nat) (mode : Bool) :
    cost (readNode mode bX pL) t = (if mode then 6541 else 6535) := by
  simp only [readNode, costs_readLook, crLd4, crGet, crChkPs, crChildPs, trimRegister,
    cost, blkSteps, List.length_cons, List.length_nil]
  cases mode <;> decide

theorem sizes_readLeaf (bX pL : Nat) (mode : Bool) :
    sizeIR (readLeaf mode bX pL) = (if mode then 210 else 204) := by
  cases mode <;> rfl

theorem costs_readLeaf (bX pL t : Nat) (mode : Bool) :
    cost (readLeaf mode bX pL) t = (if mode then 6506 else 6500) := by
  simp only [readLeaf, costs_readLook, crGet, cost, blkSteps, List.length_cons, List.length_nil]
  cases mode <;> decide

theorem size_walkPath (bX pL D : Nat) (mode : Bool) :
    sizeIR (walkPath bX pL mode D) = 1 + 249 * D - (if D = 0 ∨ mode = true then 0 else 6) := by
  induction D generalizing mode with
  | zero => simp [walkPath,sizeIR,blkSteps]
  | succ n ih =>
    simp only [walkPath,sizeIR,sizes_readNode,ih, List.length_cons,List.length_nil,blkSteps]
    cases mode <;> simp <;> omega

theorem cost_walkPath (bX pL D t : Nat) (mode : Bool) :
    cost (walkPath bX pL mode D) t = 1 + 6544 * D - (if D = 0 ∨ mode = true then 0 else 6) := by
  induction D generalizing mode with
  | zero => simp [walkPath,cost,blkSteps]
  | succ n ih =>
    simp only [walkPath,cost,costs_readNode,ih,List.length_cons,List.length_nil,blkSteps]
    cases mode <;> simp <;> omega

theorem size_projectedReadIR (bX pL capW wB nPos D z occ : Nat) :
    sizeIR (projectedReadIR bX pL capW wB nPos D z occ) = 317 + 249 * D := by
  simp only [projectedReadIR,projectedPos,sizeIR,size_walkPath,sizes_readLeaf,crCapGPs,
    crLd4,crCopyG,crZeroG,crZeroBody,crCopyBody,blkSteps,List.length_cons,List.length_nil]
  cases D <;> simp <;> omega

theorem cost_projectedReadIR (bX pL capW wB nPos D z occ t : Nat)
    (hn : nPos < 2^64) (hz : z < 2^64) (ho : occ < 2^64) :
    cost (projectedReadIR bX pL capW wB nPos D z occ) t =
      14 + nPos * (6563 + 6544 * D + 9 * z + 25 * occ) := by
  simp only [projectedReadIR,projectedPos,cost,cost_walkPath,costs_readLeaf,crCapGPs,
    crLd4,crCopyG,crZeroG,crZeroBody,crCopyBody,blkSteps,List.length_cons,List.length_nil,
    toNat_toWord hn,toNat_toWord hz,toNat_toWord ho]
  cases D with
  | zero => simp; ring
  | succ n =>
    simp
    ring_nf
    rw [show 6545 + n * 6544 - 6 = 6539 + n * 6544 by omega]
    ring

end Multiproof.TruncatedMerkle
