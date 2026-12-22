import SmallCapsExtractChain
import SmallCapsCheckpointChain
import ShortFrontDenseShape

namespace Multiproof.SmallCaps
open ShortFrontAligned
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
set_option maxRecDepth 20000

theorem noLoop_denseReadAt (d pos : Nat) : NoLoopT (denseReadAt d pos) :=
  ⟨trivial, noLoop_denseInput ..⟩

theorem noLoop_denseCntBody : NoLoopT denseCntBody :=
  ⟨noLoop_denseInput .., trivial⟩

theorem noLoop_denseWord (n : Nat) : NoLoopT (denseWord n) := by
  simp [denseWord, denseQuery, lenIR, ansIR, lastIR, recIR, recPre, st4IR, nextIR,
    nextPre, stNext, NoLoopT, noLoop_denseInput]

theorem boundsOk_of_noLoopT {I : Array Word} {t : Nat} :
    ∀ {P : XIR}, NoLoopT P → ∀ s : St, BoundsOk I t P s
  | .blk _, _, _ => trivial
  | .load .., _, _ => trivial
  | .store .., _, _ => trivial
  | .input .., _, _ => trivial
  | .out _, _, _ => trivial
  | .seq _ _, h, s => ⟨boundsOk_of_noLoopT h.1 s, boundsOk_of_noLoopT h.2 _⟩
  | .ite _ _ _, h, s => by
    rw [boundsOk_ite]
    split
    · exact boundsOk_of_noLoopT h.2 s
    · exact boundsOk_of_noLoopT h.1 s
  | .loopK _ _ _ b, h, _ => fun _ _ => boundsOk_of_noLoopT (P := b) h _
  | .loopT .., h, _ => h.elim

private theorem between_tapes_loop_bound (I J : Array Word) (t c n : Nat)
    (cap : Aff) (p q : XIR) (s : St) (loopBound : BoundsOk J t (.loopT c n cap q) s)
    (h : NoLoopT p) (wf : WF p) :
    BoundsOk I t (.loopT c n cap p) s := by
  refine ⟨loopBound.1, fun j hj => ?_⟩
  exact boundsOk_of_noLoopT h _

theorem bounds_layeredChain (c : Digest) (p : Proof) (L : Log) (hs : logicalFront ≤ p.size)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (s : St)
    (h : DenseState (extractorInput c p L).toArray (extractorInput c (virtualOf p s) L).toArray s)
    (size : chEnd ≤ s.M.size) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length (denseChain (posL p.size) (nCh6 P17) chainTable sd6) s := by
  let I := (extractorInput c p L).toArray
  let v := virtualOf p s
  let J := (extractorInput c v L).toArray
  let t := (extractorInput c p L).length
  let pos := posL p.size
  have vt : (extractorInput c v L).length = t := tape_length_eq c p v L (virtualOf_size s hs)
  have loc : 5 + (v.size + 7) / 8 = pos := by
    rw [show v.size = p.size from virtualOf_size s hs]
    rfl
  have top : (extractorInput c v L).length ≤ 2^64 := vt.trans_le ht
  have wf : WF (chainIR pos (nCh6 P17) chainTable sd6) :=
    wf_chainIR pos (nCh6 P17) chainTable wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  have safe := safe_chainIR c v L loc hq top (nCh6 P17) chainTable (sd := sd6)
    ⟨trivial, trivial⟩ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  rw [vt] at safe
  have ref := boundsOk_of_safe safe wf s h.inv
  let start : XIR := .blk [.const rP (toWord (pos + 1))]
  let last : XIR := .blk [.const rKd (toWord (pos + 1)), .op .sub rCn5 rP rKd]
  let tail : XIR := .seq (storesIR chB chainTable) (.seq sd6 (.blk (startPs pos)))
  have startState : DenseState I J (semXIR J start s) := h.block _ (by
    simp +decide [Prim.dst, separate, rP, regs, rDensePos, rDenseTmp, rDenseAux])
  have eqStart :
      semXIR I (.seq start (denseReadAt rN pos)) s =
        semXIR J (.seq start (readAt rN pos)) s := by
    rw [semXIR_seq, semXIR_seq, sem_other_tape I J start trivial]
    exact denseReadAt_exact I J _ _ _ startState (by unfold separate; decide)
  have eqPre :
      semXIR I (.seq (denseCnt pos) tail) s = semXIR J (.seq (cntIR pos) tail) s := by
    have nt : noTape tail := ⟨noTape_stores chB chainTable, ⟨trivial, trivial⟩, trivial⟩
    calc
      _ = semXIR I tail (semXIR I (denseCnt pos) s) := semXIR_seq ..
      _ = semXIR I tail (semXIR J (cntIR pos) s) := congrArg (semXIR I tail) (denseCnt_model I J s pos h size).1
      _ = semXIR J tail (semXIR J (cntIR pos) s) := congrFun (sem_other_tape I J tail nt) _
      _ = _ := (semXIR_seq ..).symm
  change BoundsOk J t (.seq (.seq (cntIR pos) tail)
    (.loopT Lvm.X.rCC rCn5 ⟨0,1,1⟩ (wordIR (nCh6 P17)))) s at ref
  change BoundsOk I t (.seq (.seq (denseCnt pos) tail)
    (.loopT Lvm.X.rCC rCn5 ⟨0,1,1⟩ (denseWord (nCh6 P17)))) s
  rw [boundsOk_seq, eqPre]
  refine ⟨?_, between_tapes_loop_bound I J _ _ _ _ _ _ _ ref.2 (noLoop_denseWord _) (wf_denseWord _)⟩
  rw [boundsOk_seq]
  refine ⟨?_, boundsOk_of_noLoopT
    (show NoLoopT tail from ⟨noLoopT_storesIR .., ⟨trivial, trivial⟩, trivial⟩) _⟩
  change BoundsOk I t (.seq (.seq (.seq start (denseReadAt rN pos))
      (.loopT rCW rN ⟨0,1,5⟩ denseCntBody)) last) s
  rw [boundsOk_seq, boundsOk_seq, eqStart]
  have ct : BoundsOk J t (cntIR pos) s := ref.1.1
  refine ⟨⟨boundsOk_of_noLoopT (show NoLoopT (.seq start (denseReadAt rN pos)) from
    ⟨trivial, noLoop_denseReadAt ..⟩) _, between_tapes_loop_bound I J _ _ _ _ _ _ _ ct.1.2
      noLoop_denseCntBody wf_denseCntBody⟩, trivial⟩

end Multiproof.SmallCaps
