import ShortFrontChain
import Lvm6XTop

namespace ShortFrontAligned
open RecursionFast Lvm.X

theorem noTape_stores (b : Nat) (words : List Word) : noTape (storesIR b words) := by
  induction words generalizing b with
  | nil => trivial
  | cons w rest ih => exact ⟨⟨trivial, trivial⟩, ih _⟩

theorem DenseState.stores {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (tab : List Word) (cap : tab.length ≤ 8192)
    (size : chEnd ≤ s.M.size) : DenseState physical virtual (semXIR virtual (storesIR chB tab) s) := by
  have hs : chB + tab.length ≤ s.M.size := by unfold chB chEnd at *; omega
  have hw : chB + tab.length < 2^64 := by unfold chB; omega
  obtain ⟨_, preserves, inv, _⟩ := storesIR_sem virtual tab chB s h.inv (by decide) hs hw
  refine ⟨inv, h.tape.transfer ?_, ?_⟩
  · intro j _
    apply preserves
    · unfold denseBase cTmp; omega
    · unfold denseBase rAd4; omega
    · unfold denseBase rKd; omega
    · right; unfold denseBase chB; omega
  · exact ⟨(preserves _ (by decide) (by decide) (by decide) (Or.inl (by decide))).trans h.scratch.1,
      (preserves _ (by decide) (by decide) (by decide) (Or.inl (by decide))).trans h.scratch.2.1,
      (preserves _ (by decide) (by decide) (by decide) (Or.inl (by decide))).trans h.scratch.2.2⟩

theorem DenseState.seed {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size) :
    DenseState physical virtual (semXIR virtual Lvm6.X.sd6 s) := by
  have preserve := ((Lvm6.X.seedOK_sd6 virtual).2.2 s h.inv size).2.2
  have eq (r : Nat) (hlo : r < regs) (h1 : r ≠ rAd4) (h2 : r ≠ rKd) (h3 : r ≠ cTmp) :=
    Lvm.X.frame virtual Lvm6.X.sd6 s Lvm6.X.wf_sd6 h.inv r hlo (Lvm6.X.nw_sd6 r h1 h2 h3)
  refine ⟨inv_sem _ Lvm6.X.wf_sd6 h.inv, h.tape.transfer ?_, ?_⟩
  · intro j _
    apply preserve _ (denseRegion_high j)
    right
    unfold hB denseBase
    omega
  · exact ⟨(eq _ (by decide) (by decide) (by decide) (by decide)).trans h.scratch.1,
      (eq _ (by decide) (by decide) (by decide) (by decide)).trans h.scratch.2.1,
      (eq _ (by decide) (by decide) (by decide) (by decide)).trans h.scratch.2.2⟩

theorem denseChain_exact (physical virtual : Array Word) (s : St) (pL n : Nat) (tab : List Word)
    (hn : n < 2^11) (hTab : tab.length ≤ 8192) (h : DenseState physical virtual s)
    (size : chEnd ≤ s.M.size) :
    semXIR physical (denseChain pL n tab Lvm6.X.sd6) s =
      semXIR virtual (chainIR pL n tab Lvm6.X.sd6) s := by
  obtain ⟨countEq, countState⟩ := denseCnt_model physical virtual s pL h size
  let afterCnt := semXIR virtual (cntIR pL) s
  let afterTable := semXIR virtual (storesIR chB tab) afterCnt
  let afterSeed := semXIR virtual Lvm6.X.sd6 afterTable
  let start := semXIR virtual (.blk (startPs pL)) afterSeed
  have hC : chEnd ≤ afterCnt.M.size := by simpa only [afterCnt, size_sem] using size
  have hT : chEnd ≤ afterTable.M.size := by simpa only [afterTable, size_sem] using hC
  have seed := (countState.stores tab hTab hC).seed hT
  have good : DenseState physical virtual start := seed.block _ (by
    simp +decide [startPs, Prim.dst, separate, rWp, rEo, rPi, rTl, rTh, rTo, rMt, regs,
      rDensePos, rDenseTmp, rDenseAux])
  have hFinal : chEnd ≤ start.M.size := by simpa only [start, afterSeed, size_sem] using hT
  unfold denseChain chainIR
  simp only [semXIR_seq, countEq, sem_other_tape physical virtual (storesIR chB tab) (noTape_stores chB tab),
    sem_other_tape physical virtual Lvm6.X.sd6 (by exact ⟨trivial, trivial⟩),
    sem_other_tape physical virtual (.blk (startPs pL)) trivial]
  exact denseWords_exact physical virtual start n hn good hFinal

end ShortFrontAligned
