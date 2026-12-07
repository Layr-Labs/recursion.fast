import SmallCapsReadRows
import SmallCapsMachineFacts

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open Multiproof.TruncatedMerkle

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (denseBase denseWords denseChain recoverList)

def FrontReady (M : Mem) (raw : Proof) (L : Log) : Prop :=
    (∀ i < 3, ∀ p < 2^ht6 i, ∀ t < occ6 i,
      rdK M (wB6 i+occ6 i*p+t) = (rows6 i L (cap6 raw i) p).getD t 0) ∧
    (∀ p < nCh6 P17, ∀ a, fmAns (fsQ6 P17 raw) zeroDL L p = some a → ∀ m < 4,
      rd M (ansB+4*p+m) = (packBytes a.toList).getD m 0) ∧
    (∀ j < 8697, rd M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord j) 0)

attribute [local irreducible] semXIR

theorem front_sem (c : Digest) (p raw : Proof) (L : Log) (s : St)
    (hRaw : raw.size = 208984) (hLow : 76424 ≤ p.size) (hHigh : p.size ≤ 331736)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (hSt : ¬ StateHit L) (hlabels : (L.map logicalAnswer).Nodup) (inv : Inv s.M) (room : bX6+L.length+L.length ≤ s.M.size)
    (slots : List ((Nat × Nat) × Nat))
    (loc : ∀ e ∈ slots, e.2 < 8697)
    (fit : ∀ e ∈ slots, ShortFrontAligned.SlotFits s.M.size e)
    (read : ∀ j < 8697, rd (semXIR (extractorInput c p L).toArray (recoverList slots)
      (semXIR (extractorInput c p L).toArray (idxIR4 bX6 (posL p.size)) s)).M (denseBase+j) =
      (packBytes raw.data.toList).getD (layoutWord j) 0)
    (cap : Nat → Nat) (hcap : ∀ i < 3, cap i+4*2^lv6 i < 2^62)
    (capWord : ∀ i < 3, ∀ j < 4*2^lv6 i, (extractorInput c p L).toArray.getD (cap i+j) 0 =
      (extractorInput c raw L).toArray.getD (capW6 i+j) 0) :
    let after := semXIR (extractorInput c p L).toArray (layeredFront (posL p.size) (recoverList slots) cap) s
    Inv after.M ∧ FrontReady after.M raw L := by
  let I := (extractorInput c p L).toArray
  let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
  let recovered := semXIR I (recoverList slots) indexed
  let reset := semXIR I resetDense recovered
  let chain := denseChain (posL p.size) (nCh6 P17) chainTable sd6
  let ready := semXIR I chain reset
  have idxInv : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
  have recInv : Inv recovered.M := inv_sem I (ShortFrontAligned.prefix_fold_wf slots) idxInv
  have resetInv : Inv reset.M := inv_sem I wf_reset recInv
  have readyInv : Inv ready.M := inv_sem I (ShortFrontAligned.wf_denseChain ..) resetInv
  have zi : indexed.M.size = s.M.size := size_sem ..
  have zr : recovered.M.size = s.M.size := (size_sem ..).trans zi
  have zz : reset.M.size = s.M.size := (size_sem ..).trans zr
  have zf : ready.M.size = s.M.size := (size_sem ..).trans zz
  have chainRoom : chEnd ≤ reset.M.size := by rw [zz]; exact (show chEnd ≤ bX6 by decide).trans (by omega)
  have data : ∀ j < 8697, rd reset.M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord j) 0 := by
    intro j hj
    rw [show rd reset.M (denseBase+j) = rd recovered.M (denseBase+j) from
      resetHeap I recovered _ (by change 256 ≤ 33488896+j; omega)]
    exact read j hj
  obtain ⟨answers,keeps⟩ := chain_recovered c p raw L reset (hRaw.trans (by decide +kernel))
    hLow hq ht hSt resetInv (resetScratch I recovered recInv) chainRoom data
  have same (j : Nat) (hj : regs ≤ j) (high : chEnd ≤ j) (outside : ∀ e ∈ slots, j ≠ denseBase+e.2) :
      rd ready.M j = rd indexed.M j := by
    rw [keeps j hj (Or.inr high), resetHeap I recovered j hj]
    exact ShortFrontAligned.recoverList_other I slots indexed idxInv (by simpa only [zi] using fit) j hj outside
  have indexRead : ∀ j < L.length, rd ready.M (bX6+j) = rd indexed.M (bX6+j) := by
    intro j _
    apply same
    · change 256 ≤ 2147483648+j; omega
    · change 16801792 ≤ 2147483648+j; omega
    · intro e he
      have h := loc e he
      change 2147483648+j ≠ 33488896+e.2
      omega
  have wordRead : ∀ j < 8697, rd ready.M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord j) 0 := by
    intro j hj
    rw [keeps _ (by change 256 ≤ 33488896+j; omega) (Or.inr (by change 16801792 ≤ 33488896+j; omega))]
    exact data j hj
  simp only [layeredFront, semXIR_seq]
  exact layeredReads_sem hlabels hRaw hHigh hq ht s ready inv room readyInv zf cap hcap capWord indexRead answers wordRead

end Multiproof.SmallCaps
