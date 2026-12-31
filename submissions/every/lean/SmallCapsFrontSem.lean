import SmallCapsReadRows
import SmallCapsMachineFacts

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open Multiproof.TruncatedMerkle

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (denseBase denseWords denseChain recoverList)

/-- The front's memory after `layeredFront`: the caps' rows, the chain answers after the
checkpoint position `ckChain` and in front of `chainCut`, and the front words from byte `fillHi` on
and below `tailLo` (`fillHi ≤ 8*j`, `8*j+8 ≤ tailLo`). A compact proof carries neither the earlier
answers nor the derived words below `fillHi`, and neither the tail's words (from `tailLo` on) nor
the answers of the tail's positions (from `chainCut` on); the fill and the descent read none of
them. -/
def FrontReady (M : Mem) (raw : Proof) (L : Log) : Prop :=
    (∀ i < 3, ∀ p < 2^ht6 i, ∀ t < occ6 i,
      rdK M (wB6 i+occ6 i*p+t) = (rows6 i L (cap6 raw i) p).getD t 0) ∧
    (∀ p, ckChain < p → p < chainCut → ∀ a, fmAns (fsQ6 P17 raw) zeroDL L p = some a → ∀ m < 4,
      rd M (ansB+4*p+m) = (packBytes a.toList).getD m 0) ∧
    (∀ j, fillHi ≤ 8*j → 8*j+8 ≤ tailLo → j < 9384 →
      rd M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord j) 0)

attribute [local irreducible] semXIR

/-- The front, for a recover program `R` that restores the front words `known` (at least those from
`fillHi` on and below `tailLo`) and a chain program `C` that turns them into the answers after
`ckChain` and in front of `chainCut`. -/
theorem front_sem (c : Digest) (p raw : Proof) (L : Log) (s : St)
    (hRaw : raw.size = 178272) (hHigh : p.size ≤ 284368)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (hlabels : (L.map logicalAnswer).Nodup) (inv : Inv s.M) (room : bX6+L.length+L.length ≤ s.M.size)
    (R : XIR) (ok : FrontRecover R) (C : XIR) (wfC : WF C)
    (known : Nat → Prop) (late : ∀ j, fillHi ≤ 8*j → 8*j+8 ≤ tailLo → known j)
    (read : ∀ j < 9384, known j → rd (semXIR (extractorInput c p L).toArray R
      (semXIR (extractorInput c p L).toArray (idxIR4 bX6 (posL p.size)) s)).M (denseBase+j) =
      (packBytes raw.data.toList).getD (layoutWord j) 0)
    (chain : ∀ t : St, Inv t.M → ShortFrontAligned.DenseScratchZero t → chEnd ≤ t.M.size →
      (∀ j < 9384, known j →
        rd t.M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord j) 0) →
      (∀ i, ckChain < i → i < chainCut → ∀ a, fmAns (fsQ6 P17 raw) zeroDL L i = some a → ∀ m < 4,
        rd (semXIR (extractorInput c p L).toArray C t).M (ansB+4*i+m) =
          (packBytes a.toList).getD m 0) ∧
      (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
        rd (semXIR (extractorInput c p L).toArray C t).M y = rd t.M y))
    (cap : Nat → Nat) (hcap : ∀ i < 3, cap i+4*2^lv6 i < 2^62)
    (capWord : ∀ i < 3, ∀ j < 4*2^lv6 i, (extractorInput c p L).toArray.getD (cap i+j) 0 =
      (extractorInput c raw L).toArray.getD (capW6 i+j) 0) :
    let after := semXIR (extractorInput c p L).toArray (layeredFront (posL p.size) R C cap) s
    Inv after.M ∧ FrontReady after.M raw L := by
  let I := (extractorInput c p L).toArray
  let indexed := semXIR I (idxIR4 bX6 (posL p.size)) s
  let recovered := semXIR I R indexed
  let reset := semXIR I resetDense recovered
  let ready := semXIR I C reset
  have idxInv : Inv indexed.M := inv_sem I (wf_idxIR4 ..) inv
  have recInv : Inv recovered.M := inv_sem I ok.wf idxInv
  have resetInv : Inv reset.M := inv_sem I wf_reset recInv
  have readyInv : Inv ready.M := inv_sem I wfC resetInv
  have zi : indexed.M.size = s.M.size := size_sem ..
  have zr : recovered.M.size = s.M.size := (size_sem ..).trans zi
  have zz : reset.M.size = s.M.size := (size_sem ..).trans zr
  have zf : ready.M.size = s.M.size := (size_sem ..).trans zz
  have chainRoom : chEnd ≤ reset.M.size := by rw [zz]; exact (show chEnd ≤ bX6 by decide).trans (by omega)
  have data : ∀ j < 9384, known j →
      rd reset.M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord j) 0 := by
    intro j hj kept
    rw [show rd reset.M (denseBase+j) = rd recovered.M (denseBase+j) from
      resetHeap I recovered _ (by change 256 ≤ 33488896+j; omega)]
    exact read j hj kept
  obtain ⟨answers,keeps⟩ := chain reset resetInv (resetScratch I recovered recInv) chainRoom data
  have idxRoom : denseBase+denseWords ≤ indexed.M.size := by
    rw [zi]
    change 33488896+9553 ≤ s.M.size
    change 2147483648+L.length+L.length ≤ s.M.size at room
    omega
  have same (j : Nat) (hj : regs ≤ j) (high : chEnd ≤ j) (outside : denseBase+denseWords ≤ j) :
      rd ready.M j = rd indexed.M j := by
    rw [keeps j hj (Or.inr high), resetHeap I recovered j hj]
    exact ok.keep I indexed idxInv idxRoom j hj outside
  have indexRead : ∀ j < L.length, rd ready.M (bX6+j) = rd indexed.M (bX6+j) := by
    intro j _
    apply same
    · change 256 ≤ 2147483648+j; omega
    · change 16801792 ≤ 2147483648+j; omega
    · change 33488896+9553 ≤ 2147483648+j
      omega
  have wordRead : ∀ j, fillHi ≤ 8*j → 8*j+8 ≤ tailLo → j < 9384 →
      rd ready.M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord j) 0 := by
    intro j lo hi hj
    rw [keeps _ (by change 256 ≤ 33488896+j; omega) (Or.inr (by change 16801792 ≤ 33488896+j; omega))]
    exact data j hj (late j lo hi)
  simp only [layeredFront, semXIR_seq]
  exact layeredReads_sem hlabels hRaw hHigh hq ht s ready inv room readyInv zf cap hcap capWord indexRead answers wordRead

end Multiproof.SmallCaps
