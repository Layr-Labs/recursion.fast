import EVFillSem
import SmallCapsExtractWords
import SmallCapsS2Restore

set_option autoImplicit false
set_option maxRecDepth 24000

namespace EVFullFill
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X EVFillWire
open Multiproof
open Multiproof.SmallCaps (alignedWord)
open Multiproof.SmallCaps2 (frontWords2 fillLo2 fillHi2 tailLo2 Filled2)
open ShortFrontAligned (denseBase)
open EvChain (layoutWord2)

theorem word_range {j : Nat} (hj : j < frontWords2) :
    8 * layoutWord2 j + 8 ≤ 143864 := by
  change j < 6851 at hj
  unfold layoutWord2
  split_ifs <;> omega

theorem raw_slice {front raw : Proof} {op : List ByteArray}
    (h : SmallCapsS2.Restored front raw op) {j : Nat} (hj : j < frontWords2) :
    raw.extract (8*layoutWord2 j) (8*layoutWord2 j+8) = front.extract (8*j) (8*j+8) := by
  change j < 6851 at hj
  unfold layoutWord2
  split_ifs
  · have hit := SmallCapsS2.field_restored_at h (i := 0) (start := 0) (stop := 49752) (dest := 0)
      (off := 8*j) (len := 8) (by decide) (by omega) (by omega)
    simpa using hit
  · have hit := SmallCapsS2.field_restored_at h (i := 2) (start := 104952) (stop := 106664) (dest := 49752)
      (off := 8*(j+6900)) (len := 8) (by decide) (by omega) (by omega)
    rwa [show 49752+8*(j+6900)-104952 = 8*j by omega] at hit
  · have hit := SmallCapsS2.field_restored_at h (i := 4) (start := 140520) (stop := 143864) (dest := 51464)
      (off := 8*(j+11132)) (len := 8) (by decide) (by omega) (by omega)
    rwa [show 51464+8*(j+11132)-140520 = 8*j by omega] at hit

theorem restored_word {front raw : Proof} {op : List ByteArray}
    (h : SmallCapsS2.Restored front raw op) {j : Nat} (hj : j < frontWords2) :
    (packBytes raw.data.toList).getD (layoutWord2 j) 0 = (packBytes front.data.toList).getD j 0 := by
  have size : raw.size = 156920 := SmallCapsS2.restored_size h
  have len : front.size = 54808 := h.1
  have b := word_range hj
  have a : j < 6851 := hj
  rw [alignedWord raw (j := layoutWord2 j) (by omega), raw_slice h hj,
      alignedWord front (j := j) (by omega)]

theorem packed_word {front0 front raw : Proof} {op : List ByteArray}
    (f : Filled2 front0 front) (rest : SmallCapsS2.Restored front raw op)
    {j : Nat} (hj : j < frontWords2) (out : 8*j+8 ≤ fillLo2 ∨ (fillHi2 ≤ 8*j ∧ 8*j+8 ≤ tailLo2)) :
    (packBytes raw.data.toList).getD (layoutWord2 j) 0 = (packBytes front0.data.toList).getD j 0 := by
  have sz : front.size = 54808 := rest.1
  have sz0 := f.1
  have a : j < 6851 := hj
  rw [restored_word rest hj, alignedWord front (j := j) (by omega),
    alignedWord front0 (j := j) (by omega)]
  rcases out with head | mid
  · rw [f.2.1 _ _ head]
  · rw [f.2.2 _ _ mid.1 mid.2]

def RecoveredMid (M : Mem) (front0 : Proof) : Prop :=
  ∀ j, 5954 ≤ j → j < 6851 →
    rd M (denseBase+j) = (packBytes front0.data.toList).getD j 0

theorem ready_from_mid {M : Mem} {front0 front raw : Proof} {op : List ByteArray}
    (f : Filled2 front0 front) (rest : SmallCapsS2.Restored front raw op)
    (got : RecoveredMid M front0) : FrontWordsReady M raw := by
  intro j lo hi inFront
  rw [packed_word f rest inFront (.inr ⟨lo, hi⟩)]
  change 47632 ≤ 8*j at lo
  exact got j (by omega) inFront

attribute [local irreducible] semXIR actualCopies

theorem execute_restored (I : Array Word) (c : Digest) (L : Log) (s : St)
    {front0 front raw : Proof} {op : List ByteArray}
    (f : Filled2 front0 front) (rest : SmallCapsS2.Restored front raw op)
    (got : RecoveredMid s.M front0) (inv : Inv s.M) (space : 67108864 ≤ s.M.size) :
    let after := semXIR I layeredFillEV s
    (∀ e ∈ actualCopies, rd after.M e.2.2 = cpV (extractorInput c raw L).toArray s.M e) ∧
    (∀ y, regs ≤ y → y ∉ actualCopies.map (fun e => e.2.2) → rd after.M y = rd s.M y) ∧
    Inv after.M ∧ after.o = s.o ∧ after.M.size = s.M.size :=
  execute_fill I c raw L s (SmallCapsS2.restored_size rest) (ready_from_mid f rest got) inv space

end EVFullFill
