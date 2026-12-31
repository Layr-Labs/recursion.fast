import SmallCapsMachineFacts
import ProjectedReadNoOut
import SmallCapsHeaderTape

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open Multiproof.TruncatedMerkle

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseBase denseWords)

/-- The raw proof a tape proof `p` stands for. A compact proof expands to `front0`, whose derived
words (zero in `front0`, all inside `[fillLo, fillHi)` or from `tailLo` on) the verifier fills while
it replays the transcript; `raw` is restored from the filled front. -/
inductive RawOf (p : Proof) : Proof → Prop
  | compact {raw front0 front : Proof} {opened : List ByteArray}
      (size : p.size = packedBytes) (expanded : expandFront p = some front0)
      (filled : Filled front0 front)
      (restored : Restored front raw opened) : RawOf p raw
  | fallback (size : p.size = answerFallbackBytes) : RawOf p (p.extract 0 rawBytes)

theorem RawOf.size {p raw : Proof} (h : RawOf p raw) : raw.size = 178272 := by
  cases h with
  | compact _ _ _ h => exact restored_size h
  | fallback size => rw [ByteArray.size_extract,size]; decide

theorem RawOf.packed_or_fallback {p raw : Proof} (h : RawOf p raw) :
    p.size = packedBytes ∨ p.size = answerFallbackBytes := by
  cases h with
  | compact h _ _ _ => exact Or.inl h
  | fallback h => exact Or.inr h

theorem RawOf.sizes {p raw : Proof} (h : RawOf p raw) : 76424 ≤ p.size ∧ p.size ≤ 289344 := by
  rcases h.packed_or_fallback with a|a <;> rw [a] <;> decide

theorem RawOf.header {p raw : Proof} (h : RawOf p raw) (c : Digest) (L : Log) {j : Nat} (hj : j < 15) :
    (extractorInput c p L).toArray.getD (5+j) 0 =
      (extractorInput c raw L).toArray.getD (5+j) 0 := by
  cases h with
  | compact size expanded filled restored =>
    exact compactHeaderWord c p _ _ _ L size expanded filled restored hj
  | fallback size => exact fallbackHeaderWord c p L size hj

theorem slots_bounded (slots : List (Nat × Nat)) (h : slots.length = 9384) :
    ∀ e ∈ slots.zipIdx, e.2 < 9384 := by
  intro e he
  obtain bounds := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)).1
  rwa [h] at bounds

theorem fallback_slots_bounded : ∀ e ∈ fallbackSlots, e.2 < 9384 := by
  intro e he
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp he
  exact List.mem_range.mp h

theorem noOut_layeredFront (pos : Nat) (R : XIR) (ok : FrontRecover R) (C : XIR)
    (chain : FrontChain C) (cap : Nat → Nat) : hasOut (layeredFront pos R C cap) = false := by
  simp only [layeredFront,layeredReads,hasOut,ok.noOut,chain.noOut, read6IR, hasOut_projectedReadIR]
  rfl

attribute [local irreducible] semXIR

end Multiproof.SmallCaps
