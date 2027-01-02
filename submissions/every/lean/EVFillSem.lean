import EVFullFill
import LvmXComputes

set_option autoImplicit false
set_option maxRecDepth 24000

namespace EVFullFill

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X EVFill2 EVFillWire
open Multiproof.SmallCaps2 (fillHi2 tailLo2 frontWords2)
open ShortFrontAligned (denseBase)
open EvChain (layoutWord2 localOffset2)

def listedCopies := reqs2L.flatMap fun r =>
  cpOf (fillSources2.getD (r.1 - 4127) default) r.2

theorem copies_literal : actualCopies = listedCopies := by
  unfold actualCopies listedCopies
  rw [sources_match, fill_checks.2.2.2.1,
    flatMap_getD_drop allSrc default startEV cpOf reqs2L (requestLo startEV fill_checks.1),
    fill_checks.2.1, fill_checks.1]

def safeWord (e : Bool × Nat × Nat) : Bool :=
  let i := e.2.1
  let j := localOffset2 (8 * (i-5)) / 8
  e.1 || decide (5 ≤ i ∧ i - 5 < 19615 ∧ fillHi2 ≤ 8*j ∧ 8*j+8 ≤ tailLo2 ∧
    j < frontWords2 ∧ layoutWord2 j = i - 5)

theorem words_checked : actualCopies.all safeWord = true := by
  rw [copies_literal]
  decide +kernel

theorem relocation_dst (e : Bool × Nat × Nat) : (relocated e).2.2 = e.2.2 := by
  unfold relocated
  split <;> rfl

def FrontWordsReady (M : Mem) (raw : Proof) : Prop :=
  ∀ j, fillHi2 ≤ 8*j → 8*j+8 ≤ tailLo2 → j < frontWords2 →
    rd M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord2 j) 0

theorem relocation_read (I : Array Word) (c : Digest) (raw : Proof) (L : Log) (s : St)
    (sz : raw.size = 156920) (ready : FrontWordsReady s.M raw)
    (e : Bool × Nat × Nat) (he : e ∈ actualCopies) :
    cpV I s.M (relocated e) = cpV (extractorInput c raw L).toArray s.M e := by
  rcases e with ⟨b,src,dst⟩
  cases b
  · have chk := List.all_eq_true.mp words_checked _ he
    simp only [safeWord, Bool.false_or, decide_eq_true_eq] at chk
    obtain ⟨lo, below, mid, stop, bound, offset⟩ := chk
    let j := localOffset2 (8 * (src - 5)) / 8
    change rd s.M (denseBase+j) = (extractorInput c raw L).toArray.getD src 0
    have arr : ∀ (xs : List Word) (k : Nat), xs.toArray.getD k 0 = xs.getD k 0 := by
      intro xs k
      simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    have ih : src-5 < (raw.size+7)/8 := by omega
    have q := tape_getD_proof c raw L ih
    rw [show 5 + (src-5) = src by omega] at q
    rw [ready j mid stop bound, arr, q]
    change layoutWord2 j = src-5 at offset
    rw [offset, ← List.getD_eq_getElem _ 0]
  · rfl

attribute [local irreducible] semXIR cpsIR actualCopies copiesEV

theorem execute_fill (I : Array Word) (c : Digest) (raw : Proof) (L : Log) (s : St)
    (sz : raw.size = 156920) (ready : FrontWordsReady s.M raw)
    (inv : Inv s.M) (space : 67108864 ≤ s.M.size) :
    let after := semXIR I layeredFillEV s
    (∀ e ∈ actualCopies, rd after.M e.2.2 = cpV (extractorInput c raw L).toArray s.M e) ∧
    (∀ y, regs ≤ y → y ∉ actualCopies.map (fun e => e.2.2) → rd after.M y = rd s.M y) ∧
    Inv after.M ∧ after.o = s.o ∧ after.M.size = s.M.size := by
  dsimp only
  obtain ⟨writes, keep, valid, sameOut, sameSize⟩ := cpsIR_sem I 33554432 67108864
    copiesEV s inv space copy_checks.1 relocated_ok.2.2.1
  refine ⟨?_, ?_, valid, sameOut, sameSize⟩
  · intro e he
    have mem : relocated e ∈ copiesEV := by
      rw [← deployed_map]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    have hit := writes _ mem
    rw [relocation_dst] at hit
    exact hit.trans (relocation_read I c raw L s sz ready e he)
  · intro y hy missing
    apply keep y hy
    rw [← deployed_map, List.map_map]
    simpa only [Function.comp_def, relocation_dst] using missing

theorem size_and_cost (t : Nat) :
    sizeIR layeredFillEV ≤ 1138 ∧ cost layeredFillEV t ≤ 1138 := by
  have a := sizeIR_cpsIR copiesEV
  have b := cost_cpsIR t copiesEV
  rw [relocated_ok.2.1] at a b
  exact ⟨a,b⟩

end EVFullFill
