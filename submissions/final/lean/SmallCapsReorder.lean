-- Modified by the submitting authors to reuse checked SmallCaps static plan facts.
import SmallCapsWordCopy

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6.X

/-- Scratch region for the row-major view of the signed child trace. -/
def canonicalBase : Nat := 2147352576

def streamWords : Nat := 51497

def mkCopy (source dest width : Nat) : CopySpan :=
  ⟨tB6 + source, canonicalBase + dest, width⟩

def unchanged (start stop : Nat) : CopySpan := mkCopy start start (stop-start)

def groupSpans (base count rowWords depth : Nat) : List CopySpan :=
  (List.range count).flatMap fun row =>
    (List.range (depth+1)).map fun layer =>
      let src := base + Geometry.layerWord count rowWords row layer
      let slot := if layer = 0 then 0 else 5 + rowWords + (layer-1)*13
      let dst := base + row*(5+rowWords+depth*13) + slot
      mkCopy src dst (if layer = 0 then 5+rowWords else 13)

instance goodSpanDec (lo hi : Nat) (span : CopySpan) : Decidable (goodSpan lo hi span) := by
  unfold goodSpan
  infer_instance

def childCopies : List CopySpan :=
  [unchanged 0 16752] ++ groupSpans 16752 78 54 14 ++
  [unchanged 35550 36007] ++ groupSpans 36007 47 64 11 ++
  [unchanged 45971 46389] ++ groupSpans 46389 30 32 10 ++
  [unchanged 51399 streamWords]

def reorderChild : XIR := copySpans childCopies

def contiguous : Nat → List CopySpan → Nat → Bool
  | first, [], stop => first == stop
  | first, c :: cs, stop => (c.dst == first) && contiguous (first+c.len) cs stop

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem copySpanChecks :
    (contiguous canonicalBase childCopies (canonicalBase+streamWords) = true) ∧
    ((childCopies.all fun c => decide (goodSpan canonicalBase (canonicalBase+streamWords) c)) = true) ∧
    (childCopies.length = 2068) ∧
    ((childCopies.map fun c => c.len).sum = 51497) := by
  decide +kernel

theorem copySpans_contiguous : contiguous canonicalBase childCopies (canonicalBase+streamWords) = true := copySpanChecks.1

theorem copySpans_good :
    (childCopies.all fun c => decide (goodSpan canonicalBase (canonicalBase+streamWords) c)) = true := copySpanChecks.2.1

theorem copySpans_count : childCopies.length = 2068 := copySpanChecks.2.2.1

theorem reorderChild_size : sizeIR reorderChild ≤ 71301 := by
  unfold reorderChild
  have count := copySpans_count
  have ht := copySpans_size childCopies
  rw [count] at ht
  exact ht.trans (by norm_num)

theorem contiguous_lookup {first stop address : Nat} {cs : List CopySpan}
    (ok : contiguous first cs stop = true) (inside : first ≤ address ∧ address < stop) :
    ∃ c ∈ cs, contains c address ∧ lastSpan cs address = some c := by
  induction cs generalizing first with
  | nil =>
    simp [contiguous] at ok
    omega
  | cons c cs ih =>
    simp only [contiguous, Bool.and_eq_true, beq_iff_eq] at ok
    by_cases lower : address < first+c.len
    · have noLater {d : CopySpan} (h : lastSpan cs address = some d) :
        first+c.len ≤ address := by
        have lowerOf : ∀ (rest : List CopySpan) (start : Nat),
            contiguous start rest stop = true → ∀ span ∈ rest, start ≤ span.dst := by
          intro rest
          induction rest with
          | nil => simp
          | cons x xs ih' =>
            intro start hs span hm
            simp only [contiguous, Bool.and_eq_true, beq_iff_eq] at hs
            rcases List.mem_cons.mp hm with rfl | hm
            · omega
            · have := ih' _ hs.2 _ hm; omega
        have m := lastSpan_bounds h
        have r := lowerOf cs _ ok.2 d m.1
        exact Nat.le_trans r m.2.1
      have none : lastSpan cs address = none := by
        cases e : lastSpan cs address with
        | none => rfl
        | some d => have := noLater e; omega
      have loc : contains c address := by unfold contains; omega
      refine ⟨c, by simp, loc, ?_⟩
      simp [lastSpan, none, loc.1, loc.2]
    · obtain ⟨span, hmem, loc, hlast⟩ := ih ok.2 (by omega)
      refine ⟨span, by simp [hmem], loc, ?_⟩
      simp [lastSpan, hlast]

theorem reorderChild_sem (I : Array Word) (s : St) (hs : Inv s.M)
    (hsize : canonicalBase+streamWords ≤ s.M.size) :
    let after := semXIR I reorderChild s
    Inv after.M ∧
    (∀ address, canonicalBase ≤ address → address < canonicalBase+streamWords →
      ∃ span ∈ childCopies, contains span address ∧ lastSpan childCopies address = some span ∧
        rd after.M address = rd s.M (span.src + (address-span.dst))) ∧
    (∀ address, regs ≤ address → (address < canonicalBase ∨ canonicalBase+streamWords ≤ address) →
      rd after.M address = rd s.M address) := by
  have hgood : ∀ c ∈ childCopies, goodSpan canonicalBase (canonicalBase+streamWords) c :=
    fun c hc => of_decide_eq_true (List.all_eq_true.mp copySpans_good c hc)
  obtain ⟨inv, sem⟩ := copySpans_sem I childCopies canonicalBase (canonicalBase+streamWords)
    hgood (by decide) (by decide) s hs hsize
  refine ⟨inv, ?_, ?_⟩
  · intro a ha hb
    obtain ⟨c, hmem, loc, last⟩ := contiguous_lookup copySpans_contiguous ⟨ha,hb⟩
    refine ⟨c, hmem, loc, last, ?_⟩
    have e := sem a (Nat.le_trans (by decide) ha)
    rwa [last] at e
  · intro a hr ha
    have hn : lastSpan childCopies a = none := by
      cases h : lastSpan childCopies a with
      | none => rfl
      | some c =>
        obtain ⟨hm,hc⟩ := lastSpan_bounds h
        have g := hgood c hm
        unfold goodSpan at g
        unfold contains at hc
        omega
    have v := sem a hr
    rwa [hn] at v

end Multiproof.SmallCaps
