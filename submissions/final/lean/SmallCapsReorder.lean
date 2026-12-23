import Lvm6XGlueCp
import Lvm6XNode
import MultiproofGeometry

section
-- SmallCapsWordCopy
set_option autoImplicit false
set_option maxRecDepth 5000

namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6.X

structure CopySpan where
  src : Nat
  dst : Nat
  len : Nat
  deriving Repr, Inhabited

def copySpan (c : CopySpan) : XIR := scpIR c.len c.src 1 c.dst

def copySpans : List CopySpan → XIR
  | [] => .blk []
  | c :: cs => .seq (copySpan c) (copySpans cs)

def contains (span : CopySpan) (word : Nat) : Prop :=
  span.dst ≤ word ∧ word < span.dst + span.len

def goodSpan (lo hi : Nat) (span : CopySpan) : Prop :=
  regs ≤ span.src ∧ span.src + span.len ≤ lo ∧ lo ≤ span.dst ∧ span.dst + span.len ≤ hi

def lastSpan : List CopySpan → Nat → Option CopySpan
  | [], _ => none
  | c :: cs, word => (lastSpan cs word).orElse fun _ =>
    if c.dst ≤ word && word < c.dst + c.len then some c else none

theorem wf_copySpans (cs : List CopySpan) : WF (copySpans cs) := by
  induction cs with
  | nil => simp [copySpans, WF]
  | cons c cs ih => exact ⟨wf_scpIR .., ih⟩

theorem noLoopT_copySpans (cs : List CopySpan) : NoLoopT (copySpans cs) := by
  induction cs with
  | nil => trivial
  | cons c cs ih => exact ⟨noLoopT_scpIR .., ih⟩

theorem copySpans_size (cs : List CopySpan) : sizeIR (copySpans cs) ≤ 31 * cs.length + 1 := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    simp only [copySpans, sizeIR, copySpan, sizeIR_scpIR, List.length_cons, Nat.mul_succ]
    omega

theorem copySpans_outs (cs : List CopySpan) (t : Nat) : outs (copySpans cs) t = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [copySpans, copySpan, outs, outs_scpIR, ih]

theorem lastSpan_bounds {spans : List CopySpan} {word : Nat} {c : CopySpan}
    (h : lastSpan spans word = some c) : c ∈ spans ∧ contains c word := by
  induction spans with
  | nil => simp [lastSpan] at h
  | cons a as ih =>
    cases e : lastSpan as word with
    | none =>
      simp only [lastSpan, e, Option.orElse] at h
      split at h
      · rename_i he
        cases h
        exact ⟨by simp, by simpa [contains] using he⟩
      · contradiction
    | some a' =>
      simp only [lastSpan, e, Option.orElse, Option.some.injEq] at h
      obtain ⟨mem, he⟩ := ih (by simpa [h] using e)
      exact ⟨by simp [mem], he⟩

theorem copySpans_sem (I : Array Word) (spans : List CopySpan) (lo hi : Nat)
    (good : ∀ c ∈ spans, goodSpan lo hi c) (hr : regs ≤ lo) (hh : hi < 2 ^ 64)
    (s : St) (hm : Inv s.M) (hsize : hi ≤ s.M.size) :
    let out := semXIR I (copySpans spans) s
    Inv out.M ∧
    ∀ address, regs ≤ address →
      rd out.M address =
        match lastSpan spans address with
        | none => rd s.M address
        | some c => rd s.M (c.src + (address - c.dst)) := by
  induction spans generalizing s with
  | nil =>
    refine ⟨by simpa [copySpans, semXIR, runPrims] using hm, ?_⟩
    intro x _
    simp [copySpans, lastSpan, semXIR, runPrims]
  | cons c cs ih =>
    have here := good c (by simp)
    obtain ⟨hs, hsl, hd, hdl⟩ := here
    have bounds : ∀ j < c.len, c.dst + 1*j < s.M.size := by
      intro j hj; omega
    have disjoint : ∀ i < c.len, ∀ j < c.len, c.src + i ≠ c.dst + 1*j := by
      intro i hi j hj; omega
    obtain ⟨value, kept, inv⟩ := scpIR_sem I s hm (n := c.len) (src := c.src) (str := 1) (dst := c.dst)
      (by decide) (by omega) (by omega) hs (by omega) (by omega) bounds disjoint
    let mid := semXIR I (copySpan c) s
    have hsize' : hi ≤ mid.M.size := by
      rw [show mid.M.size = s.M.size by exact size_sem ..]
      exact hsize
    have tail := ih (fun a ha => good a (by simp [ha])) mid inv hsize'
    rw [copySpans, semXIR_seq]
    refine ⟨tail.1, fun a ha => ?_⟩
    have hrow := tail.2 a ha
    cases e : lastSpan cs a with
    | some last =>
      rw [e] at hrow
      simp only [lastSpan, e, Option.orElse]
      rw [hrow]
      have g := good last (by simp [(lastSpan_bounds e).1])
      have hg := (lastSpan_bounds e).2
      unfold goodSpan at g
      unfold contains at hg
      change rd (semXIR I (scpIR c.len c.src 1 c.dst) s).M (last.src + (a - last.dst)) = _
      apply kept _ (by omega)
      intro j hj
      omega
    | none =>
      rw [e] at hrow
      change rd (semXIR I (copySpans cs) mid).M a = rd mid.M a at hrow
      rw [hrow]
      simp only [lastSpan, e, Option.orElse]
      by_cases cond : c.dst ≤ a ∧ a < c.dst + c.len
      · have bit : (decide (c.dst ≤ a) && decide (a < c.dst + c.len)) = true := by
          simp [cond.1, cond.2]
        simp only [bit, if_true]
        change rd (semXIR I (scpIR c.len c.src 1 c.dst) s).M a = _
        have eq : c.dst + 1 * (a - c.dst) = a := by omega
        simpa only [eq] using value (a - c.dst) (by omega)
      · have bit : (decide (c.dst ≤ a) && decide (a < c.dst + c.len)) = false := by
          by_cases low : c.dst ≤ a
          · have high : ¬ a < c.dst + c.len := fun h => cond ⟨low,h⟩
            simp [high]
          · simp [low]
        simp only [bit, Bool.false_eq_true, if_false]
        change rd (semXIR I (scpIR c.len c.src 1 c.dst) s).M a = _
        apply kept _ ha
        intro j hj he
        apply cond
        omega

end Multiproof.SmallCaps

end

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6.X

/-- Scratch region for the row-major view of the signed child trace. -/
def canonicalBase : Nat := 2147352576

def streamWords : Nat := 51352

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
  [unchanged 0 16668] ++ groupSpans 16668 74 27 15 ++
  [unchanged 33466 33825] ++ groupSpans 33825 45 32 14 ++
  [unchanged 43680 44875] ++ groupSpans 44875 29 32 14 ++
  [unchanged 51226 streamWords]

def reorderChild : XIR := copySpans childCopies

def contiguous : Nat → List CopySpan → Nat → Bool
  | first, [], stop => first == stop
  | first, c :: cs, stop => (c.dst == first) && contiguous (first+c.len) cs stop

theorem copySpans_contiguous : contiguous canonicalBase childCopies (canonicalBase+streamWords) = true := by
  decide +kernel

theorem copySpans_good :
    (childCopies.all fun c => decide (goodSpan canonicalBase (canonicalBase+streamWords) c)) = true := by
  decide +kernel

theorem copySpans_count : childCopies.length = 2298 := by decide +kernel

theorem reorderChild_size : sizeIR reorderChild ≤ 71239 := by
  unfold reorderChild
  have count := copySpans_count
  have ht := copySpans_size childCopies
  rw [count] at ht
  exact ht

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
