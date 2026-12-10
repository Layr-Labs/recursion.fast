import Lvm6XGlueCp
import Lvm6XNode
import MultiproofGeometry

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
