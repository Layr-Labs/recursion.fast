import PackedBundle0137Part1

set_option autoImplicit false

namespace Multiproof.Plan

open RecursionFast Lvm Lvm.Replay Lvm6.Q

/-- Lookup of the signed trace in the order used by the mathematical verifier. -/
def toCanonical (n : Nat) (signedIndex : Nat → Nat) (tr : Trace) : Trace :=
  let src := tr.toArray
  (List.range n).map fun i => src.getD (signedIndex i) default

@[simp] theorem toCanonical_length (n : Nat) (f : Nat → Nat) (tr : Trace) :
    (toCanonical n f tr).length = n := by simp [toCanonical]

theorem toCanonical_at (n : Nat) (f : Nat → Nat) (tr : Trace) {i : Nat} (hi : i < n) :
    (toCanonical n f tr).getD i default = tr.getD (f i) default := by
  rw [toCanonical, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, Array.getD_eq_getD_getElem?,
    List.getElem?_toArray, ← List.getD_eq_getElem?_getD]

structure ScheduleMap (P S : List PE6) (f parent : Nat → Nat) : Prop where
  indices : ∀ i < P.length, f i < S.length
  sameEntry : ∀ i < P.length, S.getD (f i) default = P.getD i default
  zero : f 0 = 0
  fsRef : ∀ i < P.length, ∀ st g, (P.getD i default).k = .fs st g → st < P.length ∧ f st = st
  nodeRefs : ∀ i < P.length, ∀ pd sh hh lvl cap, (P.getD i default).k = .node pd sh hh lvl cap →
    pd < P.length ∧ f pd = pd ∧ i ≠ 0 ∧ f (i - 1) = parent (f i) ∧
      (∀ a b c, cap = some (a, b, c) → a < P.length ∧ f a = a)

theorem canonical_linked {P S : List PE6} {f parent : Nat → Nat} {c : Digest} {tr : Trace}
    (layout : ScheduleMap P S f parent) (h : LinkOkMapped parent S c tr) :
    LinkOk6 P c (toCanonical P.length f tr) := by
  constructor
  · simp
  · intro i hi
    simp only [toCanonical_length] at hi
    have link := h.2 (f i) (by rw [h.1]; exact layout.indices i hi)
    rw [layout.sameEntry i hi] at link
    have asks : ∀ j < P.length, qOf (toCanonical P.length f tr) j = qOf tr (f j) := by
      intro j hj
      exact congrArg Prod.fst (toCanonical_at _ _ _ hj)
    have answers : ∀ j < P.length, aOf (toCanonical P.length f tr) j = aOf tr (f j) := by
      intro j hj
      exact congrArg Prod.snd (toCanonical_at _ _ _ hj)
    have hfirst : aOf (toCanonical P.length f tr) 0 = aOf tr 0 := by rw [answers 0 (by omega), layout.zero]
    refine ⟨by rw [asks i hi]; exact link.1, ?_⟩
    have main := link.2
    cases e : (P.getD i default).k with
    | q0 => rw [e] at main; simpa only [asks i hi] using main
    | seed => rw [e] at main; simpa only [asks i hi, hfirst] using main
    | fs st g =>
      have ref := layout.fsRef i hi st g e
      rw [e] at main
      simpa only [asks i hi, answers st ref.1, ref.2] using main
    | leaf => trivial
    | node pd sh ht lvl cap =>
      have ⟨hpd, epd, hi0, ep, hcap⟩ := layout.nodeRefs i hi pd sh ht lvl cap e
      have pos : posOf (toCanonical P.length f tr) pd sh ht = posOf tr pd sh ht := by
        simp only [posOf, answers pd hpd, epd]
      rw [e] at main
      refine ⟨?_, ?_⟩
      · simpa only [pos, asks i hi, answers (i - 1) (by omega), ep] using main.1
      · rcases cap with _ | ⟨ce, co, path⟩
        · trivial
        · obtain ⟨hle, eq⟩ := hcap ce co path rfl
          simpa only [pos, answers i hi, asks ce hle, eq] using main.2

end Multiproof.Plan
