-- M-c11: one walk for many `getD` lookups into one list. The fill checks (`reqs2_ok`, `fillSources_late2`,
-- `fillTab2_lit`, stage 1's `fillTab_facts`) and the coded-slot checks (`codedSlots2_specs`, `codedSlots2_index`)
-- looked up a long list once per entry, each lookup walking from the list's head; through these lemmas the kernel
-- walks the list once (`walkD`), and the lookups' results are read off in order. Proof tools only: no definition the
-- verifier or the extractor runs uses them.

set_option autoImplicit false

universe u v w

namespace Multiproof.Walk

/-- The lookups `is` into `L`, by one walk: `c` is `L.drop k`; a lookup at or after `k` drops from `c`, one before
`k` starts again from `L`. (`walkD_eq`: the lookups `L.getD i d`.) -/
def walkD {α : Type u} (L : List α) (d : α) : List α → Nat → List Nat → List α
  | _, _, [] => []
  | c, k, i :: is =>
    (if k ≤ i then c.drop (i - k) else L.drop i).headD d ::
      walkD L d (if k ≤ i then c.drop (i - k) else L.drop i) i is

theorem headD_drop {α : Type u} (d : α) : ∀ (L : List α) (i : Nat), (L.drop i).headD d = L.getD i d
  | [], i => by rw [List.drop_nil, List.getD_nil]; rfl
  | _ :: _, 0 => by rw [List.drop_zero, List.getD_cons_zero]; rfl
  | _ :: L, i+1 => by rw [List.drop_succ_cons, List.getD_cons_succ]; exact headD_drop d L i

theorem walkD_eq {α : Type u} (L : List α) (d : α) :
    ∀ (is : List Nat) (k : Nat), walkD L d (L.drop k) k is = is.map (fun i => L.getD i d)
  | [], _ => rfl
  | i :: is, k => by
    have h : (if k ≤ i then (L.drop k).drop (i - k) else L.drop i) = L.drop i := by
      split
      · rw [List.drop_drop]; congr 1; omega
      · rfl
    rw [walkD, h, walkD_eq L d is i, headD_drop, List.map_cons]

/-- **The lookups of a map, by one walk.** -/
theorem map_getD_walk {α : Type u} {β : Type v} (L : List α) (d : α) (h : β → Nat) (rs : List β) :
    rs.map (fun r => L.getD (h r) d) = walkD L d L 0 (rs.map h) := by
  have e := walkD_eq L d (rs.map h) 0
  rw [List.drop_zero, List.map_map] at e
  exact e.symm

/-- **A check of every entry's lookup, by one walk.** -/
theorem all_getD_walk {α : Type u} {β : Type v} (L : List α) (d : α) (h : β → Nat) (g : α → β → Bool)
    (rs : List β) :
    rs.all (fun r => g (L.getD (h r) d) r) = ((walkD L d L 0 (rs.map h)).zip rs).all (fun p => g p.1 p.2) := by
  rw [← map_getD_walk]
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, List.zip_cons_cons, List.all_cons, ih]

/-- **A `flatMap` over every entry's lookup, by one walk.** -/
theorem flatMap_getD_walk {α : Type u} {β : Type v} {γ : Type w} (L : List α) (d : α) (h : β → Nat)
    (f : α → β → List γ) (rs : List β) :
    rs.flatMap (fun r => f (L.getD (h r) d) r) =
      ((walkD L d L 0 (rs.map h)).zip rs).flatMap (fun p => f p.1 p.2) := by
  rw [← map_getD_walk]
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, ih]

/-- A check `p x || q x` of every entry is the check `q` of the entries that fail `p`. -/
theorem all_or_filter {β : Type v} (p q : β → Bool) (l : List β) :
    l.all (fun x => p x || q x) = (l.filter (fun x => !p x)).all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.filter_cons, ih]
    cases p a <;> rfl

end Multiproof.Walk
