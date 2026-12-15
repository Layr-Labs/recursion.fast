import Address180

/- If a key was already exposed, its entire opening must already have
   been present before the challenge, unless the corresponding address
   is damaged. This lemma does not presume a unique decoder everywhere. -/
open RecursionFast Addressed180 Risk180
namespace Wire180
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {A : Type} [Fintype A]

def indexKey (r : Route A) (e : ByteArray × Digest) := (r.atQ e.1, front e.2)
def nextKey (r : Route A) (q : ByteArray) (b : Bool) := if b then r.right q else r.left q

lemma earlier (r : Route A) (pre post : Log) (x e : ByteArray × Digest)
    (hx : x ∈ pre) (he : e ∈ pre ++ post) (hr : Exposed r x.1 x.2 (indexKey r e))
    (safe : (indexKey r e).1 ∉ damaged r (pre ++ post)) : e ∈ pre := by
  classical
  rcases List.mem_append.mp he with done | later
  · exact done
  obtain ⟨q,a⟩ := x
  obtain ⟨t,b⟩ := e
  obtain ⟨p,m,ep⟩ := List.append_of_mem hx
  obtain ⟨l,s,el⟩ := List.append_of_mem later
  exfalso
  apply safe
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,p,q,a,m ++ l,t,b,s,?_,rfl,hr⟩
  rw [ep,el]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

lemma uniq (r : Route A) (l : Log) (x e : ByteArray × Digest)
    (hx : x ∈ l) (he : e ∈ l) (h : indexKey r x = indexKey r e)
    (safe : (indexKey r x).1 ∉ damaged r l) : x = e := by
  classical
  by_contra ne
  obtain ⟨q,a⟩ := x
  obtain ⟨t,b⟩ := e
  obtain ⟨p,m,hp⟩ := List.append_of_mem hx
  subst l
  apply safe
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases List.mem_append.mp he with before | afterx
  · obtain ⟨k,w,hk⟩ := List.append_of_mem before
    refine ⟨k,t,b,w,q,a,m,?_,rfl,Or.inl h⟩
    rw [hk]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  · obtain ⟨k,w,hk⟩ := List.append_of_mem ((List.mem_cons.mp afterx).resolve_left (Ne.symm ne))
    refine ⟨p,q,a,k,t,b,w,?_,congrArg Prod.fst h,?_⟩
    · rw [hk]
      simp only [List.append_assoc,List.cons_append,List.nil_append]
    · rw [congrArg Prod.fst h]
      exact Or.inl h.symm

/-- A coherent descending opening, with each traversed key unmarked in the
full log. The first argument after r is the available portion of that log. -/
def walk (r : Route A) (l : Log) (badSet : Finset A) (u : A × Label) :
    List Bool → ByteArray → Prop
  | [], row => ∃ e ∈ l, indexKey r e = u ∧ u.1 ∉ badSet ∧ e.1 = row
  | b :: bs, row => ∃ e ∈ l, indexKey r e = u ∧ u.1 ∉ badSet ∧
      walk r l badSet (nextKey r e.1 b) bs row

theorem preexisting (r : Route A) (pre post : Log) (x : ByteArray × Digest)
    (hx : x ∈ pre) (u : A × Label) (path : List Bool) (row : ByteArray)
    (ref : Exposed r x.1 x.2 u)
    (o : walk r (pre ++ post) (damaged r (pre ++ post)) u path row) :
    walk r pre (damaged r (pre ++ post)) u path row := by
  induction path generalizing x u with
  | nil =>
    rw [walk] at o ⊢
    obtain ⟨e,he,rfl,safe,eq⟩ := o
    exact ⟨e,earlier r pre post x e hx he ref safe,rfl,safe,eq⟩
  | cons b bs ih =>
    rw [walk] at o ⊢
    obtain ⟨e,he,rfl,safe,rest⟩ := o
    have hm := earlier r pre post x e hx he ref safe
    refine ⟨e,hm,rfl,safe,ih e hm _ ?_ rest⟩
    cases b
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem uniqueRow (r : Route A) (l : Log) (u : A × Label) (path : List Bool) (a b : ByteArray)
    (x : walk r l (damaged r l) u path a) (y : walk r l (damaged r l) u path b) :
    a = b := by
  induction path generalizing u with
  | nil =>
    rw [walk] at x y
    obtain ⟨e,he,rfl,safe,ea⟩ := x
    obtain ⟨f,hf,hk,_,fb⟩ := y
    have t := uniq r l e f he hf hk.symm safe
    subst f
    exact ea.symm.trans fb
  | cons hd tl ih =>
    rw [walk] at x y
    obtain ⟨e,he,rfl,safe,ea⟩ := x
    obtain ⟨f,hf,hk,_,fb⟩ := y
    have t := uniq r l e f he hf hk.symm safe
    subst f
    exact ih _ ea fb

#print axioms Wire180.preexisting
#print axioms Wire180.uniqueRow
end
end Wire180
