import Late180

/- A branch already available at the commitment cut can be ambiguous.
   Here we bound the additional branches created afterwards. -/
open RecursionFast Addressed180 Wire180 Width180 Late180
open scoped NNReal
namespace Frontier180
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

lemma extend {l : Log} {v z : Label} {path : List Move}
    (h : follows l v path z) (s : Log) : follows (l ++ s) v path z := by
  induction path generalizing v with
  | nil => exact h
  | cons m ms ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨e, he, ha, hv, h'⟩ := h
    exact ⟨e, List.mem_append_left _ he, ha, hv, ih h'⟩

lemma continueAt {l : Log} {v z : Label} {path : List Move} {e : E}
    (h : follows l v path z) (he : e ∈ l) (hz : front e.2 = z) (b : Bool) :
    follows l v (path ++ [(wire.atQ e.1,b)]) (child b e) := by
  induction path generalizing v with
  | nil => exact ⟨e,he,rfl,hz.trans (show v = z from h).symm,rfl⟩
  | cons m ms ih =>
    obtain ⟨a,c⟩ := m
    obtain ⟨x,hx,ha,hv,h'⟩ := h
    exact ⟨x,hx,ha,hv,ih h'⟩

lemma stable {l : Log} {i : ℕ} {e : E} (h : linked i l e) (s : Log) :
    linked i (l ++ s) e := by
  obtain ⟨r,hr,hp⟩ := h
  have hi : i < l.length := (List.getElem?_eq_some_iff.mp hr).choose
  exact ⟨r,(List.getElem?_append_left hi).trans hr, extend hp s⟩

lemma ordered {x y : E} {l : Log} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    ∃ a b c : Log, l = a ++ [x] ++ b ++ [y] ++ c ∨ l = a ++ [y] ++ b ++ [x] ++ c := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    rcases List.mem_cons.mp hx with rfl | hxrest
    · obtain ⟨b,c,h⟩ := List.append_of_mem ((List.mem_cons.mp hy).resolve_left (Ne.symm hne))
      exact ⟨[],b,c,Or.inl (by simp [h])⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · obtain ⟨b,c,h⟩ := List.append_of_mem hxrest
      exact ⟨[],b,c,Or.inr (by simp [h])⟩
    obtain ⟨a,b,c,h⟩ := ih hxrest hy
    exact ⟨z :: a,b,c,by simpa only [List.cons_append,List.cons.injEq,true_and] using h⟩

lemma makesDouble {i : ℕ} (hi : i < logCap) {pre : Log} {e f : E}
    (hx : linked i pre e) (hy : linked i pre f) (a b c : Log) :
    double (pre ++ (a ++ [e] ++ b ++ [f] ++ c)) := by
  refine ⟨i,hi,pre ++ a,b,c,e,f, by simp [List.append_assoc],stable hx a,?_⟩
  simpa only [List.append_assoc] using stable hy (a ++ [e] ++ b)

theorem one {pre post : Log} {i : ℕ} (hi : i < logCap) (ok : ¬ double (pre ++ post))
    {x y : E} (hx : x ∈ post) (hy : y ∈ post) (h : linked i pre x) (g : linked i pre y) :
    x = y := by
  by_contra ne
  obtain ⟨a,b,c,hord⟩ := ordered hx hy ne
  apply ok
  rcases hord with rfl | rfl
  · exact makesDouble hi h g a b c
  · exact makesDouble hi g h a b c

/-- A sequence of actual answers from the root downwards. At every row
    the path already taken agrees with the address in that row's query. -/
def chain (r : E) (v : Label) (path : List Move) : Log → Prop
  | [] => True
  | e :: es => route r.1 e.1 = path ∧ front e.2 = v ∧
      ∃ b : Bool, chain r (child b e) (path ++ [(wire.atQ e.1,b)]) es

lemma firstMissing {pre post : Log} {i : ℕ} {r : E} (hr : pre[i]? = some r)
    (xs : Log) (mem : xs ⊆ pre ++ post) {v : Label} {path : List Move}
    (hp : follows pre (front r.2) path v) (hc : chain r v path xs) (hm : ¬ xs ⊆ pre) :
    ∃ e ∈ xs, e ∈ post ∧ linked i pre e := by
  induction xs generalizing v path with
  | nil => exact (hm (List.nil_subset _)).elim
  | cons x xs ih =>
    obtain ⟨ha,hv,b,hc'⟩ := hc
    by_cases hx : x ∈ pre
    · have rest : ¬ xs ⊆ pre := fun h => hm (List.cons_subset.mpr ⟨hx,h⟩)
      obtain ⟨y,hy,hm',hl⟩ := ih (List.cons_subset.mp mem).2 (continueAt hp hx hv b) hc' rest
      exact ⟨y,List.mem_cons_of_mem _ hy,hm',hl⟩
    · have hpost := (List.mem_append.mp (List.cons_subset.mp mem).1).resolve_left hx
      exact ⟨x,List.mem_cons_self,hpost,r,hr, by rw [ha,hv]; exact hp⟩

/-- After a cut, every branch that needs even one more answer passes
    through the very same post-cut answer (if there are any such branches).
    Neither the cut nor the root index needs to be fixed in advance. -/
theorem funnel {pre post : Log} {i : ℕ} {r : E} (hi : i < logCap)
    (hr : pre[i]? = some r) (ok : ¬ double (pre ++ post)) :
    ∃ a : Address, ∀ xs : Log, xs ⊆ pre ++ post → chain r (front r.2) [] xs →
      (¬ xs ⊆ pre) → ∃ e ∈ xs, e ∈ post ∧ wire.atQ e.1 = a := by
  classical
  by_cases h : ∃ e ∈ post, linked i pre e
  · obtain ⟨e,he,hl⟩ := h
    refine ⟨wire.atQ e.1,?_⟩
    intro xs mem hc hm
    obtain ⟨x,hx,hp,hk⟩ := firstMissing hr xs mem (path := []) rfl hc hm
    exact ⟨x,hx,hp,by rw [one hi ok hp he hk hl]⟩
  · refine ⟨none,?_⟩
    intro xs mem hc hm
    obtain ⟨x,_,hp,hk⟩ := firstMissing hr xs mem (path := []) rfl hc hm
    exact (h ⟨x,hp,hk⟩).elim

/-- Consider newly reachable leaves with a correctly addressed path. Every
    answer after the cut along that path is assumed to have height at most k.
    The assumption is explicit, since the 180-bit experiment uses short labels
    even near the root. -/
def newLeaves (pre post : Log) (r : E) (t : Fin 256) (k : ℕ) (leaf : ℕ) : Prop :=
  ∃ xs : Log, xs ⊆ pre ++ post ∧ chain r (front r.2) [] xs ∧ (¬ xs ⊆ pre) ∧
    ∀ e ∈ xs, e ∈ post → leaf ∈ lost t k {wire.atQ e.1}

def large (l : Log) : Prop :=
  ∃ (pre post : Log) (i : ℕ) (r : E) (t : Fin 256) (k : ℕ) (s : Finset ℕ),
    l = pre ++ post ∧ i < logCap ∧ pre[i]? = some r ∧
    (∀ leaf ∈ s, newLeaves pre post r t k leaf) ∧ 2^k < s.card

theorem large_double (l : Log) (h : large l) : double l := by
  obtain ⟨pre,post,i,r,t,k,s,rfl,hi,hr,hs,hbig⟩ := h
  by_contra ok
  obtain ⟨a,hf⟩ := funnel hi hr ok
  have hsub : s ⊆ lost t k {a} := by
    intro x hx
    obtain ⟨xs,hm,hc,hn,hg⟩ := hs x hx
    obtain ⟨e,he,hp,rfl⟩ := hf xs hm hc hn
    exact hg e he hp
  have hle := (Finset.card_le_card hsub).trans (lost_le t k {a})
  rw [Finset.card_singleton,one_mul] at hle
  exact (not_lt.mpr hle) hbig

theorem bound {X : Type} (p : OProg X) (n : ℕ)
    (h : ∀ H, (p.queries H).length ≤ n) (hn : n ≤ logCap) :
    (prob (fun _ l => large l) p [] : ℝ) ≤ (n:ℝ)/2^141 := by
  apply le_trans _ (Late180.bound p n h hn)
  apply NNReal.coe_le_coe.mpr
  exact prob_mono (B := fun (_ : X) l => large l) (B' := fun _ l => double l)
    (fun _ l => large_double l) p []

#print axioms one
#print axioms funnel
#print axioms bound
end
end Frontier180
