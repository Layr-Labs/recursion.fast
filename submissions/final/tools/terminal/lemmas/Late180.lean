import Width180
import Cover180

/- Every addressed path to a newly sampled answer charges the root's
   budget, even if the intermediate nodes are not uniquely decodable. -/
namespace Late180
open RecursionFast Addressed180 Wire180 Width180 Excess180
open scoped NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

lemma route_simple (r q : ByteArray) : ((route r q).map Prod.fst).Nodup := by
  unfold route
  rw [List.map_map]
  apply List.Nodup.map_on _ (List.nodup_reverse.mpr List.nodup_range)
  intro i hi j hj he
  rw [List.mem_reverse, List.mem_range] at hi hj
  have h := (octet r 2).isLt
  simp only [Function.comp_apply,key,Option.some.injEq,Prod.mk.injEq] at he
  have he' := congrArg Fin.val he.2.1
  change ((octet q 2).val+i+1)%256 = ((octet q 2).val+j+1)%256 at he'
  change (octet r 2).val < 256 at h
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he'
  omega

lemma repeats_mono (l s : Log) : repeats l ≤ repeats (l ++ s) := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s e ih =>
    obtain ⟨q,a⟩ := e
    rw [← List.append_assoc,more]
    exact ih.trans (Nat.le_add_right _ _)

lemma hits_mono (p : Pair180.Plan) (l s : Log) :
    Pair180.hits p l ≤ Pair180.hits p (l ++ s) := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s e ih =>
    obtain ⟨q,a⟩ := e
    rw [← List.append_assoc,Pair180.next]
    exact ih.trans (Nat.le_add_right _ _)

/-- The answer matches an existing demand along some branch from the
specified log entry. Intermediate choices use only the preceding log. -/
def linked (i : ℕ) (l : Log) (e : E) : Prop :=
  ∃ r, l[i]? = some r ∧ follows l (front r.2) (route r.1 e.1) (front e.2)

lemma linked_hit {i : ℕ} {l : Log} {e : E} (hl : repeats l < 8192)
    (h : linked i l e) :
    Pair180.hits (capped i) (l ++ [e]) = Pair180.hits (capped i) l + 1 := by
  obtain ⟨r,hr,hp⟩ := h
  have hm : front e.2 ∈ capped i l e.1 := by
    simp only [capped, hl, ↓reduceIte, active, hr]
    exact allPaths l l {front r.2} _ _ _ (route_simple _ _) (fun _ h _ => h)
      (Finset.mem_singleton_self _) hp
  rw [Pair180.next, ite_eq_left hm]

def double (l : Log) : Prop :=
  ∃ i < logCap, ∃ (a b c : Log) (e f : E), l = ((a ++ [e] ++ b) ++ [f]) ++ c ∧
    linked i a e ∧ linked i (a ++ [e] ++ b) f

lemma double_bad {X : Type} (x : X) (l : Log) (h : double l) : overflow x l := by
  by_cases hx : 8192 ≤ repeats l
  · exact Or.inl hx
  obtain ⟨i, hi, a,b,c,e,f,rfl,h1,h2⟩ := h
  refine Or.inr ⟨i,Finset.mem_range.mpr hi,?_⟩
  have u := repeats_mono (a ++ [e] ++ b ++ [f]) c
  have v := repeats_mono (a ++ [e] ++ b) [f]
  have w := repeats_mono (a ++ [e]) b
  have y := repeats_mono a [e]
  have j := linked_hit (by omega) h1
  have k := linked_hit (by omega) h2
  have m := hits_mono (capped i) (a ++ [e]) b
  have n := hits_mono (capped i) (a ++ [e] ++ b ++ [f]) c
  unfold Pair180.bad
  omega

theorem bound {X : Type} (p : OProg X) (n : ℕ)
    (h : ∀ H, (p.queries H).length ≤ n) (hn : n ≤ logCap) :
    (prob (fun _ l => double l) p [] : ℝ) ≤ (n:ℝ)/2^141 := by
  apply le_trans _ (Width180.adaptive p n h hn)
  apply NNReal.coe_le_coe.mpr
  exact prob_mono (B := fun (_ : X) l => double l) (B' := overflow) double_bad p []

theorem joint {X : Type} (p : OProg X) (n : ℕ)
    (h : ∀ H, (p.queries H).length ≤ n) (hn : n ≤ logCap) :
    (prob (fun _ l => double l ∨ 240 ≤ (damaged wire l).card) p [] : ℝ) ≤
      65 * (n:ℝ)/2^141 := by
  have u := prob_or_le (fun (_ : X) l => double l) (fun _ l => 240 ≤ (damaged wire l).card) p []
  apply le_trans (NNReal.coe_le_coe.mpr u)
  rw [NNReal.coe_add]
  apply (add_le_add (bound p n h hn) (wireBound p n h hn)).trans
  exact le_of_eq (by ring)

#print axioms route_simple
#print axioms bound
#print axioms joint
end
end Late180
