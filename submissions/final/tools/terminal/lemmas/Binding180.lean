import Shape180
import Replay180

/- A single decoder is chosen at the commitment cut. Quantify the positions
   on which an opening may differ from this choice, under height conditions.
   These height conditions are obligations of a protocol using the bound. -/
open RecursionFast Addressed180 Wire180 Width180 Late180 Frontier180 Shape180
open scoped NNReal
namespace Binding180
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

def branch (l : Log) (r : E) (t : Fin 256) (p : ℕ) (xs : Log) : Prop :=
  (r::xs) ⊆ l ∧ opens t p (front r.2) (octet r.1 2).val (r::xs)

open Classical in
def decode (pre : Log) (r : E) (t : Fin 256) (p : ℕ) : Log :=
  if h : ∃ xs, branch pre r t p xs then r :: Classical.choose h else []

lemma decoded {pre : Log} {r : E} {t : Fin 256} {p : ℕ} {xs : Log}
    (h : branch pre r t p xs) :
    decode pre r t p ⊆ pre ∧ opens t p (front r.2) (octet r.1 2).val (decode pre r t p) := by
  have he : ∃ ys, branch pre r t p ys := ⟨xs,h⟩
  rw [decode,dite_eq_left he]
  exact Classical.choose_spec he

/-- Two different preimages for one addressed label, both already present.
    This property is decided from the commitment prefix alone. -/
def ambiguous (pre : Log) (a : Address) : Prop :=
  ∃ x ∈ pre, ∃ y ∈ pre, x ≠ y ∧ wire.atQ x.1 = a ∧ indexKey wire x = indexKey wire y

lemma damage {pre post : Log} {a : Address} (h : ambiguous pre a) :
    a ∈ damaged wire (pre ++ post) := by
  obtain ⟨x,hx,y,hy,hne,rfl,he⟩ := h
  by_contra clean
  exact hne (uniq wire (pre ++ post) x y (List.mem_append_left _ hx)
    (List.mem_append_left _ hy) he clean)

lemma equalNode {l : Log} {x y : E} {t : Fin 256} {p h : ℕ} {v : Label}
    (hx : x ∈ l) (hy : y ∈ l) (hs : ¬ ambiguous l (wire.atQ x.1))
    (ax : located t p h x) (ay : located t p h y)
    (fx : front x.2 = v) (fy : front y.2 = v) : x = y := by
  by_contra hne
  exact hs ⟨x,hx,y,hy,hne,rfl,Prod.ext (ax.2.2.2.1.trans ay.2.2.2.1.symm) (fx.trans fy.symm)⟩

lemma unique {l xs ys : Log} {t : Fin 256} {p h : ℕ} {v : Label}
    (mx : xs ⊆ l) (my : ys ⊆ l)
    (safe : ∀ x ∈ xs, ¬ ambiguous l (wire.atQ x.1))
    (hx : opens t p v h xs) (hy : opens t p v h ys) : xs = ys := by
  induction h generalizing xs ys v with
  | zero =>
    cases xs <;> cases ys <;> try contradiction
    obtain ⟨ax,fx,rfl⟩ := hx
    obtain ⟨ay,fy,rfl⟩ := hy
    exact congrArg (fun x => [x]) (equalNode (List.cons_subset.mp mx).1
      (List.cons_subset.mp my).1 (safe _ List.mem_cons_self) ax ay fx fy)
  | succ h ih =>
    cases xs <;> cases ys <;> try contradiction
    obtain ⟨ax,fx,tx⟩ := hx
    obtain ⟨ay,fy,ty⟩ := hy
    obtain ⟨mx,rx⟩ := List.cons_subset.mp mx
    obtain ⟨my,ry⟩ := List.cons_subset.mp my
    obtain rfl := equalNode mx my (safe _ List.mem_cons_self) ax ay fx fy
    exact congrArg (List.cons _) (ih rx ry (fun e he => safe e (List.mem_cons_of_mem _ he)) tx ty)

lemma includeLoss {t : Fin 256} {j : ℕ} {a : Address} {S : Finset Address}
    (ha : a ∈ S) : lost t j {a} ⊆ lost t j S := by
  intro x hx
  obtain ⟨b,hb,h⟩ := Finset.mem_biUnion.mp hx
  rw [Finset.mem_singleton] at hb
  exact Finset.mem_biUnion.mpr ⟨b,hb.symm ▸ ha,h⟩

/-- All disagreements covered by the two height cutoffs. For an entirely
    old path, ambiguous addresses must be low. For a new path, every new
    answer must be low. The height limits j and k are independent. -/
def discord (pre post : Log) (r : E) (t : Fin 256) (j k p : ℕ) : Prop :=
  p < 2^32 ∧ ∃ xs, branch (pre ++ post) r t p xs ∧ r::xs ≠ decode pre r t p ∧
    ((r::xs) ⊆ pre → ∀ e ∈ r::xs, ambiguous pre (wire.atQ e.1) →
       (octet e.1 2).val ≤ j) ∧
    (∀ e ∈ r::xs, e ∈ post → (octet e.1 2).val ≤ k)

lemma splitLoss {pre post : Log} {r : E} {t : Fin 256} {j k p : ℕ}
    (h : discord pre post r t j k p) (outside : p ∉ lost t j (damaged wire (pre ++ post))) :
    extended pre post r t k p := by
  obtain ⟨hp,xs,⟨hm,ho⟩,ne,hj,hk⟩ := h
  refine ⟨hp,xs,hm,ho,?_,hk⟩
  intro he
  apply ne
  obtain ⟨md,od⟩ := decoded (xs := xs) (r := r) (pre := pre) (t := t) (p := p) ⟨he,ho⟩
  apply unique he md _ ho od
  intro e he' bad
  obtain ⟨i,ha⟩ := (consistent r le_rfl ho).2 e he'
  exact outside (includeLoss (damage bad) (inside hp ha (ha.2.1 ▸ hj he e he' bad)))

def excessLoss (l : Log) : Prop :=
  ∃ (pre post : Log) (i : ℕ) (r : E) (t : Fin 256) (j k : ℕ) (s : Finset ℕ),
    l = pre ++ post ∧ i < logCap ∧ pre[i]? = some r ∧
    (∀ p ∈ s, discord pre post r t j k p) ∧ 239 * 2^j + 2^k < s.card

theorem reduction (l : Log) (h : excessLoss l) :
    double l ∨ 240 ≤ (damaged wire l).card := by
  obtain ⟨pre,post,i,r,t,j,k,s,rfl,hi,hr,hs,hu⟩ := h
  by_cases big : 240 ≤ (damaged wire (pre ++ post)).card
  · exact Or.inr big
  let D := lost t j (damaged wire (pre ++ post))
  have hd : D.card ≤ 239 * 2^j :=
    (lost_le t j _).trans (Nat.mul_le_mul_right _ (by omega))
  have hsub := Finset.card_le_card (show s ⊆ D ∪ (s \ D) by
    intro a ha
    by_cases h : a ∈ D
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,h⟩))
  have hv := Finset.card_union_le D (s \ D)
  apply Or.inl
  apply large_double
  refine ⟨pre,post,i,r,t,k,s \ D,rfl,hi,hr,?_,by omega⟩
  intro a ha
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp ha
  exact promote (splitLoss (hs a hm) hn)

theorem bound {X : Type} (p : OProg X) (n : ℕ)
    (h : ∀ H, (p.queries H).length ≤ n) (hn : n ≤ logCap) :
    (prob (fun _ l => excessLoss l) p [] : ℝ) ≤ 65 * (n:ℝ)/2^141 := by
  apply le_trans _ (Late180.joint p n h hn)
  apply NNReal.coe_le_coe.mpr
  apply prob_mono
  exact fun _ l => reduction l

#print axioms splitLoss
#print axioms bound
end
end Binding180
