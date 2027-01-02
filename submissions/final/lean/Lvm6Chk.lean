set_option autoImplicit false
namespace Lvm6.Node
structure Chk (P : Prop) where
  b : Bool
  sound : b = true → P
namespace Chk
variable {P Q : Prop}
def dec (P : Prop) [Decidable P] : Chk P := ⟨decide P, of_decide_eq_true⟩
def ofBool (b : Bool) (h : b = true → P) : Chk P := ⟨b, h⟩
def and (a : Chk P) (c : Chk Q) : Chk (P ∧ Q) :=
  ⟨a.b && c.b, fun h ↦ ⟨a.sound (Bool.and_eq_true_iff.mp h).1, c.sound (Bool.and_eq_true_iff.mp h).2⟩⟩
def map (f : P → Q) (a : Chk P) : Chk Q := ⟨a.b, fun h ↦ f (a.sound h)⟩
def all {α : Type} {p : α → Prop} (l : List α) (f : ∀ a, Chk (p a)) : Chk (∀ a ∈ l, p a) :=
  ⟨l.all fun a ↦ (f a).b, fun h a ha ↦ (f a).sound (List.all_eq_true.mp h a ha)⟩
def below {p : Nat → Prop} (n : Nat) (f : ∀ i, Chk (p i)) : Chk (∀ i < n, p i) :=
  (all (List.range n) f).map fun h i hi ↦ h i (List.mem_range.mpr hi)
end Chk
structure Reg where
  base : Nat
  size : Nat
  deriving DecidableEq, Repr
def Reg.Has (r : Reg) (n : Nat) : Prop := r.base ≤ n ∧ n < r.base + r.size
def chainB : Nat → List Reg → Nat → Bool
  | lo, [], N => decide (lo ≤ N)
  | lo, r :: rs, N => decide (lo ≤ r.base) && chainB (r.base + r.size) rs N
theorem chainB_le : ∀ {lo : Nat} {rs : List Reg} {N : Nat}, chainB lo rs N = true → lo ≤ N
  | _, [], _, h => of_decide_eq_true h
  | _, r :: rs, _, h => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    have := chainB_le h.2
    omega
theorem chainB_mem : ∀ {lo : Nat} {rs : List Reg} {N : Nat}, chainB lo rs N = true →
    ∀ r ∈ rs, lo ≤ r.base ∧ r.base + r.size ≤ N
  | _, [], _, _, r, hr => by cases hr
  | lo, r' :: rs, N, h, r, hr => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨h.1, chainB_le h.2⟩
    · have := chainB_mem h.2 r hr
      omega
theorem chainB_pairwise : ∀ {lo : Nat} {rs : List Reg} {N : Nat}, chainB lo rs N = true →
    rs.Pairwise fun r s ↦ r.base + r.size ≤ s.base
  | _, [], _, _ => List.Pairwise.nil
  | _, r :: rs, _, h => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons (fun s hs ↦ (chainB_mem h.2 s hs).1) (chainB_pairwise h.2)
theorem Reg.disjoint {lo N : Nat} {rs : List Reg} (h : chainB lo rs N = true) {i j : Nat} (hij : i < j)
    (hj : j < rs.length) {n : Nat} (hi : (rs[i]'(Nat.lt_trans hij hj)).Has n) : ¬ (rs[j]).Has n := by
  have := (List.pairwise_iff_getElem.mp (chainB_pairwise h)) i j (Nat.lt_trans hij hj) hj hij
  intro hn
  simp only [Reg.Has] at hi hn
  omega
section Examples
private def evenB (n : Nat) : Bool := n % 2 == 0
private theorem evenB_sound {n : Nat} (h : evenB n = true) : n % 2 = 0 := by
  simpa [evenB] using h
example : 4 % 2 = 0 ∧ 3 < 5 :=
  let c : Chk (4 % 2 = 0 ∧ 3 < 5) := (Chk.ofBool (evenB 4) evenB_sound).and (Chk.dec _)
  c.sound (by decide)
example : (Chk.all [2, 4, 6] fun a ↦ Chk.ofBool (evenB a) evenB_sound).b = true ∧
    (Chk.below (p := fun i ↦ i * 0 = 0) 3 fun _ ↦ Chk.dec _).b = true := by
  decide
example {n : Nat} (h : (⟨0, 4⟩ : Reg).Has n) : ¬ (⟨6, 2⟩ : Reg).Has n :=
  Reg.disjoint (lo := 0) (N := 8) (rs := [⟨0, 4⟩, ⟨4, 2⟩, ⟨6, 2⟩]) (i := 0) (j := 2) (by decide) (by decide)
    (by decide) h
end Examples
end Lvm6.Node
