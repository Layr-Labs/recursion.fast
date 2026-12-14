/-
  Multilinear equality weights for aligned tiles in characteristic two.
  The proof is symbolic in both challenge vectors. Neither is restricted to bits.
-/
import Concrete
set_option autoImplicit false

namespace R13.Selector
open R13.Packing

variable {E : Type} (o : Ops E)

structure Binary (o : Ops E) where
  one : E
  one_mul : ∀ x, o.mul one x = x
  mul_one : ∀ x, o.mul x one = x
  mul_comm : ∀ x y, o.mul x y = o.mul y x
  cancel : ∀ x, o.add x x = o.zero

variable (b : Binary o)

private theorem add_assoc (x y z : E) :
    o.add (o.add x y) z = o.add x (o.add y z) := by
  have h := o.swap x o.zero y z
  rw [o.add_zero, o.zero_add] at h
  exact h.symm

private theorem pairs (n : Nat) (f : Nat → E) :
    total o (List.range (n * 2)) f =
      total o (List.range n) (fun j => o.add (f (j * 2)) (f (j * 2 + 1))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul, List.range_succ, snoc, List.range_succ, snoc, List.range_succ, snoc,
      ih, add_assoc]

include b in
private theorem regroup (x y p q : E) :
    o.mul (o.mul x p) (o.mul y q) = o.mul (o.mul x y) (o.mul p q) := by
  rw [o.assoc, o.assoc, ← o.assoc p y q, b.mul_comm p y, o.assoc]

theorem one_bit (x y p q : E) :
    o.add (o.mul (o.mul (o.add b.one x) p) (o.mul (o.add b.one y) q))
      (o.mul (o.mul x p) (o.mul y q)) =
    o.mul (o.add (o.add b.one x) y) (o.mul p q) := by
  rw [regroup o b, regroup o b x y, ← o.add_mul, o.mul_add, b.mul_one, o.add_mul b.one x y,
    b.one_mul, add_assoc o (o.add b.one x), add_assoc o y, b.cancel, o.add_zero]

/-- Little-endian MLE equality factor over n bits starting at coordinate d. -/
def chi (z : Nat → E) : Nat → Nat → Nat → E
  | 0, _, _ => b.one
  | n+1, d, a =>
    o.mul (if a % 2 = 0 then o.add b.one (z d) else z d)
          (chi z n (d+1) (a/2))

/-- Product of 1 + z_j + t_j over the k shared low bits. -/
def low (z t : Nat → E) : Nat → Nat → E
  | 0, _ => b.one
  | k+1, d => o.mul (o.add (o.add b.one (z d)) (t d)) (low z t k (d+1))

private theorem even (z : Nat → E) (n d a j k : Nat) :
    chi o b z (n + (k+1)) d (a * 2^(k+1) + j*2) =
    o.mul (o.add b.one (z d)) (chi o b z (n+k) (d+1) (a*2^k + j)) := by
  rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.add_assoc n k, chi, ite_eq_left (by omega)]
  congr 2
  omega

private theorem odd (z : Nat → E) (n d a j k : Nat) :
    chi o b z (n + (k+1)) d (a * 2^(k+1) + (j*2+1)) =
    o.mul (z d) (chi o b z (n+k) (d+1) (a*2^k + j)) := by
  rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.add_assoc n k, chi, ite_eq_right (by omega)]
  congr 2
  omega

theorem factor (z t : Nat → E) (n m a c k d : Nat) :
    total o (List.range (2^k)) (fun j =>
      o.mul (chi o b z (n+k) d (a*2^k+j)) (chi o b t (m+k) d (c*2^k+j))) =
    o.mul (low o b z t k d)
      (o.mul (chi o b z n (d+k) a) (chi o b t m (d+k) c)) := by
  induction k generalizing d with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, low, b.one_mul]
    exact o.add_zero _
  | succ k ih =>
    rw [Nat.pow_succ, pairs]
    simp only [← Nat.pow_succ, even, odd, one_bit, ← distribute_left]
    rw [ih, low, o.assoc, show d+1+k = d+(k+1) by omega]


/-- Explicit Boolean sum on one tile. -/
def direct (z t : Nat → E) (m : Nat) (u : Tile) : E :=
  total o (List.range (width u)) fun j =>
    o.mul (chi o b z 24 0 (u.src + j)) (chi o b t m 0 (u.dst + j))

/-- Equality factor in each suffix, times the shared low-bit product. -/
def reduced (z t : Nat → E) (m : Nat) (u : Tile) : E :=
  o.mul (low o b z t u.logWidth 0)
    (o.mul (chi o b z (24-u.logWidth) u.logWidth (u.src / width u))
           (chi o b t (m-u.logWidth) u.logWidth (u.dst / width u)))

theorem tile_eq (z t : Nat → E) (m : Nat) (hm : 20 ≤ m) (u : Tile) (hu : u ∈ tiles) :
    direct o b z t m u = reduced o b z t m u := by
  have hall : ∀ v ∈ tiles, v.logWidth ≤ 20 := by decide
  have hl := hall u hu
  have hA := alignment u hu
  have hs : u.src / width u * width u = u.src := by
    rw [Nat.mul_comm]
    have e := Nat.div_add_mod u.src (width u)
    rw [hA.1, Nat.add_zero] at e
    exact e
  have hd : u.dst / width u * width u = u.dst := by
    rw [Nat.mul_comm]
    have e := Nat.div_add_mod u.dst (width u)
    rw [hA.2.1, Nat.add_zero] at e
    exact e
  have h := factor o b z t (24-u.logWidth) (m-u.logWidth)
    (u.src / width u) (u.dst / width u) u.logWidth 0
  unfold width at hs hd
  simpa only [direct, reduced, width, hs, hd, Nat.zero_add,
    Nat.sub_add_cancel (show u.logWidth ≤ 24 by omega),
    Nat.sub_add_cancel (show u.logWidth ≤ m by omega)] using h

theorem all_tiles (z t : Nat → E) (m : Nat) (hm : 20 ≤ m) :
    total o tiles (direct o b z t m) = total o tiles (reduced o b z t m) := by
  have aux : ∀ l : List Tile, (∀ u ∈ l, u ∈ tiles) →
      total o l (direct o b z t m) = total o l (reduced o b z t m) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons u l ih =>
      intro h
      change o.add (direct o b z t m u) (total o l _) =
        o.add (reduced o b z t m u) (total o l _)
      rw [tile_eq o b z t m hm u (h u List.mem_cons_self),
          ih (fun v hv => h v (List.mem_cons_of_mem u hv))]
  exact aux tiles (fun _ h => h)

/-- Summing a function on an interval and zero elsewhere. -/
private theorem on_interval (a q n : Nat) (f : Nat → E) :
    total o (List.range n) (fun j => if a ≤ j ∧ j < a + q then f (j - a) else o.zero) =
      total o (List.range (min q (n-a))) f := by
  induction n with
  | zero => simp only [Nat.zero_sub, Nat.min_zero]; rfl
  | succ n ih =>
    rw [List.range_succ, snoc, ih]
    by_cases h : a ≤ n ∧ n < a + q
    · rw [ite_eq_left h, Nat.min_eq_right (show n-a ≤ q by omega),
          Nat.min_eq_right (show n+1-a ≤ q by omega), Nat.succ_sub h.1, List.range_succ, snoc]
    · rw [ite_eq_right h, o.add_zero, show min q (n + 1 - a) = min q (n - a) by omega]

def span (x y : Nat → E) (u : Tile) (i : Nat) : E :=
  o.mul (x (u.src + i)) (y (u.dst + i))

def sparse (x y : Nat → E) (l : List Tile) (j : Nat) : E :=
  o.mul (project o.zero (pick Tile.dst Tile.src l) x j) (y j)

private theorem sparse_step (x y : Nat → E) (u : Tile) (l : List Tile)
    (h : (u :: l).Pairwise (sep Tile.dst)) :
    sparse o x y (u :: l) = fun j =>
      o.add (if u.dst ≤ j ∧ j < u.dst + width u then span o x y u (j-u.dst) else o.zero)
        (sparse o x y l j) := by
  funext j
  rw [List.pairwise_cons] at h
  by_cases hj : u.dst ≤ j ∧ j < u.dst + width u
  · have hn : pick Tile.dst Tile.src l j = none := by
      cases hh : pick Tile.dst Tile.src l j with
      | none => rfl
      | some k =>
        obtain ⟨v, hv, i, hi, hj', _⟩ := (pick_iff _ _ _ _ _ h.2).mp hh
        have hd := h.1 v hv
        unfold sep at hd
        omega
    simp only [sparse, span, project, pick, ite_eq_left hj, hn, o.zero_mul, o.add_zero,
      Nat.add_sub_of_le hj.1]
  · simp only [sparse, project, pick, ite_eq_right hj, o.zero_add]

theorem sparse_sum (x y : Nat → E) (n : Nat) (l : List Tile) (h : l.Pairwise (sep Tile.dst))
    (hr : ∀ u ∈ l, u.dst + width u ≤ n) :
    total o (List.range n) (sparse o x y l) =
    total o l (fun u => total o (List.range (width u)) (span o x y u)) := by
  induction l with
  | nil =>
    have e : sparse o x y [] = fun _ => o.zero := by
      funext j
      simp [sparse, project, pick, o.zero_mul]
    rw [e, total_zero]
    rfl
  | cons u l ih =>
    have hu := hr u List.mem_cons_self
    have htail := List.pairwise_cons.mp h
    have hi := ih htail.2 (fun v hv => hr v (List.mem_cons_of_mem _ hv))
    rw [sparse_step o x y u l h, total_add, on_interval, Nat.min_eq_left (show width u ≤ n-u.dst by omega), hi]
    rfl

/-- Full padded physical dot product. All destination gaps have zero projected weight. -/
theorem physical_mle (z t : Nat → E) (m : Nat) (hm : 22 ≤ m) :
    dot o (List.range (2^m))
      (project o.zero backward (chi o b z 24 0)) (chi o b t m 0) =
    total o tiles (reduced o b z t m) := by
  have hc : 28 * 2^17 ≤ 2^m :=
    Nat.le_trans (show 28 * 2^17 ≤ 2^22 by decide) (Nat.pow_le_pow_right (by decide) hm)
  rw [← all_tiles o b z t m (by omega)]
  exact sparse_sum o (chi o b z 24 0) (chi o b t m 0) (2^m) tiles dst_disjoint
    (fun u hu => Nat.le_trans (alignment u hu).2.2.2 hc)

end R13.Selector

#print axioms R13.Selector.one_bit
#print axioms R13.Selector.factor
#print axioms R13.Selector.tile_eq
#print axioms R13.Selector.all_tiles

#print axioms R13.Selector.physical_mle
