/- MLE restriction for arbitrary logical weights on the 14 aligned tiles. -/
import TileKernel
set_option autoImplicit false

namespace R13.Selector
open R13.Packing

variable {E : Type} (o : Ops E) (b : Binary o)

theorem split_weight (t : Nat → E) (n k d a i : Nat) (hi : i < 2^k) :
    chi o b t (n+k) d (a*2^k+i) =
    o.mul (chi o b t k d i) (chi o b t n (d+k) a) := by
  induction k generalizing d i with
  | zero =>
    have he : i = 0 := by omega
    simp only [he, Nat.pow_zero, Nat.mul_one, Nat.add_zero, chi, b.one_mul]
  | succ k ih =>
    rw [Nat.pow_succ] at hi
    rw [← Nat.add_assoc n k, chi, chi, Nat.pow_succ, ← Nat.mul_assoc,
        show (a*2^k*2+i)%2 = i%2 by omega, show (a*2^k*2+i)/2 = a*2^k+i/2 by omega,
        ih (d+1) (i/2) (by omega), o.assoc, show d+1+k = d+(k+1) by omega]

private theorem sum_congr {I : Type} (l : List I) (f g : I → E)
    (h : ∀ i ∈ l, f i = g i) : total o l f = total o l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change o.add (f a) (total o l f) = o.add (g a) (total o l g)
    rw [h a List.mem_cons_self, ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

/-- The low-bit restriction evaluates the logical table on the source interval. -/
def restriction (w t : Nat → E) (m : Nat) (u : Tile) : E :=
  o.mul (total o (List.range (width u))
    (fun i => o.mul (w (u.src+i)) (chi o b t u.logWidth 0 i)))
    (chi o b t (m-u.logWidth) u.logWidth (u.dst / width u))

theorem dense_mle (w t : Nat → E) (m : Nat) (hm : 22 ≤ m) :
    dot o (List.range (2^m)) (project o.zero backward w) (chi o b t m 0) =
    total o tiles (restriction o b w t m) := by
  have hc : 28 * 2^17 ≤ 2^m :=
    Nat.le_trans (show 28 * 2^17 ≤ 2^22 by decide) (Nat.pow_le_pow_right (by decide) hm)
  refine Eq.trans (sparse_sum o w (chi o b t m 0) (2^m) tiles dst_disjoint
    (fun u hu => Nat.le_trans (alignment u hu).2.2.2 hc)) ?_
  apply sum_congr
  intro u hu
  have hall : ∀ v ∈ tiles, v.logWidth ≤ 20 := by decide
  have hl := hall u hu
  have hd : u.dst / width u * width u = u.dst := by
    rw [Nat.mul_comm]
    have e := Nat.div_add_mod u.dst (width u)
    rw [(alignment u hu).2.1, Nat.add_zero] at e
    exact e
  rw [restriction, distribute_right]
  apply sum_congr
  intro i hi
  have hs := split_weight o b t (m-u.logWidth) u.logWidth 0 (u.dst / width u) i (List.mem_range.mp hi)
  unfold width at hd hs
  rw [Nat.sub_add_cancel (show u.logWidth ≤ m by omega), hd, Nat.zero_add] at hs
  rw [span, hs, o.assoc]
  rfl

end R13.Selector

#print axioms R13.Selector.split_weight
#print axioms R13.Selector.dense_mle
