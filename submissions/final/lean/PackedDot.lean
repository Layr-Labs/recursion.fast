import PackedBundle0308

namespace Packed674.Front
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)

private theorem sum_pair (a b : Nat → FE2) (r t : FE2) (n : Nat) :
    sumR (fun j => t * b j + r * a j) n = t * sumR b n + r * sumR a n := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => rw [sumR, sumR, sumR, ih]; ring

private theorem batch_pair_at (a b : FClaim) (r : FE2) (pt : List FE2) :
    (batchF r [b,a]).f pt = b.f pt + r * a.f pt := by
  change 0 + 1 * b.f pt + (1 * r) * a.f pt = _
  rw [zero_add, one_mul, one_mul]

private theorem pair_at_mul (t b r a u : FE2) :
    (t * b + r * a) * u = t * (b * u) + r * (a * u) := by
  rw [add_mul, mul_assoc, mul_assoc]

private theorem batch_lift_sum (a b : FClaim) (r x : FE2)
    (xs : Nat → List FE2) (u : Nat → FE2) (n : Nat) :
    sumR (fun j => (batchF r [liftTowerF b,a]).f (x :: xs j) * u j) n =
      (1 + betaFE2 + x) * sumR (fun j => b.f (xs j) * u j) n +
        r * sumR (fun j => a.f (x :: xs j) * u j) n := by
  rw [← sum_pair]
  apply congrArg (fun f => sumR f n)
  funext j
  rw [batch_pair_at]
  exact pair_at_mul (1 + betaFE2 + x) (b.f (xs j)) r (a.f (x :: xs j)) (u j)

theorem batch_lift (a b : FClaim) (r : FE2) (lo hi s : List FE2) (hlo : lo.length = 8) :
    dot7 (batchF r [liftTowerF b,a]).f lo hi s =
      (1 + betaFE2 + lo.headD 0) * dot7_20 b.f lo.tail hi s + r * dot7 a.f lo hi s := by
  cases lo with
  | nil => simp at hlo
  | cons x xs =>
    exact batch_lift_sum a b r x (fun j => xs ++ cubePtF 7 j ++ hi) (fun j => s.getD j 0) 128

theorem factored_eq (sp : VBMulti.SpPairBF) (o : OutBF) (μ : FE2)
    (ts f g : List FE2) (r : FE2) (x : Hdr) (lo hi s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    factored sp o μ f g r lo hi s s.toArray =
      dot7 (claimOfBHF (frobBundleOfF (sp.sp1,sp.sp2) o μ ts) (tyFfastB x o)
        ((f,g),r)).f lo hi s := by
  have ht : lo.tail.length = 7 := by simp [hlo]
  unfold factored factoredUsing
  rw [regWithPlan_eq, frobDot7Using_eq sp _ o μ ts f g lo hi s hlo hhi,
    regTotalDot7_20_eq o.ry o.c0 o.c1 lo.tail hi (eqKernelAFB hi) s (sumF o.rv) ht hhi rfl]
  simp only [claimOfBHF,tyFfastB,claimsBFF,List.take_succ_cons,List.take_nil,
    List.drop_succ_cons,List.drop_nil,List.cons_append,List.nil_append]
  rw [batch_lift _ _ _ _ _ _ hlo]

end Packed674.Front
