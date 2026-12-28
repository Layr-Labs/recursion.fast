import JointXLift

namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary Lvm6.Inner4Ary.XDesc
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- An affine upper bound allowing disjoint branches to have different
    slopes. A tape-dependent loop may only contain fixed-cost code. -/
structure Bound where
  fixed : Nat
  slope : Nat
  valid : Bool
  deriving Repr

def limit : XIR → Bound
  | .seq p q =>
    let x := limit p
    let y := limit q
    ⟨x.fixed+y.fixed+1,x.slope+y.slope,x.valid && y.valid⟩
  | .ite _ p q =>
    let x := limit p
    let y := limit q
    ⟨max x.fixed y.fixed + 1,max x.slope y.slope,x.valid && y.valid⟩
  | .loopK _ _ k p =>
    let x := limit p
    ⟨8+k.toNat*(x.fixed+3),k.toNat*x.slope,x.valid⟩
  | .loopT _ _ cap p =>
    let x := limit p
    ⟨3+cap.a*(x.fixed+3),(cap.b*(x.fixed+3)+cap.d-1)/cap.d,x.valid && x.slope == 0 && cap.d != 0⟩
  | p => ⟨Lvm.X.cost p 0,0,true⟩

private theorem linear (a b d k t : Nat) (hd : d ≠ 0) :
    3 + (a + b*t/d)*k ≤ 3 + a*k + ((b*k+d-1)/d)*t := by
  have hc : b*k ≤ ((b*k+d-1)/d)*d := by
    have := Nat.mod_add_div (b*k+d-1) d
    have := Nat.mod_lt (b*k+d-1) (show 0 < d by omega)
    rw [Nat.mul_comm _ d]
    omega
  have h : b*t/d*k ≤ ((b*k+d-1)/d)*t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
    calc
      _ = d*(b*t/d)*k := by ring
      _ ≤ b*t*k := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
      _ = b*k*t := by ring
      _ ≤ ((b*k+d-1)/d)*d*t := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  rw [Nat.add_mul]
  omega

theorem limit_ok (p : XIR) (hv : (limit p).valid = true) (t : Nat) :
    Lvm.X.cost p t ≤ (limit p).fixed + (limit p).slope*t := by
  induction p with
  | seq p q hp hq =>
    simp only [limit,Bool.and_eq_true,Lvm.X.cost,Nat.add_mul] at hv ⊢
    have := hp hv.1
    have := hq hv.2
    omega
  | ite c p q hp hq =>
    simp only [limit,Bool.and_eq_true,Lvm.X.cost] at hv ⊢
    have := hp hv.1
    have := hq hv.2
    have := Nat.mul_le_mul_right t (le_max_left (limit p).slope (limit q).slope)
    have := Nat.mul_le_mul_right t (le_max_right (limit p).slope (limit q).slope)
    omega
  | loopK c n k p hp =>
    simp only [limit,Lvm.X.cost] at hv ⊢
    refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hp hv) 3)) 8).trans ?_
    exact le_of_eq (by ring)
  | loopT c n k p hp =>
    simp only [limit,Lvm.X.cost,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hv ⊢
    have h := hp hv.1.1
    rw [hv.1.2,zero_mul,add_zero] at h
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 3)) 3).trans
      (linear _ _ _ _ _ hv.2)
  | _ => simp [Lvm.X.cost,limit]

-- Both input views change only constants in fixed-shape address tests.
private theorem lift_limit (p : XIR) (r : Bool) :
    limit (lift r p) = limit (lift true p) := by
  induction p with
  | seq _ _ h k | ite _ _ _ h k => simp only [lift,limit,h,k]
  | loopT _ _ _ _ h | loopK _ _ _ _ h => simp only [lift,limit,h]
  | _ => rfl

private theorem lift_size (p : XIR) (r : Bool) :
    sizeIR (lift r p) = sizeIR (lift true p) := by
  induction p with
  | seq _ _ h k | ite _ _ _ h k => simp only [lift,sizeIR,h,k]
  | loopT _ _ _ _ h | loopK _ _ _ _ h => simp only [lift,sizeIR,h]
  | _ => rfl

theorem cost_le_lift (p : XIR) (t : Nat) :
    Lvm.X.cost p t ≤ Lvm.X.cost (lift true p) t := by
  induction p with
  | seq _ _ h k => exact Nat.add_le_add_right (Nat.add_le_add h k) 1
  | ite _ _ _ h k => exact Nat.add_le_add_right (max_le_max h k) 1
  | loopT _ _ _ _ h | loopK _ _ _ _ h =>
    simp only [lift,Lvm.X.cost]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 3)) _
  | input d a => change 1 ≤ 25; decide
  | _ => exact le_rfl

private theorem transfer (p : XIR) (r : Bool)
    (h : let q := lift true p
         (limit q).valid = true ∧ (limit q).fixed ≤ 2^47 ∧
           (limit q).slope ≤ 6000 ∧ sizeIR q = 143282) :
    let q := lift r p
    (limit q).valid = true ∧ (limit q).fixed ≤ 2^47 ∧
      (limit q).slope ≤ 6000 ∧ sizeIR q = 143282 := by
  dsimp only
  rw [lift_limit p r,lift_size p r]
  exact h

-- Check both sizes against the same underlying program in one reduction.
private theorem inner_checks :
    sizeIR decInner4 = 137522 ∧
    (let q := lift true decInner4
     (limit q).valid = true ∧ (limit q).fixed ≤ 2^47 ∧
       (limit q).slope ≤ 6000 ∧ sizeIR q = 143282) := by decide +kernel

theorem resources (r : Bool) :
    let p := lift r decInner4
    (limit p).valid = true ∧ (limit p).fixed ≤ 2^47 ∧
    (limit p).slope ≤ 6000 ∧ sizeIR p = 143282 := by
  exact transfer decInner4 r inner_checks.2

theorem upper (r : Bool) (t : Nat) :
    Lvm.X.cost (lift r decInner4) t ≤ 2^47 + 6000*t :=
  (limit_ok _ (resources r).1 t).trans
    (Nat.add_le_add (resources r).2.1 (Nat.mul_le_mul_right _ (resources r).2.2.1))

theorem inner_size : sizeIR decInner4 = 137522 := inner_checks.1

end Packed674.JointInner.View
