import Subfield32NTT
import JointXLift
namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary Lvm6.Inner4Ary.XDesc
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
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
namespace StoreCost
open Lvm6.FD Lvm6.Inner4Ary.XFront Lvm6.Subfield32.Static
private theorem limit_stores (b : ℕ) (ws : List Word) :
    limit (storesIR b ws) = ⟨9 * ws.length + 1,0,true⟩ := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih =>
    rw [storesIR,limit,ih]
    change Bound.mk (8+(9*ws.length+1)+1) 0 true = _
    rw [List.length_cons]
    congr 1
    omega
private theorem lift_stores (b : ℕ) (ws : List Word) :
    lift true (storesIR b ws) = storesIR b ws := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih => rw [storesIR,lift,ih]; rfl
private theorem ready_stores (b : ℕ) (ws : List Word) :
    ready (storesIR b ws) = true := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih => rw [storesIR,ready,ih]; rfl
private theorem no_out_stores (b : ℕ) (ws : List Word) :
    hasOutF (storesIR b ws) = false := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih => rw [storesIR,hasOutF,ih]; rfl
private theorem length_tab (msg : ℕ → ℕ × ℕ) (n : ℕ) :
    (tab4 msg n).length = 4 * (n + 1) := by
  have h (p : ℕ) : (tabEnt4 msg p).length = 4 := by unfold tabEnt4; split <;> rfl
  rw [tab4,List.length_flatMap]
  simp only [h, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  ring
structure Info where
  size : ℕ
  bound : Bound
  wf : Bool
  emits : Bool
  liftedSize : ℕ
  liftedBound : Bound
  canLift : Bool
def info (p : XIR) : Info :=
  ⟨sizeIR p,limit p,wellFormed p,hasOutF p,sizeIR (lift true p),limit (lift true p),ready p⟩
private def sumBound (x y : Bound) : Bound :=
  ⟨x.fixed+y.fixed+1,x.slope+y.slope,x.valid && y.valid⟩
private def maxBound (x y : Bound) : Bound :=
  ⟨max x.fixed y.fixed + 1,max x.slope y.slope,x.valid && y.valid⟩
def Info.join (a b : Info) : Info :=
  ⟨a.size+b.size+1,sumBound a.bound b.bound,a.wf && b.wf,a.emits || b.emits,
    a.liftedSize+b.liftedSize+1,sumBound a.liftedBound b.liftedBound,a.canLift && b.canLift⟩
def Info.branch (a b : Info) : Info :=
  ⟨a.size+b.size+1,maxBound a.bound b.bound,a.wf && b.wf,a.emits || b.emits,
    a.liftedSize+b.liftedSize+1,maxBound a.liftedBound b.liftedBound,a.canLift && b.canLift⟩
private def table (n : ℕ) : Info :=
  let bound : Bound := ⟨9*n+1,0,true⟩
  ⟨10*n+1,bound,true,false,10*n+1,bound,true⟩
theorem seq (p q : XIR) : info (.seq p q) = (info p).join (info q) := rfl
theorem branch (c : ℕ) (p q : XIR) :
    info (.ite c p q) = (info p).branch (info q) := rfl
private theorem stores (b : ℕ) (ws : List Word) :
    info (storesIR b ws) = table ws.length := by
  have hw := (wellFormed_iff _).mpr (wf_storesIR b ws)
  unfold info
  rw [lift_stores,limit_stores,size_storesIR,hw,no_out_stores,ready_stores]
  rfl
def chain (l n : ℕ) (s : XIR) : Info :=
  ((info (cntIR l)).join ((table (4*(n+1))).join ((info s).join (info (.blk (startPs l)))))).join
    (info (.loopT Lvm.X.rCC rCn5 ⟨0,1,1⟩ (wordIR n)))
theorem front_eq (p q : XIR) (l n : ℕ) (msg : ℕ → ℕ × ℕ) (s : XIR) :
    info (.seq p (.seq (chainIR l n (tab4 msg n) s) q)) =
    (info p).join ((chain l n s).join (info q)) := by
  simp only [chainIR,seq,stores,length_tab,chain]
end StoreCost
open StoreCost Lvm6.Inner4Ary.XFront Lvm6.Inner4Ary.XSpec
private def leafCost := (info (idxIR4 bX4 pLLeaf4)).join
  ((chain pLLeaf4 nChLeaf4 sd6).join (info
    (.seq (read4IR bX4 pLLeaf4 (capW4Leaf 0) (wB4 0) 22 768)
      (.seq (read4IR bX4 pLLeaf4 (capW4Leaf 1) (wB4 1) 20 512) fillIRLeaf4))))
private def pureCost := (info (idxIR4 bX4 pLPure4)).join
  ((chain pLPure4 nChPure4 sd6).join (info
    (.seq (read4IR bX4 pLPure4 (capW4Pure 0) (wB4 0) 22 784)
      (.seq (read4IR bX4 pLPure4 (capW4Pure 1) (wB4 1) 20 512) fillIRPure4))))
private def innerCost := (info chkOkInner4IR).join
  (((info (modeEqIR 0 rModeF)).join (leafCost.branch pureCost) |>.join
    (info (.seq descInner4 outBranch4))) |>.branch (info (.blk [])))
private theorem innerCost_eq : info decInner4 = innerCost := by
  have hl : info frontIRLeaf4 = leafCost := front_eq _ _ pLLeaf4 nChLeaf4 msgLeaf4 sd6
  have hp : info frontIRPure4 = pureCost := front_eq _ _ pLPure4 nChPure4 msgPure4 sd6
  rw [decInner4,StoreCost.seq,branch,StoreCost.seq,frontBranch4,StoreCost.seq,branch,hl,hp]
  rfl
private theorem inner_checks :
    ready decInner4 = true ∧
    sizeIR decInner4 = 137522 ∧
    (let q := lift true decInner4
     (limit q).valid = true ∧ (limit q).fixed ≤ 2^47 ∧
       (limit q).slope ≤ 6000 ∧ sizeIR q = 143282) := by
  dsimp only
  rw [show ready decInner4 = innerCost.canLift from congrArg Info.canLift innerCost_eq,
      show sizeIR decInner4 = innerCost.size from congrArg Info.size innerCost_eq,
      show sizeIR (lift true decInner4) = innerCost.liftedSize from congrArg Info.liftedSize innerCost_eq,
      show limit (lift true decInner4) = innerCost.liftedBound from congrArg Info.liftedBound innerCost_eq]
  decide +kernel
theorem ready_inner : ready decInner4 = true := inner_checks.1
theorem resources (r : Bool) :
    let p := lift r decInner4
    (limit p).valid = true ∧ (limit p).fixed ≤ 2^47 ∧
    (limit p).slope ≤ 6000 ∧ sizeIR p = 143282 := by
  exact transfer decInner4 r inner_checks.2.2
theorem upper (r : Bool) (t : Nat) :
    Lvm.X.cost (lift r decInner4) t ≤ 2^47 + 6000*t :=
  (limit_ok _ (resources r).1 t).trans
    (Nat.add_le_add (resources r).2.1 (Nat.mul_le_mul_right _ (resources r).2.2.1))
theorem inner_size : sizeIR decInner4 = 137522 := inner_checks.2.1
end Packed674.JointInner.View
