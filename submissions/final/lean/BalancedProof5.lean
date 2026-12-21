import BalancedProof4

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- The low bit is the first fold. False selects the left weight 1 - α. -/
def laneProduct {m : Nat} (ws : List FE2) (v : Fin m → Bool) : E2 :=
  ∏ i : Fin m, if v i then (ws.getD i.val 0).toE2 else 1 - (ws.getD i.val 0).toE2

theorem lane_product_cons {m : Nat} (w : FE2) (ws : List FE2) (v : Fin (m+1) → Bool) :
    laneProduct (w :: ws) v =
      (if v 0 then w.toE2 else 1 - w.toE2) * laneProduct ws (Fin.tail v) := by
  rw [laneProduct,Fin.prod_univ_succ,laneProduct]
  simp only [Fin.val_zero,Fin.val_succ,List.getD_cons_zero,List.getD_cons_succ] <;> rfl

theorem fold_weight_expand {m : Nat} (W : Tup E2 (m+1) →ₗ[E2] E2)
    (α : E2) (P : Tup E2 m) :
    foldFn W α P =
      W (fun v => (if v 0 then α else 1 - α) • P (Fin.tail v)) := by
  have e : (fun v : Fin (m+1) → Bool => (if v 0 then α else 1 - α) • P (Fin.tail v)) =
      joinT ((1 - α) • P) (α • P) := by
    funext v
    simp only [joinT,Pi.smul_apply]
    split <;> rfl
  rw [e,map_joinT,foldFn_apply]
  simp only [map_smul,smul_eq_mul]

theorem move_alphas (m : Nat) (es : List Move) :
    alphasF (m+1) (es.map Move.r) =
      (es.headD default).r.α :: alphasF m (es.tail.map Move.r) := by
  cases es <;> rfl

theorem end_weight_expand (m : Nat) (es : List Move) (W : Tup E2 m →ₗ[E2] E2)
    (T : E2[X]) :
    endWeight m es W (fun _ => T) =
      W (fun v => laneProduct (alphasF m (es.map Move.r)) v • T) := by
  induction m generalizing es with
  | zero => simp [endWeight,laneProduct]
  | succ m ih =>
    rw [endWeight,ih,fold_weight_expand,move_alphas]
    apply congrArg W
    funext v
    rw [lane_product_cons,mul_smul]

theorem projected_weight_expand (m : Nat) (es : List Move) (W : Tup E2 m →ₗ[E2] E2)
    (T : E2[X]) :
    projectedWeight m es W T =
      W (fun v => laneProduct (alphasF m (es.map Move.r)) v • T) :=
  end_weight_expand m es W T

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Finset
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

def restrictionFactor (w u : FE2) : E2 := 1 + u.toE2 + u.toE2 * w.toE2

def restrictionCoeff (ws al : List FE2) : E2 :=
  ∏ i ∈ range al.length, restrictionFactor (ws.getD i 0) (al.getD i 0)

theorem restriction_coeff_cons (w u : FE2) (ws al : List FE2) :
    restrictionCoeff (w::ws) (u::al) = restrictionFactor w u * restrictionCoeff ws al := by
  rw [restrictionCoeff,List.length_cons,prod_range_succ',restrictionCoeff]
  simp [List.getD_eq_getElem?_getD,mul_comm]

theorem restriction_fold (ws al : List FE2) (fit : al.length ≤ ws.length) (acc : FE2) :
    ((List.zip ws al).foldl (fun c (w,u) => m2B c (1+u+m2B u w)) acc).toE2 =
      acc.toE2 * restrictionCoeff ws al := by
  induction al generalizing ws acc with
  | nil => simp [restrictionCoeff]
  | cons u al ih =>
    cases ws with
    | nil => simp at fit
    | cons w ws =>
      have lt : al.length ≤ ws.length := by simpa using fit
      rw [List.zip_cons_cons,List.foldl_cons,ih ws lt,restriction_coeff_cons]
      simp only [m2B_mul,toE2_mul',toE2_add',toE2_one',restrictionFactor,mul_assoc]

theorem restrict_eval (ws al : List FE2) (s : Array FE2) (fit : al.length ≤ ws.length) :
    (Wire.restrictEval ws al s).toE2 =
      restrictionCoeff ws al * (Wire.contract ((ws.drop al.length).take 8) s).toE2 := by
  unfold Wire.restrictEval; rw [m2B_mul,toE2_mul',restriction_fold ws al fit,toE2_one',one_mul]

theorem restrict_cons (w u : FE2) (ws al : List FE2) (s : Array FE2)
    (fit : al.length ≤ ws.length) :
    (Wire.restrictEval (w::ws) (u::al) s).toE2 =
      restrictionFactor w u * (Wire.restrictEval ws al s).toE2 := by
  rw [restrict_eval (w::ws) (u::al) s (by simpa using fit),restrict_eval ws al s fit,
    restriction_coeff_cons,List.length_cons,List.drop_succ_cons,mul_assoc]

theorem restrict_append (ws al bl : List FE2) (s : Array FE2)
    (fit : al.length + bl.length ≤ ws.length) :
    (Wire.restrictEval ws (al ++ bl) s).toE2 =
      restrictionCoeff ws al * (Wire.restrictEval (ws.drop al.length) bl s).toE2 := by
  induction al generalizing ws with
  | nil => simp [restrictionCoeff]
  | cons u al ih =>
    cases ws with
    | nil => simp at fit
    | cons w ws =>
      simp only [List.length_cons] at fit
      rw [List.cons_append,restrict_cons w u ws (al ++ bl) s (by rw [List.length_append]; omega),
        ih ws (by omega),restriction_coeff_cons,List.length_cons,List.drop_succ_cons,mul_assoc]

theorem restrict_sum (ws al : List FE2) (s : Array FE2) (fit : al.length + 8 ≤ ws.length) :
    (Wire.restrictEval ws al s).toE2 =
      restrictionCoeff ws al *
        ∑ j ∈ range 256, (s[j]?.getD 0).toE2 * bitWeight ((ws.drop al.length).take 8) j := by
  have len : ((ws.drop al.length).take 8).length = 8 := by
    rw [List.length_take,List.length_drop,min_eq_left (by omega)]
  rw [restrict_eval ws al s (by omega),contract_sum,len]
  rfl

theorem restrict_alphas_length (n : Nat) (rs : List RndF) : (alphasF n rs).length = n := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih => rw [alphasF,List.length_cons,ih]

theorem restrict_size (z : FE2) (rs rt : List RndF) :
    (alphasF 4 rt).length + 8 ≤ (Wire.factors z).length ∧
    (alphasF 4 rs ++ alphasF 4 rt).length + 8 ≤ (Wire.factors z).length := by
  rw [List.length_append,restrict_alphas_length,restrict_alphas_length,factors_length]
  decide

theorem weight_term_sum (al : List FE2) (s : Array FE2) (c : Wire.Check)
    (bound : al.length ≤ 9) :
    (weightTerm al s c).toE2 =
      restrictionCoeff (Wire.factors c.z) al *
        ∑ j ∈ range 256, (s[j]?.getD 0).toE2 *
          bitWeight (((Wire.factors c.z).drop al.length).take 8) j := by
  exact restrict_sum (Wire.factors c.z) al s (by rw [factors_length]; omega)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Finset Polynomial
open Lvm6.Subfield32.Whir
open Wire (Answers Front)
open Table (Assignment)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

theorem message_eval (z : FE2) (k : Nat) (hk : k ≤ 17) (v : Nat → E2) :
    (Basis.message (2^k) v).eval z.toE2 =
      ∑ i ∈ range (2^k), v i * bitWeight ((Wire.factors z).take k) i := by
  rw [Basis.message,eval_finsetSum]
  refine sum_congr rfl fun i hi => ?_
  rw [eval_mul,eval_C,extension_weight z k hk (mem_range.mp hi)]

theorem weight_append (xs ys : List FE2) (i r : Nat) (hr : r < 2^xs.length) :
    bitWeight (xs ++ ys) (2^xs.length*i+r) = bitWeight xs r * bitWeight ys i := by
  rw [bitWeight,List.length_append,prod_range_add,bitWeight,bitWeight]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine prod_congr rfl fun j hj => ?_
    have lt := mem_range.mp hj
    rw [Nat.testBit_two_pow_mul_add _ hr,ite_eq_left lt,
      List.getD_eq_getElem?_getD,List.getElem?_append_left lt,← List.getD_eq_getElem?_getD]
  · refine prod_congr rfl fun j _ => ?_
    rw [Nat.testBit_two_pow_mul_add _ hr,ite_eq_right (by omega : ¬ xs.length+j < xs.length),
      List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : xs.length ≤ xs.length+j),
      Nat.add_sub_cancel_left,← List.getD_eq_getElem?_getD]

theorem weight_interleave (ws : List FE2) (hw : 4 ≤ ws.length) (k i r : Nat) (hr : r < 16) :
    bitWeight (ws.take (4+k)) (16*i+r) =
      bitWeight (ws.take 4) r * bitWeight ((ws.drop 4).take k) i := by
  have len : (ws.take 4).length = 4 := by rw [List.length_take,min_eq_left hw]
  have h := weight_append (ws.take 4) ((ws.drop 4).take k) i r (by rw [len]; exact hr)
  rw [len] at h
  rw [List.take_add]
  exact h

theorem message_interleave (z : FE2) (k : Nat) (hk : 4+k ≤ 17) (v : Nat → Nat → E2) :
    (Basis.message (2^(4+k)) (fun j => v (j%16) (j/16))).eval z.toE2 =
      ∑ r ∈ range 16, bitWeight ((Wire.factors z).take 4) r *
        ∑ i ∈ range (2^k), v r i * bitWeight (((Wire.factors z).drop 4).take k) i := by
  rw [message_eval z _ hk,pow_add,show (2:Nat)^4 * 2^k = 2^k * 16 from Nat.mul_comm _ _,
    Lvm.E2V.sum_range_mulK,Finset.sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [Finset.mul_sum]
  have lt := mem_range.mp hr
  refine sum_congr rfl fun i _ => ?_
  rw [weight_interleave (Wire.factors z) (by rw [factors_length]; decide) k i r lt,
    show (16*i+r)%16 = r by omega,show (16*i+r)/16 = i by omega]
  ring

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Finset
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

theorem restriction_pair (w u : FE2) (ws al : List FE2) (m i : Nat) :
    bitWeight (w :: ws) (2*i) * laneProduct (u :: al) (laneBits (m+1) (2*i)) +
    bitWeight (w :: ws) (2*i+1) * laneProduct (u :: al) (laneBits (m+1) (2*i+1)) =
    restrictionFactor w u * (bitWeight ws i * laneProduct al (laneBits m i)) := by
  have bits (k : Nat) : laneBits (m+1) k =
      Fin.cons (decide (k%2 = 1)) (laneBits m (k/2)) := rfl
  rw [weight_cons,weight_cons,lane_product_cons,lane_product_cons,
    bits (2*i),bits (2*i+1),
    show 2*i%2 = 0 by omega,show (2*i+1)%2 = 1 by omega,
    show 2*i/2 = i by omega,show (2*i+1)/2 = i by omega]
  simp [restrictionFactor,CharTwo.sub_eq_add]
  ring

theorem restriction_dot (m : Nat) (ws al : List FE2) (fit : m ≤ ws.length)
    (len : al.length = m) :
    (∑ i ∈ range (2^m), bitWeight (ws.take m) i * laneProduct al (laneBits m i)) =
      restrictionCoeff ws al := by
  induction m generalizing ws al with
  | zero =>
    have h : al = [] := List.length_eq_zero_iff.mp len
    simp [h,bitWeight,laneProduct,restrictionCoeff]
  | succ m ih =>
    cases ws with
    | nil => simp at fit
    | cons w ws =>
      cases al with
      | nil => simp at len
      | cons u al =>
        rw [pow_succ',pair_sum,List.take_succ_cons,restriction_coeff_cons,
          ← ih ws al (by simpa using fit) (by simpa using len),mul_sum]
        exact sum_congr rfl fun i _ => restriction_pair w u (ws.take m) al m i

theorem restriction_dot_scaled (m : Nat) (ws al : List FE2) (fit : m ≤ ws.length)
    (len : al.length = m) (x : E2) :
    (∑ i ∈ range (2^m), bitWeight (ws.take m) i * (laneProduct al (laneBits m i) * x)) =
      restrictionCoeff ws al * x := by
  rw [← restriction_dot m ws al fit len,sum_mul]
  exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm.Nb (coeffsAt)
open Lvm6.Subfield32.Whir

theorem message_grid_value (n : Nat) (hn : n ≤ 64) (v : Nat → E2) (i : Nat) :
    Lvm.Nb.encN Lvm6.Subfield32.point (fun j : Fin (2^n) => v j.val) i =
      (message (2^n) v).eval (algebraMap K E2 (Lvm6.Subfield32.point i)) := by
  rw [Lvm.Nb.encN,message,← Fin.sum_univ_eq_sum_range
    (fun j => C (v j) * (novel j).map (algebraMap K E2)) (2^n),eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  have hj : j.val < 2^64 := j.isLt.trans_le (Nat.pow_le_pow_right (by decide) hn)
  rw [Lvm6.Subfield32.X.novelX_ptK hj,eval_mul,eval_C,eval_map,eval₂_at_apply]

theorem inverse_message_tail (n : Nat) (hn : n ≤ 16) (v : Nat → E2) (T : E2[X])
    (zero : ∀ i < 2^n, (T - message (2^n) v).eval
      (algebraMap K E2 (Lvm6.Subfield32.point i)) = 0)
    (j : Nat) (hj : j < 2^n) :
    coeffsAt Lvm6.Subfield32.point 16 n 0
      (fun i => T.eval (algebraMap K E2 (Lvm6.Subfield32.point i))) j = v j := by
  let c : Fin (2^n) → E2 := fun j => v j.val
  let y := fun i => T.eval (algebraMap K E2 (Lvm6.Subfield32.point i))
  have hc : ∀ i < 2^n, Lvm.Nb.encN Lvm6.Subfield32.point c i = y i := by
    intro i hi
    have e := zero i hi
    rw [eval_sub,sub_eq_zero] at e
    exact (message_grid_value n (by omega) v i).trans e.symm
  exact congrFun (Lvm.Nb.coeffs_unique Lvm6.Subfield32.point_xor
    (Lvm6.Subfield32.point_injOn_N (by decide : 16 ≤ 64)) hn y c hc) ⟨j,hj⟩

theorem row_tail_zero (p : Proof) (i : Nat) (hi : i < 2^8) :
    (rowTarget 2 p (fun _ _ => 0) - message (2^8) (inputCoeff 2 p (fun _ _ => 0))).eval
      (algebraMap K E2 (Lvm6.Subfield32.point i)) = 0 := by
  have vanish : vanishingAt 8 (Lvm6.Subfield32.point i) = 0 :=
    (vanishingAt_eq_zero_iff _ _).mpr (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  rw [rowTarget,show RowFold.terms 2 = 2^8+4 by decide,
    high_message_split (k := 8) (n := 4) (by decide) (by decide),add_sub_cancel_left,
    eval_mul,eval_map,eval₂_at_apply,eval_normVanishing,normVanishingAt,
    vanish,zero_mul,map_zero,mul_zero]

theorem row_inverse (p : Proof) (j : Nat) (hj : j < 256) :
    coeffsAt Lvm6.Subfield32.point 16 8 0
      (fun i => (rowTarget 2 p (fun _ _ => 0)).eval
        (algebraMap K E2 (Lvm6.Subfield32.point i))) j = inputCoeff 2 p (fun _ _ => 0) j :=
  inverse_message_tail 8 (by decide) _ _ (row_tail_zero p) j hj

theorem lane_top_inverse (p : Proof) (v : (Fin 4 → Bool) → E2) (r j : Nat) (hj : j < 256) :
    laneCoefficient 4 8 r j (fun x => v x • rowTarget 2 p (fun _ _ => 0)) =
      v (laneBits 4 r) * inputCoeff 2 p (fun _ _ => 0) j := by
  simp only [laneCoefficient,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_C_mul,eval_mul,eval_C]
  rw [inverse_scale,row_inverse p j hj]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Finset Polynomial
open Lvm6.Subfield32.Whir
open Wire (Answers Front)
open Table (Assignment)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section


theorem lane_message_eval (z : FE2) (k : Nat) (hk : 4+k ≤ 17) (al : List FE2)
    (len : al.length = 4) (v : Nat → E2) :
    (Basis.message (2^(4+k)) (fun j => laneProduct al (laneBits 4 (j%16)) * v (j/16))).eval z.toE2 =
      restrictionCoeff (Wire.factors z) al *
        ∑ i ∈ range (2^k), v i * bitWeight (((Wire.factors z).drop 4).take k) i := by
  rw [message_interleave z k hk (fun r i => laneProduct al (laneBits 4 r) * v i),
    ← restriction_dot_scaled 4 (Wire.factors z) al (by rw [factors_length]; decide) len]
  refine sum_congr (by rfl) fun r _ => ?_
  simp only [Finset.mul_sum,mul_assoc]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm.Nb (coeffsAt)
open Lvm6.Subfield32.Whir

theorem middle_restrict_eval {vk c : Digest} {p : Proof} {f : Front}
    (hd : Wire.decode vk c p = some f) (z : FE2) (al : List FE2) (len : al.length = 4) :
    (recodeMiddle (fun x => laneProduct al x • rowTarget 2 p (fun _ _ => 0))).eval z.toE2 =
      (Wire.restrictEval (Wire.factors z) al ((List.range 260).map (Wire.msg f 356)).toArray).toE2 := by
  have eq : recodeMiddle (fun x => laneProduct al x • rowTarget 2 p (fun _ _ => 0)) =
      message (2^(4+8)) (fun j => laneProduct al (laneBits 4 (j%16)) *
        inputCoeff 2 p (fun _ _ => 0) (j/16)) := by
    simp only [recodeMiddle,lowRecode,LinearMap.coe_mk,AddHom.coe_mk,message]
    refine sum_congr (by rfl) fun j hj => ?_
    have lt : j < 4096 := mem_range.mp hj
    rw [show bits 2 = 8 by decide,lane_top_inverse p (laneProduct al) _ _ (by omega)]
  rw [eq,lane_message_eval z 8 (by decide) al len,
    restrict_sum _ _ _ (by rw [len,factors_length]; decide),len]
  apply congrArg (restrictionCoeff (Wire.factors z) al * ·)
  refine sum_congr (by rfl) fun j hj => ?_
  have lt : j < 256 := mem_range.mp hj
  rw [top_array hd,ite_eq_left (by omega)]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis

theorem restrict_take_256 (z : FE2) (al s : List FE2) (fit : al.length ≤ 9) :
    (Wire.restrictEval (Wire.factors z) al s.toArray).toE2 =
      (Wire.restrictEval (Wire.factors z) al (s.take 256).toArray).toE2 := by
  have size : al.length + 8 ≤ (Wire.factors z).length := by rw [factors_length]; omega
  rw [restrict_sum _ _ _ size,restrict_sum _ _ _ size]
  apply congrArg (restrictionCoeff (Wire.factors z) al * ·)
  refine sum_congr rfl fun j hj => ?_
  rw [List.getElem?_toArray,List.getElem?_toArray,List.getElem?_take_of_lt (mem_range.mp hj)]

theorem transfer_switch_weight (enc : Recode) (W : PolyWeight) (P : Tup E2 4)
    (k : Nat) (lam : FE2) (cs : List Wire.Check) (hi : Array FE2)
    (al : List FE2) (sa : Array FE2) (t : FE2 × FE2)
    (incoming : W (enc P) = t.2.toE2)
    (ev : ∀ z : FE2, (enc P).eval z.toE2 = (Wire.restrictEval (Wire.factors z) al sa).toE2) :
    transfer enc W lam.toE2 cs P = (Wire.switchEq k lam cs hi al sa t).2.toE2 := by
  have e : (fun c : Wire.Check => (enc P).eval c.z.toE2) =
      fun c => (weightTerm al sa c).toE2 := by
    funext c
    unfold weightTerm
    exact ev c.z
  refine Eq.trans (transfer_eval enc W lam.toE2 cs P) ?_
  refine Eq.trans ?_ (switch_values k lam cs hi al sa t).2.symm
  rw [incoming,e]

theorem top_switch_eval {vk c : Digest} {p : Proof} {f : Front}
    (hd : Wire.decode vk c p = some f) (a : Answers) (y : Wire.Opened)
    (W : Weight 1) (t : FE2 × FE2)
    (incoming : projectedWeight 4 (middleMoves f a) W
      (recodeMiddle (fun v => laneProduct (alphasF 4 (wireRounds f a 2)) v •
        rowTarget 2 p (fun _ _ => 0))) = t.2.toE2) :
    endWeight 4 (lastMoves f a) (topWeight f a y W recodeMiddle)
      (fun _ => rowTarget 2 p (fun _ _ => 0)) =
      (Wire.switchEq 12 (Wire.draw a 338) (switchChecks 1 f a y) (secondHi f)
        (alphasF 4 (wireRounds f a 2))
        (((List.range 260).map (Wire.msg f 356)).take 256).toArray t).2.toE2 := by
  refine Eq.trans (end_weight_expand 4 (lastMoves f a) (topWeight f a y W recodeMiddle)
    (rowTarget 2 p (fun _ _ => 0))) ?_
  rw [(last_schedule f a).1]
  unfold topWeight
  refine transfer_switch_weight _ _ _ _ _ _ _ _ _ _ incoming ?_
  intro z
  exact (middle_restrict_eval hd z (alphasF 4 (wireRounds f a 2))
    (restrict_alphas_length 4 (wireRounds f a 2))).trans
    (restrict_take_256 z (alphasF 4 (wireRounds f a 2)) ((List.range 260).map (Wire.msg f 356))
      (by rw [restrict_alphas_length]; decide))

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis

def projectedMiddle (p : Proof) (bl : List FE2) : E2[X] :=
  recodeMiddle (fun y => laneProduct bl y • rowTarget 2 p (fun _ _ => 0))

def projectedBase (p : Proof) (al bl : List FE2) : E2[X] :=
  recodeBase (fun x => laneProduct al x • projectedMiddle p bl)

theorem lower_switch_eval (f : Front) (a : Answers) (x : Wire.Opened) (W : Weight 0)
    (T : E2[X]) (al : List FE2) (sa : Array FE2) (t : FE2 × FE2)
    (incoming : projectedWeight 6 (firstMoves f a) W T = t.2.toE2)
    (ev : ∀ z : FE2, T.eval z.toE2 = (Wire.restrictEval (Wire.factors z) al sa).toE2)
    (P : Tup E2 4) (enc : recodeBase P = T) :
    nextWeight f a x W recodeBase P =
      (Wire.switchEq 16 (Wire.draw a 287) (switchChecks 0 f a x) (firstHi f) al sa
        t).2.toE2 := by
  subst T
  unfold nextWeight
  exact transfer_switch_weight _ _ _ _ _ _ _ _ _ _
    incoming ev

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm.Nb (coeffsAt)
open Lvm6.Subfield32.Whir

theorem lane_middle_message (p : Proof) (bl : List FE2) :
    recodeMiddle (fun y => laneProduct bl y • rowTarget 2 p (fun _ _ => 0)) =
      message (2^12) (fun j => laneProduct bl (laneBits 4 (j%16)) *
        inputCoeff 2 p (fun _ _ => 0) (j/16)) := by
  simp only [recodeMiddle,lowRecode,LinearMap.coe_mk,AddHom.coe_mk,message]
  refine sum_congr (by rfl) fun j hj => ?_
  have lt : j < 4096 := mem_range.mp hj
  rw [show bits 2 = 8 by decide,lane_top_inverse p (laneProduct bl) _ _ (by omega)]

theorem lane_message_inverse (v : Nat → E2) (al : List FE2) (r j : Nat) (hj : j < 2^12) :
    laneCoefficient 4 12 r j (fun x => laneProduct al x • message (2^12) v) =
      laneProduct al (laneBits 4 r) * v j := by
  simp only [laneCoefficient,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_C_mul,eval_mul,eval_C]
  rw [inverse_scale,inverse_message_tail 12 (by decide) v (message (2^12) v)
    (fun _ _ => by rw [sub_self,eval_zero]) j hj]

theorem lane_base_message (v : Nat → E2) (al : List FE2) :
    recodeBase (fun x => laneProduct al x • message (2^12) v) =
      message (2^(4+12)) (fun j => laneProduct al (laneBits 4 (j%16)) * v (j/16)) := by
  simp only [recodeBase,lowRecode,LinearMap.coe_mk,AddHom.coe_mk,message]
  refine sum_congr (by rfl) fun j hj => ?_
  have lt : j < 65536 := mem_range.mp hj
  rw [show bits 1 = 12 by decide]
  have eq := lane_message_inverse v al (j%16) (j/16) (by omega)
  unfold message at eq
  rw [eq]

theorem lane_weight_sum (ws bl : List FE2) (fit : 4 ≤ ws.length) (len : bl.length = 4)
    (v : Nat → E2) :
    (∑ j ∈ range (2^12), laneProduct bl (laneBits 4 (j%16)) * v (j/16) *
      bitWeight (ws.take 12) j) =
      restrictionCoeff ws bl *
        ∑ i ∈ range 256, v i * bitWeight ((ws.drop 4).take 8) i := by
  rw [show (2:Nat)^12 = 256 * 16 by decide,Lvm.E2V.sum_range_mulK,Finset.sum_comm,
    ← restriction_dot_scaled 4 ws bl fit len]
  refine sum_congr (by rfl) fun r hr => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  have lt : r < 16 := mem_range.mp hr
  refine sum_congr rfl fun i _ => ?_
  rw [show (16*i+r)%16 = r by omega,show (16*i+r)/16 = i by omega]
  have e := weight_interleave ws fit 8 i r lt
  change bitWeight (ws.take 12) (16*i+r) = _ at e
  rw [e]
  ring

theorem base_restrict_eval {vk c : Digest} {p : Proof} {f : Front}
    (hd : Wire.decode vk c p = some f) (z : FE2) (al bl : List FE2)
    (lena : al.length = 4) (lenb : bl.length = 4) :
    (recodeBase (fun x => laneProduct al x •
      recodeMiddle (fun y => laneProduct bl y • rowTarget 2 p (fun _ _ => 0)))).eval z.toE2 =
      (Wire.restrictEval (Wire.factors z) (al ++ bl)
        ((List.range 260).map (Wire.msg f 356)).toArray).toE2 := by
  rw [lane_middle_message,lane_base_message,lane_message_eval z 12 (by decide) al lena (fun j => laneProduct bl (laneBits 4 (j%16)) * inputCoeff 2 p (fun _ _ => 0) (j/16)),
    restrict_append _ _ _ _ (by rw [lena,lenb,factors_length]; decide),lena]
  apply congrArg (restrictionCoeff (Wire.factors z) al * ·)
  have size : ((Wire.factors z).drop 4).length = 13 := by
    rw [List.length_drop,factors_length]
  rw [lane_weight_sum ((Wire.factors z).drop 4) bl (by rw [size]; decide) lenb,
    restrict_sum _ _ _ (by rw [lenb,size]; decide),lenb]
  apply congrArg (restrictionCoeff ((Wire.factors z).drop 4) bl * ·)
  refine sum_congr rfl fun j hj => ?_
  have lt := mem_range.mp hj
  rw [top_array hd,ite_eq_left (by omega : j < 260)]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis

def suffixAlphas (f : Front) (a : Answers) (l : Fin 3) : List FE2 :=
  alphasF 4 (wireRounds f a l)

def terminalBase (p : Proof) (f : Front) (a : Answers) : E2[X] :=
  projectedBase p (suffixAlphas f a 1) (suffixAlphas f a 2)

theorem terminal_base_eval {vk c : Digest} {p : Proof} {f : Front}
    (hd : Wire.decode vk c p = some f) (a : Answers) (z : FE2) :
    (terminalBase p f a).eval z.toE2 =
      (Wire.restrictEval (Wire.factors z) (suffixAlphas f a 1 ++ suffixAlphas f a 2)
        (((List.range 260).map (Wire.msg f 356)).take 256).toArray).toE2 := by
  have len (l : Fin 3) : (suffixAlphas f a l).length = 4 := restrict_alphas_length 4 _
  unfold terminalBase projectedBase projectedMiddle
  exact (base_restrict_eval hd z _ _ (len 1) (len 2)).trans
    (restrict_take_256 z _ _ (by rw [List.length_append,len,len]; decide))

theorem after_front_eval {vk c : Digest} {p : Proof} {f : Front}
    (hd : Wire.decode vk c p = some f) (a : Answers) (x y : Wire.Opened)
    (W : Weight 0) (t : FE2 × FE2)
    (incoming : projectedWeight 6 (firstMoves f a) W (terminalBase p f a) =
      t.2.toE2) :
    endWeight 4 (lastMoves f a) (topWeight f a y (nextWeight f a x W recodeBase) recodeMiddle)
      (fun _ => rowTarget 2 p (fun _ _ => 0)) =
      (afterFront f a x y (suffixAlphas f a 1 ++ suffixAlphas f a 2) (suffixAlphas f a 2)
        (((List.range 260).map (Wire.msg f 356)).take 256).toArray t).2.toE2 := by
  unfold afterFront
  dsimp only
  refine top_switch_eval hd a y (nextWeight f a x W recodeBase) _ ?_
  refine Eq.trans (projected_weight_expand 4 (middleMoves f a) (nextWeight f a x W recodeBase)
    (recodeMiddle (fun v => laneProduct (alphasF 4 (wireRounds f a 2)) v • rowTarget 2 p (fun _ _ => 0)))) ?_
  rw [(middle_schedule f a).1]
  have h := lower_switch_eval f a x W (terminalBase p f a) _ _
    (foldsCF 6 ((firstMoves f a).map Move.r) t.1,t.2) incoming
    (terminal_base_eval hd a) (fun v => laneProduct (suffixAlphas f a 1) v • projectedMiddle p (suffixAlphas f a 2)) rfl
  unfold suffixAlphas projectedMiddle at h
  unfold suffixAlphas
  dsimp only
  convert h using 1

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis

def InitialWeight (W : Weight 0) (p : Proof) (f : Front) (a : Answers) (b : Wire.Base) : Prop :=
  projectedWeight 6 (firstMoves f a) W (terminalBase p f a) =
    (Wire.initial b (Wire.draw a 219) (suffixAlphas f a 1 ++ suffixAlphas f a 2)
      (alphasF 6 (wireRounds f a 0)) ((List.range 260).map (Wire.msg f 356))).2.toE2

theorem terminal_weight {vk c : Digest} {p : Proof} {f : Front}
    (hd : Wire.decode vk c p = some f) (init : InitRule) (a : Answers)
    (x y : Wire.Opened) (b : Wire.Base)
    (incoming : InitialWeight (init (past f a 220)).1 p f a b) :
    endWeight (rounds 2) (lastMoves f a) (finalWeight init f a x y)
      (fun _ => rowTarget 2 p (fun _ _ => 0)) = (Wire.finalState f a x y b).2.toE2 := by
  have h := after_front_eval hd a x y (init (past f a 220)).1
    (Wire.initial b (Wire.draw a 219) (suffixAlphas f a 1 ++ suffixAlphas f a 2)
      (alphasF 6 (wireRounds f a 0)) ((List.range 260).map (Wire.msg f 356))) incoming
  have layout := after_front_layout f a x y b
  dsimp only at layout
  unfold suffixAlphas at h
  have z := h.trans (congrArg (fun t : FE2 × FE2 => t.2.toE2) layout.symm)
  generalize Wire.finalState f a x y b = s at z ⊢
  unfold finalWeight middleWeight wiredOrigin
  dsimp only
  generalize topWeight f a y (nextWeight f a x (init (past f a 220)).1 recodeBase) recodeMiddle = w at z ⊢
  generalize rowTarget 2 p (fun _ _ => 0) = T at z ⊢
  exact z

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast Finset
open Lvm6.KBB Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000

/- The four-checkpoint verifier keeps these rewrite lemmas private in
CombinedWire. The initial batch uses the same primitives with four claims. -/
theorem initial_header_eq (t : ℕ) (ry lo hi : List FE2) (a : Array FE2) (hl : lo.length = 8) :
    headerAt (headerLaneWeight ry lo) t hi a = Six.Fast.lanesDot t ry lo hi a := by
  simp only [Lvm6.KBB.Four.Fast.headerAt,headerLaneWeight,Six.Fast.lanesDot,Six.Fast.cellDot,m2B_mul,eqAtFB_eq,sum_mul]
  refine sum_congr rfl fun l h => ?_
  have hlt := (mem_Ico.mp h).2
  have ha : accCell t l = 51840+l+65536*streamSlotB t := rfl
  have loEq : eqAtF lo (accCell t l) = eqAtF lo (128+l) := by
    rw [eqAtF_mod lo (accCell t l),hl,ha]
    change eqAtF lo ((51840+l+65536*streamSlotB t)%256) = _
    rw [show (51840+l+65536*streamSlotB t)%256=128+l by omega]
  rw [loEq,ha,show (51840+l+65536*streamSlotB t)/65536 = streamSlotB t by omega,
    show (51840+l+65536*streamSlotB t)/256%256 = 202 by omega]
  ring

theorem initial_piece_eq (t : ℕ) (ry lo hi : List FE2) (hiTab pre : Array FE2) (lad : Array (Array FE2))
    (tabs : RegTabs) (s : List FE2) (a : Array FE2) (e : YSrc × YReg × ℕ) :
    livePiece t ry lo hi hiTab pre lad tabs s a e = pieceDot8 t ry lo hi hiTab pre lad tabs s a e := by
  unfold livePiece
  dsimp only
  split
  · rename_i h
    obtain ⟨hn,hr,hb,hw,hq,hz⟩ := h
    have h22 : e.2.1.log≤22 := by omega
    by_cases h8 : e.2.1.log≤8 <;> simp [pieceDot8,hr,hn,h22,hb,hw,h8,hq,hz,m2B_mul]
  · rfl

theorem initial_region_eq (o : OutBF) (lo hi s : List FE2) (a : Array FE2) (hl : lo.length=8) :
    sharedRegion o lo hi s a = corrected (regionTerm o lo) hi s a := by
  have h (hh p : List FE2) (v : Array FE2) :
      regionWith o lo (eqPreGo (o.ry2.take yVars) lo 1).toArray (regTabsOf (o.ry2.take yVars) lo)
        (headerLaneWeight (o.ry2.take yVars) lo) hh p v = regionTerm o lo hh p v := by
    simp only [regionWith,regionTerm,Six.Fast.regionDot,regTotalDot8, initial_piece_eq, initial_header_eq _ _ _ _ _ hl]
  unfold sharedRegion
  dsimp only
  rw [funext fun hh => funext fun p => funext (h hh p)]

theorem initial_batch_dot (gamma : FE2) (cs : List FClaim) (lo hi s : List FE2) :
    dot8 (batchF gamma cs).f lo hi s =
      dotF (powersF gamma cs.length) (cs.map fun c => dot8 c.f lo hi s) := by
  have hz : (0 : FE2) = dot8 (fun _ => 0) lo hi s := by unfold dot8; simp [sumR_zero']
  exact dot8_dotF_go lo hi s (powersF gamma cs.length) cs 0 (fun _ => 0) hz

def initialBatch (b : Wire.Base) (gamma : FE2) : FClaim :=
  let (p,mu,rl) := b
  batchF gamma (mergedClaim (endWord p.1.1.1) (wBitOfFB p.2) mu rl :: residues p)

theorem initial_value (b : Wire.Base) (gamma : FE2) (lo hi s : List FE2) :
    (Wire.initial b gamma lo hi s).1 = (initialBatch b gamma).v := by
  obtain ⟨p,mu,rl⟩ := b
  simp only [Wire.initial,Six.Fast.leafValue_eq]
  rfl

theorem initial_dot (b : Wire.Base) (gamma : FE2) (lo hi s : List FE2)
    (hl : lo.length = 8) (hh : hi.length = 6) :
    (Wire.initial b gamma lo hi s).2 = dot8 (initialBatch b gamma).f lo hi s := by
  obtain ⟨p,mu,rl⟩ := b
  simp only [Wire.initial,initialBatch]
  rw [initial_batch_dot]
  change dotF (powersF gamma 4) _ = dotF (powersF gamma 4) _
  apply congrArg (dotF (powersF gamma 4))
  simp only [residues,List.map_cons,List.map_nil,List.cons.injEq,and_true]
  refine ⟨?_,?_,?_,?_⟩
  · split
    · exact mergedDot_eq _ _ _ _ _ _ _ (by assumption) hl hh
    · rfl
  · exact correctedLink _ _ _ _ hl hh
  · rw [Six.Fast.leafDotTab_eq,Six.Fast.leafDot_eq _ _ _ _ hl]
  · rw [initial_region_eq _ _ _ _ _ hl,correctedRegion _ _ _ _ hl hh]

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm6.Subfield32.Fast Lvm6.VBMulti Lvm6.KBB.Four.Fast

theorem initial_sum {vk c : Digest} {p : Proof} {f : Front}
    (hd : Wire.decode vk c p = some f) (b : Wire.Base) (gamma : FE2)
    (lo hi : List FE2) (hl : lo.length = 8) (hh : hi.length = 6) :
    (Wire.initial b gamma lo hi ((List.range 260).map (Wire.msg f 356))).2.toE2 =
      ∑ j ∈ range 256, ((initialBatch b gamma).f (lo ++ cubePtF 8 j ++ hi)).toE2 *
        inputCoeff 2 p (fun _ _ => 0) j := by
  rw [initial_dot b gamma _ _ _ hl hh,dot8,toE2_sumR]
  refine sum_congr rfl fun j hj => ?_
  have lt : j < 260 := by have := mem_range.mp hj; omega
  rw [toE2_mul',List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range lt,
    Option.map_some,Option.getD_some,top_value hd lt]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm.Nb (coeffsAt)
open Lvm6.Subfield32.Whir
open Lvm6.Subfield32.Fast

def cubeWeight (g : List E2 → E2) : Tup E2 6 →ₗ[E2] E2 :=
  ∑ j ∈ range 256, ∑ r ∈ range 64, ∑ b ∈ range 16, ∑ a ∈ range 16,
    g (((cubePtF 4 a ++ cubePtF 4 b) ++ cubePtF 8 j ++ cubePtF 6 r).map FE2.toE2) •
      laneCoefficient 6 16 r (16*(16*j+b)+a)

theorem base_lane_read (v : Nat → E2) (hi : List FE2) (r i : Nat) (lt : i < 2^16) :
    laneCoefficient 6 16 r i (fun x => laneProduct hi x • message (2^16) v) =
      laneProduct hi (laneBits 6 r) * v i := by
  simp only [laneCoefficient,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_C_mul,eval_mul,eval_C]
  rw [inverse_scale,inverse_message_tail 16 (by decide) v (message (2^16) v)
    (fun _ _ => by rw [sub_self,eval_zero]) i lt]

theorem projected_base_read (p : Proof) (al bl hi : List FE2) (j r b a : Nat)
    (hj : j < 256) (hb : b < 16) (ha : a < 16) :
    laneCoefficient 6 16 r (16*(16*j+b)+a) (fun x => laneProduct hi x • projectedBase p al bl) =
      laneProduct hi (laneBits 6 r) * (laneProduct al (laneBits 4 a) *
        (laneProduct bl (laneBits 4 b) * inputCoeff 2 p (fun _ _ => 0) j)) := by
  unfold projectedBase projectedMiddle
  rw [lane_middle_message,lane_base_message,show 4+12 = 16 by decide,
    base_lane_read _ _ _ _ (by omega),
    show (16*(16*j+b)+a)%16 = a by omega,show (16*(16*j+b)+a)/16 = 16*j+b by omega,
    show (16*j+b)%16 = b by omega,show (16*j+b)/16 = j by omega]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Finset
open Lvm6.Whir Lvm6.Subfield32.Fast
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

theorem cube_point_cons (m i : Nat) :
    cubePtF (m+1) i = (if i%2 = 1 then 1 else 0) :: cubePtF m (i/2) := by
  rw [cubePtF,List.ofFn_succ,cubePtF]
  congr 1
  · simp only [Fin.val_zero,Nat.testBit_zero]
    by_cases h : i % 2 = 1 <;> simp [h]
  · refine congrArg List.ofFn (funext fun j => ?_)
    simp only [Fin.val_succ,Nat.testBit_succ]

theorem cube_expansion_pair (m i : Nat) (u : FE2) (al : List FE2)
    (g : List E2 → E2) (rest : List E2) (hg : MA (m+1) g) :
    laneProduct (u::al) (laneBits (m+1) (2*i)) *
        g ((cubePtF (m+1) (2*i)).map FE2.toE2 ++ rest) +
    laneProduct (u::al) (laneBits (m+1) (2*i+1)) *
        g ((cubePtF (m+1) (2*i+1)).map FE2.toE2 ++ rest) =
    laneProduct al (laneBits m i) * g (u.toE2 :: ((cubePtF m i).map FE2.toE2 ++ rest)) := by
  have bits (k : Nat) : laneBits (m+1) k =
      Fin.cons (decide (k%2 = 1)) (laneBits m (k/2)) := rfl
  rw [MA] at hg
  rw [hg.1 u.toE2,lane_product_cons,lane_product_cons,bits (2*i),bits (2*i+1),
    cube_point_cons,cube_point_cons,
    show 2*i%2 = 0 by omega,show (2*i+1)%2 = 1 by omega,
    show 2*i/2 = i by omega,show (2*i+1)/2 = i by omega]
  simp
  ring

theorem cube_expansion (m : Nat) (al : List FE2) (g : List E2 → E2)
    (rest : List E2) (hg : MA m g) (len : al.length = m) :
    (∑ i ∈ range (2^m), laneProduct al (laneBits m i) *
      g ((cubePtF m i).map FE2.toE2 ++ rest)) = g (al.map FE2.toE2 ++ rest) := by
  induction m generalizing al g with
  | zero =>
    have h : al = [] := List.length_eq_zero_iff.mp len
    simp [h,laneProduct,cubePtF]
  | succ m ih =>
    cases al with
    | nil => simp at len
    | cons u al =>
      have step : MA m (fun x => g (u.toE2 :: x)) := by
        rw [MA] at hg
        exact hg.2 u.toE2
      rw [pow_succ',pair_sum,List.map_cons,List.cons_append]
      refine Eq.trans ?_ (ih al (fun x => g (u.toE2 :: x)) step (by simpa using len))
      exact sum_congr rfl fun i _ => cube_expansion_pair m i u al g rest hg

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Finset
open Lvm6.Whir Lvm6.Subfield32.Fast
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

theorem cube_prefix (g : List E2 → E2) (hg : ∀ n, Lvm6.IsMA n g)
    (m : Nat) (al : List FE2) (len : al.length = m) (pre post : List E2) (v : E2) :
    (∑ i ∈ range (2^m), g (pre ++ ((cubePtF m i).map FE2.toE2 ++ post)) *
      (laneProduct al (laneBits m i) * v)) = g (pre ++ (al.map FE2.toE2 ++ post)) * v := by
  have ma : MA m (fun x => g (pre ++ x)) := by
    refine Lvm6.Node.Fin.MA_of_coord m _ fun P X x _ => ?_
    simp only [← List.append_assoc]
    rw [Lvm6.Node.Fin.IsMA.coord (pre ++ P) (hg _) x X rfl,CharTwo.sub_eq_add]
  rw [← cube_expansion m al (fun x => g (pre ++ x)) post ma len,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  ring

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Finset
open Lvm6.Whir Lvm6.Subfield32.Fast
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

theorem cube_triple (g : List E2 → E2) (hg : ∀ n, Lvm6.IsMA n g)
    (al bl hi : List FE2) (ha : al.length = 4) (hb : bl.length = 4) (hh : hi.length = 6)
    (j : Nat) (v : E2) :
    (∑ r ∈ range 64, ∑ b ∈ range 16, ∑ a ∈ range 16,
      g (((cubePtF 4 a ++ cubePtF 4 b) ++ cubePtF 8 j ++ cubePtF 6 r).map FE2.toE2) *
        (laneProduct hi (laneBits 6 r) * (laneProduct al (laneBits 4 a) *
          (laneProduct bl (laneBits 4 b) * v)))) =
      g (((al ++ bl) ++ cubePtF 8 j ++ hi).map FE2.toE2) * v := by
  let A := al.map FE2.toE2
  let B := bl.map FE2.toE2
  let J := (cubePtF 8 j).map FE2.toE2
  have high := cube_prefix g hg 6 hi hh (A ++ B ++ J) [] v
  simp only [List.append_nil,List.append_assoc] at high
  simp only [List.map_append,List.append_assoc]
  refine Eq.trans ?_ high
  refine sum_congr (by rfl) fun r _ => ?_
  let R := (cubePtF 6 r).map FE2.toE2
  have mid := cube_prefix g hg 4 bl hb A (J ++ R) (laneProduct hi (laneBits 6 r) * v)
  refine Eq.trans ?_ mid
  refine sum_congr (by rfl) fun b _ => ?_
  have low := cube_prefix g hg 4 al ha [] ((cubePtF 4 b).map FE2.toE2 ++ (J ++ R))
    (laneProduct bl (laneBits 4 b) * (laneProduct hi (laneBits 6 r) * v))
  simp only [List.nil_append] at low
  refine Eq.trans ?_ low
  refine sum_congr (by rfl) fun a _ => ?_
  dsimp only [J,R]
  ring

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm6.Subfield32.Fast Lvm6.VBMulti Lvm6.KBB.Four.Fast

theorem cube_project (g : List E2 → E2) (hg : ∀ n, Lvm6.IsMA n g)
    (p : Proof) (al bl hi : List FE2) (ha : al.length = 4) (hb : bl.length = 4) (hh : hi.length = 6) :
    cubeWeight g (fun x => laneProduct hi x • projectedBase p al bl) =
      ∑ j ∈ range 256, g (((al ++ bl) ++ cubePtF 8 j ++ hi).map FE2.toE2) *
        inputCoeff 2 p (fun _ _ => 0) j := by
  simp only [cubeWeight,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun j hj => ?_
  refine Eq.trans ?_ (cube_triple g hg al bl hi ha hb hh j _)
  refine sum_congr rfl fun r _ => ?_
  refine sum_congr rfl fun b hb' => ?_
  refine sum_congr rfl fun a ha' => ?_
  rw [projected_base_read p al bl hi j r b a (mem_range.mp hj) (mem_range.mp hb') (mem_range.mp ha')]

theorem decoded_batch_eval (q : FClaim) (xs : List FE2) :
    q.dec.1 (xs.map FE2.toE2) = (q.f xs).toE2 := by
  simp only [FClaim.dec,List.map_map,Function.comp_def]
  rw [List.map_id'' (fun y => FE2.ofE2_toE2 y) xs]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm6.Subfield32.Fast Lvm6.VBMulti Lvm6.KBB.Four.Fast

def cubeExtension (q : FClaim) (xs : List E2) : E2 :=
  if xs.length = 22 then q.dec.1 xs else 0

theorem cube_extension_ma (q : FClaim) (ma : q.dec.Multiaffine 22) (n : Nat) :
    Lvm6.IsMA n (cubeExtension q) := by
  by_cases hn : n = 22
  · subst n
    refine (Lvm6.isMA_finsetSum (univ : Finset (Fin (2^22)))
      (fun i xs => q.dec.1 (Lvm6.boolPt 22 i) * Lvm6.eqPt (Lvm6.boolPt 22 i) xs)
      (fun i _ => (Lvm6.isMA_eqPt _ 22).smul _)).congr ?_
    intro xs hx
    rw [cubeExtension,ite_eq_left hx]
    exact (ma xs hx).symm
  · refine (Lvm6.isMA_const 0 n).congr ?_
    intro xs hx
    rw [cubeExtension,ite_eq_right (by omega : xs.length ≠ 22)]

theorem batch_projection (q : FClaim) (ma : q.dec.Multiaffine 22)
    (p : Proof) (es : List Move) (al bl : List FE2) (ha : al.length = 4) (hb : bl.length = 4) :
    projectedWeight 6 es (cubeWeight (cubeExtension q)) (projectedBase p al bl) =
      ∑ j ∈ range 256, (q.f (al ++ bl ++ cubePtF 8 j ++ alphasF 6 (es.map Move.r))).toE2 *
        inputCoeff 2 p (fun _ _ => 0) j := by
  rw [projected_weight_expand,cube_project _ (cube_extension_ma q ma) _ _ _ _ ha hb
    (restrict_alphas_length 6 _)]
  refine sum_congr rfl fun j _ => ?_
  have size : ((al ++ bl ++ cubePtF 8 j ++ alphasF 6 (es.map Move.r)).map FE2.toE2).length = 22 := by
    simp only [List.length_map,List.length_append,ha,hb,cubePtF,List.length_ofFn,restrict_alphas_length]
  rw [cubeExtension,ite_eq_left size,decoded_batch_eval]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast Finset
open Lvm6.KBB Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000
open Lvm6 Lvm6.KBB.Four Lvm6.SPB Lvm6.ProgB Lvm6.FrobK Lvm.E2V

theorem batch_ma22 (gamma : FE2) (cs : List FClaim)
    (ma : ∀ c ∈ cs.map FClaim.dec, c.Multiaffine 22) :
    (batchF gamma cs).dec.Multiaffine 22 := by
  rw [batchF_dec,multiaffine_iff_mle]
  exact Ring.mle_batch _ _ _ (fun c hc => (multiaffine_iff_mle _ _).mp (ma c hc))

theorem residue_ma22 (hg : guard6 = true) (hc : regChkB base6.Ti = true)
    (x : Hdr) (p : FrontWord) : ∀ c ∈ (residues p).map FClaim.dec, c.Multiaffine 22 := by
  rw [residuesDec hg hc x p]
  intro c h
  simp only [afterFrob,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (pushedWeight_ma _ (isMA_cLinkD _)).multiaffine
  · exact leafClaimB_multiaffine _
  · exact (pushedWeight_ma _ (Six.isMA_region _ _ _ _)).multiaffine

theorem initial_ma22 (hg : guard6 = true) (hc : regChkB base6.Ti = true)
    (x : Hdr) (b : Wire.Base) (gamma : FE2) (len : b.2.2.length = 6) :
    (initialBatch b gamma).dec.Multiaffine 22 := by
  obtain ⟨p,mu,rl⟩ := b
  apply batch_ma22
  rw [List.map_cons]
  intro c h
  rcases List.mem_cons.mp h with rfl | h
  · rw [mergedClaim_dec _ _ _ _ len]
    exact frobClaim_maFour _ _ _ _
  · exact residue_ma22 hg hc x p c h

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast Finset
open Lvm6.KBB Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000
open Lvm6 Lvm6.KBB.Four Lvm6.SPB Lvm6.ProgB Lvm6.FrobK Lvm.E2V

theorem frob_round_length (n : Nat) (raw : ByteArray) (tr : List NV)
    (rs : List (FE2 × FE2)) (out : List NV)
    (h : fFrobRounds n raw tr = some (rs,out)) : rs.length = n := by
  induction n generalizing tr rs with
  | zero =>
    simp only [fFrobRounds,VF.pure,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | succ n ih =>
    rw [fFrobRounds] at h
    simp only [VF.bind,VF.pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,⟨ys,s⟩,e,eq,rest⟩ := h
    dsimp only at rest e eq
    subst s
    rw [← eq,List.length_cons,ih _ _ e]

theorem front_checks {f : Wire.Front} {a : Wire.Answers} {b : Wire.Base}
    (h : Wire.front f a = some b) :
    (guard6 = true ∧ regChkB base6.Ti = true) ∧ Wire.frontProgram f a = some b := by
  unfold Wire.front at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨z,hz,h⟩ := h
  have gate : ∀ t : Bool, (if t then some z else none) = some b → t = true ∧ z = b := by
    intro t; cases t <;> simp
  obtain ⟨flag,rfl⟩ := gate Lvm6.V.flagB h
  exact ⟨Bool.and_eq_true_iff.mp flag,hz⟩

theorem front_round_length (f : Wire.Front) (a : Wire.Answers) (b : Wire.Base)
    (h : Wire.front f a = some b) : b.2.2.length = 6 := by
  have h := (front_checks h).2
  unfold Wire.frontProgram at h
  simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  obtain ⟨_,_,_,_,⟨rs,s⟩,e,_,_,eq⟩ := h
  subst b
  exact frob_round_length _ _ _ _ _ e

theorem front_ma (hg : guard6 = true) (hc : regChkB base6.Ti = true)
    (f : Wire.Front) (a : Wire.Answers) (b : Wire.Base) (h : Wire.front f a = some b) :
    (initialBatch b (Wire.draw a 219)).dec.Multiaffine 22 :=
  initial_ma22 hg hc (hdrView P17B (hdrBytesB f.raw)) b _ (front_round_length f a b h)

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm6.Subfield32.Fast Lvm6.VBMulti Lvm6.KBB.Four.Fast

def realizeBatch (q : FClaim) : Weight 0 × FE2 :=
  (cubeWeight (cubeExtension q),q.v)

def batchRule (b : Wire.Base) (a : Answers) : Weight 0 × FE2 :=
  realizeBatch (initialBatch b (Wire.draw a 219))

theorem scheduled_projection (q : FClaim) (ma : q.dec.Multiaffine 22)
    (p : Proof) (es : List Move) (al bl : List FE2) (ha : al.length = 4) (hb : bl.length = 4)
    (rs : List RndF) (eq : es.map Move.r = rs) (value : E2)
    (dot : value = ∑ j ∈ range 256, (q.f (al ++ bl ++ cubePtF 8 j ++ alphasF 6 rs)).toE2 *
        inputCoeff 2 p (fun _ _ => 0) j) :
    projectedWeight 6 es (realizeBatch q).1 (projectedBase p al bl) = value := by
  subst rs
  have h := (batch_projection q ma p es al bl ha hb).trans dot.symm
  unfold realizeBatch
  dsimp only
  generalize cubeWeight (cubeExtension q) = W at h ⊢
  exact h

theorem batch_front_claim (b : Wire.Base) (a : Answers) :
    (batchRule b a).2 = frontClaim b a :=
  (initial_value b (Wire.draw a 219) [] [] []).symm

theorem batch_weight_aux {vk c : Digest} {p : Proof} {f : Front}
    (hd : Wire.decode vk c p = some f) (b : Wire.Base) (a : Answers)
    (ma : (initialBatch b (Wire.draw a 219)).dec.Multiaffine 22)
    (al bl al' bl' : List FE2) (rs : List RndF)
    (ha : al.length = 4) (hb : bl.length = 4) (ea : al = al') (eb : bl = bl')
    (hr : (firstMoves f a).map Move.r = rs) :
    projectedWeight 6 (firstMoves f a) (realizeBatch (initialBatch b (Wire.draw a 219))).1
      (projectedBase p al bl) =
    (Wire.initial b (Wire.draw a 219) (al' ++ bl') (alphasF 6 rs)
      ((List.range 260).map (Wire.msg f 356))).2.toE2 := by
  subst al' bl'
  have both : (al ++ bl).length = 8 := by rw [List.length_append,ha,hb]
  have dot := initial_sum hd b (Wire.draw a 219) _ _ both (restrict_alphas_length 6 rs)
  exact scheduled_projection _ ma p _ al bl ha hb rs hr _ dot

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm6.Subfield32.Fast Lvm6.VBMulti Lvm6.KBB.Four.Fast
theorem initial_from_scheduled (W : Weight 0) (p : Proof) (f : Front) (a : Answers) (b : Wire.Base)
    (h : ∀ (al bl al' bl' : List FE2) (rs : List RndF)
    (_ha : al.length = 4) (_hb : bl.length = 4) (_ea : al = al') (_eb : bl = bl')
    (_hr : (firstMoves f a).map Move.r = rs),
    projectedWeight 6 (firstMoves f a) W
      (projectedBase p al bl) =
    (Wire.initial b (Wire.draw a 219) (al' ++ bl') (alphasF 6 rs)
      ((List.range 260).map (Wire.msg f 356))).2.toE2) : InitialWeight W p f a b := by
  unfold InitialWeight terminalBase
  refine h _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · exact restrict_alphas_length 4 _
  · exact restrict_alphas_length 4 _
  · rfl
  · rfl
  · exact (first_schedule f a).1

theorem batch_weight {vk c : Digest} {p : Proof} {f : Front}
    (hd : Wire.decode vk c p = some f) (b : Wire.Base) (a : Answers)
    (ma : (initialBatch b (Wire.draw a 219)).dec.Multiaffine 22) :
    InitialWeight (batchRule b a).1 p f a b := by
  rw [batchRule]
  exact initial_from_scheduled _ p f a b (batch_weight_aux hd b a ma)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Finset
open Lvm6.Balanced.Basis RowFold
open Wire (Answers Front bytes)
open OpeningDraw (start)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

open Merkle (replayWords replayOffset replayOffset_succ ReplayLayout)

/-- At request 45 the initial six targets occupy 96 bytes before
the first bytes of the fast opening phase. -/
def eventBytes (f : Front) (k : Nat) : Nat :=
  (f.msgs[k]?.getD .empty).size - (if k = 45 then 96 else 0)

theorem event_bytes_bound {f : Front} (lay : ReplayLayout f) (k : Nat)
    (lo : 0 < k) (hi : k < 358) :
    (f.msgs[k]?.getD .empty).size ≤ 8 * replayWords k := by
  rw [lay.slices k lo hi,ByteArray.size_extract]
  omega

theorem event_span {f : Front} (lay : ReplayLayout f) (n k off : Nat)
    (lower : 0 < k) (upper : k+n ≤ 358) (start : off ≤ 8 * replayOffset k) :
    (List.range' k n).foldl (fun o j => o + eventBytes f j) off ≤
      8 * replayOffset (k+n) := by
  induction n generalizing k off with
  | zero => simpa using start
  | succ n ih =>
    rw [List.range'_succ,List.foldl_cons,show k+n.succ = k+1+n by omega]
    apply ih _ _ (by omega) (by omega)
    rw [replayOffset_succ]
    have := event_bytes_bound lay k lower (by omega)
    unfold eventBytes
    omega

theorem event_span_226 {f : Front} (lay : ReplayLayout f) :
    (List.range' 45 174).foldl (fun o j => o + eventBytes f j) 976 ≤
      8 * replayOffset 219 := by
  have off : replayOffset 45 = 110 := by
    iterate 45 rw [replayOffset_succ]
    rfl
  have width : replayWords 45 = 13 := by decide +kernel
  rw [List.range'_succ,List.foldl_cons]
  refine event_span lay 173 46 _ (by decide) (by decide) ?_
  have h := event_bytes_bound lay 45 (by decide) (by decide)
  rw [width] at h
  rw [show 46 = 45 + 1 by rfl,replayOffset_succ,off,width,eventBytes,ite_eq_left rfl]
  omega

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis

theorem view_before_batch {f g : Front} {a b : Answers}
    (h : past f a 220 = past g b 220) :
    View 219 f a g b ∧ Wire.draw a 219 = Wire.draw b 219 ∧ Wire.msg f 2 0 = Wire.msg g 2 0 := by
  change (request f a 219,ans a 219) :: past f a 219 = (request g b 219,ans b 219) :: past g b 219 at h
  rw [List.cons.injEq,Prod.mk.injEq] at h
  have v : View 219 f a g b := ⟨h.2,h.1.1⟩
  refine ⟨v,congrArg fe2OfAns h.1.2,?_⟩
  rw [Wire.msg,Wire.msg,v.bytes_eq (by decide : 2 ≤ 219)]

def FrontAt (R : Log) (w : Weight 0 × FE2) : Prop :=
  ∃ (f : Front) (a : Answers) (b : Wire.Base), Merkle.ReplayLayout f ∧
    past f a 220 = R ∧ Wire.front f a = some b ∧ batchRule b a = w

/-- A proof-side functional fixed by the history before request 220. -/
def historyInit : InitRule := fun R =>
  if h : ∃ w, FrontAt R w then Classical.choose h else (0,0)

theorem history_init_of_unique {R : Log} {w : Weight 0 × FE2}
    (hw : FrontAt R w) (uniq : ∀ v, FrontAt R v → v = w) : historyInit R = w := by
  have ex : ∃ v, FrontAt R v := ⟨w,hw⟩
  rw [historyInit,dite_eq_left ex]
  exact uniq _ (Classical.choose_spec ex)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Finset
open Lvm6.Balanced.Basis RowFold Merkle
open Lvm6.Subfield32.Fast (hdrBytesB)
open Wire (Answers Front)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

private def prefixOffset : Nat → Nat
  | 0 => 0
  | n+1 => prefixOffset n + replayWords n

private theorem prefixOffset_spec (n : Nat) : prefixOffset n = replayOffset n := by
  induction n with
  | zero => simp [prefixOffset, replayOffset]
  | succ n ih => rw [prefixOffset, replayOffset_succ, ih]

/-- Recompute the prefix length from the generated schedule, including
the additional two initial probe targets. -/
theorem replayOffset_226 : replayOffset 219 = 827 := by
  rw [← prefixOffset_spec]
  decide +kernel

variable {f g : Front} {a b : Answers}

theorem decoded_raw_size {vk c : Digest} {p : Proof} (hd : Wire.decode vk c p = some f) :
    f.raw.size = 14200 := by
  rw [← decoded_raw hd]
  change (wordsBytes (layout.map (replayValue p))).toArray.size = _
  rw [List.size_toArray, wordsBytes_length, List.length_map, layout_length]

private theorem prefixSlices (h : View 219 f a g b) (lf : ReplayLayout f) (lg : ReplayLayout g)
    (n : Nat) (hn : n ≤ 219) :
    f.raw.extract 0 (8 * replayOffset n) = g.raw.extract 0 (8 * replayOffset n) := by
  induction n with
  | zero =>
    trans ByteArray.empty
    · simp [replayOffset]
    · symm; simp [replayOffset]
  | succ n ih =>
    have prev := ih (by omega)
    rw [replayOffset_succ, Nat.mul_add]
    by_cases hn0 : n = 0
    · have hz : replayWords n = 0 := by subst n; decide +kernel
      simpa only [hz, Nat.mul_zero, Nat.add_zero] using prev
    have msg := h.bytes_eq (j := n) (by omega)
    rw [lf.slices n (by omega) (by omega), lg.slices n (by omega) (by omega)] at msg
    rw [ByteArray.extract_eq_extract_append_extract (a := f.raw) (8 * replayOffset n)
          (Nat.zero_le _) (Nat.le_add_right _ _),
        ByteArray.extract_eq_extract_append_extract (a := g.raw) (8 * replayOffset n)
          (Nat.zero_le _) (Nat.le_add_right _ _), prev, msg]

theorem View.raw_prefix (h : View 219 f a g b) (lf : ReplayLayout f) (lg : ReplayLayout g) :
    f.raw.extract 0 6616 = g.raw.extract 0 6616 := by
  have he := prefixSlices h lf lg 219 le_rfl
  rw [replayOffset_226] at he
  exact he

theorem View.raw_extract (h : View 219 f a g b) (lf : ReplayLayout f) (lg : ReplayLayout g)
    {i j : Nat} (hj : j ≤ 6616) : f.raw.extract i j = g.raw.extract i j := by
  have he := congrArg (fun w : ByteArray => w.extract i j) (h.raw_prefix lf lg)
  simpa only [ByteArray.extract_extract, Nat.zero_add, min_eq_left hj] using he

theorem View.raw_take (h : View 219 f a g b) (lf : ReplayLayout f) (lg : ReplayLayout g)
    {n : Nat} (hn : n ≤ 6616) : f.raw.data.toList.take n = g.raw.data.toList.take n := by
  have he := congrArg (fun w : ByteArray => w.data.toList) (h.raw_extract lf lg (i := 0) hn)
  simpa only [ByteArray.data_extract, Array.toList_extract, List.extract, Nat.sub_zero,
    List.drop_zero] using he

theorem View.header_eq (h : View 219 f a g b) (lf : ReplayLayout f) (lg : ReplayLayout g) :
    hdrBytesB f.raw = hdrBytesB g.raw := by
  unfold hdrBytesB
  congr 1
  exact h.raw_extract lf lg (by decide +kernel)

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast Finset
open Lvm6.KBB Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000
open Lvm6 Lvm6.KBB.Four Lvm6.SPB Lvm6.ProgB Lvm6.FrobK Lvm.E2V

def phaseClaims (b : Wire.Base) : FClaim × List FClaim :=
  let (p,mu,rl) := b
  (mergedClaim (endWord p.1.1.1) (wBitOfFB p.2) mu rl,residues p)

theorem fast_phase_front {f : Wire.Front} {a : Wire.Answers} {b : Wire.Base}
    (h : Wire.front f a = some b) :
    fastPhase (hdrView P17B (hdrBytesB f.raw)) (Wire.msg f 2 0) f.raw (Wire.events f a) =
      some (phaseClaims b,[]) := by
  have h := (front_checks h).2
  unfold Wire.frontProgram at h
  simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  obtain ⟨⟨p,r⟩,hp,⟨mu,t⟩,hm,⟨rl,s⟩,hr,_,hg,eq⟩ := h
  subst b
  dsimp only at hm hr hg
  have hs : s = [] := by
    cases s with
    | nil => rfl
    | cons _ _ => cases hg
  subst s
  simp only [fastPhase,VF.bind,VF.pure,Lvm6.KBB.Four.Fast.switch,hp,hm,hr,
    Option.bind_some,phaseClaims]

theorem replay_of_fast {α β : Type} {d : β → α} {p : VerifierProgram α} {fp : VF β}
    (h : TwinF d p fp) {raw : ByteArray} {tr : List NV} {v : β} (ok : fp raw tr = some (v,[])) :
    replayP p (tr.map (NV.val raw)) = some (d v,[]) := by
  have rel := h raw tr
  rw [ok] at rel
  generalize replayP p (tr.map (NV.val raw)) = out at rel ⊢
  cases out with
  | none => cases rel
  | some z =>
    cases rel with
    | some e => exact congrArg some (Prod.ext e.1.symm e.2)

theorem front_phase_replay (hg : guard6 = true) (hc : regChkB base6.Ti = true)
    {f : Wire.Front} {a : Wire.Answers} {b : Wire.Base} (h : Wire.front f a = some b) :
    replayP (openingPhase base6.Ti (hdrView P17B (hdrBytesB f.raw)) (Wire.msg f 2 0).toE2)
      ((Wire.events f a).map (NV.val f.raw)) = some (phaseDec (phaseClaims b),[]) :=
  replay_of_fast (phaseTwin hg hc _ _) (fast_phase_front h)

theorem claim_dec_injective : Function.Injective FClaim.dec := by
  rintro ⟨f,x⟩ ⟨g,y⟩ h
  have hx : x = y := FE2.toE2_injective (congrArg Prod.snd h)
  have he : f = g := by
    funext l
    apply FE2.toE2_injective
    have e := congrFun (congrArg Prod.fst h) (l.map FE2.toE2)
    change (f ((l.map FE2.toE2).map FE2.ofE2)).toE2 =
        (g ((l.map FE2.toE2).map FE2.ofE2)).toE2 at e
    have t : (l.map FE2.toE2).map FE2.ofE2 = l := by
      rw [List.map_map]; exact List.map_id'' (fun z => FE2.ofE2_toE2 z) l
    rw [t] at e
    exact e
  subst g; subst y; rfl

theorem initial_batch_phase {b d : Wire.Base} (gamma : FE2)
    (h : phaseDec (phaseClaims b) = phaseDec (phaseClaims d)) :
    initialBatch b gamma = initialBatch d gamma := by
  apply claim_dec_injective
  change (batchF gamma ((phaseClaims b).1 :: (phaseClaims b).2)).dec =
    (batchF gamma ((phaseClaims d).1 :: (phaseClaims d).2)).dec
  rw [batchF_dec,batchF_dec,List.map_cons,List.map_cons]
  have h1 : (phaseClaims b).1.dec = (phaseClaims d).1.dec := congrArg Prod.fst h
  have h2 : (phaseClaims b).2.map FClaim.dec = (phaseClaims d).2.map FClaim.dec :=
    congrArg Prod.snd h
  rw [h1,h2]

theorem batch_rule_eq (hg : guard6 = true) (hc : regChkB base6.Ti = true)
    {f g : Wire.Front} {a d : Wire.Answers} {b e : Wire.Base}
    (h1 : Wire.front f a = some b) (h2 : Wire.front g d = some e)
    (hh : hdrView P17B (hdrBytesB f.raw) = hdrView P17B (hdrBytesB g.raw))
    (hm : Wire.msg f 2 0 = Wire.msg g 2 0) (hd : Wire.draw a 219 = Wire.draw d 219)
    (he : (Wire.events f a).map (NV.val f.raw) = (Wire.events g d).map (NV.val g.raw)) :
    batchRule b a = batchRule e d := by
  have r1 := front_phase_replay hg hc h1
  have r2 := front_phase_replay hg hc h2
  rw [hh,hm,he] at r1
  have eq := congrArg Prod.fst (Option.some.inj (r1.symm.trans r2))
  rw [batchRule,batchRule,hd,initial_batch_phase (b := b) (d := e) _ eq]

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters
open Wire (Answers Front)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

def eventSize (f : Front) (k : Nat) :=
  (f.msgs[k]?.getD .empty).size - (if k == 45 then 96 else 0)

def eventLimit (f : Front) :=
  (List.range' 45 174).foldl (fun off k => off + eventSize f k) 976

abbrev ReadStream := Array NV × Nat

def readEvent (st : ReadStream) (w : Nat) : ReadStream :=
  (st.1.push (.rd st.2 w),st.2+w)

def fullEvents (st : ReadStream) (n : Nat) :=
  (List.range' 0 n).foldl (fun t _ => readEvent t 16) st

def eventStep (f : Front) (a : Answers) (st : ReadStream) (k : Nat) : ReadStream :=
  let n := eventSize f k
  let t := fullEvents st (n/16)
  let r := if n%16 == 8 then readEvent t 8 else t
  (r.1.push (.draw (ans a k)),r.2)

private theorem event_ite {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

theorem events_fold (f : Front) (a : Answers) :
    Wire.events f a = ((List.range' 45 174).foldl (eventStep f a) (#[],976)).1.toList := by
  simp only [Wire.events,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,event_ite,Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one,
      Nat.add_sub_cancel,show 219-45 = 174 by rfl,show 824+48+8+96 = 976 by rfl]
  refine congrArg (fun step : ReadStream → Nat → ReadStream =>
    ((List.range' 45 174).foldl step (#[],976)).1.toList) ?_
  funext st k
  unfold eventStep eventSize fullEvents readEvent ans
  dsimp only
  split_ifs <;> rfl

variable {f g : Front} {a b : Answers} {N : Nat}

def EventGood (f g : Front) (st : ReadStream) : Prop :=
  st.1.toList.map (NV.val f.raw) = st.1.toList.map (NV.val g.raw)

theorem read_event_good (raw : f.raw.data.toList.take N = g.raw.data.toList.take N)
    (st : ReadStream) (w : Nat) (ok : EventGood f g st) (fit : st.2 + w ≤ N) :
    EventGood f g (readEvent st w) := by
  have slice := congrArg (fun xs : List UInt8 => (xs.drop st.2).take w) raw
  simp only [List.drop_take,List.take_take,min_eq_left (by omega : w ≤ N-st.2)] at slice
  have eq : NV.val f.raw (.rd st.2 w) = NV.val g.raw (.rd st.2 w) := by
    rw [NV.val,NV.val,Lvm.Replay.bl,Lvm.Replay.bl,slice]
  unfold EventGood at ok ⊢
  simp only [readEvent,Array.toList_push,List.map_append,List.map_singleton,ok,eq]

theorem full_events_good (raw : f.raw.data.toList.take N = g.raw.data.toList.take N)
    (st : ReadStream) (n : Nat) (ok : EventGood f g st) (fit : st.2 + 16*n ≤ N) :
    EventGood f g (fullEvents st n) ∧ (fullEvents st n).2 = st.2 + 16*n := by
  induction n with
  | zero => exact ⟨ok,by simp [fullEvents]⟩
  | succ n ih =>
    obtain ⟨good,pos⟩ := ih (by omega)
    have step : fullEvents st (n+1) = readEvent (fullEvents st n) 16 := by
      rw [fullEvents,List.range'_1_concat,List.foldl_append]
      rfl
    rw [step]
    exact ⟨read_event_good raw _ _ good (by omega),by change (fullEvents st n).2 + 16 = _; omega⟩

theorem event_step_good (raw : f.raw.data.toList.take N = g.raw.data.toList.take N)
    (st : ReadStream) (k : Nat) (ok : EventGood f g st) (fit : st.2 + eventSize f k ≤ N) :
    EventGood f g (eventStep f a st k) ∧ (eventStep f a st k).2 ≤ st.2 + eventSize f k := by
  let n := eventSize f k
  let t := fullEvents st (n/16)
  have he : st.2 + n ≤ N := fit
  obtain ⟨good,pos⟩ := full_events_good raw st (n/16) ok (by omega)
  change t.2 = _ at pos
  let r := if n%16 == 8 then readEvent t 8 else t
  have hr : EventGood f g r ∧ r.2 ≤ st.2 + n := by
    unfold r
    split
    next h =>
      have : n%16 = 8 := eq_of_beq h
      exact ⟨read_event_good raw t 8 good (by omega),by change t.2 + 8 ≤ _; omega⟩
    next => exact ⟨good,by omega⟩
  refine ⟨?_,hr.2⟩
  change (r.1.push (.draw (ans a k))).toList.map (NV.val f.raw) =
    (r.1.push (.draw (ans a k))).toList.map (NV.val g.raw)
  have e := hr.1
  unfold EventGood at e
  simp only [Array.toList_push,List.map_append,List.map_singleton,e,NV.val]

theorem View.event_step (h : View 219 f a g b) (k : Nat) (lt : k < 219) (st : ReadStream) :
    eventStep f a st k = eventStep g b st k := by
  have size : eventSize f k = eventSize g k := by rw [eventSize,eventSize,h.bytes_eq lt.le]
  simp only [eventStep,size,(past_eq h.prior lt).2]

theorem event_limit_mono (f : Front) (ks : List Nat) (start : Nat) :
    start ≤ ks.foldl (fun off k => off + eventSize f k) start := by
  induction ks generalizing start with
  | nil => exact le_rfl
  | cons k ks ih =>
    rw [List.foldl_cons]
    exact (Nat.le_add_right _ _).trans (ih _)

theorem View.event_loop (h : View 219 f a g b)
    (raw : f.raw.data.toList.take N = g.raw.data.toList.take N)
    (ks : List Nat) (early : ∀ k ∈ ks, k < 219) (st : ReadStream) (cap : Nat)
    (ok : EventGood f g st) (pos : st.2 ≤ cap)
    (fit : ks.foldl (fun off k => off + eventSize f k) cap ≤ N) :
    (ks.foldl (eventStep f a) st).1.toList.map (NV.val f.raw) =
    (ks.foldl (eventStep g b) st).1.toList.map (NV.val g.raw) := by
  induction ks generalizing st cap with
  | nil => exact ok
  | cons k ks ih =>
    rw [List.foldl_cons] at fit
    have le := (event_limit_mono f ks (cap + eventSize f k)).trans fit
    obtain ⟨good,step⟩ := event_step_good (a := a) raw st k ok (by omega)
    rw [List.foldl_cons,List.foldl_cons,← h.event_step k (early k List.mem_cons_self)]
    exact ih (fun j hj => early j (List.mem_cons_of_mem k hj)) _
      (cap + eventSize f k) good (by omega) fit

theorem View.events_of_fold (h : View 219 f a g b) (ks : List Nat)
    (earlier : ∀ k ∈ ks, k < 219)
    (left : Wire.events f a = (ks.foldl (eventStep f a) (#[],976)).1.toList)
    (right : Wire.events g b = (ks.foldl (eventStep g b) (#[],976)).1.toList)
    (raw : f.raw.data.toList.take N = g.raw.data.toList.take N)
    (fit : ks.foldl (fun off k => off + eventSize f k) 976 ≤ N) :
    (Wire.events f a).map (NV.val f.raw) = (Wire.events g b).map (NV.val g.raw) := by
  have eq := h.event_loop raw ks earlier (#[],976) 976 (by simp [EventGood]) le_rfl fit
  exact (congrArg (List.map (NV.val f.raw)) left).trans
    (eq.trans (congrArg (List.map (NV.val g.raw)) right).symm)

theorem View.events_eq (h : View 219 f a g b)
    (raw : f.raw.data.toList.take (eventLimit f) = g.raw.data.toList.take (eventLimit f)) :
    (Wire.events f a).map (NV.val f.raw) = (Wire.events g b).map (NV.val g.raw) := by
  refine h.events_of_fold (List.range' 45 174) ?_ (events_fold f a) (events_fold g b) raw ?_
  · intro k hk
    rw [List.mem_range'_1] at hk
    omega
  · unfold eventLimit
    exact le_rfl

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast Finset
open Lvm6.KBB Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000
open Lvm6 Lvm6.KBB.Four Lvm6.SPB Lvm6.ProgB Lvm6.FrobK Lvm.E2V
open Wire (Answers Front)
open Merkle (ReplayLayout)
noncomputable section

theorem event_limit_bound {f : Front} (lay : ReplayLayout f) : eventLimit f ≤ 6616 := by
  have size : eventSize f = eventBytes f := by
    funext k
    simp only [eventSize,eventBytes,beq_iff_eq]
  have span := event_span_226 lay
  rw [replayOffset_226] at span
  unfold eventLimit
  rw [size]
  exact span

theorem history_batch_eq (hg : guard6 = true) (hc : regChkB base6.Ti = true)
    {f g : Front} {a d : Answers} {b e : Wire.Base}
    (lf : ReplayLayout f) (lg : ReplayLayout g)
    (h1 : Wire.front f a = some b) (h2 : Wire.front g d = some e)
    (pastEq : past f a 220 = past g d 220) : batchRule b a = batchRule e d := by
  obtain ⟨v,draw,msg⟩ := view_before_batch pastEq
  exact batch_rule_eq hg hc h1 h2 (congrArg (hdrView P17B) (v.header_eq lf lg)) msg draw
    (v.events_eq (v.raw_take lf lg (event_limit_bound lf)))

theorem history_batch (hg : guard6 = true) (hc : regChkB base6.Ti = true)
    {f : Front} {a : Answers} {b : Wire.Base}
    (lf : ReplayLayout f) (h : Wire.front f a = some b) :
    historyInit (past f a 220) = batchRule b a := by
  refine history_init_of_unique ⟨f,a,b,lf,rfl,h,rfl⟩ ?_
  rintro _ ⟨g,d,e,lg,pastEq,h2,rfl⟩
  exact history_batch_eq hg hc lg lf h2 h pastEq

end
end Lvm6.Balanced.Adaptive

