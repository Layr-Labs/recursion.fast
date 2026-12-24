import PackedBundle0301
import PackedBundle0331
import PackedBundle0172Part1
import PackedBundle0078Part1
import LvmFieldE2Correct

namespace Packed674
open Lvm Lvm6 Lvm6.Whir Lvm6.Balanced LeanVM.Parameters LeanVM.Protocol.Whir
open LeanVM.Protocol.Whir.AffineCombiner
set_option maxRecDepth 5000
set_option maxHeartbeats 500000

def halve (x : FK) (vs : Array FE2) (c : FE2 × FE2) : Array FE2 :=
  Array.ofFn fun i : Fin (vs.size/2) =>
    vs[2*i.val+1]! + (c.1 + c.2.mulK x) * vs[2*i.val]!

private theorem runHalves (x : FK) (cs : List (FE2 × FE2)) (row : Array FE2)
    (f : FE2 × FE2 → Array FE2 → Id (ForInStep (Array FE2)))
    (h : ∀ a b, f a b = pure (ForInStep.yield (halve x b a))) :
    forIn cs row f = pure (cs.foldl (halve x) row) := by
  have eq : f = fun a b => pure (ForInStep.yield (halve x b a)) := funext fun a => funext (h a)
  rw [eq,List.forIn_pure_yield_eq_foldl]

theorem row_eq (x : FK) (cs : Array (FE2 × FE2)) (row : Array FE2) :
    foldRow x cs row = (cs.toList.foldl (halve x) row)[0]! := by
  simp only [foldRow,Id.run]
  rw [← Array.forIn_toList,runHalves x _ _ _ (by rintro ⟨a,b⟩ v; rfl)]
  rfl

noncomputable def roundOf (c : FE2 × FE2) : Rnd E2 :=
  ⟨0,0,0,0,c.1.toE2,c.2.toE2⟩

theorem halve_read (x : FK) (cs : FE2 × FE2) {m : Nat} (vs : Array FE2)
    (hs : vs.size = 2^(m+1)) (v : Fin m → Bool) :
    (halve x vs cs)[bitsToNat v]!.toE2 =
      vs[bitsToNat (Fin.cons true v)]!.toE2 +
        ((roundOf cs).α + (roundOf cs).β * Quad.C x.toBF64) * vs[bitsToNat (Fin.cons false v)]!.toE2 := by
  have h : bitsToNat v < vs.size / 2 := by
    rw [hs,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact bitsToNat_lt _
  unfold halve
  rw [getElem!_pos _ _ (by simpa using h),Array.getElem_ofFn,
    Sound.bitsToNat_cons,Sound.bitsToNat_cons]
  simp only [Bool.toNat_true,Bool.toNat_false,Nat.zero_add,Nat.add_comm 1,
    FE2.toE2_add,FE2.fe2_mul_eq,FE2.toE2_mulK,roundOf]

theorem row_fold (x : FK) (cs : List (FE2 × FE2)) (j : Nat) (count : cs.length = j)
    (vs : Array FE2) (hs : vs.size = 2^j) :
    ((cs.foldl (halve x) vs)[0]!).toE2 = foldRowE (m := 0) (Quad.C x.toBF64) j
      (cs.map roundOf) (fun u => vs[bitsToNat u]!.toE2) lane0 := by
  induction j generalizing cs vs with
  | zero =>
    simp only [Whir.foldRowE,bitsToNat]
    simp [List.length_eq_zero_iff.mp count]
  | succ j ih =>
    cases cs with
    | nil => simp at count
    | cons c cs =>
      have h : (halve x vs c).size = 2^j := by simp [halve,hs,pow_succ]
      simp only [List.foldl_cons,List.map_cons,Whir.foldRowE,List.tail_cons,List.headD_cons]
      rw [ih cs (by simpa using count) _ h]
      refine congrArg (fun f => Whir.foldRowE (m := 0) (Quad.C x.toBF64) j (cs.map roundOf) f lane0) ?_
      funext v
      exact halve_read x c vs (by rw [hs,Nat.zero_add]) v

theorem packed_fold {n : Nat} (dom : Fin n ↪ E2) (rows : Fin n → ByteArray)
    (i : Fin n) (x : FK) (hx : dom i = Quad.C x.toBF64)
    (cs : Array (FE2 × FE2)) (count : cs.size = 4) :
    (foldRow x cs (Array.ofFn fun b : Fin 16 => readE (rows i) (16*b.val))).toE2 =
    foldsQ dom (m := 0) 4 (cs.toList.map roundOf) (Layer.lanesWord rows) lane0 i := by
  rw [row_eq,row_fold x _ 4 (by simpa using count) _ (by simp),foldsQ_eq_foldRowE,hx]
  refine congrArg (fun f => Whir.foldRowE (m := 0) (Quad.C x.toBF64) 4 (cs.toList.map roundOf) f lane0) ?_
  funext u
  rw [getElem!_pos _ _ (by simpa using bitsToNat_lt u),Array.getElem_ofFn]
  simp only [Layer.lanesWord,Recovery.values,PackedTable.laneIndex]
  rw [bitsEquiv_val (κ := 4) u]

theorem pulls_lift {n m : Nat} (dom : Fin n ↪ E2) (base : Wd E2 n m)
    (d : Nat) (B : Tup E2 m → Prop) (A : Nat → Nat)
    (j t : Nat) (rs : List (Rnd E2)) (Q : Wd E2 n (0+j)) (bad : Tup E2 (0+j) → Prop)
    (prev : Locate.Lift dom base d B Q bad t) :
    Locate.Lift dom base d B (foldsQ dom (m := 0) j rs Q)
      (pulls dom (m := 0) A d t j rs Q bad) (t+j) := by
  induction j generalizing t rs with
  | zero => exact prev
  | succ j ih =>
    rw [foldsQ,pulls,show t+(j+1) = t+1+j by omega]
    exact ih (t+1) rs.tail _ _ (Locate.lift_step dom prev (A t) _ _)

theorem four_lift {n : Nat} (dom : Fin n ↪ E2) (rows : Fin n → ByteArray)
    (d : Nat) (B : Tup E2 4 → Prop) (A : Nat → Nat) (cs : Array (FE2 × FE2)) :
    Locate.Lift dom (Layer.lanesWord rows) d B
      (foldsQ dom (m := 0) 4 (cs.toList.map roundOf) (Layer.lanesWord rows))
      (pulls dom (m := 0) A d 0 4 (cs.toList.map roundOf) (Layer.lanesWord rows) B) 4 :=
  pulls_lift dom _ d B A 4 0 _ _ _ (Locate.lift_start dom _ d B)

theorem update_correct (t a b : FE2) (v : Array FE2) :
    (updateTarget t a b v).toE2 = foldClaim t.toE2 a.toE2 b.toE2
      v[0]!.toE2 v[1]!.toE2 v[2]!.toE2 v[3]!.toE2 := by
  simp only [updateTarget,FE2.toE2_add,FE2.fe2_mul_eq,FE2.toE2_sq,foldClaim,CharTwo.sub_eq_add]
  ring

theorem advice_correct (s : Sample) (a b advice : FE2) :
    (s.step a b advice).target.toE2 = s.target.toE2 +
      (a.toE2 + b.toE2 * s.z.toE2 - s.weights.head!.toE2) * advice.toE2 := by
  simp only [Sample.step,FE2.toE2_add,FE2.fe2_mul_eq,CharTwo.sub_eq_add]
  ring

end Packed674
