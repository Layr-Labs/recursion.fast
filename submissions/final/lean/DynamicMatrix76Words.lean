import DynamicMatrix76
namespace Trial.Entry.DynamicMatrix
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Inner4Ary
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
private theorem fixed_length {α β : Type} (l : List α) (f : α → List β)
    (n : Nat) (h : ∀ a, (f a).length = n) :
    (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.add_mul,one_mul]
    omega
private theorem block {α β : Type} (l : List α) (f : α → List β) (n i : Nat)
    (h : ∀ a, (f a).length = n) (hi : i < l.length) (tail : List β) :
    (((l.flatMap f ++ tail).drop (i*n)).take n) = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.flatMap_cons,List.append_assoc]
    cases i with
    | zero =>
      rw [Nat.zero_mul,List.drop_zero,List.getElem_cons_zero]
      exact h a ▸ List.take_left
    | succ i =>
      rw [Nat.succ_mul,Nat.add_comm,← h a,List.drop_length_add_append,List.getElem_cons_succ]
      simp only [h a]
      exact ih i (by simpa using hi)
theorem digest_at (a b : Array Nat) (i : Nat) (hi : i < (a++b).size) :
    (((values a b).coeff.toList.drop (i*4)).take 4) =
      (List.range 4).map fun j => kOf ((a++b)[i] >>> (64*j)) := by
  simp only [values,List.toList_toArray,digestWords,List.append_assoc]
  have e := block (a++b).toList (fun d => (List.range 4).map fun j => kOf (d >>> (64*j)))
      4 i (by simp) (by simpa using hi)
  simpa only [Array.getElem_toList] using e
    (((positions Auth.first a).toList.flatMap firstCoeffs) ++
      ((positions Auth.second b).toList.flatMap secondCoeffs))
private theorem first_len (x : Nat) : (firstCoeffs x).length = 23 := by
  simp [firstCoeffs,(row_coefficients x []).1]
private theorem second_len (x : Nat) : (secondCoeffs x).length = 519 := by
  simp [secondCoeffs,(final_coefficients x []).1]
private theorem digest_len (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) :
    (digestWords (a++b)).length = 44 := by
  unfold digestWords
  rw [fixed_length _ _ 4 (by simp)]
  simp [ha,hb]
theorem first_at (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4)
    (i : Nat) (hi : i < 31) :
    (((values a b).coeff.toList.drop (44+i*23)).take 23) =
      firstCoeffs (positions Auth.first a)[i]! := by
  have fit : i < (positions Auth.first a).size := by simp [positions,Auth.first,hi]
  simp only [values,List.toList_toArray,List.append_assoc,← digest_len a b ha hb,
    List.drop_length_add_append,getElem!_pos (positions Auth.first a) i fit]
  have e := block (positions Auth.first a).toList firstCoeffs 23 i first_len
    (by simpa using fit) ((positions Auth.second b).toList.flatMap secondCoeffs)
  simpa using e
theorem second_at (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4)
    (i : Nat) (hi : i < 20) :
    (((values a b).coeff.toList.drop (757+i*519)).take 519) =
      secondCoeffs (positions Auth.second b)[i]! := by
  have fit : i < (positions Auth.second b).size := by simp [positions,Auth.second,hi]
  have len : (digestWords (a++b) ++ (positions Auth.first a).toList.flatMap firstCoeffs).length
      = 757 := by
    rw [List.length_append,digest_len a b ha hb,fixed_length _ _ 23 first_len]
    simp [positions,Auth.first]
  simp only [values,List.toList_toArray,← len,List.drop_length_add_append,getElem!_pos (positions Auth.second b) i fit]
  have e := block (positions Auth.second b).toList secondCoeffs 519 i second_len
    (by simpa using fit) []
  simpa using e
theorem row_eval (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4)
    (i : Nat) (hi : i < 31) (s : List FE2) :
    dotAt ((((values a b).coeff.toList.drop (44+i*23)).take 23).drop 16) s 7 =
      (highEvalF 15 7 s (nwF (kOf (positions Auth.first a)[i]!))).toE2 := by
  rw [first_at a b ha hb i hi]
  let x := (positions Auth.first a)[i]!
  let prefixWords := kOf x :: (List.range 15).map (fun i => 1 + (nwF (kOf x)).getD i 0)
  have size : prefixWords.length = 16 := by simp [prefixWords]
  change dotAt ((prefixWords ++ coefficients x 15 7).drop 16) s 7 = _
  rw [← size,List.drop_left]
  exact (row_coefficients x s).2
theorem final_eval (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4)
    (i : Nat) (hi : i < 20) (s : List FE2) :
    dotAt ((((values a b).coeff.toList.drop (757+i*519)).take 519).drop 1) s 518 =
      (fpolyEvalF 9 6 s (nwF (kOf (positions Auth.second b)[i]!))).toE2 := by
  rw [second_at a b ha hb i hi]
  exact (final_coefficients _ s).2
private theorem offset_length (d x : Nat) :
    (routeOffsets d x).length = (d+1)*4 := by
  unfold routeOffsets
  rw [fixed_length _ _ 4 (by simp)]
  simp
theorem first_routes (a b : Array Nat) (i : Nat) (hi : i < 31) :
    (((values a b).offsets.toList.drop (i*36)).take 36) =
      routeOffsets 8 (positions Auth.first a)[i]! := by
  have fit : i < (positions Auth.first a).size := by simp [positions,Auth.first,hi]
  simp only [values,List.toList_toArray,getElem!_pos (positions Auth.first a) i fit]
  have e := block (positions Auth.first a).toList (routeOffsets 8) 36 i (offset_length 8)
    (by simpa using fit) ((positions Auth.second b).toList.flatMap (routeOffsets 7))
  simpa using e
theorem second_routes (a b : Array Nat) (i : Nat) (hi : i < 20) :
    (((values a b).offsets.toList.drop (1116+i*32)).take 32) =
      routeOffsets 7 (positions Auth.second b)[i]! := by
  have fit : i < (positions Auth.second b).size := by simp [positions,Auth.second,hi]
  have len : ((positions Auth.first a).toList.flatMap (routeOffsets 8)).length = 1116 := by
    rw [fixed_length _ _ _ (offset_length 8)]
    simp [positions,Auth.first]
  simp only [values,List.toList_toArray,← len,List.drop_length_add_append,
    getElem!_pos (positions Auth.second b) i fit]
  have e := block (positions Auth.second b).toList (routeOffsets 7) 32 i (offset_length 7)
    (by simpa using fit) []
  simpa using e
theorem path_digit (x d j : Nat) (hj : j ≤ d) :
    (((routeOffsets d x).drop (j*4)).take 4) =
      List.replicate 4 (if j < d then 4*((x >>> (2*j))%4)
        else capChunkOffset4 (x >>> (2*d))) := by
  let l := (List.range d).map (fun i => 4*((x >>> (2*i))%4))
  let tail := capChunkOffset4 (x >>> (2*d))
  have len : l.length = d := by simp [l]
  have le : j < (l ++ [tail]).length := by simp [len,hj]
  have h := block (l ++ [tail]) (List.replicate 4) 4 j (by simp) le []
  rw [List.append_nil] at h
  unfold routeOffsets
  refine h.trans ?_
  split
  · rename_i hlt
    rw [List.getElem_append_left (by omega : j < l.length)]
    simp [l]
  · have eq : j = d := by omega
    rw [List.getElem_append_right (by omega : l.length ≤ j)]
    simp [eq,len,tail]
end Trial.Entry.DynamicMatrix
