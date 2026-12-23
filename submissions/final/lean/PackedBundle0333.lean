import PackedFoldRow
import Subfield32Novel
import PackedBundle0331
import PackedBundle0320
import PackedBundle0315
import PackedBundle0328

section ScopePackedBEEPDot


namespace Packed674.BEEP
open Lvm LeanVM.Parameters
set_option maxHeartbeats 350000
set_option maxRecDepth 5000

variable {α : Type} [Inhabited α]

def zipStep (act : FE2 → α → FE2) (x : FE2) (st : FE2 × Subarray α) : Id (ForInStep (FE2 × Subarray α)) :=
  match Std.Stream.next? st.2 with
  | none => pure (.done st)
  | some (c,s') => pure (.yield (st.1 + act x c,s'))

def stream (poly : Array α) (i : Nat) (h : i ≤ poly.size) : Subarray α :=
  ⟨{ array := poly, start := i, stop := poly.size, start_le_stop := h, stop_le_array_size := le_rfl }⟩

theorem stream_step (act : FE2 → α → FE2) (poly : Array α) (i : Nat) (h : i < poly.size) (x acc : FE2) :
    zipStep act x (acc,stream poly i h.le) =
      pure (ForInStep.yield (acc+act x poly[i]!,stream poly (i+1) h)) := by
  rw [getElem!_pos poly i h]
  have eq : Std.Stream.next? (stream poly i h.le) = some (poly[i],stream poly (i+1) h) := by
    change (if hj : i < poly.size then some (poly[i],stream poly (i+1) hj) else none) = _
    rw [dite_eq_left h]
  simp only [zipStep,eq]

theorem zip_sum (act : FE2 → α → FE2) (val : α → E2)
    (ha : ∀ x y, (act x y).toE2 = x.toE2 * val y) (xs : List FE2) (poly : Array α) (i : Nat) (h : i+xs.length ≤ poly.size)
    (acc : FE2) :
    (Id.run (forIn xs (acc,stream poly i (by omega)) (zipStep act))).1.toE2 =
      acc.toE2 + ∑ j ∈ Finset.range xs.length, xs[j]!.toE2 * val poly[i+j]! := by
  induction xs generalizing i acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons,stream_step act poly i (by simp at h; omega)]
    simp only [pure_bind,List.length_cons,Finset.sum_range_succ']
    rw [ih (i+1) (by simp at h; omega)]
    simp only [FE2.toE2_add,ha,List.getElem!_cons_succ,List.getElem!_cons_zero,
      Nat.add_zero,show ∀ j, i+1+j = i+(j+1) from fun _ => by omega]
    ring

end Packed674.BEEP

end ScopePackedBEEPDot

section ScopePackedBEEPRoots



namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters
set_option maxHeartbeats 400000
set_option maxRecDepth 5000

def rootStep (rs : Array FK) (j : Nat) : Array FK :=
  rs.push (rs.toList.foldl (fun w r => w*w + r*w) ⟨(Lvm6.Subfield32.encode (2^j)).toUInt64⟩)

theorem roots_eq : roots16 = (List.range 16).foldl rootStep #[] := by
  simp only [roots16,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    ← Array.forIn_toList,List.forIn_pure_yield_eq_foldl,pure_bind]
  rfl

theorem root_spec (n : Nat) :
    let rs := (List.range n).foldl rootStep #[]
    rs.size = n ∧
    (∀ i, i < n → rs[i]!.toBF64 = vanishingAt i (basisVec i)) ∧
    ∀ z : FK, (rs.toList.foldl (fun w r => w*w+r*w) z).toBF64 = vanishingAt n z.toBF64 := by
  induction n with
  | zero => simp [vanishingAt]
  | succ n ih =>
    let rs := (List.range n).foldl rootStep #[]
    obtain ⟨size,read,ev⟩ := ih
    change ∀ z : FK, (rs.toList.foldl (fun w r => w*w+r*w) z).toBF64 = vanishingAt n z.toBF64 at ev
    let x : FK := ⟨(Lvm6.Subfield32.encode (2^n)).toUInt64⟩
    let r := rs.toList.foldl (fun w r => w*w+r*w) x
    have hr : r.toBF64 = vanishingAt n (basisVec n) := ev x
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (rs.push r).size = n+1 ∧ _
    refine ⟨by rw [Array.size_push,size],?_,?_⟩
    · intro i hi
      change (rs.push r)[i]!.toBF64 = _
      rw [getElem!_pos _ _ (by rw [Array.size_push,size]; exact hi),Array.getElem_push]
      by_cases h : i < n
      · rw [dite_eq_left (by rw [size]; exact h)]
        have hh := read i h
        rw [getElem!_pos _ _ (by rw [size]; exact h)] at hh
        exact hh
      · have : i = n := by omega
        subst i
        rw [dite_eq_right (by rw [size]; omega)]
        exact hr
    · intro z
      change ((rs.push r).toList.foldl (fun w r => w*w+r*w) z).toBF64 = _
      simp only [Array.toList_push,List.foldl_append,List.foldl_cons,List.foldl_nil,
        FK.toBF64_add,FK.toBF64_mul,hr,ev,vanishingAt_succ,pow_two]

end Packed674.BEEP

end ScopePackedBEEPRoots

section ScopePackedBEEPDelta


namespace Packed674.BEEP
open Lvm Lvm6 Lvm6.Whir Lvm6.Balanced LeanVM.Parameters LeanVM.Protocol.Whir
set_option maxHeartbeats 500000

theorem fold_delta (x : FK) (δ : E2) (cs : List (FE2 × FE2)) (m : Nat) (hc : cs.length = m)
    (a b : Array FE2) (ha : a.size = 2^m) (hb : b.size = 2^m)
    (h : ∀ i : Nat, i < 2^m → b[i]!.toE2 = a[i]!.toE2 + if i+1 = 2^m then δ else 0) :
    (cs.foldl (halve x) b)[0]!.toE2 = (cs.foldl (halve x) a)[0]!.toE2 + δ := by
  induction m generalizing a b cs with
  | zero =>
    rw [List.length_eq_zero_iff.mp hc]
    simpa using h 0 (by decide)
  | succ m ih =>
    cases cs with
    | nil => simp at hc
    | cons c cs =>
      rw [pow_succ] at ha hb h
      have asz : (halve x a c).size = 2^m := by simp [halve,ha]
      have bsz : (halve x b c).size = 2^m := by simp [halve,hb]
      refine ih cs (by simpa using hc) _ _ asz bsz ?_
      intro i hi
      rw [getElem!_pos (halve x b c) i (by rw [bsz]; exact hi),
          getElem!_pos (halve x a c) i (by rw [asz]; exact hi)]
      simp only [halve,Array.getElem_ofFn,FE2.toE2_add,FE2.fe2_mul_eq]
      simp only [h (2*i+1) (by omega),h (2*i) (by omega),ite_eq_right (by omega : 2*i+1 ≠ 2^m*2),
        show 2*i+1+1 = 2^m*2 ↔ i+1 = 2^m by omega]
      ring

end Packed674.BEEP

end ScopePackedBEEPDelta

section ScopePackedBEEPBytes


namespace Packed674.BEEP
open Lvm
set_option maxHeartbeats 130000

theorem bytes_fold (f : Nat → UInt8) (n k acc : Nat) :
    (List.range' k n).foldl (fun x j => x+(f j).toNat * 256^j) acc =
      acc + CompPoly.Bytes.ofListLE ((List.range' k n).map f) * 256^k := by
  induction n generalizing k acc with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ,List.foldl_cons,ih,List.map_cons,CompPoly.Bytes.ofListLE_cons,pow_succ]
    ring

theorem little_fold (a : ByteArray) (i n : Nat) :
    Layer.little a i n = (List.range n).foldl (fun x j => x+a[i+j]!.toNat*256^j) 0 := by
  rw [Layer.little_spec]
  simp only [Layer.littleRaw,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,Std.Legacy.Range.size,Nat.sub_zero,
    Nat.add_sub_cancel,Nat.div_one,List.range_eq_range']
  rfl

theorem little_vec_nat (a : ByteArray) (i : Nat) (v : Vector UInt8 8)
    (h : ∀ j : Nat, (hj : j < 8) → a[i+j]! = v[j]) :
    Layer.little a i 8 = CompPoly.Bytes.ofVecLE v := by
  let f := fun j => a[i+j]!
  have vl : (List.range' 0 8).map f = v.toList := by
    apply List.ext_getElem (by simp)
    intro k hk hk'
    have lt : k < 8 := by simpa using hk
    simpa [f,List.getElem_range'] using h k lt
  rw [little_fold,List.range_eq_range',CompPoly.Bytes.ofVecLE,← vl]
  simpa only [zero_add,pow_zero,mul_one] using bytes_fold f 8 0 0

theorem little_vec (a : ByteArray) (i : Nat) (v : Vector UInt8 8)
    (h : ∀ j : Nat, (hj : j < 8) → a[i+j]! = v[j]) :
    (⟨(Layer.little a i 8).toUInt64⟩ : FK) = FK.ofBytes v := by
  rw [little_vec_nat a i v h,← FK.ofBytes_toNat]
  simp

theorem little_append (a b : ByteArray) (i : Nat) (h : i+8 ≤ a.size) :
    Layer.little (a++b) i 8 = Layer.little a i 8 := by
  let v : Vector UInt8 8 := Vector.ofFn fun j => a[i+j.val]!
  have hv (j : Nat) (hj : j < 8) : a[i+j]! = v[j] := by simp [v]
  rw [little_vec_nat a i v hv]
  refine little_vec_nat _ _ v ?_
  intro j hj
  rw [← hv j hj,getElem!_pos _ _ (by rw [ByteArray.size_append]; omega),
    ByteArray.getElem_append_left (by omega),getElem!_pos a _ (by omega)]

end Packed674.BEEP

end ScopePackedBEEPBytes

section ScopePackedBEEPFactors


namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def factorStep (st : FE2 × Array FE2) (r : FK) : FE2 × Array FE2 :=
  (st.1.sq + st.1.mulK r,st.2.push (st.1.mulK r⁻¹))

theorem factors_eq (z : FE2) : factors z = (roots16.toList.foldl factorStep (z,#[])).2 := by
  simp only [factors,rootsAndInv,Array.toList_map,List.foldl_map,Id.run,← Array.forIn_toList,List.forIn_pure_yield_eq_foldl,pure_bind]
  rfl

noncomputable def factorVal (z : E2) (i : Nat) : E2 :=
  ((normVanishing i).map (algebraMap K E2)).eval z

noncomputable def vanVal (z : E2) (i : Nat) : E2 :=
  ((vanishing i).map (algebraMap K E2)).eval z

theorem quad_cast (a : K) : Quad.C a = algebraMap K E2 a := rfl

theorem factor_run (z : FE2) (rs : List FK)
    (h : ∀ i, i < rs.length → rs[i]!.toBF64 = vanishingAt i (basisVec i)) :
    let st := rs.foldl factorStep (z,#[])
    st.2.size = rs.length ∧ st.1.toE2 = vanVal z.toE2 rs.length ∧
      ∀ i, i < rs.length → st.2[i]!.toE2 = factorVal z.toE2 i := by
  induction rs using List.reverseRecOn with
  | nil => simp [vanVal,vanishing_zero]
  | append_singleton rs r ih =>
    have prev (i : Nat) (hi : i < rs.length) : rs[i]!.toBF64 = vanishingAt i (basisVec i) := by
      have hh := h i (by simp; omega)
      rw [getElem!_pos _ _ (by simp; omega),List.getElem_append_left hi] at hh
      rw [getElem!_pos rs i hi]
      exact hh
    have hr : r.toBF64 = vanishingAt rs.length (basisVec rs.length) := by
      have hh := h rs.length (by simp)
      rw [getElem!_pos _ _ (by simp),List.getElem_append_right le_rfl] at hh
      simpa using hh
    let st := rs.foldl factorStep (z,#[])
    obtain ⟨len,ev,read⟩ := ih prev
    change st.2.size = rs.length at len
    change st.1.toE2 = _ at ev
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_cons,
      List.length_nil,Nat.zero_add]
    change (st.2.push (st.1.mulK r⁻¹)).size = _ ∧ (st.1.sq + st.1.mulK r).toE2 = _ ∧ _
    refine ⟨by rw [Array.size_push,len],?_,?_⟩
    · rw [FE2.toE2_add,FE2.toE2_sq,FE2.toE2_mulK,quad_cast,hr,ev]
      simp only [vanVal,vanishing_succ,Polynomial.map_mul,Polynomial.map_add,map_C,eval_mul,eval_add,eval_C]
      ring
    · intro i hi
      change (st.2.push (st.1.mulK r⁻¹))[i]!.toE2 = _
      rw [getElem!_pos _ _ (by rw [Array.size_push,len]; exact hi),Array.getElem_push]
      by_cases lt : i < rs.length
      · rw [dite_eq_left (by rw [len]; exact lt)]
        have hh : st.2[i]!.toE2 = factorVal z.toE2 i := read i lt
        rwa [getElem!_pos _ _ (by rw [len]; exact lt)] at hh
      · have : i = rs.length := by omega
        subst i
        rw [dite_eq_right (by rw [len]; omega),FE2.toE2_mulK,FK.toBF64_inv,quad_cast,hr,ev]
        simp only [factorVal,vanVal,normVanishing,Polynomial.map_mul,map_C,eval_mul,eval_C,map_inv₀]
        rw [mul_comm]

theorem factors_spec (z : FE2) (i : Nat) (hi : i < 16) :
    (factors z)[i]!.toE2 = factorVal z.toE2 i := by
  obtain ⟨len,read,_⟩ := root_spec 16
  have size : roots16.size = 16 := by rw [roots_eq]; exact len
  have h (j : Nat) (hj : j < roots16.toList.length) :
      roots16.toList[j]!.toBF64 = vanishingAt j (basisVec j) := by
    have hj' : j < roots16.size := by simpa using hj
    rw [getElem!_pos roots16.toList j hj,Array.getElem_toList,← getElem!_pos roots16 j hj',roots_eq]
    exact read j (by omega)
  rw [factors_eq]
  exact (factor_run z _ h).2.2 i (by simpa only [Array.length_toList,size] using hi)

end Packed674.BEEP

end ScopePackedBEEPFactors

section ScopePackedBEEPSuffix

namespace Packed674.BEEP
open Lvm
set_option maxHeartbeats 100000
theorem little_suffix (a : ByteArray) (x : FK) :
    (⟨(Layer.little (a ++ ByteArray.mk (FK.toBytes x).toArray) a.size 8).toUInt64⟩ : FK) = x := by
  refine (little_vec _ _ (FK.toBytes x) ?_).trans (FK.ofBytes_toBytes _)
  intro j hj
  rw [getElem!_pos _ _ (by rw [ByteArray.size_append,show (ByteArray.mk (FK.toBytes x).toArray).size = 8 from (FK.toBytes x).size_toArray]; omega),
    ByteArray.getElem_append_right (by omega)]
  simp
  rfl

theorem read_suffix (a : ByteArray) (x : FE2) :
    readE (a ++ bytesE x) a.size = x := by
  let b := ByteArray.mk (FK.toBytes x.re).toArray
  have hb : (a ++ b).size = a.size + 8 := by rw [ByteArray.size_append,show b.size = 8 from (FK.toBytes x.re).size_toArray]
  unfold readE bytesE
  rw [← ByteArray.append_assoc, little_append _ _ _ (le_of_eq hb.symm),little_suffix,← hb]
  exact congrArg (FE2.mk x.re) (little_suffix (a++b) x.im)

end Packed674.BEEP

end ScopePackedBEEPSuffix

section ScopePackedCharts



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

namespace Charts
variable {n m : Nat} (x : Fin n → Word)

def coords := (univ.image x).equivFin

def domain : Fin (univ.image x).card ↪ E2 :=
  (coords x).symm.toEmbedding.trans (Function.Embedding.subtype _ |>.trans embed)

-- Only the later occurrences can override the default representative.
theorem exists_row (w : ↥(univ.image x)) :
    (univ.filter fun i => x i = w.val).Nonempty := by
  obtain ⟨i,hi,e⟩ := mem_image.mp w.property
  exact ⟨i,mem_filter.mpr ⟨hi,e⟩⟩

def chooseRow (R : Finset (Fin n)) (w : ↥(univ.image x)) : Fin n :=
  if h : ∃ j ∈ R, x j = w.val then h.choose
  else (univ.filter fun i => x i = w.val).min' (exists_row x w)

def rows (data : Fin n → ByteArray) (R : Finset (Fin n)) (i : Fin (univ.image x).card) :=
  data (chooseRow x R ((coords x).symm i))

def choices := (redundant x).powerset

theorem bound (hr : ¬ Repeats 16 x) : (choices x).card ≤ 2^15 := by
  rw [choices,card_powerset]
  exact Nat.pow_le_pow_right (by decide) (redundant_bound x hr)

theorem selected (data : Fin n → ByteArray) (pos : Fin m → Fin n)
    (inj : Function.Injective (fun j => x (pos j))) :
    ∃ R ∈ choices x, ∀ j, ∃ i, domain x i = embed (x (pos j)) ∧
        rows x data R i = data (pos j) := by
  let R := univ.image pos ∩ redundant x
  refine ⟨R,mem_powerset.mpr inter_subset_right,fun j => ?_⟩
  let w : ↥(univ.image x) := ⟨x (pos j),mem_image_of_mem x (mem_univ _)⟩
  refine ⟨coords x w,?_,?_⟩
  · change embed ((coords x).symm (coords x w)).val = _
    rw [Equiv.symm_apply_apply]
  rw [rows,Equiv.symm_apply_apply]
  apply congrArg data
  unfold chooseRow
  split
  next h =>
    obtain ⟨l,_,hl⟩ := mem_image.mp (mem_inter.mp h.choose_spec.1).1
    have eq : x (pos l) = x (pos j) := (congrArg x hl).trans h.choose_spec.2
    exact hl.symm.trans (congrArg pos (inj eq))
  next h =>
    have hj : pos j ∉ redundant x := fun hm =>
      h ⟨pos j,mem_inter.mpr ⟨mem_image_of_mem pos (mem_univ _),hm⟩,rfl⟩
    let F := univ.filter fun i => x i = w.val
    have le := F.min'_le (pos j) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    exact le.eq_or_lt.resolve_right fun lt => hj (by unfold redundant; simp only [mem_filter]; exact
      ⟨mem_univ _,_,lt,(mem_filter.mp (F.min'_mem (exists_row x w))).2.symm⟩)
end Charts
end
end Packed674.Machine

end ScopePackedCharts

section ScopePackedBEEPRestore



namespace Packed674.BEEP
open Lvm Lvm6 Lvm6.Balanced LeanVM.Parameters LeanVM.Protocol.Whir
set_option maxHeartbeats 500000

theorem restore_eq {x : FK} {cs : Array (FE2 × FE2)} {poly : Array FE2} {wire row : ByteArray}
    (h : restore x cs poly wire = some row) :
    (foldRow x cs (Array.ofFn fun i : Fin 16 => readE row (16*i.val))).toE2 = (eval132 x poly).toE2 := by
  by_cases ok : wire.size = 240 ∧ cs.size = 4 ∧ poly.size = 132
  case neg => simp [restore,guard,ok] at h
  let a := (Array.ofFn fun i : Fin 15 => readE wire (16*i.val)).push 0
  let delta := eval132 x poly + foldRow x cs a
  have he : wire ++ bytesE delta = row := by simpa [restore,guard,ok,delta,a] using h
  rw [← he,row_eq]
  rw [fold_delta x delta.toE2 _ 4 (by simpa using ok.2.1) a _ (by simp [a]) (by simp)]
  · rw [← row_eq]
    simp only [delta,FE2.toE2_add]
    rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  · intro i hi
    rw [getElem!_pos _ _ (by simpa using hi),Array.getElem_ofFn,getElem!_pos _ _ (by simpa [a] using hi)]
    by_cases hz : i = 15
    · subst i
      simp only [a,Array.getElem_push,Array.size_ofFn,show ¬ 15 < 15 by decide,
        dite_false,FE2.toE2_zero,zero_add,show 15+1 = (2:Nat)^4 by decide,ite_true]
      rw [show 16*15 = wire.size by omega, read_suffix]
    · have hlt : i < 15 := by norm_num at hi; omega
      simp only [a,Array.getElem_push,Array.size_ofFn,hlt,dite_true,Array.getElem_ofFn,
        ite_eq_right (by norm_num; omega : i+1 ≠ (2:Nat)^4),add_zero]
      simp only [readE,little_append wire _ (16*i) (by omega),little_append wire _ (16*i+8) (by omega)]

end Packed674.BEEP

end ScopePackedBEEPRestore

section ScopePackedRecoverLayer




namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

-- Pull the good polynomial back on the full injective domain. Only
-- the chosen samples have to agree with the final folded polynomial.
theorem restrict_four {n m d : Nat} (D : Fin n ↪ E2) (rows : Fin n → ByteArray)
    (dom : Fin m ↪ K) (small : Fin m → ByteArray)
    (B : Tup E2 4 → Prop) (A : Nat → Nat) (cs : Array (FE2 × FE2)) (U : Tup E2 0)
    (hd : DegLE d U)
    (good : ¬ pulls D (m := 0) A d 0 4 (cs.toList.map roundOf) (lanesWord rows) B U)
    (hit : ∀ j, ∃ i, D i = extension dom j ∧ rows i = small j ∧
      i ∈ agree D U (foldsQ D (m := 0) 4 (cs.toList.map roundOf) (lanesWord rows))) :
    ∃ T : Tup E2 4, DegLE d T ∧ ¬ B T ∧
      (univ \ agree (extension dom) (lanesPoly T) (values small)).card ≤ 4 := by
  choose ix hx hy ha using hit
  let pick : Fin m ↪ Fin n := ⟨ix,fun a b e =>
    (extension dom).injective ((hx a).symm.trans ((congrArg D e).trans (hx b)))⟩
  have lift := four_lift D rows d B A cs
  have sub : univ.map pick ⊆ agree D U
      (foldsQ D (m := 0) 4 (cs.toList.map roundOf) (lanesWord rows)) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact ha j
  obtain ⟨T,ht,miss,hb⟩ := lift U (univ.map pick) 0 hd
    (by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp) good
  refine ⟨T,ht,hb,?_⟩
  rw [lanes_agree,← card_map pick]
  refine le_trans (card_le_card ?_) miss
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  refine mem_sdiff.mpr ⟨mem_map.mpr ⟨j,mem_univ _,rfl⟩,fun hg => (mem_sdiff.mp hj).2 ?_⟩
  apply (mem_agree _ _ _ _).mpr
  intro b
  have he := (mem_agree _ _ _ _).mp hg b
  change (T b).eval (D (ix j)) = FE2.toE2 (readE (rows (ix j)) _) at he
  rw [hx,hy] at he
  exact he

variable {c : Digest} {π : Proof} {L : Log}

theorem load_recover (k : Fin 3) (r : Reader c π L) (root : Digest)
    (s : St) (hs : X.Inv s.M) (stage : Staged k r root s.M)
    (x : Position k → Word) (ok : Position k → Bool) (data : Position k → ByteArray)
    (probe : Fin 3 → XIR) (safe : Rows.SafeProbe (probe k))
    (valid : Rows.ProbeOk x ok (crTape c π L) s.M (probe k))
    (hr : ¬ Repeats 16 x) (S : Finset (Position k)) (loss : Nat)
    (miss : (S \ ((List.finRange _).filter ok).toFinset).card ≤ loss)
    (enough : Rows.quota k + 15 + loss ≤ S.card)
    (opened : ∀ i, ok i = true →
      (tree k).Reads r root i.val (data i))
    (B : Tup E2 4 → Prop) (A : Nat → Nat) (cs : Array (FE2 × FE2)) (U : Tup E2 0)
    (count : cs.size = 4) (hd : DegLE (Recovery.degree k) U)
    (good : ∀ R ∈ Charts.choices x, ¬ pulls (Charts.domain x) (m := 0) A
      (Recovery.degree k) 0 4 (cs.toList.map roundOf) (lanesWord (Charts.rows x data R)) B U)
    (hit : ∀ j, ok j = true → ∃ z : FK, embed (x j) = Quad.C z.toBF64 ∧
      (U lane0).eval (embed (x j)) =
        (foldRow z cs (Array.ofFn fun b : Fin 16 => readE (data j) (16*b.val))).toE2) :
    let t := semXIR (crTape c π L) (.seq (load probe restore k) (Decoder.columns k)) s
    X.Inv t.M ∧ Retains s.M t.M ∧ ∃ T : Tup E2 4, DegLE (Recovery.degree k) T ∧ ¬ B T ∧
      ∀ a < 32, ∀ j ≤ Recovery.degree k, rdK t.M (Decoder.destination k a+j) =
        Samples.project k a ((lanesPoly T (Recovery.slot a)).coeff j) := by
  let I := crTape c π L
  let v := semXIR I (.seq (Rows.collect k (probe k)) (restore k)) s
  obtain ⟨hv,f,pos,dom,hp,input⟩ := select_batch k r root s hs stage x ok data _ safe valid hr S loss miss enough opened
  have inj : Function.Injective (fun j => x (pos j)) := by
    intro i j e
    exact dom.injective ((hp i).2.2.trans ((congrArg wK e).trans (hp j).2.2.symm))
  obtain ⟨R,hR,chosen⟩ := Charts.selected x data pos inj
  let D := Charts.domain x
  let rows := Charts.rows x data R
  obtain ⟨T,ht,hb,err⟩ := restrict_four D rows dom (fun j => data (pos j)) B A cs U hd (good R hR)
    (fun j => by
      obtain ⟨i,hi,he⟩ := chosen j
      obtain ⟨z,hz,hval⟩ := hit _ (hp j).1
      refine ⟨i,hi.trans (congrArg (algebraMap K E2) (hp j).2.2.symm),he,?_⟩
      change D i = _ at hi
      change rows i = _ at he
      apply (mem_agree _ _ _ _).mpr
      intro b
      rw [lane0_eq b,← packed_fold D rows i z (hi.trans hz) cs count,he,hi]
      exact hval)
  obtain ⟨hi,g,hvals⟩ := batch_decode input v hv rfl dom (fun j => (hp j).2.1)
    (lanesPoly T) (fun b => ht (PackedTable.laneIndex.symm b)) err
  simp only [v,I,semXIR_seq,stage.base,stage.slot] at hi g hvals
  simp only [load,semXIR_seq]
  exact ⟨hi,fun z hz => (g z hz).trans (f z hz),T,ht,hb,hvals⟩

end
end Packed674.Machine

end ScopePackedRecoverLayer

section ScopePackedChartList


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

namespace Charts
variable {k : Fin 3} (x : Position k → Word)

def index (j : Position k) : Fin (univ.image x).card :=
  coords x ⟨x j,mem_image_of_mem x (mem_univ _)⟩

theorem at_index (j : Position k) : domain x (index x j) = embed (x j) := by
  change embed ((coords x).symm (coords x ⟨x j,_⟩)).val = _
  rw [Equiv.symm_apply_apply]

theorem section_exists : ∃ f : Fin (univ.image x).card ↪ Position k,
    ∀ i, index x (f i) = i := by
  have sur : Function.Surjective (index x) := by
    intro i
    obtain ⟨j,_,hj⟩ := mem_image.mp ((coords x).symm i).property
    refine ⟨j,(coords x).symm.injective ?_⟩
    rw [index,Equiv.symm_apply_apply]
    exact Subtype.ext hj
  choose f hf using sur
  exact ⟨⟨f,Function.RightInverse.injective hf⟩,hf⟩

-- The marked event is uniform over all words and all intermediate arities.
theorem list_bound (hm : ¬ MarkedFamily x) {m : Nat} (hm₆ : m ≤ 6)
    (W : Wd E2 (univ.image x).card m) (C : Finset (Tup E2 m))
    (ok : ∀ P ∈ C, DegLE (Recovery.degree k) P ∧
      agreement k ≤ (agree (domain x) P W).card) : C.card ≤ 2^listBits k := by
  by_contra! h
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Label k) ≤ Fintype.card ↥C by
      rw [Fintype.card_coe,Fintype.card_fin]; exact h)
  obtain ⟨f,hf⟩ := section_exists x
  choose S sub count using fun t => exists_subset_card_eq (ok _ (pick t).property).2
  apply hm
  refine ⟨m,hm₆,pick.trans (Function.Embedding.subtype _),fun b j => W b (index x j),
    univ.map f,fun t => (S t).map f,?_,?_⟩
  · intro i hi j hj he
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    obtain ⟨b,_,rfl⟩ := mem_map.mp hj
    have e : index x (f a) = index x (f b) := congrArg (coords x) (Subtype.ext he)
    rw [hf,hf] at e
    exact congrArg f e
  · intro t
    refine ⟨(ok _ (pick t).property).1,map_subset_map.mpr (subset_univ _),
      (card_map _).trans (count t),?_⟩
    intro i hi b
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    change ((pick t).val b).eval (embed (x (f j))) = W b (index x (f j))
    rw [← at_index,hf]
    exact (mem_agree _ _ _ _).mp (sub t hj) b

end Charts
end
end Packed674.Machine

end ScopePackedChartList

section ScopePackedProbe



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 5000
set_option maxHeartbeats 140000

def stageRoot : XIR := .blk [
  .op .or rQ0 212 212, .op .or rQ1 213 213, .op .or rQ2 214 214, .op .or rQ3 215 215]

def prime (k : Fin 3) : XIR := .seq (restore k) stageRoot

def locate (k : Fin 3) : XIR :=
  .seq (prime k) ((tree k).route ((tree k).path XB.mem6B pLSlot))

def logical : XIR := .blk [.op .or crP cursor cursor]

def probePrefix (k : Fin 3) : XIR :=
  .seq (locate k) (.seq logical (Rows.coordinate k))

theorem prime_static (k : Fin 3) (t : Nat) :
    WF (prime k) ∧ LoK (prime k) ∧ NoLoopT (prime k) ∧ hasOut (prime k) = false ∧
    sizeIR (prime k) ≤ 51 ∧ cost (prime k) t ≤ 51 ∧
    ∀ z ∈ [cursor,196,209], ¬ Writes (prime k) z := by
  simp +decide [prime,stageRoot,restore,reload,WF,LoK,NoLoopT,hasOut,Writes,Prim.dst,regs,crSep,
    cursor,rQ0,rQ1,rQ2,rQ3,sizeIR,cost,blkSteps]

theorem locate_static (k : Fin 3) (t : Nat) :
    WF (locate k) ∧ LoK (locate k) ∧ NoLoopT (locate k) ∧ hasOut (locate k) = false ∧
    sizeIR (locate k) ≤ 20500 ∧ cost (locate k) t ≤ 185000 ∧
    ∀ z ∈ [cursor,196,209], ¬ Writes (locate k) z := by
  let l := tree k
  obtain ⟨w,lo,n,o,sz,ct,f⟩ := prime_static k t
  obtain ⟨wp,lp,np,op,sp,cp,fp⟩ := prepare_static l t
  obtain ⟨w1,l1,n1,o1,_,s1,c1⟩ := path_static l XB.mem6B pLSlot l.height t
  obtain ⟨w2,l2,n2,o2,_,s2,c2⟩ := path_static l XB.mem6B pLSlot (l.height-1) t
  have hh : l.height ≤ 23 := by unfold l; fin_cases k <;> decide
  refine ⟨⟨w,wp,w1,w2⟩,⟨lo,lp,l1,l2⟩,⟨n,np,n1,n2⟩,?_,?_,?_,?_⟩
  · simp only [locate,route,hasOut,show tree k = l from rfl,o,op,o1,o2,Bool.or_self]
  · simp only [locate,route,sizeIR,show tree k = l from rfl,sp]; omega
  · simp only [locate,route,cost,show tree k = l from rfl,cp]; omega
  · intro z hz
    have high : 186 ≤ z := by simp [cursor] at hz; omega
    have a := fp z (by unfold crP; omega) (by unfold crOk; omega)
      (by unfold crK; omega) (by unfold crB; omega)
    simp [locate,route,Writes,f _ hz,show tree k = l from rfl,a,path_frame l _ _ _ z high]

theorem prefix_static (k : Fin 3) (t : Nat) :
    Rows.SafeProbe (probePrefix k) ∧ LoK (probePrefix k) ∧ ¬ Writes (probePrefix k) 209 ∧
    sizeIR (probePrefix k) ≤ 20530 ∧ cost (probePrefix k) t ≤ 185030 := by
  obtain ⟨w,lo,n,o,sz,ct,f⟩ := locate_static k t
  obtain ⟨⟨wc,_,nc,oc,fc,_⟩,sc,cc⟩ := Rows.coord_static k
  have cl : LoK (Rows.coordinate k) := by simp [Rows.coordinate,Rows.addresses,LoK,Prim.dst,regs]
  have fr (z : Nat) (hz : z ∈ [cursor,196,209]) : ¬ Writes (probePrefix k) z := by
    have high : 195 ≤ z := by simp [cursor] at hz; omega
    simp [probePrefix,Writes,f z hz,logical,Rows.coordinate,Rows.addresses,Prim.dst,crP]
    omega
  refine ⟨⟨⟨w,by simp [logical,WF,Prim.dst,crP],wc⟩,⟨n,trivial,nc⟩,?_,
    fr _ (by simp),fr _ (by simp)⟩,⟨lo,by simp [logical,LoK,Prim.dst,regs,crP],cl⟩,
    fr _ (by simp),?_,?_⟩
  · simp [probePrefix,logical,hasOut,o,oc]
  · simp [probePrefix,logical,sizeIR,blkSteps,sc]; omega
  · simp [probePrefix,logical,cost,blkSteps,cc]; omega

variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L} {root : Digest}

theorem Staged.outside {M N : Mem} (st : Staged k r root M) (out : Rows.Outside M N) :
    Staged k r root N := by
  obtain ⟨lo,_,_,hb⟩ := header_bounds k
  have he (j : Nat) : rd N (headerAddr k+j) = rd M (headerAddr k+j) :=
    out.2.2 _ (hb.trans (Nat.le_add_right ..)) (.inr (lo.trans (Nat.le_add_right ..)))
  refine ⟨st.mem.trans_eq out.1.symm,st.base,st.slot,?_,?_,(he 0).trans st.sep,?_⟩
  · exact (out.2.2 _ r.hs (.inl (by rw [st.slot]; decide))).trans st.ptr
  · intro j hj
    have hi : Rows.positions + 65554 ≤ r.base := by rw [st.base]; decide
    exact (out.2.2 _ (r.hb.trans (Nat.le_add_right ..))
      (.inr (hi.trans (Nat.le_add_right ..)))).trans (st.index j hj)
  · simp only [storedRoot,he]; exact st.rootWords

theorem stageRoot_sem (I : Array Word) (s : St) (hs : X.Inv s.M) :
    target (semXIR I stageRoot s) = savedRoot s.M := by
  rw [stageRoot,target,kc_blk_rd (by simp [Prim.dst,rQ0,rQ1,rQ2,rQ3]) I s hs.1]
  change [XOp.or.eval (rd s.M 212) (rd s.M 212),XOp.or.eval (rd s.M 213) (rd s.M 213),
    XOp.or.eval (rd s.M 214) (rd s.M 214),XOp.or.eval (rd s.M 215) (rd s.M 215)] = _
  simp only [or_self_eval,savedRoot]

theorem prime_sem (I : Array Word) (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Nat) (hj : rd s.M cursor = toWord j) :
    Primed r root j (semXIR I (prime k) s) := by
  obtain ⟨wf,lo,_,_,_,_,nw⟩ := prime_static k 0
  have high := hframeK I (prime k) s lo
  obtain ⟨hv,sep,dig,_⟩ := restore_sem k I s hs
  let v := semXIR I (restore k) s
  refine ⟨inv_sem I wf hs,(high _ r.hs).trans st.ptr,?_,fun a ha =>
    (high _ (r.hb.trans (Nat.le_add_right ..))).trans (st.index a ha),
    (frame I _ s wf hs _ (by decide) (nw _ (by simp))).trans hj,?_⟩
  · rw [prime,semXIR_seq]
    exact (frame I _ v wf.2 hv crSep (by decide)
      (by simp +decide [stageRoot,Writes])).trans (sep.trans st.sep)
  · rw [prime,semXIR_seq,stageRoot_sem _ _ hv]
    exact dig.trans st.rootWords

theorem locate_sem (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Nat) (hj : rd s.M cursor = toWord j) (row : ByteArray)
    (op : (tree k).Opened root (L.take r.cutoff) j row) (hc : (tree k).Clear r root j) :
    let v := semXIR (crTape c π L) (locate k) s
    rd v.M crOk = 1 ∧ ∃ a, ∃ ha : a < L.length,
      L[a].1 = row ++ (tree k).header ((tree k).leaf j) ∧
      rd v.M crX = toWord (posE4 r.start L a) ∧ rd v.M crQn = toWord L[a].1.size := by
  let I := crTape c π L
  have h := prime_sem I s hs st j hj
  obtain ⟨ready,digest,_⟩ := prepared (tree k) r root j _ h op.1
  obtain ⟨hv,hq⟩ := path_sem (tree k) r j root hc row op _ ready digest
  rw [locate,semXIR_seq,route_sem _ _ _ _ h.inv j op.1 h.position,← st.base,← st.slot,
    ← leaf_depth _ _ op.1]
  exact ⟨hv.ok,hq⟩

theorem locate_reads (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Nat) (hj : rd s.M cursor = toWord j) (row : ByteArray)
    (op : (tree k).Reads r root j row) :
    let v := semXIR (crTape c π L) (locate k) s
    rd v.M crOk = 1 ∧ ∃ a, ∃ ha : a < L.length, ∃ suffix : ByteArray,
      L[a].1 = row ++ suffix ∧
      rd v.M crX = toWord (posE4 r.start L a) ∧ rd v.M crQn = toWord L[a].1.size := by
  let I := crTape c π L
  have h := prime_sem I s hs st j hj
  obtain ⟨ready,digest,_⟩ := prepared (tree k) r root j _ h op.range
  obtain ⟨hv,hq⟩ := op.run _ ready digest
  rw [locate,semXIR_seq,route_sem _ _ _ _ h.inv j op.range h.position,← st.base,← st.slot,
    ← leaf_depth _ _ op.range]
  exact ⟨hv.ok,hq⟩

theorem logical_sem (I : Array Word) (s : St) (hs : X.Inv s.M) :
    rd (semXIR I logical s).M crP = rd s.M cursor := by
  rw [logical,kc_blk_rd (by simp [Prim.dst,crP]) I s hs.1]
  exact or_self_eval _

theorem prefix_sem (k : Fin 3) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (j : Position k) (hj : rd s.M cursor = toWord j.val) :
    let u := semXIR I (probePrefix k) s
    let v := semXIR I (locate k) s
    X.Inv u.M ∧ rd u.M crP = toWord j.val ∧
      (if (rd u.M 192).toNat = 1 then some (rd u.M 187).toNat else none) =
        DomainLog.point s.M k.val j.val ∧
      (∀ z ∈ [crX,crQn,crOk], rd u.M z = rd v.M z) ∧
      rd u.M 209 = rd s.M 209 ∧ ∀ z, regs ≤ z → rd u.M z = rd s.M z := by
  obtain ⟨⟨wf,_,_,_,_⟩,lo,nw,_,_⟩ := prefix_static k 0
  obtain ⟨wl,ll,_,_,_,_,fl⟩ := locate_static k 0
  let v := semXIR I (locate k) s
  let w := semXIR I logical v
  have hv : X.Inv v.M := inv_sem I wl hs
  have ww : WF logical := by simp [logical,WF,Prim.dst,crP]
  have hw : X.Inv w.M := inv_sem I ww hv
  have hpos : rd w.M crP = toWord j.val := (logical_sem I v hv).trans
    ((frame I _ s wl hs cursor (by decide) (fl _ (by simp))).trans hj)
  obtain ⟨point,low⟩ := Rows.coord_sem k I w hw hpos j.isLt
  have high (z : Nat) (hz : regs ≤ z) : rd w.M z = rd s.M z :=
    (hframe I logical v (by simp [logical,Lo,Prim.dst,crP,regs]) z hz).trans (hframeK I _ s ll z hz)
  refine ⟨inv_sem I wf hs,?_,?_,?_,frame I _ s wf hs 209 (by decide) nw,hframeK I _ s lo⟩
  · rw [probePrefix,semXIR_seq,semXIR_seq]
    exact (low crP (by decide)).trans hpos
  · rw [probePrefix,semXIR_seq,semXIR_seq]
    refine point.trans ?_
    have hb : regs ≤ DomainLog.slot k.val (j.val / 4) :=
      le_trans (show regs ≤ DomainLog.base k.val by unfold DomainLog.base regs; omega) (Nat.le_add_right ..)
    simp only [DomainLog.point,high _ (hb.trans (Nat.le_add_right _ 4)),
      high _ (hb.trans (Nat.le_add_right _ (j.val%4)))]
  · intro z hz
    rw [probePrefix,semXIR_seq,semXIR_seq]
    refine (low z ?_).trans (frame I logical v ww hv z ?_ ?_) <;>
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz <;>
      rcases hz with rfl|rfl|rfl <;> simp +decide [logical,Writes]

end Packed674.Machine

end ScopePackedProbe

section ScopePackedBEEPInvariant



-- Adapted from the #901 BEEP proofs (3d5149f), using the packed verifier sample.
namespace Lvm6.Balanced.Adaptive
abbrev Check := Packed674.Sample
open scoped NNReal
noncomputable def density {ι : Type} [Fintype ι] (s : Finset ι) : ℝ≥0 :=
  (s.card : ℝ≥0) / Fintype.card ι
end Lvm6.Balanced.Adaptive
namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m : Nat}

def axes : (m : Nat) → List FE2 → Fin m → E2
  | 0, _ => Fin.elim0
  | m+1, us => Fin.cons (us.headD 0).toE2 (axes m us.tail)

def passes (cs : List Check) (P : Tup E2 m) : Prop :=
  ∀ c ∈ cs, tensor c.z.toE2 (axes m c.weights) P = c.target.toE2

theorem passes_append (cs ds : List Check) (P : Tup E2 m) :
    passes (cs ++ ds) P ↔ passes cs P ∧ passes ds P := by
  simp only [passes,List.mem_append,or_imp,forall_and]

def updateOne (a b advice : FE2) (c : Check) : Check :=
  ⟨c.z,c.weights.tail,c.target + (a + b * c.z + c.weights.headD 0) * advice⟩

def advance (cs : List Check) (a b : FE2) (advice : Nat → FE2) : List Check :=
  cs.zipIdx.map fun ci => updateOne a b (advice ci.2) ci.1

abbrev LiveIndex (cs : List Check) := {ci : Check × Nat // ci ∈ cs.zipIdx}

def sampleAt (m : Nat) (cs : List Check) (advice : Nat → FE2) (j : LiveIndex cs) :
    Sample E2 (Fin m → Bool) :=
  let c := j.val.1
  live c.z.toE2 (c.weights.headD 0).toE2 c.target.toE2 (advice j.val.2).toE2 (axes m c.weights.tail)

theorem incoming_iff (cs : List Check) (advice : Nat → FE2) (P : Tup E2 (m+1)) :
    Incoming (sampleAt m cs advice) P ↔ passes cs P := by
  have eq : cs.zipIdx.map Prod.fst = cs := by simp
  constructor
  · intro h c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc : c ∈ cs.zipIdx.map Prod.fst)
    simpa only [axes,tensor,Fin.tail_cons,Fin.cons_zero,LinearMap.add_apply,
      LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul,
      Valid,sampleAt,live] using h ⟨j,hj⟩
  · intro h j
    have hc : j.val.1 ∈ cs := by
      simpa only [eq] using List.mem_map_of_mem (f := Prod.fst) j.property
    simpa only [axes,tensor,Fin.tail_cons,Fin.cons_zero,LinearMap.add_apply,
      LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul,
      Valid,sampleAt,live] using h _ hc

theorem updated_iff (cs : List Check) (a b : FE2) (advice : Nat → FE2) (P : Tup E2 m) :
    Updated (sampleAt m cs advice) (a.toE2,b.toE2) P ↔ passes (advance cs a b advice) P := by
  constructor
  · intro h c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    simpa only [updateOne,FE2.toE2_add,FE2.fe2_mul_eq,sampleAt,live,CharTwo.sub_eq_add]
      using h ⟨j,hj⟩
  · intro h j
    have hc := h _ (List.mem_map_of_mem (f := fun ci : Check × Nat =>
      updateOne a b (advice ci.2) ci.1) j.property)
    simpa only [updateOne,FE2.toE2_add,FE2.fe2_mul_eq,sampleAt,live,CharTwo.sub_eq_add] using hc

end
end Lvm6.Balanced.Adaptive
namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat} (dom : Fin n ↪ E2)

structure RoundData where
  cs : List Check
  advice : Nat → FE2
  u : E2
  v : E2
  x : E2
  y : E2

def RoundData.next (r : RoundData) (σ : E2) (t : E2 × E2) :=
  foldClaim σ t.1 t.2 r.u r.v r.x r.y

def invariant (Q : Wd E2 n m) (W : Tup E2 m →ₗ[E2] E2) (σ : E2) (A d : Nat)
    (B : Tup E2 m → Prop) (cs : List Check) : Prop :=
  TViol dom Q W σ A d (fun P => B P ∧ passes cs P)

def Escapes (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData) (t : E2 × E2) : Prop :=
  ¬ TViol dom (foldQ dom t.1 t.2 Q) (foldFn W t.1) (r.next σ t) A d
    (fun P => pullT dom Q A d t.1 t.2 B P ∧ Updated (sampleAt m r.cs r.advice) t P)

theorem step_good (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData) (a b : FE2)
    (h : ¬ Escapes dom Q W σ A d B r (a.toE2,b.toE2)) :
    invariant dom (foldQ dom a.toE2 b.toE2 Q) (foldFn W a.toE2)
      (r.next σ (a.toE2,b.toE2)) A d (pullT dom Q A d a.toE2 b.toE2 B)
      (advance r.cs a b r.advice) := by
  intro P hd ha hp
  exact (not_not.mp h) P hd ha ⟨hp.1,(updated_iff _ _ _ _ _).mpr hp.2⟩

theorem step_count (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData)
    (pairs : Finset (Tup E2 m × Tup E2 m)) (exc : Finset (E2 × E2))
    (near : ∀ p ∈ pairs, DegLE d (joinT p.1 p.2) ∧
      A-1 ≤ (agree dom (joinT p.1 p.2) Q).card)
    (lift : ∀ t ∉ exc, ∀ P : Tup E2 m, DegLE d P →
      A ≤ (agree dom P (foldQ dom t.1 t.2 Q)).card → Updated (sampleAt m r.cs r.advice) t P →
      ∃ p ∈ pairs, NearT dom Q d (agree dom P (foldQ dom t.1 t.2 Q)) (joinT p.1 p.2) ∧
        P = fun j => p.2 j + lin t.1 t.2 * p.1 j)
    (hv : invariant dom Q W σ (A-1) d B r.cs) :
    (univ.filter (Escapes dom Q W σ A d B r)).card ≤
      exc.card + pairs.card * (2 * Fintype.card E2) := by
  refine le_trans (card_le_card ?_) (descent dom Q W (sampleAt m r.cs r.advice) B σ r.u r.v r.x r.y A d pairs exc near lift ?_)
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
  intro P hd ha hp
  exact hv P hd ha ⟨hp.1,(incoming_iff _ _ _).mp hp.2⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Lvm LeanVM.Parameters Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
variable {n : Nat} (dom : Fin n ↪ E2)

def roundLoss {m : Nat} (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2)
    (σ : E2) (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData) : Finset (E2 × E2) :=
  if invariant dom Q W σ (A-1) d B r.cs then univ.filter (Escapes dom Q W σ A d B r) else ∅

end
end Lvm6.Balanced.Adaptive
namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

abbrev Probe (m : Nat) := E2 × (Fin m → E2)
variable {m : Nat}

def probeValue (P : Tup E2 m) (t : Probe m) : E2 := tensor t.1 t.2 P
def tensorZeros (P : Tup E2 m) : Finset (Probe m) := univ.filter fun t => probeValue P t = 0

def halfLanes (P : Tup E2 (m+1)) (b : Bool) : Tup E2 m := fun v => P (Fin.cons b v)
def strip (t : Probe (m+1)) : Probe m := (t.1,Fin.tail t.2)

theorem strip_inj {x y : Probe (m+1)} (hs : strip x = strip y) (hh : x.2 0 = y.2 0) : x = y := by
  have hf := congrArg Prod.fst hs
  refine Prod.ext hf ?_
  funext i
  cases i using Fin.cases with
  | zero => exact hh
  | succ i => exact congrFun (congrArg Prod.snd hs) i

theorem probe_step (P : Tup E2 (m+1)) (t : Probe (m+1)) :
    probeValue P t = probeValue (halfLanes P true) (strip t) +
      t.2 0 * probeValue (halfLanes P false) (strip t) := by
  simp only [probeValue,tensor,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.coe_mk,
    AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul,strip]
  rfl

theorem zero_strip (P : Tup E2 (m+1)) (b : Bool) {x y : Probe (m+1)}
    (hx : probeValue P x = 0) (hy : probeValue P y = 0)
    (nz : probeValue (halfLanes P b) (strip x) ≠ 0) (hs : strip x = strip y) :
    x = y := by
  rw [probe_step] at hx hy
  rw [← hs] at hy
  have hn : probeValue (halfLanes P false) (strip x) ≠ 0 := by
    intro e
    rw [e,mul_zero,add_zero] at hx
    cases b
    · exact nz e
    · exact nz hx
  exact strip_inj hs (mul_right_cancel₀ hn (add_left_cancel (hx.trans hy.symm)))

theorem strip_count (P : Tup E2 (m+1)) (b : Bool) :
    (tensorZeros P).card ≤ (tensorZeros (halfLanes P b)).card * Fintype.card E2 +
      Fintype.card (Probe m) := by
  let Z := tensorZeros P
  let B := tensorZeros (halfLanes P b)
  rw [← card_filter_add_card_filter_not (s := Z) (fun x => strip x ∈ B)]
  refine Nat.add_le_add ?_ ?_
  · rw [← card_univ (α := E2),← card_product]
    refine card_le_card_of_injOn (fun x => (strip x,x.2 0)) ?_ ?_
    · exact fun x hx => mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩
    · intro x _ y _ he
      exact strip_inj (congrArg Prod.fst he) (congrArg Prod.snd he)
  · rw [← card_univ]
    refine card_le_card_of_injOn strip (fun i _ => mem_univ _) ?_
    intro x hx y hy hs
    obtain ⟨zx,bx⟩ := mem_filter.mp hx
    exact zero_strip P b (mem_filter.mp zx).2 (mem_filter.mp (mem_filter.mp hy).1).2
      (fun h => bx (mem_filter.mpr ⟨mem_univ _,h⟩)) hs

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m d : Nat}

theorem probe_card (m : Nat) : Fintype.card (Probe m) = Fintype.card E2 ^ (m+1) := by
  unfold Probe
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_succ']

theorem zeros_base (P : Tup E2 0) (nz : P Fin.elim0 ≠ 0) :
    (tensorZeros P).card ≤ (P Fin.elim0).natDegree := by
  let e : Probe 0 ↪ E2 :=
    ⟨Prod.fst, fun _ _ he => Prod.ext he (Subsingleton.elim _ _)⟩
  apply card_filter_eval_eq_zero_le e nz
  intro t ht
  exact (mem_filter.mp ht).2

theorem tensor_bound (P : Tup E2 m) (deg : DegLE d P) (nz : P ≠ 0) :
    (tensorZeros P).card ≤ (d+m) * Fintype.card E2 ^ m := by
  induction m with
  | zero =>
    have ne : P Fin.elim0 ≠ 0 := by
      intro h
      apply nz
      funext i
      rw [Subsingleton.elim i Fin.elim0]
      exact h
    simpa using (zeros_base P ne).trans (deg _)
  | succ m ih =>
    obtain ⟨v,hv⟩ : ∃ v, P v ≠ 0 := by
      by_contra! h
      exact nz (funext h)
    have ne : halfLanes P (v 0) ≠ 0 := by
      intro h
      have hh := congrFun h (Fin.tail v)
      simp only [halfLanes,Fin.cons_self_tail,Pi.zero_apply] at hh
      exact hv hh
    have prev := ih _ (fun j => deg (Fin.cons (v 0) j)) ne
    refine le_trans (strip_count P (v 0)) ((Nat.add_le_add_right (Nat.mul_le_mul_right _ prev) _).trans ?_)
    rw [probe_card,pow_succ]
    exact le_of_eq (by ring)

def collisionsAt (P Q : Tup E2 m) : Finset (Probe m) :=
  univ.filter fun t => probeValue P t = probeValue Q t

theorem collision_bound (P Q : Tup E2 m) (dp : DegLE d P) (dq : DegLE d Q) (ne : P ≠ Q) :
    (collisionsAt P Q).card ≤ (d+m) * Fintype.card E2 ^ m := by
  have deg : DegLE d (P-Q) := fun i =>
    (natDegree_sub_le (P i) (Q i)).trans (max_le (dp i) (dq i))
  refine le_trans (card_le_card ?_) (tensor_bound _ deg (sub_ne_zero.mpr ne))
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,by rw [probeValue,map_sub]; exact sub_eq_zero.mpr (mem_filter.mp ht).2⟩

end
end Lvm6.Balanced.Adaptive

end ScopePackedBEEPInvariant

section ScopePackedJudge




namespace Lvm6.Balanced.RowFold
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open LeanVM.Protocol.Whir Lvm6.Whir Packed674
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def raw (b : ByteArray) (i : Nat) := (Layer.little b (8*i) 8).toUInt64.toBitVec

theorem lane_raw (k : Fin 3) (b : ByteArray) (i : Nat) (hi : i < 16) :
    lane k (raw b) i = (readE b (16*i)).toE2 := by
  simp only [lane,source,hi,ite_true,access,raw,Nat.add_zero,
    show 8*(2*i) = 16*i by omega,show 8*(2*i+1) = 16*i+8 by omega]
  rfl

theorem value_fold (z : E2) (j : Nat) (rs : List (Rnd E2))
    (f c : Nat → E2) (h : ∀ i < j, c i = (rs.getD i default).α + (rs.getD i default).β * z) :
    value f c j 0 = Whir.foldRowE (m := 0) z j rs (fun u => f (bitsToNat u)) lane0 := by
  induction j generalizing rs f c with
  | zero => simp [value,Whir.foldRowE,bitsToNat]
  | succ j ih =>
    rw [value_shift,Whir.foldRowE]
    have hc (i : Nat) (hi : i < j) : c (i+1) =
        (rs.tail.getD i default).α + (rs.tail.getD i default).β * z := by
      rw [h _ (by omega),show rs.tail.getD i default = rs.getD (i+1) default by cases rs <;> rfl]
    rw [ih rs.tail _ _ hc]
    refine congrArg (fun g => Whir.foldRowE (m := 0) z j rs.tail g lane0) ?_
    funext u
    rw [Sound.bitsToNat_cons,Sound.bitsToNat_cons,h 0 (by omega),
      show rs.getD 0 default = rs.headD default by cases rs <;> rfl]
    simp only [Bool.toNat_true,Bool.toNat_false,Nat.zero_add,Nat.add_comm 1]

def pointK (x : Word) : FK := ⟨UInt64.ofBitVec x⟩

noncomputable def result (x : Word) (cs : Array (FE2 × FE2)) (b : ByteArray) :=
  (foldRow (pointK x) cs (Array.ofFn fun i : Fin 16 => readE b (16*i.val))).toE2

def Challenges (l : Fin 3) (cs : Array (FE2 × FE2)) (M : Mem) : Prop :=
  cs.size = 4 ∧ ∀ j < 4, rdE2 M (challenge l j) = (cs[j]!).1.toE2 ∧
    rdE2 M (challenge l j + 2) = (cs[j]!).2.toE2

theorem program_sem (k : Fin 3) (cs : Array (FE2 × FE2)) (I : Array Word) (s : St)
    (hs : Inv s.M) (b : ByteArray) (hr : ∀ i < 32, rd s.M (150+i) = raw b i)
    (ch : Challenges k cs s.M) :
    let v := semXIR I (program k) s
    rdE2 v.M 16 = result (rd s.M 186) cs b ∧ ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  let c := fun j => factor s.M (challenge k j)
  let z : E2 := Quad.C (pointK (rd s.M 186)).toBF64
  let rs := cs.toList.map roundOf
  have hc (j : Nat) (hj : j < 4) : c j = (rs.getD j default).α + (rs.getD j default).β * z := by
    have hcs : j < cs.size := hj.trans_eq ch.1.symm
    have e : rs.getD j default = roundOf cs[j]! := by
      simp [rs,List.getD_eq_getElem?_getD,hcs,getElem!_pos]
    rw [e]
    unfold c factor
    rw [(ch.2 _ hj).1,(ch.2 _ hj).2]
    rfl
  have inp : Input k (raw b) c s.M := ⟨hr,fun _ _ => rfl⟩
  obtain ⟨hv,hf⟩ := tree_sem k (raw b) c I 4 0 16 (by decide) (by decide)
    (by unfold rounds; decide) s hs inp
  refine ⟨hv.trans ?_,hf⟩
  rw [value_fold z 4 rs _ _ hc,result,row_eq,row_fold _ _ 4 (by simp [ch.1]) _ (by simp)]
  refine congrArg (fun g => Whir.foldRowE (m := 0) z 4 rs g lane0) ?_
  funext u
  rw [lane_raw _ _ _ (bitsToNat_lt u),getElem!_pos _ _ (by simpa using bitsToNat_lt u),Array.getElem_ofFn]
theorem check_sem (l : Fin 3) (rs : Array (FE2 × FE2)) (P : Polynomial E2) (I : Array Word)
    (s : St) (hs : Inv s.M) (b : ByteArray)
    (hr : ∀ i < 32, rd s.M (150+i) = raw b i) (hc : Challenges l rs s.M)
    (ht : Table l P s.M) :
    let v := semXIR I (checkRow l) s
    (rd v.M 208 ≠ 0 ↔ result (rd s.M 186) rs b = P.eval (algebraMap K E2 (rdK s.M 186))) ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  let u := semXIR I (program l) s
  let v := semXIR I (evaluate l) u
  obtain ⟨hh,hf⟩ := program_sem l rs I s hs b hr hc
  have hu : Inv u.M := inv_sem I (program_good l).1 hs
  have hx : rdK u.M 186 = rdK s.M 186 :=
    congrArg wK (frame I _ s (program_good l).1 hs 186 (by decide)
      ((program_good l).2.2.2 _ (by unfold Keep; omega)))
  have ht' : Table l P u.M := by
    refine ⟨ht.1,fun j hj => ?_⟩
    have ha : regs ≤ coeffBase+2*j := by unfold coeffBase regs; omega
    exact (rdE2_of_frame (hf _ ha) (hf _ (by omega))).trans (ht.2 j hj)
  obtain ⟨hv,he,hg⟩ := eval_sem l I u hu P ht'
  have keep (i : Nat) (hi : i < 32) (hj : 9 ≤ i) : rd v.M i = rd u.M i :=
    frame I _ u (eval_static l).1.1 hu i (by unfold regs; omega)
      ((eval_static l).2.2.2 i hj (.inl hi))
  have eq : rdE2 v.M 16 = rdE2 u.M 16 := rdE2_of_frame
    (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide))
  change rdE2 u.M 16 = _ at hh
  change rdE2 v.M 32 = _ at he
  refine ⟨(compare_sem I v hv).trans ?_,fun i hi => ?_⟩
  · rw [eq,hh,he,hx]
  · exact (hframe I compareBoth v (by simp [compareBoth,Lo,Prim.dst,regs]) i hi).trans
      ((hg i hi).trans (hf i hi))
end Lvm6.Balanced.RowFold

end ScopePackedJudge

section ScopePackedEligibility


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning
open Lvm6.Balanced.Rows (cursor)
open scoped NNReal
set_option maxRecDepth 5000
set_option maxHeartbeats 160000

-- Keep the logical coordinate until the path search no longer needs
-- its cutoff register. Reject a missing coordinate or missing path.
def flags : XIR := .blk [.op .eq 208 192 cOne,.op .and 208 208 crOk,.op .or 186 187 187]
def judge (k : Fin 3) : XIR := .seq (Rows.pull 32) (checkRow k)
def eligible (k : Fin 3) : XIR := .seq flags (.ite 208 (judge k) (.blk []))
def probe (k : Fin 3) : XIR := .seq (probePrefix k) (eligible k)

theorem pull_frame (n : Nat) (hn : n ≤ 32) (z : Nat) (hz : 184 ≤ z) :
    ¬ Writes (Rows.pull n) z := by
  induction n with
  | zero => simp [Rows.pull,Writes]
  | succ n ih =>
    simp [Rows.pull,Writes,Prim.dst,ih (by omega)]
    omega

theorem judge_static (k : Fin 3) (t : Nat) :
    WF (judge k) ∧ NoLoopT (judge k) ∧ hasOut (judge k) = false ∧
    sizeIR (judge k) ≤ 2400 ∧ cost (judge k) t ≤ 2400 + 44*terms k ∧
    ∀ z ∈ [cursor,196,209,187,crP], ¬ Writes (judge k) z := by
  obtain ⟨⟨w,_,n,o,_,p⟩,s,c⟩ := Rows.pull_static 32 (by decide)
  obtain ⟨⟨wf,nl,ho,_,_⟩,nw⟩ := check_static k
  obtain ⟨ts,tc⟩ := tree_cost k (rounds k) 0 16 t
  obtain ⟨_,es,ec,_⟩ := eval_static k
  have ht := ec t
  have hu := c t
  change sizeIR (RowFold.program k) + 137 = 2240 at ts
  change cost (RowFold.program k) t + 137 = 2240 at tc
  refine ⟨⟨w,wf⟩,⟨n,nl⟩,?_,?_,?_,?_⟩
  · simp [judge,hasOut,o,ho]
  · simp [judge,checkRow,compareBoth,sizeIR,blkSteps,es,s]; omega
  · simp [judge,checkRow,compareBoth,cost,blkSteps,ht,hu]; omega
  · intro z hz
    refine not_or.mpr ⟨?_,nw z ?_ ?_ ?_⟩
    · by_cases eq : z = crP
      · exact eq.symm ▸ p
      · apply pull_frame _ (by decide)
        simp [cursor] at hz
        omega
    all_goals simp [cursor,crP] at hz; omega

theorem eligible_static (k : Fin 3) (t : Nat) :
    Rows.SafeProbe (eligible k) ∧ sizeIR (eligible k) ≤ 2420 ∧
    cost (eligible k) t ≤ 2420 + 44*terms k ∧
    ∀ z ∈ [209,187,crP], ¬ Writes (eligible k) z := by
  obtain ⟨w,n,o,s,c,f⟩ := judge_static k t
  have g (z : Nat) (hz : z ∈ [cursor,196,209,187,crP]) : ¬ Writes (eligible k) z := by
    simp [eligible,flags,Writes,Prim.dst,f z hz]
    simp [cursor,crP] at hz
    omega
  refine ⟨⟨?_,?_,?_,g _ (by simp),g _ (by simp)⟩,?_,?_,?_⟩
  · simp [eligible,flags,WF,Prim.dst,w]
  · simp [eligible,flags,NoLoopT,n]
  · simp [eligible,flags,hasOut,o]
  · simp [eligible,flags,sizeIR,blkSteps]; omega
  · simp [eligible,flags,cost,blkSteps]; omega
  · intro z hz; exact g z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))

theorem probe_static (k : Fin 3) (t : Nat) :
    Rows.SafeProbe (probe k) ∧ sizeIR (probe k) ≤ 22951 ∧ cost (probe k) t ≤ 187451 + 44*terms k := by
  obtain ⟨⟨w,n,o,c,a⟩,_,_,sz,ct⟩ := prefix_static k t
  obtain ⟨⟨w',n',o',c',a'⟩,sz',ct',_⟩ := eligible_static k t
  exact ⟨⟨⟨w,w'⟩,⟨n,n'⟩,by simp [probe,hasOut,o,o'],not_or.mpr ⟨c,c'⟩,not_or.mpr ⟨a,a'⟩⟩,
    by simp only [probe,sizeIR]; omega,by simp only [probe,cost]; omega⟩

-- Preprocessing runs once per layer, after the domain scan and before
-- the position loop. It can read the previously recovered polynomial.
def ingest (setup : Fin 3 → XIR) (k : Fin 3) : XIR := .seq (setup k) (load probe restore k)

theorem ingest_static (setup : Fin 3 → XIR) (k : Fin 3)
    (hs : SafeStage (setup k)) (ho : hasOut (setup k) = false) :
    SafeStage (ingest setup k) ∧ hasOut (ingest setup k) = false ∧
    sizeIR (ingest setup k) ≤ sizeIR (setup k) + 43628 ∧
    ∀ t, cost (ingest setup k) t ≤ cost (setup k) t + (78 +
      domainSize k * (187503 + 44*terms k + 10*Rows.quota k) + Rows.quota k*185215) := by
  obtain ⟨sr,orr,szr,cr⟩ := restore_static k
  obtain ⟨hp,szp,_⟩ := probe_static k 0
  obtain ⟨hw,oh,sz,ct⟩ := load_static probe restore k hp sr orr
  refine ⟨hs.seq hw,by simp [ingest,hasOut,ho,oh],?_,?_⟩
  · simp only [ingest,sizeIR]; omega
  · intro t
    have hc := ct t
    unfold work at hc
    have ht := Nat.mul_le_mul_left (domainSize k) (probe_static k t).2.2
    have hr := cr t
    simp only [ingest,cost]
    rw [show 187503 + 44*terms k + 10*Rows.quota k =
      (187451 + 44*terms k) + (52 + 10*Rows.quota k) by omega,Nat.mul_add (domainSize k) (187451 + _)]
    omega

theorem certificate_of_probe (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 622408)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 261314572558788 + 309*t)
    (pot : Digest → Log → ℝ≥0) (law : ∀ vk, RemainingLaw PackedTable.risk (pot vk))
    (extract : ∀ vk, TerminalExtraction (indexed (ingest setup) finish)
      (withDomain PackedTable.risk (pot vk)) vk) :
    CertificateR XB.declared6B (candidate (indexed (ingest setup) finish)) := by
  have h (k : Fin 3) := ingest_static setup k (hs k) (ho k)
  refine certificate_with_domain _ finish (fun i => (h i).1) hf (fun i => (h i).2.1)
    hout ?_ ?_ pot law extract
  · have a := (h 0).2.2.1
    have b := (h 1).2.2.1
    have c := (h 2).2.2.1
    omega
  · intro t
    have a := (h 0).2.2.2 t
    have b := (h 1).2.2.2 t
    have c := (h 2).2.2.2 t
    specialize hc t
    norm_num [domainSize,Rows.quota,Recovery.quota,terms,Recovery.degree] at a b c
    omega

end Packed674.Machine

end ScopePackedEligibility

section ScopePackedProbeRun


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning LeanVM.Parameters Polynomial
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 5000
set_option maxHeartbeats 300000

structure Tables (k : Fin 3) (cs : Array (FE2 × FE2)) (P : E2[X]) (M : Mem) : Prop where
  ch : Challenges k cs M
  tab : Table k P M

variable {k : Fin 3} {cs : Array (FE2 × FE2)} {P : E2[X]} {M N : Mem}

theorem Tables.keep (h : Tables k cs P M)
    (fr : ∀ i, Rows.positions+65554 ≤ i → rd N i = rd M i) : Tables k cs P N := by
  refine ⟨⟨h.ch.1,?_⟩,h.tab.1,?_⟩
  · intro j hj
    have ha := (challenge_bounds k (k := j) hj).2.2.1
    exact ⟨(rdE2_of_frame (fr _ ha) (fr _ (by omega))).trans (h.ch.2 j hj).1,
      (rdE2_of_frame (fr _ (by omega)) (fr _ (by omega))).trans (h.ch.2 j hj).2⟩
  · intro j hj
    have ha : Rows.positions+65554 ≤ coeffBase := by decide
    exact (rdE2_of_frame (fr _ (by omega)) (fr _ (by omega))).trans (h.tab.2 j hj)

theorem Tables.high (h : Tables k cs P M)
    (fr : ∀ i, regs ≤ i → rd N i = rd M i) : Tables k cs P N :=
  h.keep fun _ hi => fr _ (le_trans (by decide : regs ≤ Rows.positions+65554) hi)

variable {c : Digest} {π : Proof} {L : Log}

theorem judge_sem (r : Layer.Reader c π L) (s : St) (hs : X.Inv s.M) (tb : Tables k cs P s.M)
    (a : Nat) (ha : a < L.length) (hx : rd s.M crX = toWord (posE4 r.start L a))
    (row hdr : ByteArray) (he : L[a].1 = row ++ hdr) (sz : row.size = 256) :
    let t := semXIR (crTape c π L) (judge k) s
    (rd t.M 208 ≠ 0 ↔ RowFold.result (rd s.M 186) cs row = P.eval (algebraMap K E2 (rdK s.M 186))) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let u := semXIR I (Rows.pull 32) s
  obtain ⟨⟨w,lo,_⟩,_⟩ := Rows.pull_static 32 (by decide)
  have hu : X.Inv u.M := inv_sem I w hs
  have high := hframe I _ s lo
  have tbl : Tables k cs P u.M := tb.high high
  have payload (j : Nat) (hj : j < 32) : rd u.M (150+j) = raw row j := by
    have hm := Rows.pull_sem I s hs.1 32 (by decide) (150+j) (by omega)
    rw [ite_eq_left (by omega),Nat.add_sub_cancel_left,hx] at hm
    have cp := cr_cpW_entry r.dom ha j
    rw [crCpW,ite_eq_left (by rw [he,ByteArray.size_append,sz]; omega),
      crLeafW,Option.getD_some,xQb,he,Layer.payload_word row hdr sz j hj] at cp
    exact hm.trans cp
  have hp : rd u.M 186 = rd s.M 186 :=
    frame I _ s w hs 186 (by decide) (pull_frame _ (by decide) _ (by decide))
  obtain ⟨eq,fr⟩ := check_sem k cs P I u hu row payload tbl.ch tbl.tab
  rw [judge,semXIR_seq]
  unfold Lvm.X.rdK at eq
  rw [hp] at eq
  exact ⟨eq,fun z hz => (fr z hz).trans (high z hz)⟩

theorem flags_sem (I : Array Word) (s : St) (hs : X.Inv s.M) :
    let t := semXIR I flags s
    rd t.M 208 = (if rd s.M 192 = 1 then rd s.M crOk &&& 1 else 0) ∧
    rd t.M 186 = rd s.M 187 ∧ rd t.M crX = rd s.M crX := by
  have one : rd s.M cOne = 1 := hs.2 0 (by decide)
  dsimp only
  rw [flags,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  simp [kcEval,kcStep,upd,XOp.eval,crOk,crX,one]
  split <;> simp [BitVec.and_comm]

theorem flags_frame (I : Array Word) (s : St) :
    ∀ z, regs ≤ z → rd (semXIR I flags s).M z = rd s.M z :=
  hframe I flags s (by simp [flags,Lo,Prim.dst,regs])

theorem eligible_hit (r : Layer.Reader c π L) (s : St) (hs : X.Inv s.M) (tb : Tables k cs P s.M)
    (ok : rd s.M crOk = 1) (seen : rd s.M 192 = 1)
    (a : Nat) (ha : a < L.length) (hx : rd s.M crX = toWord (posE4 r.start L a))
    (row hdr : ByteArray) (he : L[a].1 = row ++ hdr) (sz : row.size = 256) :
    let t := semXIR (crTape c π L) (eligible k) s
    (rd t.M 208 ≠ 0 ↔ RowFold.result (rd s.M 187) cs row = P.eval (algebraMap K E2 (rdK s.M 187))) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let u := semXIR I flags s
  obtain ⟨sel,pt,ptr⟩ := flags_sem I s hs
  rw [seen,ok,ite_eq_left rfl,BitVec.and_self] at sel
  have wu : WF flags := by simp [flags,WF,Prim.dst]
  obtain ⟨eq,fr⟩ := judge_sem r u (inv_sem I wu hs) (tb.high (flags_frame I s))
    a ha (ptr.trans hx) row hdr he sz
  change rd u.M 186 = _ at pt
  unfold Lvm.X.rdK at eq
  rw [pt] at eq
  rw [eligible,semXIR_seq,semXIR_ite,sel,ite_eq_right (by decide)]
  exact ⟨eq,fun z hz => (fr z hz).trans (flags_frame I s z hz)⟩

theorem eligible_miss (k : Fin 3) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (miss : rd s.M 192 ≠ 1 ∨ rd s.M crOk = 0) :
    let t := semXIR I (eligible k) s
    rd t.M 208 = 0 ∧ ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  have sel : rd (semXIR I flags s).M 208 = 0 := by
    rw [(flags_sem I s hs).1]
    rcases miss with h|h
    · exact ite_eq_right h
    · simp [h]
  rw [eligible,semXIR_seq,semXIR_ite,sel,ite_eq_left rfl]
  exact ⟨sel,flags_frame I s⟩

noncomputable def accepts (visible : Position k → Bool) (x : Position k → Word) (data : Position k → ByteArray)
    (cs : Array (FE2 × FE2)) (P : E2[X]) (j : Position k) : Bool :=
  visible j && decide (RowFold.result (x j) cs (data j) = P.eval (algebraMap K E2 (wK (x j))))

structure Coverage (k : Fin 3) (r : Layer.Reader c π L) (root : Digest) (M : Mem)
    (visible : Position k → Bool) (x : Position k → Word) (data : Position k → ByteArray) : Prop where
  staged : Staged k r root M
  hit : ∀ j, visible j = true →
    DomainLog.point M k.val j.val = some (x j).toNat ∧
    (tree k).Reads r root j.val (data j)
  miss : ∀ j, visible j = false → DomainLog.point M k.val j.val = none ∨
    ∀ s : St, X.Inv s.M → Rows.Outside M s.M → rd s.M cursor = toWord j.val →
      rd (semXIR (crTape c π L) (locate k) s).M crOk = 0

theorem scan_point (out : Rows.Outside M N) (j : Position k) :
    DomainLog.point N k.val j.val = DomainLog.point M k.val j.val := by
  have hj : j.val < 2^23 := lt_of_lt_of_le j.isLt (by fin_cases k <;> decide)
  have f (i : Nat) (hi : i ≤ 4) :
      rd N (DomainLog.slot k.val (j.val / 4)+i) = rd M (DomainLog.slot k.val (j.val / 4)+i) := by
    have := k.isLt
    apply out.2.2
    · unfold DomainLog.slot DomainLog.base regs; omega
    · left; unfold DomainLog.slot DomainLog.base Rows.countAddr; omega
  simp only [DomainLog.point,f 4 le_rfl,f (j.val%4) (by omega)]

theorem probe_ok {r : Layer.Reader c π L} {root : Digest}
    {visible : Position k → Bool} {x : Position k → Word} {data : Position k → ByteArray}
    (cov : Coverage k r root M visible x data) (tb : Tables k cs P M) :
    Rows.ProbeOk x (accepts visible x data cs P) (crTape c π L) M (probe k) := by
  intro j s hs out hj
  let I := crTape c π L
  let u := semXIR I (probePrefix k) s
  obtain ⟨hu,idx,point,reg,keep,high⟩ := prefix_sem k I s hs j hj
  rw [scan_point out j] at point
  obtain ⟨⟨wf,_⟩,_,_,nw⟩ := eligible_static k 0
  have fr (a : Nat) (ha : a ∈ [209,187,crP]) : rd (semXIR I (eligible k) u).M a = rd u.M a :=
    frame I _ u wf hu a ((by decide : ∀ i ∈ [209,187,crP], i < regs) a ha) (nw a ha)
  rw [probe,semXIR_seq]
  let t := semXIR I (eligible k) u
  have res : (∀ z, regs ≤ z → rd t.M z = rd s.M z) ∧
      (rd t.M 208 ≠ 0 ↔ accepts visible x data cs P j = true) ∧
      (accepts visible x data cs P j = true → rd t.M 187 = x j) := by
    cases hv : visible j with
    | false =>
      have miss : rd u.M 192 ≠ 1 ∨ rd u.M crOk = 0 := by
        rcases cov.miss j hv with absent|fail
        · left
          intro h
          rw [absent,show (rd u.M 192).toNat = 1 by rw [h]; rfl,ite_eq_left rfl] at point
          cases point
        · exact .inr ((reg _ (by simp)).trans (fail s hs out hj))
      obtain ⟨zero,f⟩ := eligible_miss k I u hu miss
      refine ⟨fun z hz => (f z hz).trans (high z hz),?_,?_⟩
      · change rd t.M 208 = 0 at zero
        rw [zero]; simp only [accepts,hv,Bool.false_and]; decide
      · simp only [accepts,hv,Bool.false_and,Bool.false_eq_true,false_implies]
    | true =>
      obtain ⟨vis,op⟩ := cov.hit j hv
      rw [vis] at point
      split at point
      next h =>
        have seen : rd u.M 192 = 1 := BitVec.eq_of_toNat_eq h
        have hx : rd u.M 187 = x j := BitVec.eq_of_toNat_eq (Option.some.inj point)
        obtain ⟨ok,a,ha,_,he,addr,_⟩ := locate_reads s hs (cov.staged.outside out) j.val hj _ op
        have tables : Tables k cs P u.M := (tb.keep (fun z hz =>
          out.2.2 z (le_trans (by decide : regs ≤ Rows.positions+65554) hz) (.inr hz))).high high
        obtain ⟨eq,f⟩ := eligible_hit r u hu tables ((reg _ (by simp)).trans ok) seen
          a ha ((reg _ (by simp)).trans addr) _ _ he op.size
        refine ⟨fun z hz => (f z hz).trans (high z hz),?_,fun _ => (fr 187 (by simp)).trans hx⟩
        simpa only [accepts,hv,Bool.true_and,decide_eq_true_eq,Lvm.X.rdK,hx] using eq
      next => cases point
  exact ⟨(fr 209 (by simp)).trans keep,res.1,res.2.1,res.2.2,(fr crP (by simp)).trans idx⟩

end Packed674.Machine

end ScopePackedProbeRun

section ScopePackedLedger



namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Whir4Ext Lvm6.Balanced.PackedTable LeanVM.Parameters Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000

-- An outstanding request reserves its mean loss over the next answer.
-- Several requests may be waiting on the same query. Settle them all
-- on that answer, regardless of which transcript prompted the query.
structure Pending where
  query : ByteArray
  loss : Digest → ℝ≥0

def Pending.mean (p : Pending) := (∑ a, p.loss a) / 2^256

def Pending.after (p : Pending) (q : ByteArray) (a : Digest) :=
  if q = p.query then p.loss a else p.mean

def reserve (ps : List Pending) := (ps.map Pending.mean).sum
def settle (ps : List Pending) (q : ByteArray) (a : Digest) :=
  (ps.map fun p => p.after q a).sum

theorem pending_sum (p : Pending) (q : ByteArray) :
    ∑ a, p.after q a = p.mean * 2^256 := by
  by_cases h : q = p.query
  · simp only [Pending.after,h,ite_true,Pending.mean,div_mul_cancel₀ _ (by norm_num : (2 : ℝ≥0)^256 ≠ 0)]
  · simp only [Pending.after,ite_eq_right h,sum_const,card_univ,fintype_card_digest,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm _ p.mean]

theorem settle_sum (ps : List Pending) (q : ByteArray) :
    ∑ a, settle ps q a = reserve ps * 2^256 := by
  induction ps with
  | nil => simp [settle,reserve]
  | cons p ps ih =>
    simp only [settle,reserve,List.map_cons,List.sum_cons,sum_add_distrib,pending_sum,add_mul]
    exact congrArg (p.mean * 2^256 + ·) ih

def pairPending (q : ByteArray) (S : Finset (Digest × Digest)) (a : Digest) : Pending :=
  ⟨q,fun b => if (a,b) ∈ S then 1 else 0⟩

theorem pending_pair (q : ByteArray) (S : Finset (Digest × Digest)) (a : Digest) :
    (pairPending q S a).mean = Wire.credit S a := rfl

-- At most one new charge is issued per fresh query. Previously reserved
-- losses are independent of this limit.
inductive Issued (L : Log) (q : ByteArray) : (Digest → ℝ≥0) → Prop
  | none : Issued L q (fun _ => 0)
  | field (chain : Chain L q) (price : Nat) (bad : Finset E2) (h : bad.card ≤ price) :
      Issued L q (fun a => if a ∈ Wire.charged price bad then 1 else 0)
  | pair (chain : Chain L q) (price : Nat) (bad : Finset (E2 × E2)) (h : bad.card ≤ price*2^128) :
      Issued L q (Wire.credit (Wire.pairCharge price bad))
  | bounded (quiet : Quiet L q) (f : Digest → ℝ≥0) (h : ∑ a, f a ≤ ε4_nn * 2^256) :
      Issued L q f

theorem Issued.bound {L : Log} {q : ByteArray} {f : Digest → ℝ≥0}
    (h : Issued L q f) (cleanL : ¬ FullBad L) :
    ∑ a, f a ≤ (if Quiet L q then ε4_nn else 0) * 2^256 := by
  cases h with
  | none => simp
  | field chain price bad h =>
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter,
      ite_eq_left (quiet_chain cleanL chain)]
    exact Wire.charged_nn price bad h
  | pair chain price bad h =>
    rw [ite_eq_left (quiet_chain cleanL chain)]
    exact Wire.first_charge price bad h
  | bounded quiet f h => rwa [ite_eq_left quiet]

structure Ledger where
  failed : Bool
  pending : List Pending

def Ledger.value (b : Ledger) : ℝ≥0 := if b.failed then 1 else reserve b.pending

structure Accounted (book : Log → Ledger) : Prop where
  initial : (book []).value = 0
  seed : ∀ q a, ¬ FullBad [(q,a)] → (book [(q,a)]).value = 0
  transition : ∀ L q, L ≠ [] → L.length < logCap → ¬ FullBad L →
    (book L).value + risk L < 1 → q ∉ L.map Prod.fst →
    ∃ extra, Issued L q extra ∧ ∀ a, ¬ FullBad (L ++ [(q,a)]) →
      (book (L ++ [(q,a)])).value ≤ settle (book L).pending q a + extra a

theorem Ledger.live {b : Ledger} (h : b.value < 1) : b.failed = false ∧ b.value = reserve b.pending := by
  unfold value at *
  split at h
  · exact False.elim ((lt_irrefl _) h)
  next he => exact ⟨Bool.eq_false_iff.mpr he,ite_eq_right he⟩

attribute [local irreducible] risk
set_option linter.constructorNameAsVariable false in
theorem Accounted.law {book : Log → Ledger} (h : Accounted book) :
    RemainingLaw risk (fun L => (book L).value) where
  empty := h.initial
  first := by
    intro q
    have hz (a : Digest) : clean (fun L => (book L).value) [(q,a)] = 0 := by
      unfold clean
      split
      · rfl
      next he => exact h.seed q a he
    simp only [hz,sum_const_zero,zero_le]
  step := by
    intro L q hn hl hb hs hf
    obtain ⟨extra,hq,step⟩ := h.transition L q hn hl hb hs hf
    apply le_trans (b := ∑ a, (settle (book L).pending q a + extra a))
    · apply sum_le_sum
      intro a _
      unfold clean
      split
      · exact zero_le
      next ha => exact step a ha
    rw [sum_add_distrib,settle_sum,add_mul,(Ledger.live (lt_of_le_of_lt le_self_add hs)).2]
    exact add_le_add le_rfl (hq.bound hb)

end
end Packed674.Machine

end ScopePackedLedger

section ScopePackedExtExpand



-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis.Zero
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Samples (inc inc_sem)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Clear a contiguous scratch span before accumulating a conversion stage. -/
def clearStart (p n : Nat) : XIR := .blk [
  .const 32 0,.const 33 (toWord p),.const 34 (toWord n)]
def clearBody : XIR := .seq (.store 33 32) (inc 33)
def clearTarget (p n : Nat) : XIR :=
  .seq (clearStart p n) (.loopK 35 34 (toWord n) clearBody)

theorem clearTarget_static (p n : Nat) (hb : n < 2^64) :
    WF (clearTarget p n) ∧ NoLoopT (clearTarget p n) ∧ hasOut (clearTarget p n) = false ∧
    sizeIR (clearTarget p n) = 24 ∧ (∀ t, cost (clearTarget p n) t = 14+9*n) ∧
    ∀ z, 35 < z → ¬ Writes (clearTarget p n) z := by
  simp [clearTarget,clearStart,clearBody,inc,WF,Writes,Prim.dst,regs,cTmp,NoLoopT,hasOut,
    sizeIR,cost,blkSteps,toNat_toWord hb]
  constructor
  · omega
  · intro z hz; omega

structure Clearing (p : Nat) (M : Mem) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  zero : rd s.M 32 = 0
  ptr : rd s.M 33 = toWord (p+j)
  written : ∀ i < j, rd s.M (p+i) = 0
  keep : ∀ z, 35 < z → (z < p ∨ p+j ≤ z) → rd s.M z = rd M z

theorem clear_entry (p n : Nat) (M : Mem) (t : St) (ht : Inv t.M) (hz : t.M.size = M.size)
    (ha : rd t.M 32 = 0) (hb : rd t.M 33 = toWord p)
    (hf : ∀ z, 35 < z → rd t.M z = rd M z) :
    Clearing p M 0 ⟨entryK 35 34 (toWord n) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide)]; exact ha
  · rw [entryK_frame _ (by decide) (by decide)]; exact hb
  · intro z h _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hf z h

theorem clear_start (p n : Nat) (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I (clearStart p n) s
    Inv t.M ∧ rd t.M 34 = toWord n ∧
    Clearing p s.M 0 ⟨entryK 35 34 (toWord n) t.M,t.o⟩ := by
  let t := semXIR I (clearStart p n) s
  have ht : Inv t.M := inv_sem I (by simp [clearStart,WF,Prim.dst]) hs
  have he : rd t.M 32 = 0 ∧ rd t.M 33 = toWord p ∧
      rd t.M 34 = toWord n ∧ ∀ z, 35 < z → rd t.M z = rd s.M z := by
    unfold t clearStart
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z h
    simp [show z ≠ 32 by omega,show z ≠ 33 by omega,show z ≠ 34 by omega]
  exact ⟨ht,he.2.2.1,clear_entry p n s.M t ht (size_sem I (clearStart p n) s)
    he.1 he.2.1 he.2.2.2⟩

theorem clear_step (p n : Nat) (hl : regs ≤ p) (hb : p+n ≤ XB.mem6B) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (j : Nat) (s : St) (hj : j < n) (h : Clearing p M j s) :
    Clearing p M (j+1) (decS 35 (semXIR I clearBody s)) := by
  have hh : XB.mem6B < 2^64 := by decide
  have size := h.size
  let a := semXIR I (.store 33 32) s
  obtain ⟨ea,fa,ia⟩ := store_sem I s h.inv (v := 32) (by decide) (by decide) h.ptr
    (Nat.le_add_right_of_le hl) (by omega) (by omega)
  unfold regs at hl
  obtain ⟨it,et,ft⟩ := inc_sem I a ia (by decide) (by decide)
    ((fa 33 (by omega) (by decide)).trans h.ptr)
  let t := decS 35 (semXIR I (inc 33) a)
  have keep (z : Nat) (hr : 35 < z) : rd t.M z = rd a.M z :=
    (rd_decS (by omega) _).trans (ft z (by omega))
  have same (z : Nat) (hr : 35 < z) (ne : z ≠ p+j) : rd t.M z = rd s.M z :=
    (keep z hr).trans (fa z ne (by unfold cTmp; omega))
  rw [clearBody,semXIR_seq]
  refine ⟨inv_decS it (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),ft _ (by decide),fa _ (by omega) (by decide),h.zero]
  · rw [rd_decS (by decide),et,Nat.add_assoc]
  · intro i hi
    by_cases eq : i = j
    · subst i; exact (keep _ (by omega)).trans (ea.trans h.zero)
    · exact (same _ (by omega) (by omega)).trans (h.written i (by omega))
  · intro z hr ho
    exact (same z hr (by omega)).trans (h.keep z hr (by omega))

theorem clearTarget_words (p n : Nat) (hl : regs ≤ p) (he : p+n ≤ XB.mem6B) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) : Clearing p s.M (n) (semXIR I (clearTarget p n) s) := by
  obtain ⟨ht,hn,h0⟩ := clear_start p n I s hs
  have hb : n < 2^64 := by
    have : XB.mem6B < 2^64 := by decide
    omega
  exact loopK_run I (c := 35) (n := 34) clearBody (Clearing p s.M)
    _ ht (by decide) (by decide) (by decide) hn hb h0 (clear_step p n hl he I s.M hz)

end Lvm6.Balanced.Basis.Zero
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Subfield32.Whir
open Finset Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- The factor used to normalize the degree 2^v subspace polynomial. -/
def root (v : Nat) : K := vanishingAt v (basisVec v)

theorem root_ne {v : Nat} (hv : v < 64) : root v ≠ 0 :=
  vanishingAt_basisVec_ne_zero hv

/-- The two contributions in the next row of the triangular coefficient
table come from scaling and squaring the preceding row. -/
def weight : Nat → Nat → K
  | 0, d => if d = 0 then 1 else 0
  | v+1, d => weight v d * root v + if d = 0 then 0 else (weight v (d-1))^2

theorem weight_above (v d : Nat) (h : v < d) : weight v d = 0 := by
  induction v generalizing d with
  | zero => simp [weight,show d ≠ 0 by omega]
  | succ v ih =>
    rw [weight,ih d (by omega),ih (d-1) (by omega)]
    simp

theorem weight_top (v : Nat) : weight v v = 1 := by
  induction v with
  | zero => simp [weight]
  | succ v ih => simp [weight,weight_above v (v+1) (by omega),ih]

theorem vanishing_sparse (v : Nat) :
    vanishing v = ∑ d ∈ Finset.range (v+1), C (weight v d) * X^(2^d) := by
  induction v with
  | zero => simp [vanishing_zero,weight]
  | succ v ih =>
    have sq : (vanishing v)^2 =
        ∑ d ∈ Finset.range (v+1+1),
          C (if d = 0 then 0 else (weight v (d-1))^2) * X^(2^d) := by
      rw [Finset.sum_range_succ',← frobenius_def 2,ih,map_sum]
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_true,map_zero,zero_mul,add_zero]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [frobenius_def,mul_pow,← map_pow,← pow_mul,pow_succ (2 : Nat) d]
    have scale : vanishing v * C (root v) =
        ∑ d ∈ Finset.range (v+1+1), C (weight v d * root v) * X^(2^d) := by
      rw [Finset.sum_range_succ,weight_above v (v+1) (by omega),zero_mul,map_zero,zero_mul,add_zero,
        ih,Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul,mul_right_comm]
    rw [vanishing_succ,mul_add,← pow_two,sq,show vanishingAt v (basisVec v) = root v from rfl,
      scale,add_comm,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [weight,map_add,add_mul]

/-- At each merge the scaled row is shared by the real and imaginary limbs. -/
def factor (v d : Nat) : K := weight v d * (root v)⁻¹

theorem normalized_sparse (v : Nat) :
    normVanishing v = ∑ d ∈ Finset.range (v+1), C (factor v d) * X^(2^d) := by
  rw [normVanishing,vanishing_sparse,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [factor,map_mul,← mul_assoc,mul_comm (C (vanishingAt v (basisVec v))⁻¹)]
  rfl

/-- A finite block of normalized coefficients in ascending order. -/
def message (n : Nat) (a : Nat → E2) : E2[X] :=
  ∑ i ∈ Finset.range n, C (a i) * (novel i).map (algebraMap K E2)

theorem message_lt {n : Nat} (hn : 0 < n) (hb : n ≤ 2^64) (a : Nat → E2) :
    (message n a).natDegree < n := by
  have he : (message n a).natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have h := Finset.mem_range.mp hi
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_map,natDegree_novel (h.trans_le hb)]; omega)
  omega

theorem message_join {v : Nat} (hv : v < 64) (a : Nat → E2) :
    message (2^(v+1)) a = message (2^v) a +
      message (2^v) (fun i => a (2^v+i)) * (normVanishing v).map (algebraMap K E2) := by
  unfold message
  rw [pow_succ,mul_two,Finset.sum_range_add,Finset.sum_mul]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Lvm6.Subfield32.X.novel_two_pow_add hv (Finset.mem_range.mp hi),Polynomial.map_mul,mul_assoc]

/-- At stage v both input windows have length 2^v. A shifted high
coefficient is used only when its index lies inside that window. -/
def merge (v : Nat) (lo hi : Nat → E2) (t : Nat) : E2 :=
  (if t < 2^v then lo t else 0) +
    ∑ d ∈ Finset.range (v+1), if 2^d ≤ t ∧ t-2^d < 2^v then
      hi (t-2^d) * algebraMap K E2 (factor v d) else 0

theorem merge_coeff {v : Nat} (L H : E2[X]) (hl : L.natDegree < 2^v)
    (hh : H.natDegree < 2^v) (t : Nat) :
    (L + H * (normVanishing v).map (algebraMap K E2)).coeff t =
      merge v L.coeff H.coeff t := by
  rw [normalized_sparse,Polynomial.map_sum,Finset.mul_sum,coeff_add,finsetSum_coeff,merge]
  refine congrArg₂ (· + ·) ?_ ?_
  · split
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,← mul_assoc,
      coeff_mul_X_pow']
    by_cases h : 2^d ≤ t
    · rw [ite_eq_left h,coeff_mul_C]
      by_cases he : t-2^d < 2^v
      · rw [ite_eq_left ⟨h,he⟩]
      · rw [ite_eq_right (by simp [he]),coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
    · rw [ite_eq_right h,ite_eq_right (by simp [h])]

def forward : Nat → (Nat → E2) → Nat → E2
  | 0, a, t => if t = 0 then a 0 else 0
  | v+1, a, t => merge v (forward v a) (forward v (fun i => a (2^v+i))) t

theorem forward_coeff {v : Nat} (hv : v ≤ 64) (a : Nat → E2) (t : Nat) :
    forward v a t = (message (2^v) a).coeff t := by
  induction v generalizing a t with
  | zero => simp [forward,message,novel,coeff_C]
  | succ v ih =>
    have hv' : v < 64 := by omega
    have hb : 2^v ≤ 2^64 := Nat.pow_le_pow_right (by decide) hv'.le
    rw [forward,message_join hv',merge_coeff _ _ (message_lt (by positivity) hb _)
      (message_lt (by positivity) hb _)]
    rw [show forward v a = (message (2^v) a).coeff from funext (ih hv'.le a),
      show forward v (fun i => a (2^v+i)) = (message (2^v) (fun i => a (2^v+i))).coeff
        from funext (ih hv'.le _)]

/-- A merge only needs base-field multiplication, with the same weight
for the two limbs of each extension coefficient. -/
theorem merge_limb (v : Nat) (lo hi : Nat → E2) (t : Nat) (k : Nat) :
    Samples.project 1 k (merge v lo hi t) =
      (if t < 2^v then Samples.project 1 k (lo t) else 0) +
      ∑ d ∈ Finset.range (v+1), if 2^d ≤ t ∧ t-2^d < 2^v then
        Samples.project 1 k (hi (t-2^d)) * factor v d else 0 := by
  rw [merge,map_add,map_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · split <;> simp
  · refine Finset.sum_congr rfl fun d _ => ?_
    split <;> simp [Samples.project_linear]

/-- Pad only to the next power of two. No element past the end of the
actual normalized coefficient vector is read. -/
def pad (n : Nat) (a : Nat → E2) (j : Nat) := if j < n then a j else 0

theorem message_pad {n m : Nat} (h : n ≤ m) (a : Nat → E2) :
    message m (pad n a) = message n a := by
  unfold message
  calc
    _ = ∑ i ∈ Finset.range n, C (pad n a i) * (novel i).map (algebraMap K E2) := by
      symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro i _ hi
      simp [pad,show ¬i < n from fun h' => hi (Finset.mem_range.mpr h')]
    _ = _ := Finset.sum_congr rfl fun i hi => by rw [pad,ite_eq_left (Finset.mem_range.mp hi)]

def stages (l : Fin 3) := bits l + 1
theorem stages_bound (l : Fin 3) :
    stages l ≤ 17 ∧ 0 < RowFold.terms l ∧ RowFold.terms l ≤ 2^stages l ∧
    RowFold.terms l = dim l + RowFold.rounds l + (if l = 0 then 2 else 0) := by
  fin_cases l <;> decide

def expanded (l : Fin 3) (a : Nat → E2) : Nat → E2 :=
  forward (stages l) (pad (RowFold.terms l) a)

theorem expanded_coeff (l : Fin 3) (a : Nat → E2) (t : Nat) :
    expanded l a t = (message (RowFold.terms l) a).coeff t := by
  obtain ⟨hl,_,hb,_⟩ := stages_bound l
  rw [expanded,forward_coeff (by omega),message_pad hb]

theorem expanded_degree (l : Fin 3) (a : Nat → E2) :
    (message (RowFold.terms l) a).natDegree < RowFold.terms l := by
  obtain ⟨hl,hp,hb,_⟩ := stages_bound l
  exact message_lt hp (hb.trans (Nat.pow_le_pow_right (by decide) (by omega))) a

theorem expanded_tail (l : Fin 3) (a : Nat → E2) {t : Nat} (ht : RowFold.terms l ≤ t) :
    expanded l a t = 0 := by
  rw [expanded_coeff,coeff_eq_zero_of_natDegree_lt ((expanded_degree l a).trans_le ht)]

/-- Reverse the retained monomial coefficients to feed the Horner evaluator. -/
theorem expanded_table (l : Fin 3) (a : Nat → E2) (M : Mem)
    (h : ∀ j < RowFold.terms l, rdE2 M (RowFold.coeffBase+2*j) =
      expanded l a (RowFold.terms l-1-j)) :
    RowFold.Table l (message (RowFold.terms l) a) M :=
  ⟨expanded_degree l a,fun j hj => (h j hj).trans (expanded_coeff l a _)⟩

end
end Lvm6.Balanced.Basis

end ScopePackedExtExpand

section ScopePackedExtScatter



namespace Packed674.Machine.Transfer
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

-- Strided transport serves both the layer transpose and child installation.
structure Layout where
  src : Nat
  dst : Nat
  stride : Nat
  step : Nat
  count : Nat
  zero : Bool := false

variable (b : Layout)
def origin (i : Nat) := b.src + b.stride*i
def address (i : Nat) := b.dst + b.step*i
def value (M : Mem) (i : Nat) : Word := if b.zero then 0 else rd M (origin b i)
structure Fits : Prop where
  low : regs ≤ b.dst
  pos : 0 < b.step
  apart : address b b.count ≤ b.src
  high : origin b b.count < XB.mem6B

def start : XIR := .blk [
  .const 199 (toWord b.src),.const 200 (toWord b.dst),.const 197 (toWord b.count)]

def advance : XIR := .blk [
  .const 201 (toWord b.stride),.const 202 (toWord b.step),
  .op .add 199 199 201,.op .add 200 200 202]

def fetch : XIR := if b.zero then .blk [.const 198 0] else .load 198 199
def body : XIR := .seq (fetch b) (.seq (.store 200 198) (advance b))
def copy : XIR := .seq (start b) (.loopK 196 197 (toWord b.count) (body b))

theorem static (t : Nat) (hn : b.count < 2^64) :
    WF (copy b) ∧ NoLoopT (copy b) ∧ hasOut (copy b) = false ∧
    sizeIR (copy b) ≤ 48 ∧ cost (copy b) t ≤ 32 + 32*b.count ∧
    ∀ z, 202 < z → ¬ Writes (copy b) z := by
  cases h : b.zero <;>
    simp [copy,start,body,fetch,h,advance,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,
      Writes,cTmp,regs,toNat_toWord hn] <;> constructor <;> first | omega | intro z hz; omega

theorem advance_sem (I : Array Word) (s : St) (hs : X.Inv s.M) (i : Nat)
    (src : rd s.M 199 = toWord (origin b i)) (dst : rd s.M 200 = toWord (address b i)) :
    let t := semXIR I (advance b) s
    X.Inv t.M ∧ rd t.M 199 = toWord (origin b (i+1)) ∧ rd t.M 200 = toWord (address b (i+1)) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  have hw : WF (advance b) := by simp +decide [advance,WF,Prim.dst]
  refine ⟨inv_sem I hw hs,?_,?_,hframe I _ s (by simp [advance,Lo,Prim.dst,regs])⟩ <;>
    rw [advance,kc_blk_rd (by simp [Prim.dst]) I s hs.1] <;>
    simp [kcEval,kcStep,upd,src,dst,add_toWord,origin,address,Nat.mul_succ,Nat.add_assoc]

structure Moving (M : Mem) (i : Nat) (s : St) : Prop where
  inv : X.Inv s.M
  size : s.M.size = M.size
  src : rd s.M 199 = toWord (origin b i)
  dst : rd s.M 200 = toWord (address b i)
  written : ∀ j < i, rd s.M (address b j) = value b M j
  keep : ∀ z, regs ≤ z → (∀ j < i, z ≠ address b j) → rd s.M z = rd M z

theorem entry (M : Mem) (t : St) (ht : X.Inv t.M) (hsize : t.M.size = M.size)
    (ha : rd t.M 199 = toWord b.src) (hb : rd t.M 200 = toWord b.dst)
    (hf : ∀ z, regs ≤ z → rd t.M z = rd M z) :
    Moving b M 0 ⟨entryK 196 197 (toWord b.count) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,hsize]
  · rw [entryK_frame _ (by decide) (by decide)]; simpa [origin] using ha
  · rw [entryK_frame _ (by decide) (by decide)]; simpa [address] using hb
  · intro z hz _
    rw [entryK_frame _ (by unfold regs at hz; omega) (by unfold regs at hz; unfold cTmp; omega)]
    exact hf z hz

theorem start_sem (I : Array Word) (s : St) (hs : X.Inv s.M) :
    let t := semXIR I (start b) s
    X.Inv t.M ∧ rd t.M 197 = toWord b.count ∧
      Moving b s.M 0 ⟨entryK 196 197 (toWord b.count) t.M,t.o⟩ := by
  let t := semXIR I (start b) s
  have hw : WF (start b) := by simp +decide [start,WF,Prim.dst]
  have ht := inv_sem I hw hs
  have hv : rd t.M 199 = toWord b.src ∧ rd t.M 200 = toWord b.dst ∧
      rd t.M 197 = toWord b.count := by
    unfold t start
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  exact ⟨ht,hv.2.2,entry b s.M t ht (size_sem I (start b) s) hv.1 hv.2.1
    (hframe I (start b) s (by simp [start,Lo,Prim.dst,regs]))⟩

theorem fetch_sem (I : Array Word) (s : St) (hs : X.Inv s.M) (i : Nat)
    (src : rd s.M 199 = toWord (origin b i)) (bound : origin b i < 2^64) :
    let t := semXIR I (fetch b) s
    rd t.M 198 = value b s.M i ∧ (∀ z, z ≠ 198 → rd t.M z = rd s.M z) ∧ X.Inv t.M := by
  unfold fetch value
  split
  · refine ⟨?_,?_,inv_sem I (by simp +decide [WF,Prim.dst]) hs⟩ <;>
      rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1] <;> simp [kcEval,kcStep,upd]
    intro z h; simp [h]
  · exact load_sem I s hs (d := 198) (by decide) (by decide) src bound

end Packed674.Machine.Transfer

end ScopePackedExtScatter
