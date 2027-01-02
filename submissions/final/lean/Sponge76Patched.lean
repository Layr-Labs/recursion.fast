import Sponge76Slots
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
open DynamicMatrix.Child
namespace PublicSlot
open Lvm6.Ring Finset
noncomputable def MOf (ly : Lay) (a b : Array Nat) (move : Nat → Nat) (z : Sparse.Memory) :=
  memOf ly (words (Sparse.lift (inverse (columns ly a b move)) z))
def base (q : Bool) (i : Nat) := pbC + (if q then 400 else 200) + 2*i
def atPos (a b : Array Nat) (q : Bool) (i : Nat) :=
  (if q then positions Auth.second b else positions Auth.first a)[i]!
def coeff (a b : Array Nat) (q : Bool) (i : Nat) :=
  coefficients (atPos a b q i) (degree q) (count q)
theorem coeff_len (a b : Array Nat) (q : Bool) (i : Nat) : (coeff a b q i).length = count q := by
  cases q
  · exact (row_coefficients _ []).1
  · exact (final_coefficients _ []).1
variable {ly : Lay} (ok : SlotsOk ly) (a b : Array Nat) (move : Nat → Nat) (z : Sparse.Memory)
private theorem read_free (x : Nat) (h : ly.cst? x = none) :
    kv (MOf ly a b move z) (kc x) =
      Sparse.lift (inverse (columns ly a b move)) z (ly.wordK x) := by
  change FK.toBF64 ((ly.cst? x).getD (FK.ofBF64 _)) = _
  rw [h,Option.getD_none,FK.toBF64_ofBF64]
include ok
theorem read_source (q : Bool) (j : Nat) (hj : j < 2 * count q) :
    kv (MOf ly a b move z) (kc (start q+j)) = z (move (ly.wordK (start q+j))) := by
  have hn := source_slot ok (pa := positions Auth.first a) (pb := positions Auth.second b)
    (by simp [positions,Auth.first]) (by simp [positions,Auth.second]) q j hj
  rw [read_free a b move z _ (ok.source q j hj)]
  simp [Sparse.lift,inverse,columns,hn]
theorem read_target (q : Bool) (i : Nat) (hi : i < queries q) (l : Nat) (hl : l < 2) :
    kv (MOf ly a b move z) (kc (base q i+l)) =
      ∑ j ∈ range (count q), ((coeff a b q i).getD j 0).toBF64 *
        kv (MOf ly a b move z) (kc (start q+2*j+l)) := by
  have hx := mem_keys q i l hi hl
  have ht := target_slot ok (pa := positions Auth.first a) (pb := positions Auth.second b)
    (by simp [positions,Auth.first]) (by simp [positions,Auth.second]) _ hx
  change (slots ly (positions Auth.first a) (positions Auth.second b))[ly.wordK (base q i+l)]? =
    some (start q+l,(coeff a b q i).toArray) at ht
  rw [read_free a b move z (base q i+l) (ok.free _ hx)]
  simp only [Sparse.lift,inverse,columns,ht,List.size_toArray,coeff_len,List.map_map]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  have le : j < (coeff a b q i).length := by rw [coeff_len]; exact h
  have eq : start q+2*j+l = start q+(l+2*j) := by omega
  rw [eq,read_source ok a b move z q _ (by omega)]
  simp only [Function.comp_apply,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem le,
    Option.getD_some,getElem!_pos (coeff a b q i).toArray j (by simpa using le),
    List.getElem_toArray,Nat.add_assoc]
def messages (q : Bool) := (List.range (count q)).map fun j => ld2 (start q + 2*j)
def inputs (M : Mem) (q : Bool) := (messages q).map fun x => x.val M
omit ok in
theorem input_at (M : Mem) (q : Bool) (j : Nat) (hj : j < count q) :
    ((inputs M q).getD j 0).toE2 = ev2 M (ld2 (start q+2*j)) := by
  rw [inputs,messages,List.map_map,Lvm6.QC.getD_range_map _ _ hj]
  rfl
omit ok in
private theorem pair (M : Mem) (n : Nat) :
    ev2 M (ld2 n) = ofK2 (kv M (kc n)) + ofK2 (kv M (kc (n+1))) * omegaE2 :=
  eq_re_add_im _
theorem read_pair (q : Bool) (i : Nat) (hi : i < queries q) :
    ev2 (MOf ly a b move z) (ld2 (base q i)) =
      dotAt (coeff a b q i) (inputs (MOf ly a b move z) q) (count q) := by
  have real := read_target ok a b move z q i hi 0 (by decide)
  simp only [Nat.add_zero] at real
  rw [pair,real,
    read_target ok a b move z q i hi 1 (by decide),ofK2_sum,ofK2_sum,
    Finset.sum_mul,← Finset.sum_add_distrib,dotAt]
  refine sum_congr rfl fun j hj => ?_
  rw [input_at _ _ _ (mem_range.mp hj),pair,ofK2_mul,ofK2_mul,add_mul]
  unfold ofK2
  ac_rfl
omit ok in
theorem position {t h : Nat} {pa : Array Nat} {ps : Fin t → Fin (2^h)}
    (hp : pa.toList = List.ofFn fun i => (ps i : ℕ)) (i : Fin t) :
    pa[i.val]! = (ps i : ℕ) := by
  have size : pa.size = t := by simpa using congrArg List.length hp
  have idx : i.val < pa.size := size.symm ▸ i.isLt
  have e := congrArg (fun l => l[i.val]?) hp
  simp [idx] at e
  rw [getElem!_pos pa i.val idx]
  exact e
omit ok in
theorem point {h : Nat} (hh : h ≤ 64) (i : Fin (2^h)) :
    FE2.toE2 (FE2.ofK (kOf i)) = Whir.domE h hh i := by
  rw [V.toE2_ofK',domE_apply]
  exact congrArg (algebraMap K E2) (V.toBF64_kOfNat _)
omit ok in
theorem map_inputs (M : Mem) (q : Bool) :
    (inputs M q).map FE2.toE2 = (messages q).map (ev2 M) := by
  rw [inputs,List.map_map]
  rfl
theorem read_high (ps : Fin 31 → Fin (2^22))
    (hp : (positions Auth.first a).toList = List.ofFn fun i => (ps i : ℕ)) :
    HighValues (MOf ly a b move z) (messages false) ps := by
  intro i
  let M := MOf ly a b move z
  have h := read_pair ok a b move z false i.val i.isLt
  change ev2 M (ld2 (pbC+200+2*i.val)) =
    dotAt (coefficients (positions Auth.first a)[i.val]! 15 7) (inputs M false) 7 at h
  rw [(row_coefficients _ _).2,← V.highEval_eq 15 7 (by decide) (by decide),
    position hp i,point (by decide : 22 ≤ 64),map_inputs] at h
  exact h
theorem read_final (ps : Fin 20 → Fin (2^20))
    (hp : (positions Auth.second b).toList = List.ofFn fun i => (ps i : ℕ)) :
    FinalValues (MOf ly a b move z) (positions Auth.second b) (messages true) ps := by
  have size : (positions Auth.second b).size = 20 := by simpa using congrArg List.length hp
  unfold FinalValues
  apply List.ext_getElem (by simp [size])
  intro j _ hj
  let i : Fin 20 := ⟨j,by simpa using hj⟩
  let M := MOf ly a b move z
  have h := read_pair ok a b move z true i.val i.isLt
  change ev2 M (ld2 (pbC+400+2*i.val)) =
    dotAt (coefficients (positions Auth.second b)[i.val]! 9 518) (inputs M true) 518 at h
  rw [(final_coefficients _ _).2,← V.fpolyEval_eq 9 6 (by decide) (by decide),
    position hp i,point (by decide : 20 ≤ 64),map_inputs] at h
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact h
end PublicSlot
theorem patched (ly : Lay) (ok : SlotsOk ly) (a b : Array Nat) (move : Nat → Nat)
    (z : Sparse.Memory) :
    Patched (memOf ly (words (Sparse.lift (inverse (columns ly a b move)) z))) a b :=
  ⟨PublicSlot.read_high ok a b move z,PublicSlot.read_final ok a b move z⟩
end Trial.Entry.Child76.Refine
