import DynamicMatrix76Routes
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
open LeanVM.Protocol.Whir (normVanishingAt basisVec)
private theorem low_read (x j : Nat) (lt : j < 512) :
    (coefficients x 9 518).getD j 0 = novN (nwF (kOf x)) j 9 := by
  let w := nwF (kOf x)
  let lo := (List.range 512).map fun i => novN w i 9
  let hi := (List.range 6).map fun i => fastMul (w.getD 9 0) (novN w i 9)
  have size : lo.length = 512 := by simp [lo]
  have eq : coefficients x 9 518 = lo ++ hi := rfl
  rw [eq,List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega)]
  simp [lo,List.getElem?_map,List.getElem?_eq_getElem
    (by simpa using lt : j < (List.range 512).length),w]
private theorem low_zero (a b : Array Nat) (i : Fin 20) :
    Coeff.read a b (.final i 0) = 1 := by
  rw [Coeff.read,show (0 : Fin 518).val = 0 by rfl,low_read _ 0 (by decide),← FK.toBF64_inj,novN_eq _ 0 9 (by decide) (by decide),
    ← novN_eq _ 0 0 (by decide) (by decide)]
  rfl
private theorem low_one (a b : Array Nat) (i : Fin 20) :
    Coeff.read a b (.final i 1) = Coeff.read a b (.second i) := by
  rw [Coeff.read,Coeff.read,show (1 : Fin 518).val = 1 by rfl,low_read _ 1 (by decide),← FK.toBF64_inj,
    novN_eq _ 1 9 (by decide) (by decide), ← novN_eq _ 1 1 (by decide) (by decide),
    novN,novN,ite_eq_left (by decide),one_mul,nwF_spec _ 0 (by decide)]
  simp [normVanishingAt,vanishingAt_zero',show basisVec 0 = 1 from rfl]
def Mark.normalize : Mark → Mark
  | .real o x y (.second i) => .real o x y (.final i 1)
  | .imag o x y (.second i) => .imag o x y (.final i 1)
  | .real o x y (.final i j) =>
    if j = 0 then .fixed ⟨o,x,y,⟨1,0⟩⟩ else .real o x y (.final i j)
  | .imag o x y (.final i j) =>
    if j = 0 then .fixed ⟨o,x,y,⟨0,1⟩⟩ else .imag o x y (.final i j)
  | m => m
theorem Mark.normalize_ok (a b : Array Nat) (m : Mark) :
    m.normalize.eval a b = m.eval a b := by
  cases m with
  | real o x y j | imag o x y j =>
    cases j with
    | final i j => by_cases h : j = 0 <;> simp only [normalize,eval,h,ite_true,ite_false,low_zero]
    | second i => simp only [normalize,eval,low_one]
    | _ => rfl
  | _ => rfl
theorem normalize_map (a b : Array Nat) (ms : List Mark) :
    (ms.map Mark.normalize).map (Mark.eval a b) = ms.map (Mark.eval a b) := by
  simp only [List.map_map,Function.comp_def,Mark.normalize_ok]
end Trial.Entry.DynamicMatrix.Child
