import SharedInstances

namespace Packed674.Shared
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm.Typed Lvm.Loop Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
noncomputable section

/-- Raw column tables admit both redirected inputs and additional gates. -/
abbrev RawColumns := Nat → Nat → E2

def rawValues (v : RawColumns) (pt : List E2) :=
  [mleXE pt (v 0),mleXE pt (v 1),mleXE pt (v 2)]

def rawDelta (v : RawColumns) (i : Nat) := v 0 i * v 1 i + v 2 i

def rawGate (v : RawColumns) (pt : List E2) := zfinE (rawValues v pt)

theorem rawDegree (v : RawColumns) (pre post : List E2) :
    PolyLEF 2 fun x => rawGate v (pre ++ x::post) :=
  PolyLEF.add (PolyLEF.mul (polyLEF_mleXE pre post _) (polyLEF_mleXE pre post _))
    ((polyLEF_mleXE pre post _).mono (by norm_num))

theorem rawCube (v : RawColumns) {τ : List E2} (hτ : τ.length = xVars) :
    eqCubeSumF τ xVars (rawGate v) [] = foldTF (rawDelta v) τ 0 := by
  rw [eqCubeSumF_nil,foldTF,hτ]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [rawGate,zfinE,rawValues,List.getD_cons_zero,List.getD_cons_succ,
    mleXE_bits (Finset.mem_range.mp hu),rawDelta,mul_zero,add_zero]

variable {β : Type} (v : β → RawColumns) (r tau : List E2)

def rawGates : Family β := fun q => eqCubeSumF (r++tau) xVars (rawGate (v q))

theorem rawFamily (hr : r.length = 15) (ht : tau.length = 5) :
    EqFamilyF (rawGates v r tau) (r++tau) 2 :=
  eqCubeSumF_eqFamily _ _ _ (by rw [List.length_append,hr,ht]) _ (fun q => rawDegree (v q))

theorem rawFinish (hr : r.length = 15) (ht : tau.length = 5) (q : β) (x u : List E2)
    (hx : x.length = 15) (hu : u.length = 5) :
    suffix (rawGates v r tau) tau x q u = eqPtPoly tau u * zfinE (rawValues (v q) (x++u)) := by
  unfold suffix rawGates
  rw [eqCubeSumF_full _ _ _ (by rw [List.length_append,hx,hu])
    (by rw [List.length_append,hr,ht])]
  rfl

end
end Packed674.Shared
