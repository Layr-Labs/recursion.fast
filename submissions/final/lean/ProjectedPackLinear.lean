import ProjectedPack
namespace Lvm6.ProjectedPack
open LeanVM.Parameters Finset
noncomputable section
set_option maxHeartbeats 900000
theorem inverse_word:Lvm.FK.toBF64 ⟨0x800000000000000d⟩=g⁻¹:=by
  have h:(⟨0x800000000000000d⟩:Lvm.FK) * Lvm.FK.x=1:=by decide +kernel
  have he:=congrArg Lvm.FK.toBF64 h
  rw [Lvm.FK.toBF64_mul,Lvm.FK.toBF64_one] at he
  exact eq_inv_of_mul_eq_one_left he
theorem mu_word:μ=(Lvm.FK.toBF64 ⟨0x800000000000000d⟩)^2:=by
  rw [inverse_word,sq]
  rfl
theorem convert_v (e o:E2) :
    convert (v e o) =
      ((convert o).1 + (convert e).2*μ,(convert o).2 + ((convert e).1 + (convert e).2)):=by
  have ha:=mul_alpha (convert e).1 (convert e).2
  rw [pair_convert] at ha
  rw [v,ha]
  apply Prod.ext
  · rfl
  · simp [convert,pair,mul_add,g_ne]
theorem convert_star (x:E2) :
    convert (star x)=((convert x).1 + (convert x).2,(convert x).2):=by
  simp [convert,CharTwo.neg_eq]
theorem convert_mul (a b c d:K) :
    convert (pair a b * pair c d)=(a*c + μ*(b*d),a*d+b*c+b*d):=by
  apply Prod.ext
  · simp only [convert,pair,Lvm.Quad.re_mul,μ]
    ring
  · simp only [convert,pair,Lvm.Quad.im_mul]
    field_simp [g_ne]
theorem digit_add (a b:K) (i:Fin 2) :
    digit (a+b) i=digit a i + digit b i:=by
  have h:a+b=join (low a + low b) (high a + high b):=by
    conv => lhs; rw [← join_split a,← join_split b]
    simp only [join,Subfield.coe_add]
    ring
  rw [h]
  simp only [digit,low_join,high_join]
  split <;> rfl
theorem digit_scale (a:H) (b:K) (i:Fin 2) :
    digit (a*b) i=a * digit b i:=by
  have h:(a:K)*b=join (a * low b) (a * high b):=by
    conv => lhs; rw [← join_split b]
    simp only [join,Subfield.coe_mul]
    ring
  rw [h]
  simp only [digit,low_join,high_join]
  split <;> rfl
def embed:H →+* E2:=(algebraMap K E2).comp H.subtype
theorem limb_add (x y:E2) (i:Fin 2):limb (x+y) i=limb x i + limb y i:=by
  unfold limb
  split <;> simp [convert,mul_add]
theorem limb_scale (a:H) (x:E2) (i:Fin 2) :
    limb (embed a*x) i=a * limb x i:=by
  change limb ((⟨a,0⟩:E2)*x) i=_
  unfold limb
  split <;> simp [convert]
  ring
theorem coord_add (x y:E2) (i:Fin 4) :
    coord (x+y) i=coord x i + coord y i:=by
  simp only [coord,Equiv.coe_fn_mk,limb_add,digit_add]
theorem coord_scale (a:H) (x:E2) (i:Fin 4) :
    coord (embed a*x) i=a * coord x i:=by
  simp only [coord,Equiv.coe_fn_mk,limb_scale,digit_scale]
def coordinate (i:Fin 4):E2 →+ H where
  toFun x:=coord x i
  map_zero':=by
    change digit (limb 0 _) _=0
    have hz (j:Fin 2):limb 0 j=0:=by simp [limb,convert]
    rw [hz,digit_zero]
  map_add' x y:=coord_add x y i
theorem decompose {n:ℕ} (x:Fin n→H) :
    x = ∑ i:Fin n,x i • (Pi.single i (1:H):Fin n→H):=by
  funext j
  simp [Pi.single_apply]
theorem extended {n k:ℕ} (r:ProjectedCode.Rows H n k) (x:Fin k→E2) (j:Fin n) :
    ProjectedCode.extendOne r coord x j =
      ∑ t,embed (r j (Pi.single t 1)) * x t:=by
  apply coord.injective
  funext i
  simp only [ProjectedCode.extendOne,Equiv.apply_symm_apply]
  change _=coordinate i _
  rw [map_sum]
  conv => lhs; rw [decompose (fun t => coord (x t) i),map_sum]
  apply sum_congr rfl
  intro t _
  rw [map_smul,smul_eq_mul,mul_comm]
  exact (coord_scale _ _ i).symm
def matrixRow {n k:ℕ} (r:ProjectedCode.Rows H n k) (j:Fin n):(Fin k→E2) →ₗ[E2] E2 where
  toFun x := ∑ t,embed (r j (Pi.single t 1)) * x t
  map_add' x y:=by simp [mul_add,sum_add_distrib]
  map_smul' a x:=by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem matrix_eq {n k m:ℕ} (r:ProjectedCode.Rows H n k) (x:Fin m→Fin k→E2) (j:Fin n) (i:Fin m) :
    ProjectedCode.extend r coord m x j i=matrixRow r j (x i) :=
  extended r (x i) j
end
end Lvm6.ProjectedPack
