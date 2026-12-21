import Lvm6Ride
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace WeightedFamily
open Lvm.E2V

variable {F : Type} [Field F]

def scale (a b t : F) : F := a + (b-a)*t

/-- Homogeneous Lagrange basis at the first of three distinct field points. -/
def basis (a b i j k t : F) : F :=
    ((i-j)*(i-k))⁻¹ * ((b*t - j*scale a b t)*(b*t - k*scale a b t))

def interp (a b c t y₀ y₁ yc : F) : F :=
  basis a b 0 1 c t * y₀ + basis a b 1 0 c t * y₁ + basis a b c 0 1 t * yc

theorem lin_degree (a b j : F) :
    PolyLEF 1 (fun t ↦ b*t - j*scale a b t) :=
  (PolyLEF.affine (-(j*a)) (b-j*(b-a))).congr fun t ↦ by unfold scale; ring

theorem basis_degree (a b i j k : F) : PolyLEF 2 (basis a b i j k) :=
  ((lin_degree a b j).mul (lin_degree a b k)).const_mul _

theorem interp_degree (a b c y₀ y₁ yc : F) :
    PolyLEF 2 fun t ↦ interp a b c t y₀ y₁ yc :=
  ((((basis_degree a b 0 1 c).const_mul y₀).add
    ((basis_degree a b 1 0 c).const_mul y₁)).add
    ((basis_degree a b c 0 1).const_mul yc)).congr fun t ↦ by unfold interp; ring

theorem quadratic_form {f : F → F} (h : PolyLEF 2 f) :
    ∃ c₀ c₁ c₂, ∀ t, f t = c₀ + c₁*t + c₂*t^2 := by
  obtain ⟨p,hp,hf⟩ := h
  refine ⟨p.coeff 0,p.coeff 1,p.coeff 2,fun t ↦ ?_⟩
  have he := congrArg (Polynomial.eval t) (p.as_sum_range_C_mul_X_pow' (n := 3) (by omega))
  rw [hf, he]
  simp [Finset.sum_range_succ]

theorem interp_draw {f : F → F} (hf : PolyLEF 2 f) (a b c t : F)
    (hc : c ≠ 0) (hc1 : c ≠ 1) (hD : scale a b t ≠ 0) :
    interp a b c t (f 0) (f 1) (f c) = (scale a b t)^2 * f (b*t/scale a b t) := by
  obtain ⟨c₀,c₁,c₂,he⟩ := quadratic_form hf
  have h1c : (1:F) - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have hc1' : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  simp only [interp,basis,he]
  field_simp
  ring

theorem interp_zero (a b c v₀ v₁ vc : F) (hc : c ≠ 0) :
    interp a b c 0 v₀ v₁ vc = a^2*v₀ := by
  simp [interp,basis,scale]
  left
  field_simp [hc]

theorem interp_one (a b c v₀ v₁ vc : F) (hc1 : c ≠ 1) :
    interp a b c 1 v₀ v₁ vc = b^2*v₁ := by
  simp [interp,basis,scale]
  left
  field_simp [sub_ne_zero.mpr hc1.symm]

/-- Tensor product of the three homogeneous interpolation bases. -/
def tensor (c : F) : List (F × F) → (List F → F) → List F → F
  | [], f, _ => f []
  | _ :: _, _, [] => 0
  | (a,b) :: ps, f, t :: ts =>
    interp a b c t (tensor c ps (fun u ↦ f (0::u)) ts)
      (tensor c ps (fun u ↦ f (1::u)) ts) (tensor c ps (fun u ↦ f (c::u)) ts)

theorem tensor_degree (c : F) (ps : List (F × F)) (f : List F → F) (pre post : List F) :
    PolyLEF 2 fun x ↦ tensor c ps f (pre ++ x :: post) := by
  induction ps generalizing f pre with
  | nil => exact PolyLEF.const _ _
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    cases pre with
    | nil => exact interp_degree _ _ _ _ _ _
    | cons t ts =>
      exact (((ih (fun u ↦ f (0::u)) ts).const_mul _).add
        ((ih (fun u ↦ f (1::u)) ts).const_mul _)).add
        ((ih (fun u ↦ f (c::u)) ts).const_mul _)

theorem tensor_family {β : Type} (c : F) (ps : List (F × F)) (G : β → List F → F) :
    PlainFamilyF (fun q acc ↦ Lvm.E2T.tCubeSumF ps.length (tensor c ps (G q)) acc) 2 ps.length :=
  Lvm.E2T.tCubeSumF_plainFamily _ _ _ (fun q pre post ↦ tensor_degree c ps (G q) pre post)

/-- Scale and ordinary point corresponding to a sequence of nonsingular homogeneous evaluations. -/
def coordinates [DecidableEq F] : List (F × F) → List F → Option (F × List F)
  | [], [] => some (1,[])
  | (a,b) :: ps, t :: ts =>
    let d := scale a b t
    if d = 0 then none else (coordinates ps ts).map (fun (k,u) ↦ (d^2 * k, (b*t/d)::u))
  | _, _ => none

theorem tensor_eval [DecidableEq F] (c : F) (hc : c ≠ 0) (hc1 : c ≠ 1) (ps : List (F × F))
    (f : List F → F) (hf : ∀ pre post, PolyLEF 2 fun x ↦ f (pre ++ x::post))
    (ts u : List F) (k : F) (h : coordinates ps ts = some (k,u)) :
    tensor c ps f ts = k * f u := by
  induction ps generalizing f ts k u with
  | nil =>
    cases ts <;> simp [coordinates] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [tensor]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    cases ts with
    | nil => simp [coordinates] at h
    | cons t ts =>
      simp only [coordinates] at h
      split at h
      · contradiction
      rename_i hd
      cases hrest : coordinates ps ts with
      | none => simp [hrest] at h
      | some val =>
        obtain ⟨k',u'⟩ := val
        simp [hrest] at h
        obtain ⟨rfl,rfl⟩ := h
        have hchild (i : F) : tensor c ps (fun v ↦ f (i::v)) ts = k' * f (i::u') :=
          ih (fun v ↦ f (i :: v)) (fun pre post ↦ hf (i :: pre) post) ts u' k' hrest
        simp only [tensor,hchild]
        have hr := interp_draw (f := fun x ↦ k' * f (x :: u'))
          ((hf [] u').const_mul k') a b c t hc hc1 hd
        exact hr.trans (mul_assoc _ _ _).symm

end WeightedFamily
