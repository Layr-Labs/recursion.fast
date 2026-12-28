-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Restrict this module to the coordinate identities for the compact grid.
import SharedCore
namespace Packed674.Shared
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm6.V
open Lvm.Typed Lvm.Loop Finset
open Lvm (FE2 FK)
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

def flipWeight (a : List E2) (i : ℕ) := eqAtF (a.map (1+·)) i
def wireScale (a : List E2) := (a.map (fun x => x*(1+x))).prod

theorem flip_cancel (a : List E2) (i : ℕ) :
    eqAtF a i * flipWeight a i = wireScale a := by
  induction a generalizing i with
  | nil => simp [flipWeight,eqAtF,wireScale]
  | cons x a ih =>
    specialize ih (i/2)
    simp only [wireScale, List.map_cons, List.prod_cons, flipWeight, eqAtF] at ih ⊢
    rw [← ih]
    split
    · ring
    · simp only [← add_assoc,CharTwo.add_self_eq_zero,zero_add]; ring

def changePoint : List E2 → List E2 → E2 × List E2
  | [], y => (1,y)
  | a::r, s::y =>
    let p := changePoint r y
    ((a+s)*p.1,(s*(1+a)*(a+s)⁻¹)::p.2)
  | _::_, [] => (0,[])

theorem shift_decode (a y : List FE2) :
    let p := Lvm6.VBMulti.Shared.shift a y
    (p.1.toE2,p.2.map FE2.toE2) = changePoint (a.map FE2.toE2) (y.map FE2.toE2) := by
  induction a generalizing y with
  | nil => simp [Lvm6.VBMulti.Shared.shift, changePoint]
  | cons x a ih =>
    cases y with
    | nil => simp [Lvm6.VBMulti.Shared.shift,changePoint]
    | cons s y =>
      simp only [List.map_cons,Lvm6.VBMulti.Shared.shift,changePoint,← ih y,
        toE2_add',toE2_mul',toE2_one',FE2.toE2_inv]

theorem shift_eq (a y : List E2) (i : ℕ) (nz : (changePoint a y).1 ≠ 0) :
    flipWeight a i * eqAtF y i =
      (changePoint a y).1 * eqAtF (changePoint a y).2 i := by
  induction a generalizing y i with
  | nil => simp [flipWeight,changePoint]
  | cons x a ih =>
    cases y with
    | nil => simp [changePoint] at nz
    | cons s y =>
      simp only [changePoint,ne_eq,mul_eq_zero,not_or] at nz
      specialize ih y (i/2) nz.2
      have h : (x+s)*(s*(1+x)*(x+s)⁻¹) = s*(1+x) := by
        rw [mul_comm, mul_assoc,inv_mul_cancel₀ nz.1,mul_one]
      have h' : (x+s)*(1+s*(1+x)*(x+s)⁻¹) = x*(1+s) := by
        rw [mul_add,mul_one,h,mul_add,mul_one,← add_assoc,add_assoc x s s,
          CharTwo.add_self_eq_zero,add_zero]
        ring
      simp only [flipWeight, changePoint, List.map_cons, eqAtF] at ih ⊢
      split
      · linear_combination (s*(1+x))*ih -
          (changePoint a y).1 * eqAtF (changePoint a y).2 (i/2) * h
      · rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
        linear_combination (x*(1+s))*ih -
          (changePoint a y).1 * eqAtF (changePoint a y).2 (i/2) * h'

theorem row_split (rx : List E2) (x y : ℕ) (p : List E2) (hr : rx.length = xVars) (hx : x < 2 ^ xVars) :
    eqAtF (rx ++ p) (x + 2 ^ xVars * y) = eqAtF rx x * eqAtF p y := by
  rw [eqAtF_append,eqAtF_mod rx,hr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hx,zero_add]

open Packed674.Unified.Terminal Packed674.Compact

def weightedMatrix (es : List EntT) (g : E2) (rx a y : List E2) : E2 :=
  (es.map fun e => flipWeight a e.y *
    (g ^ kE e.o * (Lvm6.PhB.cE e * eqAtF (rx ++ y) (e.x + 2 ^ xVars * e.y)))).sum

theorem weighted_eq (es : List EntT) (fit : ∀ e ∈ es, e.x < 2^xVars)
    (g : E2) (rx a y : List E2) (hr : rx.length = xVars) (nz : (changePoint a y).1 ≠ 0) :
    weightedMatrix es g rx a y = (changePoint a y).1 *
      Lvm6.PhB.wireMES es xVars g rx (changePoint a y).2 := by
  rw [weightedMatrix,Lvm6.PhB.wireMES,← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have hx := fit e he
  rw [row_split rx _ _ _ hr hx,row_split rx _ _ _ hr hx]
  linear_combination (g ^ kE e.o * Lvm6.PhB.cE e * eqAtF rx e.x) * shift_eq a y e.y nz

-- The shifted argument reaches only the cached public matrix. The witness
-- evaluation and the halving weights continue to use y.
theorem compact_shift (h : liveOk = true) (g : FE2) (rx a y : List FE2)
    (hr : rx.length = xVars) (nz : (Lvm6.VBMulti.Shared.shift a y).1.toE2 ≠ 0) :
    weightedMatrix (Packed674.Compact.Matrix.substitute columns (entsE program liveLay))
      g.toE2 (rx.map FE2.toE2) (a.map FE2.toE2) (y.map FE2.toE2) =
    (Lvm6.VBMulti.Shared.shift a y).1.toE2 *
      (Packed674.Compact.eval g (rx ++ (Lvm6.VBMulti.Shared.shift a y).2)).toE2 := by
  have fit := Packed674.Compact.Matrix.substitute_fit columns columns_fit program liveLay
    (live_sound h).1
  rw [eval_ok h g rx _, weighted_eq _ (fun e he => (fit e he).2.1) _ _ _ _
    (by simpa using hr) (by rw [← shift_decode]; exact nz), ← shift_decode]

end
end Packed674.Shared
