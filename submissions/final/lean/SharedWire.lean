import SharedSpec
import SharedTerminal

/-! The two wire phases use the actual terminal matrix. -/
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

variable (Q : Program) (ly : Lay) (g : E2) (rx a : List E2)

def sharp (y : List E2) : E2 :=
  ((entsE Q ly).map fun e => flipWeight a e.y *
    (g ^ kE e.o * (FE2.toE2 e.c * eqAtF (rx ++ y) (e.x + 2 ^ xVars * e.y)))).sum

theorem sharp_degree (pre post : List E2) :
    PolyLEF 1 fun x => sharp Q ly g rx a (pre ++ x::post) := by
  refine polyLEF_listSumE 1 _ _ fun e _ =>
    PolyLEF.const_mul (PolyLEF.const_mul (PolyLEF.const_mul ?_ _) _) _
  simpa only [List.append_assoc] using polyLEF_eqAtF (rx ++ pre) post (e.x + 2 ^ xVars * e.y)

theorem row_split (x y : ℕ) (p : List E2) (hr : rx.length = xVars) (hx : x < 2 ^ xVars) :
    eqAtF (rx ++ p) (x + 2 ^ xVars * y) = eqAtF rx x * eqAtF p y := by
  rw [eqAtF_append,eqAtF_mod rx,hr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hx,zero_add]

theorem sharp_point (hly : ly.Ok Q) (hr : rx.length = xVars) (y : List E2)
    (nz : (changePoint a y).1 ≠ 0) :
    sharp Q ly g rx a y = (changePoint a y).1 * wireME Q ly g rx (changePoint a y).2 := by
  rw [sharp,wireME,← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have hx := (entsE_fit Q ly hly e he).2.1
  rw [row_split rx _ _ _ hr hx,row_split rx _ _ _ hr hx]
  linear_combination (g ^ kE e.o * FE2.toE2 e.c * eqAtF rx e.x) * shift_eq a y e.y nz

theorem sharp_cube (hly : ly.Ok Q) (hr : rx.length = xVars) {u : ℕ} (hu : u < 2 ^ yVars) :
    sharp Q ly g rx a (bitsF u yVars) =
      flipWeight a u * wireME Q ly g rx (bitsF u yVars) := by
  rw [sharp,wireME,← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  obtain ⟨_,hx,hy⟩ := entsE_fit Q ly hly e he
  rw [row_split rx _ _ _ hr hx,eqAtF_bitsF_lt hu hy]
  split <;> simp_all only [mul_zero]

def wireTerm (z : ℕ → FK) (y : List E2) :=
  sharp Q ly g rx a y * mleYE y (zwE z)

theorem term_degree (z : ℕ → FK) (pre post : List E2) :
    PolyLEF 2 fun x => wireTerm Q ly g rx a z (pre ++ x::post) :=
  (sharp_degree Q ly g rx a pre post).mul (polyLEF_mleYE pre post (zwE z))

theorem wire_start (hly : ly.Ok Q) (hr : rx.length = xVars) (z : ℕ → FK) :
    eqCubeSumF a yVars (wireTerm Q ly g rx a z) [] =
      wireScale a * wBatchE g (vals3 Q ly z rx) := by
  rw [← wire_nil_genE Q ly hly z g hr yVars rfl, tCubeSumF_nil,eqCubeSumF_nil,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [wireTerm, wireGE,sharp_cube Q ly g rx a hly hr (Finset.mem_range.mp hu),
      ← mul_assoc, ← mul_assoc,flip_cancel,mul_assoc]

/-- The extension of eqCubeSumF_eqFamily from Lvm6KPack to a shorter prefix. -/
theorem shortFamily {F : Type} [Field F] {β : Type} (r : List F) (n d : ℕ) (hr : r.length ≤ n) (G : β → List F → F)
    (hG : ∀ q pre post, PolyLEF d fun x ↦ G q (pre ++ x :: post)) :
    EqFamilyF (fun q acc ↦ eqCubeSumF r n (G q) acc) r d := by
  intro q acc hacc
  have hm : n - acc.length = (n - (acc.length + 1)) + 1 := by (clear * - n F acc r hr hacc; omega)
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · refine PolyLEF.congr (f := fun x ↦ ∑ u ∈ range (2 ^ (n - (acc.length + 1))),
      eqAtF (r.drop (acc.length + 1)) u * G q (acc ++ x :: bitsF u (n - (acc.length + 1)))) ?_ fun x ↦ ?_
    · exact PolyLEF.sum _ fun u _ ↦ PolyLEF.const_mul (hG q acc _) _
    · simp only [eqCubeSumF, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
  · simp only [eqCubeSumF, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, hdrop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [eqAtF_succ, eqAtF_succ, bitsF_two_mul, bitsF_two_mul_add_one]
    have h1 : 2 * u % 2 = 0 := by (clear * - u F r n acc; omega)
    have h2 : (2 * u + 1) % 2 = 1 := by (clear * - u F r n acc h1; omega)
    have h3 : 2 * u / 2 = u := by (clear * - u F r n acc h1; omega)
    have h4 : (2 * u + 1) / 2 = u := by (clear * - u F r n acc h1 h2; omega)
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false, List.append_assoc,
      List.singleton_append]
    ring
theorem wire_prefix {β : Type} (z : β → ℕ → FK) (ha : a.length = 15) :
    EqFamilyF (fun q => eqCubeSumF a yVars (wireTerm Q ly g rx a (z q))) a 2 :=
  shortFamily a yVars 2 (by rw [ha]; decide) _ (fun q => term_degree Q ly g rx a (z q))

theorem wire_switch (z : ℕ → FK) (x : List E2) (ha : a.length = 15) (hx : x.length = 15) :
    eqCubeSumF a yVars (wireTerm Q ly g rx a z) x =
    tCubeSumF 6 (fun y => wireTerm Q ly g rx a z (x++y)) [] := by
  rw [eqCubeSumF,tCubeSumF_nil,hx,show yVars - 15 = 6 by decide,
    List.drop_eq_nil_of_le (by omega : a.length ≤ 15)]
  simp [eqAtF]

theorem wire_suffix {β : Type} (z : β → ℕ → FK) (x : List E2) :
    PlainFamilyF (fun q => tCubeSumF 6 (fun y => wireTerm Q ly g rx a (z q) (x++y))) 2 6 := by
  refine tCubeSumF_plainFamily 6 2 _ fun q pre post => ?_
  simpa only [List.append_assoc] using term_degree Q ly g rx a (z q) (x++pre) post
end
end Packed674.Shared
