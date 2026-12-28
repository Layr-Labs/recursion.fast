-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Compact experiment using substituted columns and the original witness point.
import SharedBlock
namespace Packed674.Shared
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm6.V
open Lvm.Typed Lvm.Loop Finset
open Lvm (FE2 FK)
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

open Packed674.Compact.Matrix Lvm6.PhB
variable (es : List EntT) (g : E2) (rx a : List E2)

theorem weighted_degree (pre post : List E2) :
    PolyLEF 1 fun x => weightedMatrix es g rx a (pre ++ x::post) := by
  refine polyLEF_listSumE 1 _ _ fun e _ =>
    PolyLEF.const_mul (PolyLEF.const_mul (PolyLEF.const_mul ?_ _) _) _
  simpa only [List.append_assoc] using polyLEF_eqAtF (rx ++ pre) post (e.x + 2 ^ xVars * e.y)

theorem weighted_cube (fit : ∀ e ∈ es, e.o < 4 ∧ e.x < 2^xVars ∧ e.y < 2^yVars)
    (hr : rx.length = xVars) {u : ℕ} (hu : u < 2 ^ yVars) :
    weightedMatrix es g rx a (bitsF u yVars) =
      flipWeight a u * wireMES es xVars g rx (bitsF u yVars) := by
  rw [weightedMatrix,wireMES,← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  obtain ⟨_,hx,hy⟩ := fit e he
  rw [row_split rx _ _ _ hr hx,eqAtF_bitsF_lt hu hy]
  split <;> simp_all only [mul_zero]

def wireTerm (z : ℕ → LeanVM.Parameters.K) (y : List E2) :=
  weightedMatrix es g rx a y * mleYE y (embed z)

theorem term_degree (z : ℕ → LeanVM.Parameters.K) (pre post : List E2) :
    PolyLEF 2 fun x => wireTerm es g rx a z (pre ++ x::post) :=
  (weighted_degree es g rx a pre post).mul (polyLEF_mleYE pre post (embed z))

theorem wire_start (cols : Columns) (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars)
    (Q : Program) (ly : Lay) (hly : ly.Ok Q) (hr : rx.length = xVars) (z : ℕ → LeanVM.Parameters.K) :
    eqCubeSumF a yVars (wireTerm (substitute cols (entsE Q ly)) g rx a z) [] =
      wireScale a * wBatchE g (vals3 Q ly (Packed674.Compact.Matrix.restore cols z) rx) := by
  rw [← Packed674.Compact.Matrix.wire_start cols bound Q ly hly z g rx hr,
    tCubeSumF_nil,eqCubeSumF_nil,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [wireTerm, wireGES,weighted_cube _ g rx a (substitute_fit cols bound Q ly hly)
    hr (Finset.mem_range.mp hu), ← mul_assoc, ← mul_assoc,flip_cancel,mul_assoc]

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
theorem wire_prefix {β : Type} (z : β → ℕ → LeanVM.Parameters.K) (ha : a.length = 15) :
    EqFamilyF (fun q => eqCubeSumF a yVars (wireTerm es g rx a (z q))) a 2 :=
  shortFamily a yVars 2 (by rw [ha]; decide) _ (fun q => term_degree es g rx a (z q))

theorem wire_switch (z : ℕ → LeanVM.Parameters.K) (x : List E2) (ha : a.length = 15) (hx : x.length = 15) :
    eqCubeSumF a yVars (wireTerm es g rx a z) x =
    tCubeSumF 6 (fun y => wireTerm es g rx a z (x++y)) [] := by
  rw [eqCubeSumF,tCubeSumF_nil,hx,show yVars - 15 = 6 by decide,
    List.drop_eq_nil_of_le (by omega : a.length ≤ 15)]
  simp [eqAtF]

theorem wire_suffix {β : Type} (z : β → ℕ → LeanVM.Parameters.K) (x : List E2) :
    PlainFamilyF (fun q => tCubeSumF 6 (fun y => wireTerm es g rx a (z q) (x++y))) 2 6 := by
  refine tCubeSumF_plainFamily 6 2 _ fun q pre post => ?_
  simpa only [List.append_assoc] using term_degree es g rx a (z q) (x++pre) post
end
end Packed674.Shared
