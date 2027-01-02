-- New for v4c R2 (2026-12-16): the row-ordered entry list `entsR` is a permutation of `entsE0`.
import Lvm6TyProg
import LvmE2VPhiTEqC
import Lvm6Inline

/-!
# `entsR` is a permutation of `entsE0` (v4c R2)

The start-up check pushes `Q`'s entries row by row (`entsR`, `Lvm6VPhiRowsQ.rowIs`/`rowE`); the relation before
inlining reads them in `entsX`'s order (`entsE0`). `entsR_perm`: the two lists are permutations of each other
(`w_ents_rows` at the summand `e ↦ {e}` in multisets). The inline plan runs on `entsR` (`entsE`).
-/

set_option autoImplicit false

namespace Lvm6.Ty

open Lvm Lvm.Typed Lvm.Loop

theorem aux_coe_flatMap {α β : Type} (l : List α) (f : α → List β) :
    (l.map fun a ↦ ((f a : List β) : Multiset β)).sum = ((l.flatMap f : List β) : Multiset β) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem aux_coe_single {α : Type} (l : List α) : (l.map fun a ↦ ({a} : Multiset α)).sum = (l : Multiset α) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Multiset.singleton_add]

/-- **The raw rows are a permutation of `entsX`.** -/
theorem rawRows_perm (Q : Program) (lay : Lay) :
    ((rowsOf Q lay).flatMap fun s ↦ (List.range (2 ^ srcL Q lay s)).flatMap fun jf ↦ rawX Q lay s jf).Perm
      (entsX Q lay) := by
  rw [← Multiset.coe_eq_coe]
  have h := Lvm.Typed.KT.w_ents_rows Q lay (fun e ↦ ({e} : Multiset Ent))
  rw [aux_coe_single] at h
  rw [h, ← aux_coe_flatMap]
  congr 1
  refine List.map_congr_left fun s _ ↦ ?_
  rw [← aux_coe_flatMap]
  congr 1
  refine List.map_congr_left fun jf _ ↦ ?_
  exact (aux_coe_single _).symm

/-- **`entsR` is a permutation of `entsE0`.** -/
theorem entsR_perm (Q : Program) (lay : Lay) : (entsR Q lay).Perm (entsE0 Q lay) := by
  have e1 : entsR Q lay = ((rowsOf Q lay).flatMap fun s ↦ (List.range (2 ^ srcL Q lay s)).flatMap fun jf ↦
      rawX Q lay s jf).flatMap fun e ↦ (splitEnt e).filter fun e ↦ decide (e.o < 4) := by
    simp only [entsR, List.flatMap_assoc, List.filter_flatMap]
  have e2 : entsE0 Q lay = (entsX Q lay).flatMap fun e ↦ (splitEnt e).filter fun e ↦ decide (e.o < 4) := by
    simp only [entsE0, entsT, List.filter_flatMap]
  rw [e1, e2]
  exact (rawRows_perm Q lay).flatMap_right _

theorem mem_entsR {Q : Program} {lay : Lay} {e : EntT} (h : e ∈ entsR Q lay) : e ∈ entsE0 Q lay :=
  (entsR_perm Q lay).subset h


/-! ## The deployed relation ignores the committed values at the inlined words (v4c R2 round 1, A-R2)

`TGoodE Ti L pw p = WiringRelE Ti.Q Ti.lay (Ti.zOf …)` and `zX = extE … (Ti.zOf …)`: both depend on the committed
words only off the words the inline plan defines (`inlW`). So the prover may commit any value (e.g. zero) at an
inlined word, and the statement side (`memTi`, the rows, the segments, `readd`) does not change. -/

/-- **The words the layout's inline plan defines** (`Inl.defW` on `entsR`; none without an accepted set). -/
def inlW (Q : Program) (lay : Lay) : ℕ → Bool := Inl.defW (entsR Q lay) (ysrcL lay.yregs) lay.inl

/-- **Every item's word is an inlined word** once the plan accepts the layout's set (round 2, B-N1). -/
theorem inlW_item {Q : Program} {lay : Lay} {Da : Array (Option Inl.LinF)} {Sa : Array Bool}
    (h : Inl.plan (entsR Q lay) (ysrcL lay.yregs) lay.inl = some (Da, Sa)) {it : Inl.InlIt} (hit : it ∈ lay.inl) :
    inlW Q lay it.2.1 = true :=
  Inl.plan_item_defW h hit

/-- **`entsE` has no entry on an inlined word.** -/
theorem entsE_undef {Q : Program} {lay : Lay} {e : EntT} (he : e ∈ entsE Q lay) : inlW Q lay e.y = false :=
  Inl.inlineEnts_undef he

/-- **The relation the certificate checks (`WiringRelE`, hence `TGoodE`) ignores the inlined words.** -/
theorem wiringRelE_congr_inl {Q : Program} {lay : Lay} {z z' : ℕ → FK}
    (h : ∀ y, inlW Q lay y = false → z y = z' y) : WiringRelE Q lay z ↔ WiringRelE Q lay z' := by
  have hx : ∀ x, relE Q lay z x = relE Q lay z' x := fun x ↦ Inl.relL_inline_congr h x
  exact forall_congr' fun x ↦ by rw [hx x]

/-- **The extended words (`zX`, hence `memTi`) ignore the inlined words.** -/
theorem extE_congr_inl {Q : Program} {lay : Lay} {z z' : ℕ → FK}
    (h : ∀ y, inlW Q lay y = false → z y = z' y) : extE Q lay z = extE Q lay z' :=
  Inl.extendE_congr h

end Lvm6.Ty
