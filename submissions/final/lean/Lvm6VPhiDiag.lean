import Lvm6VPhiPair

set_option autoImplicit false

namespace Lvm6.V

open Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- An aligned diagonal in the coefficient matrix. The stored indices
give the suffixes of its row and column blocks. -/
structure DiagGroup where
  log : Nat
  positions : Array (Nat × Nat)

def diagEntries (k : Nat) (x y : Nat) : List Q4 :=
  (List.range (2 ^ k)).flatMap fun j =>
    [⟨1, 0, j + 2 ^ k * x, j + 2 ^ k * y⟩,
     ⟨1, 1, j + 2 ^ k * x, j + 2 ^ k * y⟩,
     ⟨1, 2, j + 2 ^ k * x, j + 2 ^ k * y⟩]

def DiagGroup.ents (g : DiagGroup) : List Q4 :=
  g.positions.toList.flatMap fun xy => diagEntries g.log xy.1 xy.2

private theorem diagEntries_eval (k x y : Nat) (m b : List FE2) (fa : Nat → FE2)
    (hm : k ≤ m.length) (hb : k ≤ b.length) :
    ((diagEntries k x y).map (qv fa (eqAtF m) (eqAtF b))).sum =
      (fa 0 + fa 1 + fa 2) * (wPreH (hzip (m.take k) (b.take k)) (2 ^ k)).1 *
        (eqAtF (m.drop k) x * eqAtF (b.drop k) y) := by
  have mt : (m.take k).length = k := by simp [Nat.min_eq_left hm]
  have bt : (b.take k).length = k := by simp [Nat.min_eq_left hb]
  have h := congrArg Prod.fst (wPre_eq (m.take k) (b.take k) (2 ^ k) (mt.trans bt.symm) (by rw [mt]))
  rw [wPreH_eq, h]
  unfold diagEntries
  rw [sum_map_flatMap]
  simp only [List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj' : j < 2 ^ k := List.mem_range.mp hj
  simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, qv, one_mul, add_zero]
  rw [eq_split m k j x hm hj', eq_split b k j y hb hj']
  ring

@[specialize] def DiagGroup.val (g : DiagGroup) (fa : Nat → FE2) (m b : List FE2)
    (mh bh : Array FE2) : FE2 :=
  let k := g.log
  let ms := segTab (sfSeg m) [k]
  let bs := segTab (sfSeg b) [k]
  let mx := kpair (m.drop 11) mh
  let bx := kpair (b.drop 11) bh
  let a := m2B (fa 0 + fa 1 + fa 2) (wPreH (hzip (m.take k) (b.take k)) (2 ^ k)).1
  let v := sumArrU g.positions fun xy =>
    m2U (sufT m ms mx k xy.1) (sufT b bs bx k xy.2)
  m2B a v

theorem DiagGroup.val_eq (g : DiagGroup) (fa : Nat → FE2) (m b : List FE2)
    (hm : 11 ≤ m.length) (hb : 11 ≤ b.length) (hgm : g.log ≤ m.length) (hgb : g.log ≤ b.length) :
    g.val fa m b (kerF (m.drop 11)) (kerF (b.drop 11)) =
      (g.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  unfold DiagGroup.val DiagGroup.ents
  rw [sum_map_flatMap]
  simp only [m2B_eq, Lvm.Typed.KT.m2_eq, sumArrU_eq, fin_m2U_eq, sufT_eq _ _ _ hm rfl, sufT_eq _ _ _ hb rfl]
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro xy _
  exact (diagEntries_eval _ _ _ _ _ _ hgm hgb).symm

end Lvm6.V
