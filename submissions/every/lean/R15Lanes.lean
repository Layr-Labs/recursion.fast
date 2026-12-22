-- R15 H19 port of ArthurOstapenko #229 Lvm6WhirLanes, its leanVM and recursion.fast predecessors.
import R15Schedule
import Lvm6WhirLanes
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

namespace Lvm6.Whir.H19
open Lvm6.Node.R14
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir Finset

noncomputable def laneVal (z : Bool) (row : List K) (s : ℕ) : E2 :=
  if z then algebraMap K E2 (row.getD (127 - s) 0) else ⟨row.getD (2 * s) 0, row.getD (2 * s + 1) 0⟩


noncomputable def laneRow (z : Bool) (row : List K) (s : ℕ) : E2 :=
  if z then algebraMap K E2 (row.reverse.getD s 0) else ⟨row.getD (2 * s) 0, row.getD (2 * s + 1) 0⟩

theorem laneRow_eq (r : List K) (h : r.length = 128) {s : ℕ} (hs : s < 128) :
    laneRow true r s = laneVal true r s := by
  have hr : s < r.reverse.length := by simp [h, hs]
  have hu : 127 - s < r.length := by omega
  simp only [laneRow, laneVal, ite_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr,
    List.getElem?_eq_getElem hu, Option.getD_some, List.getElem_reverse]
  congr 2
  omega

noncomputable def wordE (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) : Wd E2 (2 ^ h) m :=
  fun u p ↦ match cs[i]? with
    | some c => laneRow z (c.2.2 ((p : ℕ) % 2 ^ c.1)) (bitsToNat u)
    | none => 0

theorem wordE_append (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) (c : ℕ × ℕ × Word)
    (hl : cs.length = i + 1) : wordE z i m h (cs ++ [c]) = wordE z i m h cs := by
  funext u p
  simp only [wordE, List.getElem?_append_left (by omega : i < cs.length)]


noncomputable def valsE (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneRow z (rowAt rows k) (bitsToNat v)) lane0 - (highF κ ℓ hi).eval (domE h hh (ps k))

noncomputable def fvE (z : Bool) (h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneRow z (rowAt rows k) (bitsToNat v)) lane0

theorem hread_valsE (z : Bool) (i h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows) (hi : List E2) :
    valsE z h ℓ κ hh rs hi ps rows = fun k ↦
      foldsQ (domE h hh) ℓ rs (wordE z i (0 + ℓ) h (commits h₀)) lane0 (ps k) -
        (highF κ ℓ hi).eval (domE h hh (ps k)) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := rowAt_of_answer hans k
  rw [valsE, foldsQ_eq_foldRowE, hrow]
  congr 2
  funext v
  simp only [wordE, hc]

theorem hread_fvE (z : Bool) (i h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows) :
    fvE z h ℓ hh rs ps rows = fun k ↦
      foldsQ (domE h hh) ℓ rs (wordE z i (0 + ℓ) h (commits h₀)) lane0 (ps k) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := rowAt_of_answer hans k
  rw [fvE, foldsQ_eq_foldRowE, hrow]
  congr 1
  funext v
  simp only [wordE, hc]


theorem occupied (r : List K) (s : ℕ) (hs : s < 28) :
    laneVal true (List.replicate 100 0 ++ r) s = algebraMap K E2 (r.getD (27 - s) 0) := by
  simp only [laneVal, ite_true, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp; omega : (List.replicate 100 (0 : K)).length ≤ 127-s),
    List.length_replicate, show 127-s-100 = 27-s by omega]

theorem padding (r : List K) (s : ℕ) (hs : 28 ≤ s) :
    laneVal true (List.replicate 100 0 ++ r) s = 0 := by
  have h : 127-s < 100 := by omega
  simp only [laneVal, ite_true, List.getD_eq_getElem?_getD, List.getElem?_append_left
    (show 127-s < (List.replicate 100 (0 : K)).length by simpa), List.getElem?_replicate, h, ite_true, Option.getD_some, map_zero]

end Lvm6.Whir.H19

#print axioms Lvm6.Whir.H19.occupied
#print axioms Lvm6.Whir.H19.padding
#print axioms Lvm6.Whir.H19.hread_valsE
#print axioms Lvm6.Whir.H19.hread_fvE
