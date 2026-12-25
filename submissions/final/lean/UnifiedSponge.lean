import SparsePack001
import Lvm6PhBSp

namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr
open Lvm6 Lvm6.KBB Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The extra active GKR rows duplicate a genuine zero-message permutation. -/
def physical (x : Nat) := min x (rows-1)
def cont (x : Nat) : Bool := (1 ≤ x && x < 2052) || (2452 ≤ x && x < 2483)
def output (q : Stack) (l x : Nat) := unpackStack32 q (yAddr (physical x) l)
def input (q : Stack) (x l : Nat) : K :=
  (if cont x then output q l (x-1) else 0) + (if l < 17 then msg q x l else 0)

def column (q : Stack) (i : Nat) : K :=
  let x := i % 4096
  let s := i / 4096
  if s < 25 then input q x s
  else unpackStack32 q ((s-25)*rows + physical x)

def Sponge (q : Stack) : Prop :=
  RegionValidB 12 (column q) ∧ OutRel29 12 25 (column q) (output q)

theorem padded_input (q : Stack) {x : Nat} (hx : 2559 ≤ x) (l : Nat) :
    input q x l = 0 := by
  simp [input, cont, msg, show ¬ x < 2052 by omega, show ¬ x < 2483 by omega,
    show ¬ x < 2501 by omega]

theorem column_at (q : Stack) {x : Nat} (hx : x < 4096) (s : Nat) :
    column q (x + 4096*s) =
    if s < 25 then input q x s else unpackStack32 q ((s-25)*rows + physical x) := by
  simp only [column, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (by decide : 0 < 4096), Nat.div_eq_of_lt hx, zero_add]

theorem top_read (q : Stack) {m x j : Nat} (hm : m < 6) (hx : x < 4096) (hj : j < 1600) :
    topStateOf 12 (column q) (output q) m x j =
    (unpackStack32 q ((25*m+j/64)*rows + physical x)).toBitVec.getLsbD (j%64) := by
  unfold topStateOf
  split_ifs with h
  · rw [sbit, lane_inState 12 _ (m+1) x (by omega)]
    rw [show 2^12 = (4096 : Nat) by decide, column_at q hx, ite_eq_right (by omega)]
    rw [show 25*(m+1)+j/64-25 = 25*m+j/64 by omega]
    rfl
  · have : m = 5 := by omega
    subst m
    unfold output yAddr states
    rfl

theorem sponge_output {q : Stack} (good : Sponge q) {x l : Nat} (hx : x < 2560) (hl : l < 25) :
    unpackStack32 q (yAddr x l) = laneWord (keccakF1600 (inState 12 (column q) 0 x)) l := by
  have h := good.2 l hl x (by omega)
  unfold output physical at h
  rw [min_eq_left (show x ≤ rows-1 by unfold rows; omega)] at h
  exact h

open RecursionFast Lvm.KSponge

def Y (q : Stack) (r l : Nat) : K :=
  if r < 2560 then unpackStack32 q (yAddr r l)
  else laneWord (keccakF1600 (inState 12 (column q) 0 r)) l

theorem spongeRel {q : Stack} (s : Sponge q) :
    Lvm.KG.SpongeRel 12 (column q) (Y q) (msg q) cont where
  out i _ l hl := by
    unfold Y
    split
    · exact sponge_output s ‹_› hl
    · rfl
  link i hi l hl := by
    rw [show 2^12 = (4096 : Nat) by decide, column_at q hi, ite_eq_left hl]
    unfold input
    by_cases h : cont i = true
    · have hlt : i-1 < 2560 := by
        simp only [cont, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        omega
      simp only [h, Y, hlt, output, physical, min_eq_left (show i-1 ≤ rows-1 by unfold rows; omega),
        ↓reduceIte]
    · simp [h]
  cont0 := rfl

def st (q : Stack) := Lvm.KG.yState (Y q)

theorem sig_row {q : Stack} (s : Sponge q) (r : Nat) (hr : r < 449) :
    BlockPerm (xorMsg (if 400 ≤ r ∧ r < 431 then st q (2052+r-1) else zeroSt)
      (Lvm.KG.msgBytes (msg q) (2052+r))) (st q (2052+r)) := by
  have h := Lvm.KG.row_perm 12 _ _ _ _ (spongeRel s) (i := 2052+r) (by omega)
  have hc : cont (2052+r) = true ↔ 400 ≤ r ∧ r < 431 := by
    simp only [cont, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  simpa only [Lvm.KG.prevState, hc, st] using h

end Packed674.Unified.Terminal.Placement
