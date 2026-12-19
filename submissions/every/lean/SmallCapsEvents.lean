import SmallCapsWordMap
import Lvm6QCStmt

set_option autoImplicit false

namespace Multiproof.SmallCaps

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.E2V Lvm.Q2 Lvm6.QK
open LeanVM.Protocol.Compile

def fixedEvent : LEv → Bool
  | .e a => decide (physicalWord a = a ∧ physicalWord (a+1) = a+1)
  | .k a => decide (physicalWord a = a)
  | .d a _ => decide (physicalWord a = a ∧ physicalWord (a+1) = a+1 ∧ physicalWord (a+2) = a+2)

theorem event_unchanged (M : Mem) (slot : LEv) (event : Ev) (fixed : fixedEvent slot = true) :
    EvM (logicalMem M) slot event ↔ EvM M slot event := by
  cases slot <;> cases event <;>
    simp only [fixedEvent, decide_eq_true_eq] at fixed <;>
    simp [EvM, ev2, ld2, C2.val, Cell.val, kc, Mem.rd, logicalMem, lk, fixed,
      and_assoc] at *

theorem eventMatch_original {M : Mem} {slots : List LEv} {events : List Ev}
    (fixed : slots.all fixedEvent = true) (matched : EvMatch (logicalMem M) slots events) :
    EvMatch M slots events := by
  induction matched with
  | nil => exact .nil
  | cons h _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at fixed
    exact .cons ((event_unchanged _ _ _ fixed.1).mp h) (ih fixed.2)

theorem powLay_original {M : Mem} {slots : List LEv}
    (fixed : slots.all fixedEvent = true) (work : PowLay (logicalMem M) slots) :
    PowLay M slots := by
  intro a g mem
  have eq : physicalWord (a+2) = a+2 :=
    (of_decide_eq_true (List.all_eq_true.mp fixed _ mem)).2.2
  simpa only [lk, logicalMem, eq] using work a g mem

open Lvm6
open Lvm6.QC

def oldOpenRow (lev : Lvm6.Level) (wd b row : Nat) : List (Option Nat) :=
  List.replicate (wd-lev.leafB/8) none ++
    (List.range (lev.leafB/8)).map fun j => some (b+row*openStride lev+j)

def oldOpenRows (lev : Lvm6.Level) (wd b count : Nat) : List (List (Option Nat)) :=
  (List.range count).map (oldOpenRow lev wd b)

theorem openedRows_original (M : Mem) {o : Lvm6.Q.Open6Q} (ho : o ∈ Lvm6.Plan2.opensTab2)
    (lev : Lvm6.Level) (wd : Nat) (leaf : lev.leafB = o.row) (depth : lev.ht-lev.lv = o.path) :
    rowsOf (logicalMem M) (oldOpenRows lev wd (groupBase o+1) o.t) =
      rowsOf M (openRows lev wd (groupBase o+1) o.t) := by
  unfold oldOpenRows openRows rowsOf
  simp only [List.map_map]
  apply List.map_congr_left
  intro row rowMem
  have hr := List.mem_range.mp rowMem
  unfold oldOpenRow openRow
  simp only [Function.comp_apply, List.map_append, List.map_map]
  have equal (w : Option Nat) (mem : w ∈ List.replicate (wd-lev.leafB/8) none) :
      Lvm6.QC.lw (logicalMem M) w = Lvm6.QC.lw M w := by
    rw [(List.eq_of_mem_replicate mem)]
    rfl
  rw [List.map_congr_left equal]
  congr 1
  apply List.map_congr_left
  intro j jm
  have hj : j < o.row/8 := by simpa only [leaf, List.mem_range] using jm
  have idx := groupWord_leaf ho hr (show 1+j < 5+o.row/8 by omega)
  simp only [Function.comp_apply, Lvm6.QC.lw, lk, logicalMem]
  have eq : groupBase o+1+row*openStride lev+j = rawStart (groupBase o) o row 0+(1+j) := by
    simp [rawStart, rowStride, openStride, leaf, depth, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [eq, idx]
  simp [Multiproof.Plan.entryStart, Geometry.layerWord, leaf, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def layerSlot : OEv → OEv
  | .o rows => .o (rows.map fun row => row.map (Option.map physicalWord))
  | slot => slot

def fixedOpening : OEv → Bool
  | .b slot => fixedEvent slot
  | _ => true

theorem mappedRows (M : Mem) (rows : List (List (Option Nat))) :
    rowsOf (logicalMem M) rows = rowsOf M (rows.map fun row => row.map (Option.map physicalWord)) := by
  simp only [rowsOf, List.map_map]
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_apply, List.map_map]
  apply List.map_congr_left
  intro word _
  cases word <;> rfl

theorem openingEvent_original (M : Mem) (slot : OEv) (event : Ev)
    (fixed : fixedOpening slot = true) :
    OEvM (logicalMem M) slot event ↔ OEvM M (layerSlot slot) event := by
  cases slot with
  | b phase => exact event_unchanged M phase event fixed
  | c ht wd => cases event <;> rfl
  | o rows =>
    cases event <;> simp only [OEvM, layerSlot, mappedRows]

theorem openingEvents_original {M : Mem} {slots : List OEv} {events : List Ev}
    (fixed : slots.all fixedOpening = true) (matched : OEvMatch (logicalMem M) slots events) :
    OEvMatch M (slots.map layerSlot) events := by
  induction matched with
  | nil => exact .nil
  | cons h _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at fixed
    exact .cons ((openingEvent_original _ _ _ fixed.1).mp h) (ih fixed.2)

theorem openingPow_original {M : Mem} {slots : List OEv}
    (fixed : slots.all fixedOpening = true) (work : PowLayO (logicalMem M) slots) :
    PowLayO M (slots.map layerSlot) := by
  intro a g mem
  obtain ⟨slot, hs, he⟩ := List.mem_map.mp mem
  cases slot with
  | c _ _ => cases he
  | o _ => cases he
  | b s =>
    simp only [layerSlot, OEv.b.injEq] at he
    subst s
    have check : fixedEvent (.d a g) = true := List.all_eq_true.mp fixed _ hs
    have eq : physicalWord (a+2) = a+2 := (of_decide_eq_true check).2.2
    simpa only [lk, logicalMem, eq] using work a g hs

def fixedCell (c : Cell) : Bool :=
  match c.ty with
  | .K => decide (physicalWord c.n = c.n)
  | .E => true

theorem cellView_original (M : Mem) (c : Cell) (fixed : fixedCell c = true) :
    c.val (logicalMem M) = c.val M := by
  obtain ⟨ty, n⟩ := c
  cases ty <;> simp [fixedCell, Cell.val, Mem.rd, logicalMem] at fixed ⊢
  exact congrArg (fun j => FE.ofK (M.k j)) fixed

def fixedC2 (x : C2) : Bool := fixedCell x.re && fixedCell x.im

theorem eval2_original (M : Mem) (x : C2) (fixed : fixedC2 x = true) :
    ev2 (logicalMem M) x = ev2 M x := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp fixed
  simp only [ev2, C2.val, cellView_original M x.re a, cellView_original M x.im b]

theorem eval2Map_original (M : Mem) (xs : List C2) (okay : xs.all fixedC2 = true) :
    xs.map (ev2 (logicalMem M)) = xs.map (ev2 M) := by
  apply List.map_congr_left
  intro x hm
  exact eval2_original M x (List.all_eq_true.mp okay _ hm)

theorem wordBeforeOpenings {j : Nat} (small : j < 14545) : physicalWord j = j := by
  unfold physicalWord
  split_ifs with h0 h1 h2
  · simp [groupContains, groupBase, rowStride, o0] at h0
    omega
  · simp [groupContains, groupBase, rowStride, o1] at h1
    omega
  · simp [groupContains, groupBase, rowStride, o2] at h2
    omega
  · rfl

end Multiproof.SmallCaps
