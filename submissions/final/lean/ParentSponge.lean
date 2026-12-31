import ParentBinding
import TerminalWiring

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr
open Lvm6 Lvm6.KBB Lvm6.Tower32 Lvm.KSponge Lvm.Wots Lvm.KG
open RecursionFast RecursionFast.Keccak
open Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Placement Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

def children (q : Stack) (i : Nat) := K.lane (Placement.Y q (2499+i/4) (i%4))

def parentLane (q : Stack) (l : Nat) : UInt64 :=
  if l = 0 then (children q 0 <<< 8) ^^^ tagNode.toUInt64
  else if l < 8 then (children q (l-1) >>> 56) ^^^ (children q l <<< 8)
  else if l = 8 then (children q 7 >>> 56) ^^^ 0x100
  else if l = 16 then 0x8000000000000000 else 0

def message (q : Stack) (r l : Nat) : K :=
  if r = 2501 then K.ofLane (parentLane q l) else msg q r l

def parentColumn (q : Stack) (i : Nat) : K :=
  let r := i % 4096
  let l := i / 4096
  if l < 25 then (if cont r then output q l (r-1) else 0) +
    (if l < 17 then message q r l else 0)
  else unpackStack32 q ((l-25)*rows + physical r)

def parentSponge (q : Stack) :=
  RegionValidB 12 (parentColumn q) ∧ OutRel29 12 25 (parentColumn q) (output q)

theorem parent_at (q : Stack) {r : Nat} (hr : r < 4096) (l : Nat) :
    parentColumn q (r+4096*l) =
      if l < 25 then (if cont r then output q l (r-1) else 0) +
        (if l < 17 then message q r l else 0)
      else unpackStack32 q ((l-25)*rows + physical r) := by
  simp only [parentColumn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_left _ _ (by decide : 0 < 4096),Nat.div_eq_of_lt hr,zero_add]

theorem relation {q : Stack} (s : parentSponge q) :
    SpongeRel 12 (parentColumn q) (Placement.Y q) (message q) cont where
  out i hi l hl := by
    unfold Placement.Y
    split
    · have h := s.2 l hl i (by omega)
      unfold output physical at h
      rw [min_eq_left (show i ≤ rows-1 by unfold rows; omega)] at h
      exact h
    · have e : inState 12 (Placement.column q) 0 i = inState 12 (parentColumn q) 0 i := by
        apply Vector.ext
        intro j hj
        simp only [inState,Vector.getElem_ofFn,show (2:Nat)^12 = 4096 by decide,
          column_at q hi,parent_at q hi,input,message,ite_eq_right (show i ≠ 2501 by omega)]
      rw [e]
  link i hi l hl := by
    rw [show 2^12 = (4096 : Nat) by decide,parent_at q hi,ite_eq_left hl]
    by_cases h : cont i = true
    · have lt : i-1 < 2560 := by
        simp only [cont,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
        omega
      simp only [h,Placement.Y,lt,output,physical,min_eq_left (show i-1 ≤ rows-1 by unfold rows; omega),
        ↓reduceIte]
    · simp [h]
  cont0 := rfl

theorem child_digest (q : Stack) (r : Nat) :
    digOfW (fun i => K.lane (Placement.Y q r i)) = stDigest (st q r) := by
  apply Vector.ext
  intro i hi
  rw [digOfW_get _ hi,stDigest_getElem _ hi]
  simp only [st,yState,Vector.getElem_ofFn]
  rfl

theorem parent_input (q : Stack) (i : Nat) (hi : i < rate) :
    msgBytes (message q) 2501 i = parentBytes (stDigest (st q 2499)) (stDigest (st q 2500)) i := by
  have t := two_lanes tagNode (fun j => K.lane (Placement.Y q 2499 j)) (fun j => K.lane (Placement.Y q 2500 j))
    (parentLane q) rfl (by intro k hk he; interval_cases k <;> rfl) rfl
    (by intro k hk he; interval_cases k <;> rfl) rfl
    (by intro l hl he; simp [parentLane,show l ≠ 0 by omega,show ¬ l < 8 by omega,
      show l ≠ 8 by omega,show l ≠ 16 by omega]) rfl
  change laneByte (parentLane q) i = _
  rw [← child_digest,← child_digest]
  unfold parentBytes
  split_ifs with h k m
  · subst i; exact t.1
  ·
    have e := t.2.1 ((i-1)%32) (by omega)
    rw [show 1+(i-1)%32 = i by omega] at e
    exact e
  ·
    have e := t.2.2.1 ((i-33)%32) (by omega)
    rw [show 33+(i-33)%32 = i by omega] at e
    exact e
  · exact t.2.2.2 i (by omega) hi

theorem parent_node {q : Stack} (s : parentSponge q) :
    stDigest (st q 2501) = nodeStmt (stDigest (st q 2499)) (stDigest (st q 2500)) :=
  parent_binding _ _ _ (relation s) (parent_input q)

end Packed674.Shared.PrivateGrid
