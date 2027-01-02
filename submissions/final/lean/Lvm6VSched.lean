import RecursionFast.Contract.Relation
namespace Lvm6.V
structure Lev where
  ht : Nat
  lv : Nat
  wd : Nat
  oc : Nat
  t : Nat
deriving Inhabited, DecidableEq, Repr
namespace Lev
def per (l : Lev) : Nat := 128 / l.ht
def draws (l : Lev) : Nat := max 1 ((l.t + l.per - 1) / l.per)
def path (l : Lev) : Nat := l.ht - l.lv
def lb (l : Lev) : Nat := 8 * min l.oc l.wd
def cnts (l : Lev) : List Nat := (List.range l.draws).map fun j => min l.per (l.t - j * l.per)
end Lev
inductive Item
  | E (k : Nat)
  | K (k : Nat)
  | cap (i : Nat)
  | G (g : Nat)
  | D (k : Nat)
  | B
  | pos (i g : Nat)
  | «open» (i : Nat)
deriving Inhabited, DecidableEq, Repr
def rep (m : Nat) (xs : List Item) : List Item := (List.replicate m xs).flatten
def levOf (L : List Lev) (ht w : Nat) : Option Lev := L.find? fun l => l.ht == ht && l.wd == w
def capOfL (L : List Lev) (ht w : Nat) : Nat := ((levOf L ht w).map Lev.lv).getD 0
def occL (L : List Lev) (ht w : Nat) : Nat := ((levOf L ht w).map Lev.oc).getD w
def widthsI : Item → List Nat
  | .E k => (List.replicate k [16]).flatten
  | .K k => (List.replicate k [8]).flatten
  | .G _ => [8]
  | .pos _ _ => [8]
  | _ => []
def widths : List Item → List Nat
  | [] => []
  | it :: r => widthsI it ++ widths r
def rwOf (s : List Item) (n : Nat) : Nat := (widths s).getD n 8
theorem mem_widths {s : List Item} {x : Nat} (h : x ∈ widths s) : x = 8 ∨ x = 16 := by
  induction s with
  | nil => simp [widths] at h
  | cons it r ih =>
    simp only [widths, List.mem_append] at h
    rcases h with h | h
    · cases it <;> simp [widthsI] at h <;> omega
    · exact ih h
theorem rwOf_pos (s : List Item) (n : Nat) : 0 < rwOf s n := by
  unfold rwOf
  rw [List.getD_eq_getElem?_getD]
  cases h : (widths s)[n]? with
  | none => simp
  | some x =>
    have := mem_widths (List.mem_of_getElem? h)
    simp only [Option.getD_some]
    omega
section Counts
variable (L : List Lev)
def queriesI : Item → Nat
  | .E _ => 0
  | .K _ => 0
  | .cap _ => 0
  | .G _ => 1
  | .D k => k
  | .B => 1
  | .pos i _ => (L.getD i default).draws
  | .open i => (L.getD i default).t * (1 + (L.getD i default).path)
def queriesOf (s : List Item) : Nat := (s.map (queriesI L)).sum
end Counts
end Lvm6.V
