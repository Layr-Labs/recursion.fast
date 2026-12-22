/-
  Standalone resource and projection lemmas for the R13 T24 28-column proposal.
  The word type and zero value are arbitrary.
  No connection to the recursive verifier is assumed here.
-/
import Init

set_option autoImplicit false

namespace R13.Packing

structure Tile where
  src : Nat
  dst : Nat
  logWidth : Nat

def width (t : Tile) : Nat := 2 ^ t.logWidth

/-- The canonical sig = 2048, X = 17408 instance of t24/split28.rs. -/
def tiles : List Tile :=
  [⟨0,0,20⟩, ⟨1048576,1048576,17⟩, ⟨1310720,1310720,17⟩,
   ⟨1572864,1572864,17⟩, ⟨1835008,1835008,17⟩, ⟨2097152,2097152,20⟩,
   ⟨3145728,3145728,19⟩, ⟨3670016,1179648,17⟩, ⟨3932160,1441792,17⟩,
   ⟨4063232,1703936,17⟩, ⟨4194304,1974272,13⟩, ⟨3801088,1966080,11⟩,
   ⟨4456448,1982464,14⟩, ⟨4472832,1998848,10⟩]

abbrev sep (a : Tile → Nat) (t u : Tile) : Prop :=
  a t + width t ≤ a u ∨ a u + width u ≤ a t

theorem src_disjoint : tiles.Pairwise (sep Tile.src) := by decide
theorem dst_disjoint : tiles.Pairwise (sep Tile.dst) := by decide

theorem alignment : ∀ t ∈ tiles, t.src % width t = 0 ∧ t.dst % width t = 0 ∧
    t.src + width t ≤ 2^24 ∧ t.dst + width t ≤ 28 * 2^17 := by decide

theorem occupancy : (tiles.map width).sum + 103424 = 28 * 2^17 := by decide

def pick (a b : Tile → Nat) : List Tile → Nat → Option Nat
  | [], _ => none
  | t :: ts, i =>
    if a t ≤ i ∧ i < a t + width t then some (b t + (i - a t))
    else pick a b ts i

theorem pick_iff (a b : Tile → Nat) (l : List Tile) (i j : Nat)
    (h : l.Pairwise (sep a)) :
    pick a b l i = some j ↔ ∃ t ∈ l, ∃ k < width t, i = a t + k ∧ j = b t + k := by
  induction l with
  | nil => simp [pick]
  | cons t ts ih =>
    rw [List.pairwise_cons] at h
    rw [pick]
    split
    · constructor
      · intro he
        have hj := Option.some.inj he
        exact ⟨t, List.mem_cons_self, i - a t, by omega, by omega, hj.symm⟩
      · rintro ⟨u, hu, k, hk, hi, hj⟩
        rcases List.mem_cons.mp hu with hEq | hm
        · subst u
          congr 1
          omega
        · have hn := h.1 u hm
          unfold sep at hn
          omega
    · rw [ih h.2]
      constructor
      · rintro ⟨u, hu, k, hk, hi, hj⟩
        exact ⟨u, List.mem_cons_of_mem _ hu, k, hk, hi, hj⟩
      · rintro ⟨u, hu, k, hk, hi, hj⟩
        rcases List.mem_cons.mp hu with hEq | hm
        · subst u
          omega
        · exact ⟨u, hm, k, hk, hi, hj⟩

def forward := pick Tile.src Tile.dst tiles
def backward := pick Tile.dst Tile.src tiles

theorem inverse (i j : Nat) : forward i = some j ↔ backward j = some i := by
  rw [forward, backward, pick_iff _ _ _ _ _ src_disjoint, pick_iff _ _ _ _ _ dst_disjoint]
  simp only [and_comm]

theorem range_forward (i j : Nat) (h : forward i = some j) : i < 2^24 ∧ j < 28 * 2^17 := by
  obtain ⟨t, ht, k, hk, hi, hj⟩ := (pick_iff _ _ _ _ _ src_disjoint).mp h
  have hcap := (alignment t ht).2.2
  omega

theorem injective_on_source (i j k : Nat) (h : forward i = some k)
    (h' : forward j = some k) : i = j :=
  Option.some.inj (((inverse i k).mp h).symm.trans ((inverse j k).mp h'))

variable {W : Type}

def project (z : W) (f : Nat → Option Nat) (w : Nat → W) (i : Nat) : W :=
  match f i with
  | none => z
  | some j => w j

theorem logical_roundtrip (z : W) (q : Nat → W) (i : Nat) :
    project z forward (project z backward q) i =
    if forward i = none then z else q i := by
  cases h : forward i with
  | none => simp [project, h]
  | some j => simp [project, h, (inverse i j).mp h]

theorem physical_roundtrip (z : W) (p : Nat → W) (j : Nat) :
    project z backward (project z forward p) j =
    if backward j = none then z else p j := by
  cases h : backward j with
  | none => simp [project, h]
  | some i => simp [project, h, (inverse i j).mpr h]

theorem reconstruct_iff (z : W) (q : Nat → W) :
    project z forward (project z backward q) = q ↔ ∀ i, forward i = none → q i = z := by
  constructor
  · intro h i hi
    have he := congrFun h i
    rw [logical_roundtrip, ite_eq_left hi] at he
    exact he.symm
  · intro h
    funext i
    rw [logical_roundtrip]
    split
    · exact (h _ ‹_›).symm
    · rfl


/-- For example, taking one bit plane or embedding a word into an extension field. -/
theorem map_project {E : Type} (g : W → E) (z : W) (f : Nat → Option Nat) (w : Nat → W)
    (i : Nat) : g (project z f w i) = project (g z) f (g ∘ w) i := by
  cases h : f i <;> simp [project, h]

/-- Independent piecewise form with 2^18-word slots, as in split28.rs::image. -/
def slotMap (i : Nat) : Option Nat :=
  let s := i / 262144
  let j := i % 262144
  if s ≤ 3 ∨ (8 ≤ s ∧ s ≤ 13) then some i
  else if 4 ≤ s ∧ s ≤ 7 ∧ j < 131072 then some i
  else if s = 14 ∧ j < 131072 then some (9 * 131072 + j)
  else if s = 14 ∧ 131072 ≤ j ∧ j < 131072 + 2048 then some (15 * 131072 + j - 131072)
  else if s = 15 ∧ j < 131072 then some (11 * 131072 + j)
  else if s = 15 then some (13 * 131072 + j - 131072)
  else if s = 16 ∧ j < 8192 then some (15 * 131072 + 8192 + j)
  else if s = 17 ∧ j < 17408 then some (15 * 131072 + 16384 + j)
  else none

private theorem branch (c : Prop) [Decidable c] (u v t : Option Nat)
    (hc : c → u = t) (hn : ¬c → v = t) : (if c then u else v) = t := by
  split
  · apply hc; assumption
  · apply hn; assumption

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem matches_slot_map (i : Nat) : forward i = slotMap i := by
  simp only [forward, tiles, pick, width, slotMap, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul]
  repeat' (apply branch <;> intro)
  all_goals symm
  all_goals repeat' (apply branch <;> intro)
  all_goals simp only [Option.some.injEq, reduceCtorEq]
  all_goals omega

end R13.Packing

#print axioms R13.Packing.alignment
#print axioms R13.Packing.occupancy
#print axioms R13.Packing.inverse
#print axioms R13.Packing.range_forward
#print axioms R13.Packing.injective_on_source
#print axioms R13.Packing.logical_roundtrip
#print axioms R13.Packing.physical_roundtrip
#print axioms R13.Packing.reconstruct_iff
#print axioms R13.Packing.map_project
#print axioms R13.Packing.matches_slot_map
