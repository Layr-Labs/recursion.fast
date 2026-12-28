import SparsePages

namespace Packed674.Columns14
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

/-- A tile contains 256 coefficients, each made of four 32-bit limbs.
A block copies 2^bits tiles and replaces only the high address bits. -/
structure Block where
  bits : Nat
  src : Nat
  dst : Nat
deriving DecidableEq, Repr

def blocks : List Block := [
  ⟨9, 0, 0⟩,
  ⟨8, 3, 2⟩,
  ⟨7, 4, 8⟩,
  ⟨7, 8, 10⟩,
  ⟨6, 10, 18⟩,
  ⟨6, 18, 22⟩,
  ⟨6, 29, 24⟩,
  ⟨5, 22, 50⟩,
  ⟨5, 38, 51⟩,
  ⟨4, 46, 104⟩,
  ⟨4, 124, 105⟩,
  ⟨4, 127, 106⟩,
  ⟨3, 156, 214⟩,
  ⟨3, 240, 215⟩,
  ⟨1, 1000, 384⟩,
  ⟨1, 1001, 416⟩,
  ⟨1, 1002, 448⟩,
  ⟨1, 1003, 480⟩]

def hits (j : Nat) := blocks.filter fun b => j / 2^b.bits == b.dst

def back (j : Nat) := (hits j).head?.map fun b =>
  j % 2^b.bits + 2^b.bits * b.src

def forward (j : Nat) :=
  (blocks.find? fun b => j / 2^b.bits == b.src).map fun b =>
    j % 2^b.bits + 2^b.bits * b.dst

/-- Low to high tile bits are lane[0], row[8:13], lane[1:3],
row[13:15], lane[3]. The 10 lower limb bits stay in place. -/
def lane (j : Nat) := j%2 + j/64%4*2 + j/1024*8
def band (j : Nat) := j/2%32 + j/256%4*32
def tile (l t : Nat) := l%2 + t%32*2 + l/2%4*64 + t/32*256 + l/8*1024

def used (j : Nat) : Prop :=
  lane j < 14 ∧ (band j < 96 ∨ (band j = 96 ∧ lane j < 8))

instance (j : Nat) : Decidable (used j) := by unfold used; infer_instance

theorem block_bounds : ∀ b ∈ blocks, b.bits ≤ 11 ∧ b.src < 2^(11-b.bits) ∧
    b.dst < 2^(11-b.bits) := by decide +kernel

/-- Check only the 11 high bits. A unique hit prevents adding two
weights together at the same physical address. -/
def valid (i : Nat) : Prop :=
  (hits i).length ≤ 1 ∧
  (if SparsePages.rank (i/8) < 169 then
    (forward i).any (fun j => j < 2048 && back j == some i) = true
   else forward i = none) ∧
  (if used i then
    (back i).any (fun j => j < 2048 && forward j == some i) = true
   else back i = none)

instance (i : Nat) : Decidable (valid i) := by unfold valid; infer_instance

theorem valid_all : ∀ i : Fin 2048, valid i.val := by
  have ok : (List.range 2048).all (fun i => decide (valid i)) = true := by decide +kernel
  exact fun i => of_decide_eq_true (List.all_eq_true.mp ok _ (List.mem_range.mpr i.isLt))
end Packed674.Columns14
