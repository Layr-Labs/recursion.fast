import PackedBundle0059
import LvmKeccakRmfeLit
import PackedBundle0041
import LvmCpAmbientStacking
import Mathlib.Algebra.MvPolynomial.Degrees
namespace LeanVM.Semantics
open LeanVM.Parameters
section
def laneState (L : Fin 25 → K) : KeccakState := Vector.ofFn fun l ↦ (L l).lane
def stateLanes (S : KeccakState) (l : Fin 25) : K := K.ofLane (Keccak.lane S l)
def keccakSegment (m : ℕ) (a : KeccakState) : KeccakState :=
  ((keccakRC.drop (12 * m)).take 12).foldl Keccak.round a
end
end LeanVM.Semantics
namespace LeanVM.Protocol
open LeanVM.Parameters LeanVM.Semantics CompPoly CMlPolynomialEval
section
abbrev OneOracle (M : Type) : Fin 1 → Type := fun _ ↦ M
inductive Side
  | push
  | pull
  deriving DecidableEq, Repr
structure Shape where
  ntab : ℕ
  τ : Fin ntab → ℕ
  width : Fin ntab → ℕ
abbrev Shape.ColumnId (S : Shape) : Type := Σ j : Fin S.ntab, Fin (S.width j)
def Layout.readWith {μ : ℕ} {ι : Type} {κ : ι → ℕ}
    (extend : (c : ι) → Vector E (κ c) → Vector E μ) (q : Column μ) (c : ι) : Column (κ c) :=
  ⟨Vector.ofFn fun x ↦ q.values.get (boolIndex (extend c (boolVec x)))⟩
structure Layout (μ : ℕ) (ι : Type) (κ : ι → ℕ) where
  extend : (c : ι) → Vector E (κ c) → Vector E μ
  read_eval : ∀ (q : Column μ) (c : ι) (z : Vector E (κ c)),
    eval₂Mle (Layout.readWith extend q c).values (algebraMap K E) z =
      eval₂Mle q.values (algebraMap K E) (extend c z)
abbrev Layout.read {μ : ℕ} {ι : Type} {κ : ι → ℕ} (L : Layout μ ι κ) :
    Column μ → (c : ι) → Column (κ c) :=
  Layout.readWith L.extend
inductive Coord (S : Shape) (κ : ℕ)
  | const (c : K)
  | known (col : Column κ)
  | committed (c : S.ColumnId) (h : S.τ c.1 = κ)
def Coord.committed? {S : Shape} {κ : ℕ} : Coord S κ → Option S.ColumnId
  | .committed c _ => some c
  | _ => none
structure BoundaryBlock (S : Shape) where
  κ : ℕ
  side : Side
  coords : Vector (Coord S κ) 16
structure PublicLine (S : Shape) where
  col : S.ColumnId
  cell0 : K
  cell1 : K
  sent : Bool
  pos : 0 < S.τ col.1
structure KeccakRegion (S : Shape) where
  col : S.ColumnId
  logSteps : ℕ
  height : S.τ col.1 = logSteps + 6
def KeccakRegion.word {S : Shape} (r : KeccakRegion S) (c : Column (r.logSteps + 6)) (slot : ℕ)
    (x : Fin (2 ^ r.logSteps)) : K :=
  c.values.toArray.getD (x.val + 2 ^ r.logSteps * slot) 0
def KeccakRegion.state {S : Shape} (r : KeccakRegion S) (c : Column (r.logSteps + 6))
    (base : ℕ) (x : Fin (2 ^ r.logSteps)) : KeccakState :=
  laneState fun l ↦ r.word c (base + l) x
def KeccakRegion.Holds {S : Shape} (r : KeccakRegion S) (c : Column (r.logSteps + 6)) : Prop :=
  ∀ x, r.state c 25 x = keccakSegment 0 (r.state c 0 x)
instance {S : Shape} (r : KeccakRegion S) (c : Column (r.logSteps + 6)) : Decidable (r.Holds c) :=
  inferInstanceAs (Decidable (∀ y, r.state c 25 y = keccakSegment 0 (r.state c 0 y)))
structure M3Instance extends Shape where
  Stmt : Type
  constraints : (j : Fin ntab) → List (MvPolynomial (Fin (width j)) K)
  flushes : (j : Fin ntab) → List (Side × Vector (MvPolynomial (Fin (width j)) K) 16)
  d : ℕ
  constraints_degree : ∀ j, ∀ C ∈ constraints j, C.totalDegree ≤ d
  flushes_degree : ∀ j, ∀ f ∈ flushes j, ∀ k, (f.2.get k).totalDegree ≤ d
  counts : (j : Fin ntab) → List (Fin (width j))
  rows : Fin ntab → ℕ
  rows_le : ∀ j, rows j ≤ 2 ^ τ j
  padRow : (j : Fin ntab) → Fin (width j) → K
  boundary : List (BoundaryBlock toShape)
  μ : ℕ
  layout : Layout μ toShape.ColumnId (fun c ↦ τ c.1)
  derived : (c : toShape.ColumnId) → Option (Column μ → Column (τ c.1))
  nLines : ℕ
  publicLines : Stmt → Vector (PublicLine toShape) nLines
  keccak : Option (KeccakRegion toShape)
namespace M3Instance
variable (I : M3Instance)
abbrev κ (c : I.ColumnId) : ℕ := I.τ c.1
def column (q : Column I.μ) (c : I.ColumnId) : Column (I.κ c) :=
  (I.derived c).elim (I.layout.read q c) fun f ↦ f q
def row (q : Column I.μ) (j : Fin I.ntab) (x : Fin (2 ^ I.τ j)) : Fin (I.width j) → K :=
  fun i ↦ (I.column q ⟨j, i⟩).values.get x
def coordCell (q : Column I.μ) {κ : ℕ} : Coord I.toShape κ → Fin (2 ^ κ) → K
  | .const c, _ => c
  | .known col, x => col.values.get x
  | .committed c h, x => (I.column q c).values.get (Fin.cast (congrArg (2 ^ ·) h.symm) x)
def executed (j : Fin I.ntab) : List (Fin (2 ^ I.τ j)) :=
  (List.finRange (2 ^ I.τ j)).filter fun x ↦ decide (x.val < I.rows j)
def flushTuples (q : Column I.μ) (s : Side) : List (Vector K 16) :=
  (List.finRange I.ntab).flatMap fun j ↦
    ((I.flushes j).filter fun f ↦ decide (f.1 = s)).flatMap fun f ↦
      (I.executed j).map fun x ↦ f.2.map fun P ↦ MvPolynomial.eval (I.row q j x) P
def boundaryTuples (q : Column I.μ) (s : Side) : List (Vector K 16) :=
  (I.boundary.filter fun b ↦ decide (b.side = s)).flatMap fun b ↦
    (List.finRange (2 ^ b.κ)).map fun x ↦ b.coords.map fun co ↦ I.coordCell q co x
def tuples (q : Column I.μ) (s : Side) : List (Vector K 16) :=
  I.flushTuples q s ++ I.boundaryTuples q s
def keccakColumn (r : KeccakRegion I.toShape) (q : Column I.μ) : Column (r.logSteps + 6) :=
  ⟨Vector.cast (congrArg (2 ^ ·) r.height) (I.column q r.col).values⟩
def SumcheckTable (j : Fin I.ntab) : Prop :=
  I.constraints j ≠ [] ∨ I.flushes j ≠ [] ∨ I.counts j ≠ []
instance instDecidableSumcheckTable (j : Fin I.ntab) : Decidable (I.SumcheckTable j) :=
  decidable_of_iff ((I.constraints j).isEmpty = false ∨ (I.flushes j).isEmpty = false ∨
    (I.counts j).isEmpty = false) (by simp [SumcheckTable])
abbrev SumcheckTables : Type := {j : Fin I.ntab // I.SumcheckTable j}
def τmax : ℕ := Finset.univ.sup fun j : I.SumcheckTables ↦ I.τ j.1
theorem τ_le_τmax (j : I.SumcheckTables) : I.τ j.1 ≤ I.τmax :=
  Finset.le_sup (f := fun j : I.SumcheckTables ↦ I.τ j.1) (Finset.mem_univ j)
def pushLeaves : ℕ :=
  ((I.boundary.filter fun b ↦ decide (b.side = .push)).map fun b ↦ 2 ^ b.κ).sum +
    ((List.finRange I.ntab).map fun j ↦
      ((I.flushes j).filter fun f ↦ decide (f.1 = .push)).length * 2 ^ I.τ j).sum
def μBus : ℕ := Nat.clog 2 I.pushLeaves
def boundaryColumns : List I.ColumnId :=
  (([Side.push, Side.pull].flatMap fun s ↦
    (I.boundary.filter fun b ↦ decide (b.side = s)).flatMap fun b ↦
      b.coords.toList.filterMap Coord.committed?)).eraseDups
def tableColumns : ℕ := ∑ j : I.SumcheckTables, I.width j.1
abbrev busClaims : ℕ := I.boundaryColumns.length
abbrev tableClaims : ℕ := I.busClaims + I.tableColumns
end M3Instance
namespace M3Instance
variable (I : M3Instance)
def ConstraintsVanish (q : Column I.μ) : Prop :=
  ∀ j, ∀ C ∈ I.constraints j, ∀ x, MvPolynomial.eval (I.row q j x) C = 0
def Balanced (q : Column I.μ) : Prop := (I.tuples q .push).Perm (I.tuples q .pull)
def CountsNonzero (q : Column I.μ) : Prop :=
  ∀ j, ∀ i ∈ I.counts j, ∀ x : Fin (2 ^ I.τ j), x.val < I.rows j →
    (I.column q ⟨j, i⟩).values.get x ≠ 0
def PaddingHonest (q : Column I.μ) : Prop :=
  ∀ j, ∀ x : Fin (2 ^ I.τ j), I.rows j ≤ x.val → I.row q j x = I.padRow j
def PublicLinesHold (input : I.Stmt) (q : Column I.μ) : Prop :=
  ∀ l ∈ (I.publicLines input).toList,
    (I.column q l.col).values.get ⟨0, Nat.two_pow_pos _⟩ = l.cell0 ∧
      (I.column q l.col).values.get ⟨1, Nat.one_lt_two_pow l.pos.ne'⟩ = l.cell1
def aux (q : Column I.μ) : Prop := ∀ r ∈ I.keccak, r.Holds (I.keccakColumn r q)
instance instDecidableAux (q : Column I.μ) : Decidable (I.aux q) :=
  inferInstanceAs (Decidable (∀ r ∈ I.keccak, r.Holds (I.keccakColumn r q)))
deriving noncomputable instance Decidable for ConstraintsVanish, Balanced, CountsNonzero, PublicLinesHold,
  PaddingHonest
end M3Instance
def M3Holds (I : M3Instance) (input : I.Stmt) (q : Column I.μ) : Prop :=
  I.ConstraintsVanish q ∧ I.Balanced q ∧ I.CountsNonzero q ∧ I.PublicLinesHold input q ∧ I.aux q
deriving noncomputable instance Decidable for M3Holds
abbrev TheOracle (I : M3Instance) : Fin 1 → Type := OneOracle (Column I.μ)
end
end LeanVM.Protocol
