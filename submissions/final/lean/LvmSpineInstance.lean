import LvmDslProg
import LvmFieldFacts
import LvmProtoField
import LvmCpMultilinear
import Mathlib.Algebra.MvPolynomial.Degrees
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Spine/Instance.lean` (formal rev 40f877dc) as `LvmSpineInstance` for lvm (WP-2).
/-
  LeanVM.Protocol.Spine.Instance
  The abstract instance the proof system is stated over, and the relation it proves knowledge of.
-/
-- lvm (WP-2) changes: constraint and flush polynomials are Mathlib's `MvPolynomial (Fin w) K`
-- (leanVM: CompPoly's `CMvPolynomial w K`, outside the allowlist; the two are isomorphic by
-- `fromCMvPolynomial`, which preserves `eval` and `totalDegree`); `laneState`, `stateLanes`,
-- `keccakSegment` restated from `LeanVM.Semantics.KeccakCells` (leanISA seam); `NoOracle`,
-- `OneOracle` restated from `ToArkLib.Oracles` (ArkLib seam) as plain type families.





/-!
# The M3 instance and the relation `M3Holds`
An `M3Instance` is everything the verifier reads about an arithmetization: the tables with their
log-heights and widths; per table, the constraint polynomials that must vanish on every row
(§5.5) and the bus flushes, each a side and sixteen coordinate polynomials with the domain
separator first (§5.1); a bound `d` on the total degree of both (leanVM's is 2); the count
columns whose cells must be nonzero (§6.2); the boundary blocks, tuples the verifier's side of
the bus provides or consumes, with constant, publicly known or committed coordinates (§5.4); the
layout of every column inside the one committed stack `q`; the columns that are not committed but
derived from the stack (`derived`: for leanISA, the `KECCAK` table's output lanes, Keccak-f[1600]
of its input lanes, which no opening reads; their claims are the Keccak reduction's); the columns
whose first two cells the public statement fixes (§8.2); and, where the arithmetization has one,
the region of the stack the Keccak reduction owns, with the predicate it establishes of it (for
leanISA, that every step's state after twelve rounds, committed in `q_keccak`, is the first
twelve rounds of its input state; the toy has none). Nothing here knows leanISA: leanISA is one
instance, built by the adaptor.
Four kinds of quantity are read off an instance by the protocol's schedule. The *sumcheck
tables* are those with a constraint, a flush or a count column; the others are column groups
the table sumcheck never visits. `τmax` is the largest log-height among them, `B` the number of
their constraints, `μBus` the log-height of the bus's leaf stacks, and the claim counts
(`busClaims`, `tableClaims`, `pubClaims`) are how many claims the phases pool.
Each table also has a row count `rows j ≤ 2 ^ τ j`, the announced one: its rows `x < rows j`
are the *executed* rows, the others *padding* rows, which an honest prover fills with the
public row `padRow j` (§8.3). `M3Holds I input q` is the relation: constraints vanish on every
row, the tuples the executed rows and the boundary push and pull are one multiset (a
permutation, counted in the integers: in characteristic two a tuple pushed twice and never
pulled would sum to zero), executed count cells are nonzero, the public lines hold, the Keccak
predicate holds of its region. A padding row is free (Proposition `prop:pad`); completeness
starts from `M3Honest`, which also asks the padding rows to be `padRow` (`PaddingHonest`). It is decidable, and every value is read from `q` through
`I.layout`, so knowledge of `q` is exactly as strong as the layout is. Polynomials are CompPoly's
computable `CMvPolynomial` and degrees its `totalDegree`; `fromCMvPolynomial` bridges to
Mathlib's, whose degree lemmas prove a concrete instance's bound. The announced sizes are not a
clause: the compiled verifier rejects inadmissible sizes before the protocol starts, so the
protocol is a family over admissible instances.
Written from the specification; nothing here transcribes Rust.
-/
namespace LeanVM.Semantics
open LeanVM.Parameters
section
/-! ## Restated from `LeanVM.Semantics.KeccakCells` (lvm, WP-2) -/
def laneState (L:Fin 25→K):KeccakState:=Vector.ofFn fun l ↦ (L l).lane
def stateLanes (S:KeccakState) (l:Fin 25):K:=K.ofLane (Keccak.lane S l)
theorem laneState_stateLanes (S:KeccakState):laneState (stateLanes S)=S:=by
  apply Vector.ext
  intro i hi
  simp [laneState,stateLanes,Keccak.lane,Array.getD_eq_getD_getElem?]
  rfl
theorem stateLanes_laneState (L:Fin 25→K):stateLanes (laneState L)=L:=by
  funext l
  simp [laneState,stateLanes,Keccak.lane,Array.getD_eq_getD_getElem?]
  rfl
def keccakSegment (m:ℕ) (a:KeccakState):KeccakState :=
  ((keccakRC.drop (12 * m)).take 12).foldl Keccak.round a
theorem keccakF_eq_segments (a:KeccakState) :
    keccakF1600 a=keccakSegment 1 (keccakSegment 0 a):=by
  unfold keccakF1600 keccakSegment
  rw [← List.foldl_append]
  rfl
end
end LeanVM.Semantics
namespace LeanVM.Protocol
open LeanVM.Parameters LeanVM.Semantics CompPoly CMlPolynomialEval
section
/-! ## Restated from `ToArkLib.Oracles` (lvm, WP-2) -/
abbrev NoOracle:Fin 0→Type:=fun i ↦ i.elim0
abbrev OneOracle (M:Type):Fin 1→Type:=fun _ ↦ M
inductive Side
  | push
  | pull
  deriving DecidableEq,Repr
structure Shape where
  ntab:ℕ
  τ:Fin ntab→ℕ
  width:Fin ntab→ℕ
abbrev Shape.ColumnId (S:Shape):Type:=Σ j:Fin S.ntab,Fin (S.width j)
def Layout.readWith {μ:ℕ} {ι:Type} {κ:ι→ℕ}
    (extend:(c:ι)→Vector E (κ c)→Vector E μ) (q:Column μ) (c:ι):Column (κ c) :=
  ⟨Vector.ofFn fun x ↦ q.values.get (boolIndex (extend c (boolVec x)))⟩
structure Layout (μ:ℕ) (ι:Type) (κ:ι→ℕ) where
  extend:(c:ι)→Vector E (κ c)→Vector E μ
  read_eval : ∀ (q:Column μ) (c:ι) (z:Vector E (κ c)),
    eval₂Mle (Layout.readWith extend q c).values (algebraMap K E) z =
      eval₂Mle q.values (algebraMap K E) (extend c z)
abbrev Layout.read {μ:ℕ} {ι:Type} {κ:ι→ℕ} (L:Layout μ ι κ) :
    Column μ→(c:ι)→Column (κ c) :=
  Layout.readWith L.extend
inductive Coord (S:Shape) (κ:ℕ)
  | const (c:K)
  | known (col:Column κ)
  | committed (c:S.ColumnId) (h:S.τ c.1=κ)
def Coord.committed? {S:Shape} {κ:ℕ}:Coord S κ→Option S.ColumnId
  | .committed c _ => some c
  | _ => none
structure BoundaryBlock (S:Shape) where
  κ:ℕ
  side:Side
  coords:Vector (Coord S κ) 16
structure PublicLine (S:Shape) where
  col:S.ColumnId
  cell0:K
  cell1:K
  sent:Bool
  pos:0 < S.τ col.1
def cellBit (a:K) (i:ℕ):E:=if a.toBitVec.getLsbD i then 1 else 0
def bitTable {n:ℕ} (c:Column n) (i:Fin 64):CMlPolynomialEval E n :=
  Vector.ofFn fun u ↦ cellBit (c.values.get u) i
structure KeccakRegion (S:Shape) where
  col:S.ColumnId
  logSteps:ℕ
  height:S.τ col.1=logSteps + 6
def KeccakRegion.word {S:Shape} (r:KeccakRegion S) (c:Column (r.logSteps + 6)) (slot:ℕ)
    (x:Fin (2 ^ r.logSteps)):K :=
  c.values.toArray.getD (x.val + 2 ^ r.logSteps * slot) 0
def KeccakRegion.state {S:Shape} (r:KeccakRegion S) (c:Column (r.logSteps + 6))
    (base:ℕ) (x:Fin (2 ^ r.logSteps)):KeccakState :=
  laneState fun l ↦ r.word c (base + l) x
def KeccakRegion.Holds {S:Shape} (r:KeccakRegion S) (c:Column (r.logSteps + 6)):Prop :=
  ∀ x,r.state c 25 x=keccakSegment 0 (r.state c 0 x)
instance {S:Shape} (r:KeccakRegion S) (c:Column (r.logSteps + 6)):Decidable (r.Holds c) :=
  inferInstanceAs (Decidable (∀ y,r.state c 25 y=keccakSegment 0 (r.state c 0 y)))
structure M3Instance extends Shape where
  Stmt:Type
  constraints:(j:Fin ntab)→List (MvPolynomial (Fin (width j)) K)
  flushes:(j:Fin ntab)→List (Side × Vector (MvPolynomial (Fin (width j)) K) 16)
  /-- The degree bound: every constraint and every flush coordinate has total degree at most
  `d`; leanVM's is 2. -/
  d:ℕ
  constraints_degree : ∀ j,∀ C∈constraints j,C.totalDegree≤d
  flushes_degree : ∀ j,∀ f∈flushes j,∀ k,(f.2.get k).totalDegree≤d
  counts:(j:Fin ntab)→List (Fin (width j))
  rows:Fin ntab→ℕ
  rows_le : ∀ j,rows j≤2 ^ τ j
  padRow:(j:Fin ntab)→Fin (width j)→K
  boundary:List (BoundaryBlock toShape)
  μ:ℕ
  layout:Layout μ toShape.ColumnId (fun c ↦ τ c.1)
  /-- The columns derived from the stack rather than read off it, with how: for leanISA, the
  `KECCAK` table's output lanes. A derived column's claims are never opened against the stack. -/
  derived:(c:toShape.ColumnId)→Option (Column μ→Column (τ c.1))
  nLines:ℕ
  publicLines:Stmt→Vector (PublicLine toShape) nLines
  keccak:Option (KeccakRegion toShape)
namespace M3Instance
variable (I:M3Instance)
abbrev κ (c:I.ColumnId):ℕ:=I.τ c.1
/-- One column of the stack: derived from it, or read off it through the layout. -/
def column (q:Column I.μ) (c:I.ColumnId):Column (I.κ c) :=
  (I.derived c).elim (I.layout.read q c) fun f ↦ f q
def row (q:Column I.μ) (j:Fin I.ntab) (x:Fin (2 ^ I.τ j)):Fin (I.width j)→K :=
  fun i ↦ (I.column q ⟨j,i⟩).values.get x
def coordCell (q:Column I.μ) {κ:ℕ}:Coord I.toShape κ→Fin (2 ^ κ)→K
  | .const c,_ => c
  | .known col,x => col.values.get x
  | .committed c h,x => (I.column q c).values.get (Fin.cast (congrArg (2 ^ ·) h.symm) x)
def executed (j:Fin I.ntab):List (Fin (2 ^ I.τ j)) :=
  (List.finRange (2 ^ I.τ j)).filter fun x ↦ decide (x.val < I.rows j)
theorem filter_finRange_lt : ∀ {N m:ℕ} (h:m≤N),
    (List.finRange N).filter (fun x ↦ decide (x.val < m))=(List.finRange m).map (Fin.castLE h)
  | 0,0,_ => rfl
  | N + 1,m,h => by
    rw [List.finRange_succ_last,List.filter_append,List.filter_map]
    by_cases hm:m≤N
    · have hl : ¬ (Fin.last N).val < m:=by simp; omega
      rw [List.filter_cons_of_neg (by simpa using hl),List.filter_nil,List.append_nil]
      have ih:=filter_finRange_lt hm
      rw [show (fun x:Fin (N + 1) ↦ decide (x.val < m)) ∘ Fin.castSucc =
        fun x:Fin N ↦ decide (x.val < m) from rfl,ih,List.map_map]
      rfl
    · have hmN:m=N + 1:=by omega
      subst hmN
      rw [List.filter_cons_of_pos (by simp),List.filter_eq_self.mpr (fun x _ ↦ by simp),
        List.finRange_succ_last,List.map_append,List.map_map,List.map_cons,List.map_nil]
      rfl
theorem executed_eq (j:Fin I.ntab) :
    I.executed j=(List.finRange (I.rows j)).map (Fin.castLE (I.rows_le j)) :=
  filter_finRange_lt (I.rows_le j)
def flushTuples (q:Column I.μ) (s:Side):List (Vector K 16) :=
  (List.finRange I.ntab).flatMap fun j ↦
    ((I.flushes j).filter fun f ↦ decide (f.1=s)).flatMap fun f ↦
      (I.executed j).map fun x ↦ f.2.map fun P ↦ MvPolynomial.eval (I.row q j x) P
def boundaryTuples (q:Column I.μ) (s:Side):List (Vector K 16) :=
  (I.boundary.filter fun b ↦ decide (b.side=s)).flatMap fun b ↦
    (List.finRange (2 ^ b.κ)).map fun x ↦ b.coords.map fun co ↦ I.coordCell q co x
def tuples (q:Column I.μ) (s:Side):List (Vector K 16) :=
  I.flushTuples q s ++ I.boundaryTuples q s
def keccakColumn (r:KeccakRegion I.toShape) (q:Column I.μ):Column (r.logSteps + 6) :=
  ⟨Vector.cast (congrArg (2 ^ ·) r.height) (I.column q r.col).values⟩
def SumcheckTable (j:Fin I.ntab):Prop :=
  I.constraints j≠[]∨I.flushes j≠[]∨I.counts j≠[]
instance instDecidableSumcheckTable (j:Fin I.ntab):Decidable (I.SumcheckTable j) :=
  decidable_of_iff ((I.constraints j).isEmpty=false∨(I.flushes j).isEmpty=false ∨
    (I.counts j).isEmpty=false) (by simp [SumcheckTable])
abbrev SumcheckTables:Type:={j:Fin I.ntab // I.SumcheckTable j}
def τmax:ℕ:=Finset.univ.sup fun j:I.SumcheckTables ↦ I.τ j.1
theorem τ_le_τmax (j:I.SumcheckTables):I.τ j.1≤I.τmax :=
  Finset.le_sup (f:=fun j:I.SumcheckTables ↦ I.τ j.1) (Finset.mem_univ j)
def B:ℕ := ∑ j:I.SumcheckTables,(I.constraints j.1).length
def pushLeaves:ℕ :=
  ((I.boundary.filter fun b ↦ decide (b.side = .push)).map fun b ↦ 2 ^ b.κ).sum +
    ((List.finRange I.ntab).map fun j ↦
      ((I.flushes j).filter fun f ↦ decide (f.1 = .push)).length * 2 ^ I.τ j).sum
def μBus:ℕ:=Nat.clog 2 I.pushLeaves
def boundaryColumns:List I.ColumnId :=
  (([Side.push,Side.pull].flatMap fun s ↦
    (I.boundary.filter fun b ↦ decide (b.side=s)).flatMap fun b ↦
      b.coords.toList.filterMap Coord.committed?)).eraseDups
def tableColumns:ℕ := ∑ j:I.SumcheckTables,I.width j.1
abbrev busClaims:ℕ:=I.boundaryColumns.length
abbrev tableClaims:ℕ:=I.busClaims + I.tableColumns
abbrev pubClaims:ℕ:=I.tableClaims + I.nLines
end M3Instance
namespace M3Instance
variable (I:M3Instance)
def ConstraintsVanish (q:Column I.μ):Prop :=
  ∀ j,∀ C∈I.constraints j,∀ x,MvPolynomial.eval (I.row q j x) C=0
def Balanced (q:Column I.μ):Prop:=(I.tuples q .push).Perm (I.tuples q .pull)
def CountsNonzero (q:Column I.μ):Prop :=
  ∀ j,∀ i∈I.counts j,∀ x:Fin (2 ^ I.τ j),x.val < I.rows j →
    (I.column q ⟨j,i⟩).values.get x≠0
def PaddingHonest (q:Column I.μ):Prop :=
  ∀ j,∀ x:Fin (2 ^ I.τ j),I.rows j≤x.val→I.row q j x=I.padRow j
def PublicLinesHold (input:I.Stmt) (q:Column I.μ):Prop :=
  ∀ l∈(I.publicLines input).toList,
    (I.column q l.col).values.get ⟨0,Nat.two_pow_pos _⟩=l.cell0 ∧
      (I.column q l.col).values.get ⟨1,Nat.one_lt_two_pow l.pos.ne'⟩=l.cell1
def aux (q:Column I.μ):Prop := ∀ r∈I.keccak,r.Holds (I.keccakColumn r q)
instance instDecidableAux (q:Column I.μ):Decidable (I.aux q) :=
  inferInstanceAs (Decidable (∀ r∈I.keccak,r.Holds (I.keccakColumn r q)))
deriving noncomputable instance Decidable for ConstraintsVanish,Balanced,CountsNonzero,PublicLinesHold,
  PaddingHonest
end M3Instance
def M3Holds (I:M3Instance) (input:I.Stmt) (q:Column I.μ):Prop :=
  I.ConstraintsVanish q∧I.Balanced q∧I.CountsNonzero q∧I.PublicLinesHold input q∧I.aux q
deriving noncomputable instance Decidable for M3Holds
def M3Honest (I:M3Instance) (input:I.Stmt) (q:Column I.μ):Prop :=
  M3Holds I input q∧I.PaddingHonest q
abbrev TheOracle (I:M3Instance):Fin 1→Type:=OneOracle (Column I.μ)
/-- `M3Holds` as ArkLib states relations: the statement is the public input with no oracle, the
witness is the stack. -/
def M3Rel (I:M3Instance):Set ((I.Stmt × (∀ i,NoOracle i)) × Column I.μ) :=
  {p | M3Holds I p.1.1 p.2}
/-- `M3Honest` as ArkLib states relations: the relation completeness starts from. -/
def M3HonestRel (I:M3Instance):Set ((I.Stmt × (∀ i,NoOracle i)) × Column I.μ) :=
  {p | M3Honest I p.1.1 p.2}
end
end LeanVM.Protocol
