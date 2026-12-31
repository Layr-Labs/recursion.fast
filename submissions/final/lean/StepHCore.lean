-- Modified by the submitting authors to adapt folded-row proofs and add concrete parameter checks.
import HPQ2P1
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

/-! # Step H Core: folded-row-per-level (`anthropics/crypto-notes` MIT @ a9d52cd5), 17 minimal modules -/

-- ===== module PolyMultipliers.LevelDefinitions =====
section
/-!
# Definitions for levels, lists and names
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels
section Live
variable {B K W M : Type} [Field B] [Field K] [Algebra B K] [Fintype W] {Dom : Finset B} {s : ℕ}

/-- Responses. -/
abbrev Resp (K M : Type) [Field K] (s N : ℕ) : Type := Fin s → M → degreeLT K N

/-- The live responses: `|S(g)| ≥ A`. -/
def live (N As : ℕ) (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B) (z : Fin s → W → K[X]) :
    Set (Resp K M s N) := {g | As ≤ #(agree U₀ U z fun a c => g a c)}

/-- The live responses of type `ν`: the least number with `D U_i = P_i` on `S(g)`, `deg D ≤ ν`,
`deg P_i < k + ν`. -/
def ofType (N As k ν : ℕ) (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B) (z : Fin s → W → K[X]) :
    Set (Resp K M s N) :=
  {g ∈ live N As U₀ U z | IsLeast {d | CommonDenom k d U (agree U₀ U z fun a c => g a c)} ν}

/-- `𝒥(a, κ)`: the largest number of subsets of the domain with at least `a` points and pairwise
fewer than `κ` common points. -/
noncomputable def pack (Dom : Finset B) (a κ : ℕ) : ℕ :=
  ({𝓕 : Finset (Finset Dom) | (∀ T ∈ 𝓕, a ≤ T.card) ∧ ∀ T ∈ 𝓕, ∀ T' ∈ 𝓕, T ≠ T' → #(T ∩ T') < κ} :
    Finset _).sup card

/-- The second count: `∑_(d+u=ν) C(n, u) 𝒥(A - u, k + 2d)`. -/
noncomputable def count₂ (Dom : Finset B) (As k ν : ℕ) : ℕ :=
  ∑ x ∈ antidiagonal ν, (Dom.card).choose x.2 * pack Dom (As - x.2) (k + 2 * x.1)

/-- The smaller of the two counts; the second is infinite if `A < k + 2ν`. -/
noncomputable def minCount (Dom : Finset B) (As N k ν : ℕ) : ℝ :=
  if k + 2 * ν ≤ As then min (bin Dom.card As N ν) (count₂ Dom As k ν) else bin Dom.card As N ν

/-- Off a bad set of mass `ε` the test gives a common denominator, and the mean number of live
responses of type `ν`, counted off the bad set, is at most `mean ν`. -/
def Counts {Ch : Type} [Fintype Ch] (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B)
    (z : Ch → Fin s → W → K[X]) (N As k r : ℕ) (ε : ℝ) (mean : ℕ → ℝ) : Prop :=
  ∃ bad : Ch → Prop, Pr bad ≤ ε ∧
    (∀ χ, ¬ bad χ → ForAllResponses N As U₀ U (z χ) (CommonDenom k r U)) ∧
    ∀ ν ≤ r, Ex (fun χ => if bad χ then 0 else ((ofType N As k ν U₀ U (z χ)).ncard : ℝ)) ≤ mean ν

/-- The offsets are `∑ (M_i / m) U_i` with `deg m ≤ δ`, `deg M_i ≤ δ + t` and no root of `m` in the
domain. Zero offsets have `m = 1`, `δ = 0`. -/
def Shift (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B) (t δ : ℕ) : Prop :=
  ∃ (m : K[X]) (Mo : Fin s → W → K[X]), m ≠ 0 ∧ m.natDegree ≤ δ ∧ (∀ x : Dom, ev m x ≠ 0) ∧
    (∀ a i, (Mo a i).natDegree ≤ δ + t) ∧
    ∀ a c x, ev m x * U₀ a c x = ∑ i, ev (Mo a i) x * algebraMap B K (U i c x)

/-- The first round, with at most `L` live responses. -/
def FewLive {Ch : Type} [Fintype Ch] (Off : Set (Fin s → M → Dom → K)) (z : Ch → Fin s → W → K[X])
    (N As k r L : ℕ) (ε : ℝ) : Prop :=
  ∀ U₀ ∈ Off, ∀ U, Pr (fun χ => ¬ (ForAllResponses N As U₀ U (z χ) (CommonDenom k r U) ∧
    (live N As U₀ U (z χ)).encard ≤ L)) ≤ ε

/-- The polynomial with the given coefficients. -/
noncomputable def poly {ρ : ℕ} (c : Fin ρ → K) : K[X] := ∑ j, C (c j) * X ^ (j : ℕ)

/-- Product multipliers `z_(ij) = z'_i z''_j`, fresh in each repetition. -/
noncomputable def prodMult {W₁ W₂ : Type} {ρ : ℕ}
    (χ : Fin s → (W₁ → Fin ρ → K) × (W₂ → Fin ρ → K)) (a : Fin s) (i : W₁ × W₂) : K[X] :=
  poly ((χ a).1 i.1) * poly ((χ a).2 i.2)

/-- A response read as one polynomial of degree below `s N`. -/
noncomputable def concat {N : ℕ} (g : Resp K Unit s N) : K[X] := ∑ a : Fin s, X ^ (N * a) * (g a ()).1

/-- The hash `𝖧_u(g)_j = ∑_(x ∈ Pt) X_j(x) ∑_i u_(i,x) (Δ^i g)(x)`. -/
noncomputable def rankHash (Xb : ℕ → K[X]) (Δ : K[X] →ₗ[K] K[X]) {Pt : Finset K} (τ : ℕ) {d : ℕ}
    (u : Fin d → Pt → K) (g : K[X]) (j : Fin τ) : K :=
  ∑ x : Pt, (Xb j).eval x.1 * ∑ i, u i x * ((Δ ^ (i : ℕ)) g).eval x.1

/-- Any `d + 1` affinely independent vectors collide with probability at most `ε`. -/
def KeepsRank (K : Type) [Field K] {V Uu Y : Type} [AddCommGroup V] [Module K V] [Fintype Uu]
    (name : Uu → V → Y) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ (g₀ : V) (g : Fin d → V), LinearIndependent K (fun a => g a - g₀) →
    Pr (fun u => ∀ a, name u (g a) = name u g₀) ≤ ε
end Live

section Stage
variable {B K L W M Ch Uu Ξ Y Y' St O Msg : Type} [Field B] [Field K] [Field L] [Algebra B K]
  [Algebra B L] [Fintype W] [Fintype M] [Fintype Ch] [Fintype Uu] [Fintype Ξ] {Dom : Finset B}
  {s N : ℕ}

/-- The state of a level when it hands down: `named g` says that `g` has the two names sent. -/
structure Stage (St K W M O : Type) [Field K] (Dom : Finset B) (s N : ℕ) where
  st : St
  U₀ : Fin s → M → Dom → K
  U : W → M → Dom → B
  z : Fin s → W → K[X]
  named : Resp K M s N → Prop
  out : O

/-- The rounds of a level: oracle; `z, u`; `y`; `ξ`; `y'` and the statement; the claim protocol `π`. -/
noncomputable def level (Off : Set (Fin s → M → Dom → K)) (ε₁ : ℝ≥0) (z : Ch → Fin s → W → K[X])
    (name : Uu → Resp K M s N → Y) (ε₂ : ℝ≥0) (name' : Ξ → Resp K M s N → Y') (π : St → Proto O) :
    Proto (Stage St K W M O Dom s N) :=
  .send (Off × (W → M → Dom → B)) fun U =>
  .coin ε₁ (Ch × Uu) fun c =>
  .send Y fun y =>
  .coin ε₂ Ξ fun ξ =>
  .send Y' fun y' =>
  .send St fun st =>
  (π st).bind fun o =>
  .done ⟨st, U.1.1, U.2, z c.1, fun g => name c.2 g = y ∧ name' ξ g = y', o⟩

/-- The state of the plain compiled proof for the response `g` and the last message `m`. -/
noncomputable def Stage.state (p : Stage St K W M O Dom s N) (fin : O → Msg → Final (W × M) L)
    (f : Resp K M s N × Msg) : State St W M L Dom :=
  ⟨p.st, p.U, agree p.U₀ p.U p.z fun a c => f.1 a c, fin p.out f.2⟩

/-- `(g, m)` is valid if `g` has the names, the clear checks hold and more than `Θ` points
pass. -/
def Stage.Valid (p : Stage St K W M O Dom s N) (fin : O → Msg → Final (W × M) L) (Θ : ℕ)
    (f : Resp K M s N × Msg) : Prop :=
  p.named f.1 ∧ ∃ T : Finset Dom, Θ < T.card ∧ (p.state fin f).accepts T
end Stage

section Next
variable {F V O Q : Type} [Field F] [AddCommGroup V] [Module F V]

/-- The protocol up to `ζ`: `π`; `h`; `ζ`. -/
noncomputable def upToZeta (π : Proto O) (H : ℕ) (εζ : ℝ≥0) (Z : Finset F) :
    Proto (O × degreeLT F H × Z) :=
  π.bind fun o => .send (degreeLT F H) fun h => .coin εζ Z fun ζ => .done (o, h, ζ)

/-- The checks on `g₂` for product weights: `h ∈ 𝒞`, `Φ(g₂) = h(ζ)`, and `g₂ = ∑ M_i U_i` at a point. -/
noncomputable def Split.lastChecks {B I R : Type} [Field B] [Algebra B F] [Fintype I] [Fintype R]
    {μ H : ℕ} {Z : Finset F} (σ : Split B B I μ) (y' : O → R → F) (y'' : O → I → F)
    (Adm : O → Set F[X]) (k₂ : ℕ) (o : O × degreeLT F H × Z) (g₂ : degreeLT B k₂) : Final R B :=
  ⟨o.2.1.1 ∈ Adm o.1 ∧ ∑ u, y'' o.1 u * aeval o.2.2.1 (σ.cmp g₂ u) = o.2.1.1.eval o.2.2.1,
    {linEq g₂ fun i => aeval σ.sg (rep B o.2.2.1 (y' o.1 i))}⟩

/-- `eq(ξ, b)`. -/
def eqw {n : ℕ} (ξ : Fin n → F) (b : Fin n → Bool) : F := ∏ i, if b i then ξ i else 1 - ξ i

variable [Fintype F] [Fintype Q]

/-- Sumcheck rounds for the claim `∑_b w_b(f_b) = v`. They end in a point `ξ`, a linear form and a
value, for the claim `w(∑_b eq(ξ, b) f_b) = v`. -/
noncomputable def cubeRounds : (n : ℕ) → ((Fin n → Bool) → Dual F V) → F →
    Proto ((Fin n → F) × Dual F V × F)
  | 0, w, v => .done (![], w ![], v)
  | n + 1, w, v =>
    .send {q : F[X] // q.natDegree ≤ 2 ∧ q.eval 0 + q.eval 1 = v} fun q =>
    .coin (2 / Fintype.card F) F fun ξ =>
    (cubeRounds n (fun b => (1 - ξ) • w (Fin.cons false b) + ξ • w (Fin.cons true b))
      (q.1.eval ξ)).bind fun o => .done (Fin.cons ξ o.1, o.2)

/-- Points `q` and a coin `γ`; the equations `∑_b w(q, c)_b(f_b) = v(q, c)`, `c ∈ {0,1}^l`,
are merged with the weights `eq(γ, c)`; then sumcheck rounds. -/
noncomputable def handDown {l n : ℕ} (εq : ℝ≥0) (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F V)
    (v : Q → (Fin l → Bool) → F) : Proto ((Fin n → F) × Dual F V × F) :=
  .coin (εq + l / Fintype.card F) (Q × (Fin l → F)) fun c =>
  cubeRounds n (fun b => ∑ a, eqw c.2 a • w c.1 a b) (∑ a, eqw c.2 a * v c.1 a)
end Next

section Late
variable {B F W O St : Type} [Field B] [Field F]

/-- All labels multiplied by `ℓ`. -/
def Proto.times (ℓ : ℕ) : Proto O → Proto O
  | .done o => .done o
  | .send Msg next => .send Msg fun m => times ℓ (next m)
  | @coin _ ε Ch _ next => .coin (ℓ * ε) Ch fun c => times ℓ (next c)

/-- The state of the one-row level when it hands down. -/
structure Late (St W O F Ch : Type) [Field F] (Dom : Finset B) where
  st : St
  U : W → Dom → B
  out : O
  h : F[X]
  ζ : F
  χ : Ch

/-- Oracle and statement; `π`; `h`; then `ζ` and `z` in one draw. -/
noncomputable def late (W : Type) (Dom : Finset B) (π : St → Proto O) (H : ℕ) (ε : ℝ≥0) (Z : Finset F)
    (Ch : Type) [Fintype Ch] : Proto (Late St W O F Ch Dom) :=
  .send (W → Dom → B) fun U => .send St fun st => (π st).bind fun o =>
  .send (degreeLT F H) fun h => .coin ε (Z × Ch) fun c => .done ⟨st, U, o, h, c.1, c.2⟩

/-- The multipliers `ψ_a = M_a + m z_a`. -/
noncomputable def lateMult (M : W → B[X]) (m : B[X]) {e : ℕ} (z : W → Fin e → B) (a : W) : B[X] :=
  M a + m * poly (z a)

/-- `G` survives: degree below `N₁`, `G(χ_j) = ψ(χ_j)·υ_j`, and `G = ψ·U` on `A` points. -/
def Survives [Algebra B F] [Fintype W] {Dom : Finset B} {T : Type} (U : W → Dom → B) (N₁ As : ℕ)
    (χ : T → F) (υ : W → T → F) (ψ : W → B[X]) (G : B[X]) : Prop :=
  G.degree < N₁ ∧ (∀ j, aeval (χ j) G = ∑ a, aeval (χ j) (ψ a) * υ a j) ∧ As ≤ #(passing univ U ψ G)

/-- The state of the projection when it hands down. -/
structure Proj (B F O : Type) [Field F] (w e τ : ℕ) where
  χ : Fin τ → F
  υ : Fin w → Fin τ → F
  out : O
  h : F[X]
  ζ : F
  z : Fin w → Fin e → B

/-- The projection: `χ`; `υ`; the claim protocol `π`; `h`; `ζ`; `z`. -/
noncomputable def projection (B : Type) [Fintype B] (w e τ H : ℕ) (Z : Finset F) (ε₁ : ℝ≥0)
    (π : Proto O) (ε₂ ε₃ : ℝ≥0) : Proto (Proj B F O w e τ) :=
  .coin ε₁ (Fin τ → Z) fun χ => .send (Fin w → Fin τ → F) fun υ => π.bind fun o =>
  .send (degreeLT F H) fun h => .coin ε₂ Z fun ζ => .coin ε₃ (Fin w → Fin e → B) fun z =>
  .done ⟨fun j => χ j, υ, o, h, ζ, z⟩
end Late

section Frame
variable {B F I W O P Ch Cells : Type} [Field B] [Field F] [Fintype I] [Fintype W] [Fintype Ch] {μ : ℕ}

/-- Height `r'`: some `Δ ≠ 0` of degree at most `r'` makes `Δ(σ) φ` polynomial of degree below
`μ (H + r')`. -/
def Split.Height (σ : Split B B I μ) (H r' : ℕ) (φ : W → RatFunc B) : Prop :=
  ∃ (Δ : B[X]) (Q : W → B[X]), Δ ≠ 0 ∧ Δ.natDegree ≤ r' ∧
    ∀ i, (Q i).degree < (μ * (H + r') : ℕ) ∧ φ i = rat (Q i) / rat (aeval σ.sg Δ)

/-- The transcript of a level when it hands down; `past` holds oracle, naming phase and statement. -/
structure Hand (P O F Ch : Type) [Field F] where
  past : P
  out : O
  h : F[X]
  ζ : F
  late : Ch

/-- `ζ`, then the late coin. -/
noncomputable def lateCoins (εζ : ℝ≥0) (Z : Finset F) (εz : ℝ≥0) (Ch : Type) [Fintype Ch] (p : P)
    (o : O) (h : F[X]) : Proto (Hand P O F Ch) :=
  .coin εζ Z fun ζ => .coin εz Ch fun c => .done ⟨p, o, h, ζ, c⟩

/-- The first rounds of a level: oracle and naming; `π`; `h`; `ζ`; the late coin. -/
noncomputable def frame (naming : Proto P) (π : P → Proto O) (H : ℕ) (εζ : ℝ≥0) (Z : Finset F)
    (εz : ℝ≥0) (Ch : Type) [Fintype Ch] : Proto (Hand P O F Ch) :=
  naming.bind fun p => (π p).bind fun o => .send (degreeLT F H) fun h => lateCoins εζ Z εz Ch p o h

/-- The list property `(ℒ, r')`: off the bad sets of naming, `Λ` has at most `ℒ` tuples of height `r'`;
off those of `ζ` and the late coin, every survivor has `G = ψ·φ` for the `φ ∈ Λ` that `solve` finds. -/
def ListProperty (σ : Split B B I μ) (H ℒ r' : ℕ) (naming : Proto P) (Λ : P → Finset (W → RatFunc B))
    (εζ : ℝ≥0) (Z : Finset F) (εz : ℝ≥0) (surv : Hand P O F Ch → Cells → Prop)
    (G : Hand P O F Ch → Cells → B[X]) (ψ : Hand P O F Ch → W → B[X])
    (solve : Hand P O F Ch → Cells → W → RatFunc B) : Prop :=
  naming.RBR fun p => #(Λ p) ≤ ℒ ∧ (∀ φ ∈ Λ p, σ.Height H r' φ) ∧
    ∀ o h, (lateCoins εζ Z εz Ch p o h).RBR fun t =>
      ∀ f, surv t f → solve t f ∈ Λ p ∧ rat (G t f) = ∑ i, rat (ψ t i) * solve t f i
end Frame

section Long
variable {B K W M R Ch Uu Ky Ξ Y Y' St O : Type} [Field B] [Field K] [Fintype Ch] [Fintype Uu]
  [Fintype Ky] [Fintype Ξ] {Dom : Finset B} {s N kt : ℕ}

/-- A level with a long name: oracle; `z` and a key; an oracle on `Dom'` for the rows of the first
name; a fresh key; `y`; `ξ`; `y'` and the statement; the claim protocol `π`. It also ends with the map
from a response to the columns of the second oracle that the rows of its first name fit. -/
noncomputable def longLevel (Off : Set (Fin s → M → Dom → K)) (Dom' : Finset B) (ε₁ : ℝ≥0)
    (z : Ch → Fin s → W → K[X]) (name : Uu → Resp K M s N → R → degreeLT B kt) (ε₂ : ℝ≥0)
    (name₂ : Ky → Resp K M s N → Y) (ε₃ : ℝ≥0) (name' : Ξ → Resp K M s N → Y') (π : St → Proto O) :
    Proto (Stage St K W M O Dom s N × (Resp K M s N → Finset Dom')) :=
  .send (Off × (W → M → Dom → B)) fun U =>
  .coin ε₁ (Ch × Uu) fun c =>
  .send (R → Dom' → B) fun Ut =>
  .coin ε₂ Ky fun κ =>
  .send Y fun y =>
  .coin ε₃ Ξ fun ξ =>
  .send Y' fun y' =>
  .send St fun st =>
  (π st).bind fun o =>
  .done (⟨st, U.1.1, U.2, z c.1, fun g => name₂ κ g = y ∧ name' ξ g = y', o⟩,
    fun g => {x | ∀ i, ev (name c.2 g i).1 x = Ut i x})
end Long

section Trees
variable {Pos Col Out Str Ans Lab Ext : Type}

/-- An oracle proof with any number of oracles: `commit` sends one, `read j x` reads column `x` of
oracle `j`, at any time. -/
inductive Iop (Pos Col Out : Type) : Type 1
  | done (o : Out)
  | send (Msg : Type) (next : Msg → Iop Pos Col Out)
  | coin (ε : ℝ≥0) (Ch : Type) [Fintype Ch] (next : Ch → Iop Pos Col Out)
  | commit (next : Iop Pos Col Out)
  | read (j : ℕ) (x : Pos) (next : Col → Iop Pos Col Out)

namespace Iop
/-- The interactive protocol. It ends with the output and the list of oracles. -/
def toProto [Inhabited Col] : Iop Pos Col Out → List (Pos → Col) → Proto (Out × List (Pos → Col))
  | done o, Us => .done (o, Us)
  | send Msg next, Us => .send Msg fun m => toProto (next m) Us
  | @coin _ _ _ ε Ch _ next, Us => .coin ε Ch fun c => toProto (next c) Us
  | commit next, Us => .send (Pos → Col) fun U => toProto next (Us ++ [U])
  | read j x next, Us => toProto (next (Us[j]?.getD default x)) Us

/-- How messages are parsed and challenges decoded. -/
def Format (Str Ans : Type) : Iop Pos Col Out → Type
  | done _ => Unit
  | send Msg next => (Str → Option Msg) × ∀ m, Format Str Ans (next m)
  | @coin _ _ _ _ Ch _ next => (Ans → Option Ch) × ∀ c, Format Str Ans (next c)
  | commit next => Format Str Ans next
  | read _ _ next => ∀ c, Format Str Ans (next c)

/-- As `Proto.Ground`. -/
def Ground [Fintype Ans] (ε : ℝ) : (π : Iop Pos Col Out) → π.Format Str Ans → Prop
  | done _, _ => True
  | send _ next, f => ∀ m, Ground ε (next m) (f.2 m)
  | @coin _ _ _ ε' Ch _ next, f => (∃ γ : ℝ≥0, γ * ε' ≤ ε ∧
      ∀ c, Pr (fun a => f.1 a = some c) ≤ γ / Fintype.card Ch) ∧ ∀ c, Ground ε (next c) (f.2 c)
  | commit next, f => Ground ε next f
  | read _ _ next, f => ∀ c, Ground ε (next c) (f c)

/-- A position: what is left to run, its format, and the roots so far. -/
abbrev Place (Pos Col Out Str Ans Lab : Type) : Type 1 :=
  Σ π : Iop Pos Col Out, π.Format Str Ans × List Lab

variable (opens : Lab → Pos → Col → Prop) (s : Str)

/-- One round leads to `p`: messages from `s`, the root `rt`, opened columns, the challenge from `a`. -/
def Step (rt : Lab) (a : Ans) (p : Place Pos Col Out Str Ans Lab) :
    (π : Iop Pos Col Out) → π.Format Str Ans → List Lab → Prop
  | done _, _, _ => False
  | send _ next, f, rs => ∃ m, f.1 s = some m ∧ Step rt a p (next m) (f.2 m) rs
  | @coin _ _ _ _ _ _ next, f, rs => ∃ c, f.1 a = some c ∧ p = ⟨next c, f.2 c, rs⟩
  | commit next, f, rs => Step rt a p next f (rs ++ [rt])
  | read j x next, f, rs => ∃ l c, rs[j]? = some l ∧ opens l x c ∧ Step rt a p (next c) (f c) rs

/-- After the last challenge: messages from `s` and opened columns lead to the output `o`. -/
def Ends (rs : List Lab) (o : Out) : (π : Iop Pos Col Out) → π.Format Str Ans → Prop
  | done o', _ => o' = o
  | send _ next, f => ∃ m, f.1 s = some m ∧ Ends rs o (next m) (f.2 m)
  | read j x next, f => ∃ l c, rs[j]? = some l ∧ opens l x c ∧ Ends rs o (next c) (f c)
  | _, _ => False

/-- The log holds a chain of `i` rounds. The chain query of round `i + 1` has the previous label and a
root as pointers, and the string `(i, s)`. -/
inductive Chain (log : Log Col Lab Ext (ℕ × Str)) (start : Place Pos Col Out Str (Lab × Ext) Lab) :
    ℕ → Lab → Place Pos Col Out Str (Lab × Ext) Lab → Prop
  | init {a} : (.init, a) ∈ log → Chain log start 0 a.1 start
  | step {i l p rt s a p'} : Chain log start i l p → (.first l rt (i, s), a) ∈ log →
      Step opens s rt a p' p.1 p.2.1 p.2.2 → Chain log start (i + 1) a.1 p'
end Iop
end Trees
end PolyMultLevels
end

-- ===== module PolyMultipliers.SumcheckComposition =====
section
/-! Merging with eq, sumcheck rounds, and the composition of levels. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {F V O Q : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype F] [Fintype Q] {n : ℕ}

lemma Pr_zero {p : F[X]} (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree ≤ d) :
    Pr (fun ξ : F => p.eval ξ = 0) ≤ d / Fintype.card F :=
  Pr_le_of_card ((card_le_card (t := p.roots.toFinset) fun x hx => by simpa [hp] using hx).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans hd)))

lemma sum_cube {A : Type} [AddCommMonoid A] (f : (Fin (n + 1) → Bool) → A) :
    ∑ b, f b = ∑ b, (f (Fin.cons false b) + f (Fin.cons true b)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type_right]
  simp [Fin.consEquiv, add_comm]

lemma sum_eqw_cons (ξ : F) (η : Fin n → F) (f : (Fin (n + 1) → Bool) → V) :
    ∑ b, eqw (Fin.cons ξ η) b • f b =
      ∑ b, eqw η b • ((1 - ξ) • f (Fin.cons false b) + ξ • f (Fin.cons true b)) := by
  rw [sum_cube]
  simp [eqw, Fin.prod_univ_succ, smul_smul, mul_comm]

lemma Pr_eqw : ∀ (l : ℕ) (e : (Fin l → Bool) → F), e ≠ 0 →
    Pr (fun γ : Fin l → F => ∑ a, eqw γ a • e a = 0) ≤ l / Fintype.card F
  | 0, e, h => (Pr_false fun γ h' => h (funext fun a => by
      simpa [eqw, Fintype.sum_subsingleton _ a, - univ_unique] using h')).trans_le (by simp)
  | l + 1, e, h => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h
    let p : F[X] := (1 - X) * C (e (Fin.cons false (Fin.tail a))) + X * C (e (Fin.cons true (Fin.tail a)))
    have hp : p ≠ 0 := fun h0 => ha (by
      have h1 := congrArg (eval 0) h0
      have h2 := congrArg (eval 1) h0
      rw [← Fin.cons_self_tail a]
      cases a 0
      exacts [by simpa [p] using h1, by simpa [p] using h2])
    rw [← Pr_equiv (Fin.consEquiv fun _ => F)]
    refine (Pr_prod_le (Bad := fun ξ => p.eval ξ = 0) (q := l / Fintype.card F) zero_le_one
      (by positivity) (fun _ _ => Pr_le_one _) fun ξ hξ => ?_).trans ?_
    · simp only [Fin.consEquiv, Equiv.coe_fn_mk, sum_eqw_cons]
      exact Pr_eqw l _ fun h0 => hξ (by
        simpa only [p, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C, smul_eq_mul,
          Pi.zero_apply] using
          congrFun h0 (Fin.tail a))
    · have := Pr_zero hp (d := 1) (by simp only [p]; compute_degree)
      push_cast at this ⊢
      rw [add_div]
      linarith

theorem cube_sound : ∀ (n : ℕ) (w : (Fin n → Bool) → Dual F V) (v : F) (f : (Fin n → Bool) → V),
    ∑ b, w b (f b) ≠ v → (cubeRounds n w v).RBR fun o => o.2.1 (∑ b, eqw o.1 b • f b) ≠ o.2.2
  | 0, w, v, f, h => by
    simpa [cubeRounds, Proto.RBR, eqw, Fintype.sum_subsingleton _ ![], - univ_unique] using h
  | n + 1, w, v, f, h => fun q => by
    let p : F[X] := ∑ b : Fin n → Bool,
      ((1 - X) * ((1 - X) * C (w (Fin.cons false b) (f (Fin.cons false b))) +
          X * C (w (Fin.cons false b) (f (Fin.cons true b)))) +
        X * ((1 - X) * C (w (Fin.cons true b) (f (Fin.cons false b))) +
          X * C (w (Fin.cons true b) (f (Fin.cons true b)))))
    have hp : p - q.1 ≠ 0 := fun h0 => h (by
      rw [← q.2.2, ← sub_eq_zero.1 h0, sum_cube]
      simp [p, eval_finsetSum, sum_add_distrib])
    refine ⟨fun ξ => (p - q.1).eval ξ = 0, ?_, fun ξ hξ => (Proto.rbr_bind _ _).2
      ((cube_sound n _ _ (fun b => (1 - ξ) • f (Fin.cons false b) + ξ • f (Fin.cons true b))
        fun e => hξ ?_).mono fun o ho => ?_)⟩
    · exact_mod_cast Pr_zero hp (d := 2) ((natDegree_sub_le _ _).trans (max_le
        (natDegree_sum_le_of_forall_le _ _ fun b _ => by compute_degree) q.2.1))
    · dsimp only
      rw [eval_sub, ← e, sub_eq_zero, eval_finsetSum]
      exact sum_congr rfl fun b _ => by simp; ring
    · simpa only [Proto.RBR, sum_eqw_cons] using ho

theorem cube_complete : ∀ (n : ℕ) (w : (Fin n → Bool) → Dual F V) (f : (Fin n → Bool) → V),
    (cubeRounds n w (∑ b, w b (f b))).Complete fun o => o.2.1 (∑ b, eqw o.1 b • f b) = o.2.2
  | 0, w, f => by
    simp [cubeRounds, Proto.Complete, eqw, Fintype.sum_subsingleton _ ![], - univ_unique]
  | n + 1, w, f => by
    let p : F[X] := ∑ b : Fin n → Bool,
      ((1 - X) * ((1 - X) * C (w (Fin.cons false b) (f (Fin.cons false b))) +
          X * C (w (Fin.cons false b) (f (Fin.cons true b)))) +
        X * ((1 - X) * C (w (Fin.cons true b) (f (Fin.cons false b))) +
          X * C (w (Fin.cons true b) (f (Fin.cons true b)))))
    refine ⟨⟨p, natDegree_sum_le_of_forall_le _ _ fun b _ => by compute_degree, ?_⟩, fun ξ =>
      (Proto.complete_bind _ _).2 ?_⟩
    · rw [sum_cube]
      simp [p, eval_finsetSum, sum_add_distrib]
    · have := cube_complete n (fun b => (1 - ξ) • w (Fin.cons false b) + ξ • w (Fin.cons true b))
        fun b => (1 - ξ) • f (Fin.cons false b) + ξ • f (Fin.cons true b)
      convert this using 2
      · simp only [Proto.Complete, sum_eqw_cons]
      · rw [eval_finsetSum]
        exact sum_congr rfl fun b _ => by simp; ring

theorem handDown_sound {l : ℕ} {εq : ℝ≥0} (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F V)
    (v : Q → (Fin l → Bool) → F) (f : (Fin n → Bool) → V)
    (h : Pr (fun q => ∀ a, ∑ b, w q a b (f b) = v q a) ≤ εq) :
    (handDown εq w v).RBR fun o => o.2.1 (∑ b, eqw o.1 b • f b) ≠ o.2.2 := by
  refine ⟨fun c => ∑ a, eqw c.2 a • (∑ b, w c.1 a b (f b) - v c.1 a) = 0, ?_, fun c hc =>
    cube_sound _ _ _ _ fun e => hc ?_⟩
  · refine (Pr_prod_le (Bad := fun q => ∀ a, ∑ b, w q a b (f b) = v q a) (q := l / Fintype.card F)
      zero_le_one (by positivity) (fun _ _ => Pr_le_one _) fun q hq => ?_).trans ?_
    · dsimp only
      convert Pr_eqw l (fun a => ∑ b, w q a b (f b) - v q a) fun h0 =>
        hq fun a => sub_eq_zero.1 (congrFun h0 a)
    · push_cast
      linarith
  · simp only [smul_eq_mul, mul_sub, sum_sub_distrib, ← e, mul_sum, LinearMap.sum_apply,
      LinearMap.smul_apply]
    rw [sum_comm, sub_self]

section
variable {B₀ J : Type} [Field B₀] [Algebra B₀ F] [Fintype J]
theorem handDown_tables {l H : ℕ} {εq : ℝ≥0} (idx : J → Fin n → Bool)
    (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : Q → (Fin l → Bool) → F)
    {Rel : Table B₀ J H → Prop} (h : ∀ f, ¬ Rel f → Pr (fun q => ∀ a,
      ∑ j, w q a (idx j) ((f j : B₀[X]).map (algebraMap B₀ F)) = v q a) ≤ εq) :
    S1 Rel (handDown εq w v) (fun o j => eqw o.1 (idx j)) fun o => {h | o.2.1 h = o.2.2} := by
  intro f hf
  have key : ∀ {A : Type} [AddCommMonoid A] (g : (Fin n → Bool) → F[X] →+ A),
      ∑ b, g b (∑ j with idx j = b, (f j : B₀[X]).map (algebraMap B₀ F)) =
        ∑ j, g (idx j) ((f j : B₀[X]).map (algebraMap B₀ F)) := fun g => by
    rw [← sum_fiberwise univ idx]
    exact sum_congr rfl fun b _ => by
      rw [map_sum]; exact sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]
  refine (handDown_sound w v (fun b => ∑ j with idx j = b, (f j : B₀[X]).map (algebraMap B₀ F))
    ((Pr_congr fun q => forall_congr' fun a => ?_).trans_le (h f hf))).mono fun o ho e => ho ?_
  · exact Eq.congr_left (key fun b => (w q a b).toAddMonoidHom)
  · have := key fun b => DistribSMul.toAddMonoidHom F[X] (eqw o.1 b)
    simp only [DistribSMul.toAddMonoidHom_apply] at this
    rw [this]
    simpa only [fold, C_mul', Set.mem_ofPred_eq] using e
end

variable {P St St' Wit Wit' : Type} {Rel : St → Wit → Prop} {first : Proto P} {st : P → St}
  {valid : P → Wit' → Prop} {ext : P → Wit' → Option Wit} {next : P → Proto (Outcome St' Wit')}

theorem compose_knowledge (h : first.RBR fun p => ∀ f, valid p f → ∃ w ∈ ext p f, Rel (st p) w)
    (h' : ∀ p, (next p).Knowledge fun _ => valid p) :
    (first.bind fun p => (next p).bind fun o =>
      .done ⟨st p, o.accept, o.extracted.bind (ext p)⟩).Knowledge Rel := by
  refine (Proto.rbr_bind _ _).2 (h.mono fun p hp => (Proto.rbr_bind _ _).2 ((h' p).mono ?_))
  intro o ho ha
  obtain ⟨f, e, hf⟩ := ho ha
  obtain ⟨w, e', hw⟩ := hp f hf
  exact ⟨w, Option.mem_bind_iff.2 ⟨f, e, e'⟩, hw⟩

lemma Proto.All.mono {good good' : O → Prop} (h : ∀ o, good o → good' o) {π : Proto O} :
    π.All good → π.All good' := by
  induction π with
  | done o => exact h o
  | send _ _ ih => exact fun s m => ih m (s m)
  | coin _ _ _ ih => exact fun s c => ih c (s c)

theorem compose_doomed (h : first.RBR fun p => ∀ f, valid p f → ∃ w ∈ ext p f, Rel (st p) w)
    (h' : ∀ p, (next p).Doomed fun _ => valid p) :
    (first.bind fun p => (next p).bind fun o =>
      .done ⟨st p, o.accept, o.extracted.bind (ext p)⟩).Doomed Rel := by
  induction first with
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih =>
    obtain ⟨bad, b1, b2⟩ := h
    exact Or.inr ((Pr_mono fun c hc => by_contra fun hb => hc (ih c (b2 c hb))).trans b1)
  | done p =>
    have := h' p
    show ((next p).bind _).Doomed Rel
    generalize next p = π at this
    induction π with
    | done o => exact this
    | send _ _ ih => exact fun m => ih m (this m)
    | coin _ _ _ ih =>
      rcases this with ⟨_, f, hf, ha⟩ | hb
      · obtain ⟨w, e, hw⟩ := h f hf
        exact Or.inl ⟨_, w, hw, fun c => (Proto.all_bind _ _).2 ((ha c).mono fun o ho =>
          ⟨rfl, Option.mem_bind_iff.2 ⟨f, ho.2, e⟩⟩)⟩
      · exact Or.inr ((Pr_mono fun c hc hd => hc (ih c hd)).trans hb)
end PolyMultLevels
end

-- ===== module PolyMultipliers.NameBound =====
section
/-! The bound on 𝒥 and results that use it. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B K W M : Type} [Field B] [Field K] [Algebra B K] [Fintype W] [Fintype M] {Dom : Finset B}
  {s N As k r a κ : ℕ}

lemma encard_le_of_finsets {ι : Type} {A : Set ι} {n : ℕ} (h : ∀ G : Finset ι, ↑G ⊆ A → G.card ≤ n) :
    A.encard ≤ n := by
  by_contra hc
  obtain ⟨T, hT, e⟩ := Set.exists_subset_encard_eq (k := (n + 1 : ℕ))
    (Order.add_one_le_of_lt (not_le.1 hc))
  have hf := Set.finite_of_encard_eq_coe e
  rw [hf.encard_eq_coe_toFinset_card, Nat.cast_inj] at e
  have := h hf.toFinset (by simpa using hT)
  omega

lemma encard_le_pack {ι : Type} {A : Set ι} (S : ι → Finset Dom) (hκ : κ ≤ a) (h1 : ∀ i ∈ A, a ≤ #(S i))
    (h2 : ∀ i ∈ A, ∀ i' ∈ A, κ ≤ #(S i ∩ S i') → i = i') : A.encard ≤ pack Dom a κ := by
  refine encard_le_of_finsets fun G hG => ?_
  rw [← card_image_of_injOn (f := S) fun i hi i' hi' e => h2 i (hG hi) i' (hG hi') (by
    rw [← e, inter_self]; exact hκ.trans (h1 i (hG hi)))]
  refine le_sup (f := card) (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
  · simpa using fun i hi => h1 i (hG hi)
  · simp only [mem_image]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩ hne
    exact not_le.1 fun h => hne (by rw [h2 i (hG hi) i' (hG hi') h])

theorem pack_le {j : ℕ} (hj : j < κ) (hκ : κ ≤ a)
    (hd : (0 : ℝ) < (a - j) ^ 2 - (Dom.card - j) * (κ - 1 - j)) :
    (pack Dom a κ : ℝ) ≤ (Dom.card).choose j / a.choose j *
      ((Dom.card - j) * (a - κ + 1) / ((a - j) ^ 2 - (Dom.card - j) * (κ - 1 - j))) := by
  obtain ⟨𝓕, h𝓕, e⟩ := exists_mem_eq_sup ({𝓕 : Finset (Finset Dom) | (∀ T ∈ 𝓕, a ≤ T.card) ∧
    ∀ T ∈ 𝓕, ∀ T' ∈ 𝓕, T ≠ T' → #(T ∩ T') < κ} : Finset _) ⟨∅, by simp⟩ card
  obtain ⟨-, h1, h2⟩ := mem_filter.1 h𝓕
  choose! S hS hc using fun T hT => exists_subset_card_eq (h1 T hT)
  have ha : (0 : ℝ) < a.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  rw [pack, e, div_mul_eq_mul_div, le_div_iff₀ ha]
  calc (𝓕.card * a.choose j : ℝ)
      ≤ (∑ T ∈ 𝓕, #((powersetCard j univ).bipartiteAbove (fun T J => J ⊆ S T) T) : ℕ) := by
        rw [← Nat.cast_mul, Nat.cast_le]
        refine card_nsmul_le_sum _ _ _ fun T hT => ?_
        rw [← hc T hT, ← card_powersetCard]
        exact card_le_card fun J hJ => (mem_bipartiteAbove _).2
          ⟨powersetCard_mono (subset_univ _) hJ, (mem_powersetCard.1 hJ).1⟩
    _ ≤ _ := by
        rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, Nat.cast_sum]
        refine (sum_le_card_nsmul _ _ _ fun J hJ => ?_).trans_eq (by
          rw [card_powersetCard, card_univ, Fintype.card_coe, nsmul_eq_mul])
        have hJ := (mem_powersetCard.1 hJ).2
        have hn : j ≤ Dom.card := hJ ▸ (card_le_univ J).trans_eq (Fintype.card_coe _)
        rw [le_div_iff₀ hd]
        rcases (𝓕.bipartiteBelow (fun T J => J ⊆ S T) J).eq_empty_or_nonempty with h0 | h0
        · have : (j : ℝ) ≤ Dom.card := by exact_mod_cast hn
          have : (κ : ℝ) ≤ a := by exact_mod_cast hκ
          rw [h0, card_empty, Nat.cast_zero, zero_mul]
          exact mul_nonneg (by linarith) (by linarith)
        have m := fun T => (mem_bipartiteBelow (s := 𝓕) (a := T) (b := J) fun T J => J ⊆ S T).1
        have := johnson (univ \ J) _ (fun T => S T \ J) (a := a - j) (j := κ - 1 - j) h0
          (fun _ => sdiff_subset_sdiff (subset_univ _) Subset.rfl)
          (fun T hT => by rw [card_sdiff_of_subset (m T hT).2, hc T (m T hT).1, hJ])
          fun T hT T' hT' hne => by
            have := (card_le_card (inter_subset_inter (hS T (m T hT).1) (hS T' (m T' hT').1))).trans_lt
              (h2 T (m T hT).1 T' (m T' hT').1 hne)
            rw [show S T \ J ∩ (S T' \ J) = (S T ∩ S T') \ J by ext; simp; tauto,
              card_sdiff_of_subset (subset_inter (m T hT).2 (m T' hT').2)]
            omega
        rw [card_univ_sdiff, Fintype.card_coe, hJ, Nat.cast_sub (by omega), Nat.cast_sub hn,
          Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
        have := (Int.cast_le (R := ℝ)).2 this
        push_cast at this
        linarith

variable {U₀ : Fin s → M → Dom → K} {U : W → M → Dom → B} {z : Fin s → W → K[X]}

lemma mem_agree {g : Fin s → M → K[X]} {x : Dom} : x ∈ agree U₀ U z g ↔
    ∀ a c, ev (g a c) x = U₀ a c x + ∑ i, ev (z a i) x * algebraMap B K (U i c x) := by
  simp [agree]

lemma resp_eq {g g' : Resp K M s N} {T : Finset Dom} (hT : N ≤ T.card)
    (h : T ⊆ agree U₀ U z fun a c => g a c) (h' : T ⊆ agree U₀ U z fun a c => g' a c) : g = g' := by
  funext a c
  refine Subtype.ext (sub_eq_zero.1 (eq_zero_of_ev (S := T) (deg_lt_mono (deg_sub_lt
    (mem_degreeLT.1 (g a c).2) (mem_degreeLT.1 (g' a c).2)) hT) fun x hx => ?_))
  rw [ev_sub, mem_agree.1 (h hx) a c, mem_agree.1 (h' hx) a c, sub_self]

theorem live_le (hN : N ≤ As) : (live N As U₀ U z).encard ≤ pack Dom As N :=
  encard_le_pack (fun g => agree U₀ U z fun a c => g a c) hN (fun _ h => h)
    fun _ _ _ _ h => resp_eq h inter_subset_left inter_subset_right

instance : Module.Finite K (degreeLT K N) := Module.Finite.of_basis (degreeLT.basis K N)

lemma few_in_flat (hN : N ≤ As) (hA : As ≤ Dom.card) (δ : ℕ) : ∀ (Vs : Submodule K (Resp K M s N))
    (G : Finset (Resp K M s N)), finrank K Vs ≤ δ → ↑G ⊆ live N As U₀ U z →
      (∀ g ∈ G, ∀ g' ∈ G, g - g' ∈ Vs) → (G.card : ℝ) ≤ ((Dom.card - N + 1) / (As - N + 1)) ^ δ := by
  have hN' : (N : ℝ) ≤ As := by exact_mod_cast hN
  have hA' : (As : ℝ) ≤ Dom.card := by exact_mod_cast hA
  have h1 : (1 : ℝ) ≤ (Dom.card - N + 1) / (As - N + 1) := (one_le_div (by linarith)).2 (by linarith)
  have bot : ∀ G : Finset (Resp K M s N), (∀ g ∈ G, ∀ g' ∈ G, g - g' ∈ (⊥ : Submodule K _)) →
      (G.card : ℝ) ≤ 1 := fun G h => by
    exact_mod_cast card_le_one.2 fun g hg g' hg' => sub_eq_zero.1 (h g hg g' hg')
  induction δ with
  | zero => exact fun Vs G h _ hG => bot G (Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h) ▸ hG)
  | succ δ ih =>
    intro Vs G h hl hG
    by_cases hb : Vs = ⊥
    · exact (bot G (hb ▸ hG)).trans (one_le_pow₀ h1)
    let van : Dom → Submodule K (Resp K M s N) := fun x =>
      { carrier := {g | ∀ a c, ev (g a c).1 x = 0}
        zero_mem' := by simp
        add_mem' := fun ha hb a c => by simp [ha a c, hb a c]
        smul_mem' := fun _ _ ha a c => by simp [ha a c] }
    let Z : Finset Dom := {x | Vs ≤ van x}
    have hZ : Z.card < N := not_le.1 fun hc => hb ((Submodule.eq_bot_iff _).2 fun g hg =>
      funext fun a => funext fun c => Subtype.ext (eq_zero_of_ev (S := Z)
        (deg_lt_mono (mem_degreeLT.1 (g a c).2) hc) fun x hx => (mem_filter.1 hx).2 hg a c))
    have hZ' : (Z.card : ℝ) + 1 ≤ N := by exact_mod_cast hZ
    have key : (G.card * (As - Z.card) : ℝ) ≤ (Dom.card - Z.card) * ((Dom.card - N + 1) / (As - N + 1)) ^ δ :=
      calc (G.card * (As - Z.card) : ℝ) ≤ (∑ g ∈ G, #((univ \ Z).bipartiteAbove
            (fun (g : Resp K M s N) x => x ∈ agree U₀ U z fun a c => g a c) g) : ℕ) := by
            rw [← Nat.cast_sub (by omega), ← Nat.cast_mul, Nat.cast_le]
            refine card_nsmul_le_sum _ _ _ fun g hg => (Nat.sub_le_sub_right (hl hg) _).trans
              ((le_card_sdiff _ _).trans (card_le_card fun x hx => (mem_bipartiteAbove _).2 ?_))
            exact ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩, (mem_sdiff.1 hx).1⟩
        _ ≤ _ := by
            rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, Nat.cast_sum]
            refine (sum_le_card_nsmul _ _ _ fun x hx => ih (Vs ⊓ van x) _ ?_
              (fun g hg => hl ((mem_bipartiteBelow _).1 hg).1) fun g hg g' hg' => ?_).trans_eq ?_
            · have := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun h' : Vs ≤ van x =>
                (mem_sdiff.1 hx).2 (mem_filter.2 ⟨mem_univ _, h'⟩))
              omega
            · obtain ⟨a1, a2⟩ := (mem_bipartiteBelow _).1 hg
              obtain ⟨b1, b2⟩ := (mem_bipartiteBelow _).1 hg'
              exact ⟨hG g a1 g' b1, fun a c => by
                simp [mem_agree.1 a2 a c, mem_agree.1 b2 a c]⟩
            · rw [card_univ_sdiff, Fintype.card_coe, nsmul_eq_mul, Nat.cast_sub (by omega)]
    rw [← le_div_iff₀ (by linarith), mul_div_right_comm] at key
    rw [pow_succ']
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem flat_count (hN : N ≤ As) {d : ℕ} {G : Set (Resp K M s N)} (hG : G ⊆ live N As U₀ U z)
    (hd : finrank K (vectorSpan K G) < d) :
    G.encard ≤ ⌊(((Dom.card - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊ := by
  refine encard_le_of_finsets fun G' h => ?_
  rcases G'.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
  · simp
  exact Nat.le_floor (few_in_flat hN ((hG (h hg)).trans ((card_le_univ _).trans_eq
    (Fintype.card_coe _))) _ (vectorSpan K G) _ (Nat.le_sub_one_of_lt hd) (h.trans hG)
    fun g hg g' hg' => vsub_mem_vectorSpan K (h hg) (h hg'))

theorem names_flat {V Uu Y : Type} [AddCommGroup V] [Module K V] [Fintype Uu] {name : Uu → V → Y}
    {d L : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 ≤ ε) (h : KeepsRank K name d ε) {A : Set V}
    (hA : A.encard ≤ L) :
    Pr (fun u => ∃ y, d ≤ finrank K (vectorSpan K {g ∈ A | name u g = y})) ≤ L.choose (d + 1) * ε := by
  have hf := Set.finite_of_encard_le_coe hA
  rw [hf.encard_eq_coe_toFinset_card, Nat.cast_le] at hA
  refine le_trans ?_ ((Pr_union (powersetCard (d + 1) hf.toFinset) (fun T u =>
    (∃ g₀ ∈ T, ∃ g : Fin d → V, (∀ a, g a ∈ T) ∧ LinearIndependent K fun a => g a - g₀) ∧
      ∀ g ∈ T, ∀ g' ∈ T, name u g = name u g') (ε := ε) fun T _ => ?_).trans ?_)
  · apply Pr_mono
    rintro u ⟨y, hy⟩
    rcases Set.eq_empty_or_nonempty {g ∈ A | name u g = y} with h0 | ⟨g₀, h0⟩
    · rw [h0, vectorSpan_empty, finrank_bot] at hy; omega
    rw [vectorSpan_eq_span_vsub_set_right K h0] at hy
    have := Module.Finite.span_of_finite K ((hf.subset (Set.sep_subset A fun g => name u g = y)).image
      (· -ᵥ g₀))
    obtain ⟨f, h1, -, h2⟩ := Submodule.exists_fun_fin_finrank_span_eq K
      ((· -ᵥ g₀) '' {g ∈ A | name u g = y})
    choose g hg e using fun a => h1 (Fin.castLE hy a)
    have li : LinearIndependent K fun a => g a - g₀ := by
      simp only [← vsub_eq_sub, e]
      exact h2.comp _ (Fin.castLE_injective hy)
    have hm : ∀ x ∈ insert g₀ (univ.image g), x ∈ A ∧ name u x = y := by
      simpa using ⟨h0, hg⟩
    refine ⟨insert g₀ (univ.image g), mem_powersetCard.2 ⟨fun x hx => hf.mem_toFinset.2 (hm x hx).1, ?_⟩,
      ⟨g₀, mem_insert_self _ _, g, by simp, li⟩, fun x hx x' hx' => (hm x hx).2.trans (hm x' hx').2.symm⟩
    rw [card_insert_of_notMem (by simpa [sub_eq_zero] using li.ne_zero), card_image_of_injective _
      fun a b hab => li.injective (by simp [hab]), card_fin]
  · by_cases hT : ∃ g₀ ∈ T, ∃ g : Fin d → V, (∀ a, g a ∈ T) ∧ LinearIndependent K fun a => g a - g₀
    · obtain ⟨g₀, h0, g, h1, h2⟩ := hT
      exact (Pr_mono fun u hu a => hu.2 _ (h1 a) _ h0).trans (h g₀ g h2)
    · exact (Pr_false fun u hu => hT hu.1).trans_le hε
  · rw [card_powersetCard]
    gcongr

theorem names_separate {V Uu Y : Type} [AddCommGroup V] [Module K V] [Fintype Uu] {name : Uu → V → Y}
    {L : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (h : KeepsRank K name 1 ε) {A : Set V} (hA : A.encard ≤ L) :
    Pr (fun u => ¬ Set.InjOn (name u) A) ≤ L.choose 2 * ε := by
  refine le_trans ?_ (names_flat one_pos hε h hA)
  apply Pr_mono
  refine fun u hu => by_contra fun hc => hu fun g hg g' hg' e => ?_
  have := finiteDimensional_vectorSpan_of_finite K ((Set.finite_of_encard_le_coe hA).subset
    (Set.sep_subset A fun x => name u x = name u g'))
  have h0 := Submodule.finrank_eq_zero.1 (Nat.lt_one_iff.1 (not_le.1 fun h => hc ⟨name u g', h⟩))
  have := vsub_mem_vectorSpan K (s := {x ∈ A | name u x = name u g'}) ⟨hg, e⟩ ⟨hg', rfl⟩
  rwa [h0, Submodule.mem_bot, vsub_eq_zero_iff_eq] at this

variable {L' Ch Uu Ξ Y Y' St O Msg Wit Q : Type} [Field L'] [Algebra B L'] [Fintype Ch] [Fintype Uu]
  [Fintype Ξ] [Fintype Q] {Off : Set (Fin s → M → Dom → K)} {z : Ch → Fin s → W → K[X]}

theorem fewLive_pack {ε : ℝ} {L : ℕ} (hN : N ≤ As) (hL : pack Dom As N ≤ L)
    (h : FirstRound Off z N As (CommonDenom k r) ε) : FewLive Off z N As k r L ε := fun U₀ hU U =>
  (Pr_mono fun _ hn hg => hn ⟨hg, (live_le hN).trans (by exact_mod_cast hL)⟩).trans (h U₀ hU U)

theorem level_sound {L d Θ : ℕ} {ε εh εp : ℝ≥0} {name : Uu → Resp K M s N → Y}
    {name' : Ξ → Resp K M s N → Y'} {π : St → Proto O} {fin : O → Msg → Final (W × M) L'}
    {Rd : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop} (A : Solver k r Dom W M)
    (hN : N ≤ As) (hd : 0 < d) (h1 : FewLive Off z N As k r L ε) (hh : KeepsRank K name d εh)
    (hp : KeepsRank K name' 1 εp) (hΘ : As - 1 ≤ Θ) (hπ : ∀ st, SoundForFractions k r Θ Rd (Rel st)
      ((π st).bind fun o => .send Msg fun m => .done (fin o m))) :
    (level Off (ε + L.choose (d + 1) * εh) z name
      (⌊(((Dom.card - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊.choose 2 * εp) name' π).RBR fun p =>
      ∀ f, p.Valid fin Θ f → ∃ w ∈ Rd (A.fracs p.U (p.state fin f).S), Rel p.st w := by
  rintro ⟨⟨U₀, hU⟩, U⟩
  refine ⟨fun c => ¬ (ForAllResponses N As U₀ U (z c.1) (CommonDenom k r U) ∧ ∀ y,
    finrank K (vectorSpan K {g ∈ live N As U₀ U (z c.1) | name c.2 g = y}) < d), ?_, fun c hc y => ?_⟩
  · refine (Pr_prod_le (Bad := fun χ => ¬ (ForAllResponses N As U₀ U (z χ) (CommonDenom k r U) ∧
      (live N As U₀ U (z χ)).encard ≤ L)) (q := L.choose (d + 1) * εh) zero_le_one (by positivity)
      (fun _ _ => Pr_le_one _) fun χ hχ => le_trans ?_
        (names_flat hd εh.2 hh (not_not.1 hχ).2)).trans ?_
    · apply Pr_mono
      exact fun u hu => by_contra fun h => hu ⟨(not_not.1 hχ).1, fun y => not_le.1 fun e => h ⟨y, e⟩⟩
    · push_cast
      linarith [h1 U₀ hU U]
  obtain ⟨h2, h3⟩ := not_not.1 hc
  refine ⟨_, (names_separate εp.2 hp (flat_count hN (Set.sep_subset _ _) (h3 y))).trans_eq (by simp),
    fun ξ hξ y' st => (Proto.rbr_bind _ _).2 ?_⟩
  have hl : ∀ o (f : Resp K M s N × Msg), Stage.Valid ⟨st, U₀, U, z c.1,
      fun g => name c.2 g = y ∧ name' ξ g = y', o⟩ fin Θ f → f.1 ∈ live N As U₀ U (z c.1) :=
    fun o f ⟨_, T, a, b⟩ => le_trans (by omega) (card_le_card fun x hx => (b.2 x hx).1)
  by_cases hg : ∃ g ∈ live N As U₀ U (z c.1), (name c.2 g = y ∧ name' ξ g = y') ∧
    ¬ ∃ w ∈ Rd (A.fracs U (agree U₀ U (z c.1) fun a c => g a c)), Rel st w
  swap
  · refine Proto.rbr_of_forall (fun o => ?_) _
    exact fun f hf => by_contra fun hw => hg ⟨f.1, hl o f hf, hf.1, hw⟩
  obtain ⟨g, g1, g2, g3⟩ := hg
  have hF := A.spec _ _ (h2 _ (fun a c => mem_degreeLT.1 (g a c).2) _ Subset.rfl g1)
  refine ((Proto.rbr_bind _ _).1 (hπ st _ hF.isFr g3)).mono fun o ho => ?_
  rintro ⟨g', m⟩ hf
  obtain rfl : g' = g := not_not.1 hξ ⟨hl o _ hf, hf.1.1⟩ ⟨g1, g2.1⟩ (hf.1.2.trans g2.2.symm)
  obtain ⟨T, t1, t2⟩ := State.few_of_fracs (p := ⟨st, U, _, fin o m⟩) hF (ho m)
  obtain ⟨-, T', a, b⟩ := hf
  have := card_le_card (coe_subset.1 (t2 _ b))
  omega

theorem invalid_points {Θ : ℕ} {εq : ℝ} {pts : Q → Set Dom} (hq : LastRound pts Θ εq)
    {p : Stage St K W M O Dom s N} {fin : O → Msg → Final (W × M) L'} {f : Resp K M s N × Msg}
    (h : ¬ p.Valid fin Θ f) : Pr (fun q => p.named f.1 ∧ (p.state fin f).accepts (pts q)) ≤ εq := by
  by_cases h0 : p.named f.1 ∧ (p.state fin f).fin.ok
  · refine le_trans ?_ (hq {x | (p.state fin f).accepts {x}} (not_lt.1 fun hc => h ⟨h0.1, _, hc, h0.2,
      fun x hx => (mem_filter.1 hx).2.2 x rfl⟩))
    apply Pr_mono
    exact fun q hq x hx => mem_filter.2 ⟨mem_univ _, h0.2, fun _ e => e ▸ hq.2.2 x hx⟩
  · exact (Pr_false fun q hq => h0 ⟨hq.1, hq.2.1⟩).trans_le ((Pr_nonneg _).trans (hq ∅ (by simp)))

lemma second_eq {F R : Type} [Field F] [Fintype R] (π : Proto O) (Adm : O → Set F[X]) (H : ℕ)
    (εζ : ℝ≥0) (Z : Finset F) (k₂ : ℕ) (Φ : O → F → B[X] → F) (Mu : O → F → R → B[X]) :
    second π Adm H εζ Z k₂ Φ Mu = (upToZeta π H εζ Z).bind fun o => .send (degreeLT B k₂) fun g₂ =>
      .done ⟨o.2.1.1 ∈ Adm o.1 ∧ Φ o.1 o.2.2 g₂ = o.2.1.1.eval o.2.2.1, {linEq g₂ (Mu o.1 o.2.2)}⟩ := by
  rw [upToZeta, Proto.bind_assoc]; rfl
end PolyMultLevels
end


section StepHHelpers
open Polynomial Finset Module
open scoped Classical
namespace PolyMultLevels
lemma rank_of_indep {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type} (u : ι → V) (N : Submodule K V) (s : Finset ι)
    (h : ∀ c : ι → K, ∑ j ∈ s, c j • u j ∈ N → ∀ j ∈ s, c j = 0) (F : Submodule K V) (hN : N ≤ F)
    (hu : ∀ j ∈ s, u j ∈ F) : finrank K N + s.card ≤ finrank K F := by
  have h' : ∀ c : s → K, ∑ j, c j • u j ∈ N → ∀ j, c j = 0 := fun c hc j => by
    have := h (fun j => if hj : j ∈ s then c ⟨j, hj⟩ else 0) (by
      rw [← sum_coe_sort]; simpa using hc) j j.2
    simpa using this
  have li : LinearIndependent K fun j : s => u j :=
    Fintype.linearIndependent_iff.2 fun c hc => h' c (hc ▸ N.zero_mem)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq N (Submodule.span K (Set.range fun j : s => u j))
  have h2 : N ⊓ Submodule.span K (Set.range fun j : s => u j) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx'
    simp [h' c hx]
  rw [h2, finrank_bot, finrank_span_eq_card li, Fintype.card_coe] at h1
  have := Submodule.finrank_mono (_root_.sup_le hN
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j : s => hu j j.2)))
  omega

lemma Pr_onto {A A' : Type} [AddCommGroup A] [AddCommGroup A'] [Fintype A] [Fintype A'] (f : A →+ A')
    (hf : Function.Surjective f) (v : A') : Pr (fun a => f a = v) = 1 / Fintype.card A' := by
  have h : Fintype.card A = Fintype.card A' * ({a : A | f a = v} : Finset A).card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (by simp),
      sum_congr rfl fun y _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf v)]
    simp
  have h0 : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : (Fintype.card A' : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Pr, div_eq_div_iff h0 h1, one_mul, mul_comm]
  exact_mod_cast h.symm
end PolyMultLevels
end StepHHelpers

-- ===== module PolyMultipliers.ReedSolomonWords =====
section
/-! Words modulo Reed-Solomon codes: many witnesses, relations, descent. -/
open Polynomial Finset Module Submodule
open scoped Classical
namespace PolyMultLevels
variable {B E : Type} [Field B] [Field E] [Algebra B E] {Dom : Finset B} {M W : Type}

/-- `C_N(T)`: words that agree on `T` with a vector of polynomials of degree below `N` -/
def RS (N : ℕ) (T : Finset Dom) : Submodule E (M → Dom → E) where
  carrier := {V | ∃ P : M → E[X], ∀ c, (P c).degree < N ∧ ∀ x ∈ T, V c x = ev (P c) x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨P, hP⟩ ⟨Q, hQ⟩
    exact ⟨P + Q, fun c => ⟨deg_add_lt (hP c).1 (hQ c).1, fun x hx => by
      simp [(hP c).2 x hx, (hQ c).2 x hx]⟩⟩
  smul_mem' := by
    rintro a f ⟨P, hP⟩
    exact ⟨a • P, fun c => ⟨(degree_smul_le _ _).trans_lt (hP c).1, fun x hx => by
      simp [(hP c).2 x hx]⟩⟩

/-- multiplication of a word by a polynomial -/
noncomputable def pm : E[X] →ₐ[E] Module.End E (M → Dom → E) where
  toFun D :=
    { toFun := fun V c x => ev D x * V c x
      map_add' := fun _ _ => by funext c x; simp [mul_add]
      map_smul' := fun _ _ => by funext c x; simp [mul_left_comm] }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_mul]
  commutes' _ := by ext; simp

@[simp] lemma pm_apply (D : E[X]) (V : M → Dom → E) (c : M) (x : Dom) :
    pm D V c x = ev D x * V c x := rfl
lemma pm_pm (D D' : E[X]) (V : M → Dom → E) : pm D (pm D' V) = pm (D * D') V := by
  rw [map_mul]; rfl

variable {N N' : ℕ} {S T : Finset Dom}
lemma RS_anti (h : T ⊆ S) : (RS N S : Submodule E (M → Dom → E)) ≤ RS N T :=
  fun _ ⟨P, hP⟩ => ⟨P, fun c => ⟨(hP c).1, fun x hx => (hP c).2 x (h hx)⟩⟩
lemma RS_mono (h : N ≤ N') : (RS N S : Submodule E (M → Dom → E)) ≤ RS N' S :=
  fun _ ⟨P, hP⟩ => ⟨P, fun c => ⟨deg_lt_mono (hP c).1 h, (hP c).2⟩⟩
lemma pm_mem {D : E[X]} {d : ℕ} {V : M → Dom → E} (hV : V ∈ RS N S) (hD : D.natDegree ≤ d)
    (h : N + d ≤ N') : pm D V ∈ RS N' S :=
  let ⟨P, hP⟩ := hV
  ⟨fun c => D * P c, fun c => ⟨deg_mul_lt hD (hP c).1 h, fun x hx => by simp [(hP c).2 x hx]⟩⟩
lemma denom_iff {k r : ℕ} {V : M → Dom → E} {D : E[X]} :
    Denom k r S V D ↔ D ≠ 0 ∧ D.natDegree ≤ r ∧ pm D V ∈ RS (k + r) S :=
  ⟨fun ⟨P, h⟩ => ⟨h.ne, h.degD, P, fun c => ⟨h.degP c, h.eq c⟩⟩,
   fun ⟨a, b, P, h⟩ => ⟨P, a, b, fun c => (h c).1, fun c => (h c).2⟩⟩

section Many
variable {P : Type} [AddCommGroup P] [Module E P] [FiniteDimensional E P]
  (Lv : P →ₗ[E] (M → Dom → E))

lemma extend_aux (m : ℕ) : ∀ T ⊆ S, N ≤ T.card →
    finrank E ((RS N T).comap Lv) ≤ finrank E ((RS N S).comap Lv) + m →
    ∃ T', T ⊆ T' ∧ T' ⊆ S ∧ T'.card ≤ T.card + m ∧ (RS N T').comap Lv ≤ (RS N S).comap Lv := by
  induction m with
  | zero =>
    exact fun T hT _ h => ⟨T, Subset.rfl, hT, le_rfl,
      (eq_of_le_of_finrank_le (comap_mono (RS_anti hT)) h).ge⟩
  | succ m ih =>
    intro T hT hK h
    by_cases h0 : (RS N T).comap Lv ≤ (RS N S).comap Lv
    · exact ⟨T, Subset.rfl, hT, by omega, h0⟩
    obtain ⟨d, hd, hd0⟩ := SetLike.not_le_iff_exists.1 h0
    obtain ⟨P, hP⟩ := id hd
    obtain ⟨c, x, hx, hne⟩ : ∃ c, ∃ x ∈ S, Lv d c x ≠ ev (P c) x := by
      by_contra hc
      push Not at hc
      exact hd0 ⟨P, fun c => ⟨(hP c).1, hc c⟩⟩
    have hlt : (RS N (insert x T)).comap Lv < (RS N T).comap Lv := by
      refine lt_of_le_of_ne (comap_mono (RS_anti (subset_insert _ _))) fun e => ?_
      rw [← e] at hd
      obtain ⟨Q, hQ⟩ := hd
      have : P c = Q c := by
        rw [← sub_eq_zero]
        refine eq_zero_of_ev (deg_lt_mono (deg_sub_lt (hP c).1 (hQ c).1) hK) fun y hy => ?_
        rw [ev_sub, ← (hP c).2 y hy, ← (hQ c).2 y (mem_insert_of_mem hy), sub_self]
      exact hne (this ▸ (hQ c).2 x (mem_insert_self _ _))
    have hr := finrank_lt_finrank_of_lt hlt
    obtain ⟨T', h1, h2, h3, h4⟩ := ih (insert x T) (insert_subset hx hT)
      (hK.trans (card_le_card (subset_insert _ _))) (by omega)
    have := card_insert_le x T
    exact ⟨T', (subset_insert _ _).trans h1, h2, by omega, h4⟩

lemma count_rigid {ι : Type} {K ρ : ℕ} (Rg : Finset ι → Prop)
    (up : ∀ T T' S, T ⊆ T' → T' ⊆ S → Rg T → Rg S → Rg T')
    (ext : ∀ S, Rg S → K + ρ ≤ S.card → ∀ R ⊆ S, R.card = K → ∃ T, R ⊆ T ∧ T ⊆ S ∧ T.card = K + ρ ∧ Rg T) :
    ∀ (j m : ℕ) (S R : Finset ι), Rg S → S.card = K + ρ + j → R ⊆ S → R.card + m = K →
      (j + m).choose m ≤ #{T ∈ powersetCard (K + ρ) S | R ⊆ T ∧ Rg T} := by
  intro j
  induction j with
  | zero =>
    intro m S R hS hc hR _
    rw [zero_add, Nat.choose_self]
    exact card_pos.2 ⟨S, mem_filter.2 ⟨mem_powersetCard.2 ⟨Subset.rfl, hc⟩, hR, hS⟩⟩
  | succ j ihj =>
    intro m
    induction m with
    | zero =>
      intro S R hS hc hR hK
      obtain ⟨T, t1, t2, t3, t4⟩ := ext S hS (by omega) R hR hK
      rw [Nat.choose_zero_right]
      exact card_pos.2 ⟨T, mem_filter.2 ⟨mem_powersetCard.2 ⟨t2, t3⟩, t1, t4⟩⟩
    | succ m ihm =>
      intro S R hS hc hR hK
      obtain ⟨R', r1, r2, r3⟩ := exists_subsuperset_card_eq (n := K) hR (by omega) (by omega)
      obtain ⟨T, t1, t2, t3, t4⟩ := ext S hS (by omega) R' r2 r3
      obtain ⟨e, he, heT⟩ := exists_mem_notMem_of_card_lt_card (s := T) (t := S) (by omega)
      have heR : e ∉ R := fun h => heT (t1 (r1 h))
      have hT : T ⊆ S.erase e := subset_erase.2 ⟨t2, heT⟩
      have h1 := ihj (m + 1) (S.erase e) R (up _ _ _ hT (erase_subset _ _) t4 hS)
        (by rw [card_erase_of_mem he]; omega) (r1.trans (t1.trans hT)) hK
      have h2 := ihm S (insert e R) hS hc (insert_subset he hR)
        (by rw [card_insert_of_notMem heR]; omega)
      rw [show j + 1 + (m + 1) = (j + 1 + m) + 1 by omega, Nat.choose_succ_succ']
      rw [show j + (m + 1) = j + 1 + m by omega] at h1
      refine (add_le_add h2 h1).trans ?_
      rw [← card_union_of_disjoint]
      · refine card_le_card fun U hU => ?_
        simp only [mem_union, mem_filter, mem_powersetCard] at hU ⊢
        rcases hU with ⟨a, b, c⟩ | ⟨⟨a, a'⟩, b, c⟩
        · exact ⟨a, (subset_insert _ _).trans b, c⟩
        · exact ⟨⟨a.trans (erase_subset _ _), a'⟩, b, c⟩
      · rw [Finset.disjoint_left]
        intro U h h'
        simp only [mem_filter, mem_powersetCard] at h h'
        exact notMem_erase e S (h'.1.1 (h.2.1 (mem_insert_self _ _)))

/-- **Many witnesses.** Relations of codimension at most `ν` on `S` are the same on many small subsets. -/
theorem many {ν : ℕ} (h : finrank E P ≤ finrank E ((RS N S).comap Lv) + ν) (hS : N + ν ≤ S.card) :
    (S.card - ν).choose N ≤
      #{T ∈ powersetCard (N + ν) S | (RS N T).comap Lv = (RS N S).comap Lv} := by
  have up : ∀ T T' S' : Finset Dom, T ⊆ T' → T' ⊆ S' → (RS N T).comap Lv = (RS N S).comap Lv →
      (RS N S').comap Lv = (RS N S).comap Lv → (RS N T').comap Lv = (RS N S).comap Lv :=
    fun T T' S' a b c d => le_antisymm (c ▸ comap_mono (RS_anti a)) (d ▸ comap_mono (RS_anti b))
  have := count_rigid (K := N) (ρ := ν) (fun T => (RS N T).comap Lv = (RS N S).comap Lv) up
    (fun S' hS' hc R hR hK => by
      obtain ⟨T', h1, h2, h3, h4⟩ := extend_aux Lv ν R hR hK.ge
        ((finrank_le _).trans (by rwa [hS']))
      obtain ⟨T, h5, h6, h7⟩ := exists_subsuperset_card_eq h2 (hK ▸ h3) hc
      exact ⟨T, h1.trans h5, h6, h7, up _ _ _ h5 h6
        ((le_antisymm h4 (comap_mono (RS_anti h2))).trans hS') hS'⟩)
    (S.card - (N + ν)) N S ∅ rfl (by omega) (empty_subset _) (by simp)
  rw [show S.card - ν = S.card - (N + ν) + N by omega]
  simpa using this
end Many

lemma lower {n t : ℕ} {u : M → Dom → E} (h : ∀ j ≤ t, pm (X ^ j) u ∈ RS (n + t) S)
    (hS : n + t < S.card) : u ∈ RS n S := by
  obtain ⟨P, hP⟩ := h 0 (Nat.zero_le _)
  refine ⟨P, fun c => ⟨?_, by simpa using (hP c).2⟩⟩
  have h1 := (hP c).1
  rw [deg_lt_iff] at h1 ⊢
  by_contra hc
  push Not at hc
  have h2 := h1.resolve_left hc.1
  obtain ⟨Q, hQ⟩ := h (n + t - (P c).natDegree) (by omega)
  have h3 : (X ^ (n + t - (P c).natDegree) * P c).natDegree = n + t := by
    rw [natDegree_X_pow_mul _ hc.1]; omega
  have h4 : X ^ (n + t - (P c).natDegree) * P c - Q c = 0 := by
    refine eq_zero_of_ev (S := S) (deg_sub_lt ((deg_lt_iff _ _).2 (Or.inr (by omega)))
      (deg_lt_mono (hQ c).1 hS.le)) fun x hx => ?_
    have := (hP c).2 x hx
    simp only [pow_zero, pm_apply, ev_one, one_mul] at this
    rw [ev_sub, ← (hQ c).2 x hx, ev_mul, ← this, pm_apply, sub_self]
  rw [sub_eq_zero.1 h4] at h3
  rcases (deg_lt_iff _ _).1 (hQ c).1 with h5 | h5
  · rw [h5, natDegree_zero] at h3; omega
  · omega

variable [Fintype M]
/-- the Cayley-Hamilton step -/
lemma cayley {ν : ℕ} {α : E} (F : Submodule E (M → Dom → E)) (hN : RS N S ≤ F)
    (hr : finrank E F ≤ finrank E (RS N S : Submodule E (M → Dom → E)) + ν)
    (hF : F ≤ RS (N + 1) S ⊔ F.map (pm (X - C α))) :
    ∃ D : E[X], D ≠ 0 ∧ D.natDegree ≤ ν ∧ ∀ v ∈ F, pm D v ∈ RS (N + ν) S := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (RS N S : Submodule E (M → Dom → E))
  set G := q ⊓ F with hG
  have h1 : RS N S ⊔ G = F := by rw [hG, ← sup_inf_assoc_of_le _ hN, hq.sup_eq_top, top_inf_eq]
  have h2 := finrank_sup_add_finrank_inf_eq (RS N S) G
  rw [h1, hG, ← inf_assoc, hq.inf_eq_bot, bot_inf_eq, finrank_bot, ← hG] at h2
  have hl : ∀ a, ((X - C α) ^ a).natDegree ≤ a := fun a => by simp [natDegree_pow]
  have h3 : ∀ g : G, ∃ g' : G, g.1 - pm (X - C α) g'.1 ∈ RS (N + 1) S := fun g => by
    obtain ⟨y, hy, _, ⟨v, hv, rfl⟩, e⟩ := Submodule.mem_sup.1 (hF g.2.2)
    rw [← h1] at hv
    obtain ⟨c, hc, g', hg', rfl⟩ := Submodule.mem_sup.1 hv
    refine ⟨⟨g', hg'⟩, ?_⟩
    rw [← e, map_add, ← add_assoc, add_sub_cancel_right]
    exact add_mem hy (pm_mem hc (natDegree_X_sub_C α).le le_rfl)
  choose θ hθ using h3
  let b := Module.finBasis E G
  let Θ : G →ₗ[E] G := b.constr E fun i => θ (b i)
  have h4 : ∀ g : G, g.1 - pm (X - C α) (Θ g).1 ∈ RS (N + 1) S := fun g => by
    have : (⊤ : Submodule E G) ≤
        (RS (N + 1) S).comap (G.subtype - pm (X - C α) ∘ₗ G.subtype ∘ₗ Θ) := by
      rw [← b.span_eq, span_le, Set.range_subset_iff]
      intro i
      simpa [Θ] using hθ (b i)
    exact this mem_top
  have h5 : ∀ (a : ℕ) (g : G), g.1 - pm ((X - C α) ^ a) ((Θ ^ a) g).1 ∈ RS (N + a) S := by
    intro a g
    induction a with
    | zero => simp
    | succ a ih =>
      have := add_mem (RS_mono (Nat.le_succ _) ih) (pm_mem (h4 ((Θ ^ a) g)) (hl a) (by omega))
      rwa [map_sub, pm_pm, sub_add_sub_cancel, ← pow_succ, ← Module.End.mul_apply, ← pow_succ'] at this
  set h := finrank E G
  have hχ : Θ.charpoly.natDegree = h := Θ.charpoly_natDegree
  let D : E[X] := ∑ a ∈ range (h + 1), Θ.charpoly.coeff a • (X - C α) ^ (h - a)
  have hD : D.natDegree ≤ h := natDegree_sum_le_of_forall_le _ _ fun a _ =>
    (natDegree_smul_le _ _).trans ((hl _).trans (Nat.sub_le _ _))
  refine ⟨D, fun e => ?_, by omega, fun v hv => ?_⟩
  · have := congrArg (eval α) e
    rw [eval_finsetSum, sum_range_succ, sum_eq_zero fun a ha => by
      simp [Nat.sub_ne_zero_of_lt (mem_range.1 ha)], ← hχ] at this
    simp [Θ.charpoly_monic.leadingCoeff] at this
  · rw [← h1] at hv
    obtain ⟨c, hc, g, hg, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    refine add_mem (pm_mem hc hD (by omega)) ?_
    have h6 := congrArg (fun f : G →ₗ[E] G => pm ((X - C α) ^ h) (f ⟨g, hg⟩).1) Θ.aeval_self_charpoly
    simp only [aeval_eq_sum_range, hχ, LinearMap.sum_apply, LinearMap.smul_apply,
      Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, LinearMap.zero_apply, Submodule.coe_zero, map_zero] at h6
    rw [← sub_zero (pm D g), ← h6]
    simp only [D, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← sum_sub_distrib,
      ← smul_sub]
    refine Submodule.sum_mem _ fun a ha => smul_mem _ _ ?_
    have ha := mem_range.1 ha
    have := pm_mem (N' := N + ν) (h5 a ⟨g, hg⟩) (hl (h - a)) (by omega)
    rwa [map_sub, pm_pm, ← pow_add, Nat.sub_add_cancel (by omega)] at this

/-- `C_N(S)` plus the span of the words `p V_i` with `deg p < e` -/
noncomputable def Gn (N : ℕ) (S : Finset Dom) (e : ℕ) (V : W → M → Dom → E) :
    Submodule E (M → Dom → E) :=
  RS N S ⊔ span E {v | ∃ i, ∃ p : E[X], p.degree < e ∧ v = pm p (V i)}

omit [Fintype M] in
lemma mem_Gn {e : ℕ} {V : W → M → Dom → E} (i : W) {p : E[X]} (h : p.degree < e) :
    pm p (V i) ∈ Gn N S e V := mem_sup_right (subset_span ⟨i, p, h, rfl⟩)

omit [Fintype M] in
lemma pm_split (p : E[X]) (α : E) (v : M → Dom → E) :
    pm p v = p.eval α • v + pm (X - C α) (pm (p /ₘ (X - C α)) v) := by
  conv_lhs => rw [← modByMonic_add_div p (X - C α), modByMonic_X_sub_C_eq_C_eval]
  funext c x; simp

/-- **Relations**, from relations whose values at `α` span everything -/
lemma rel {κ t ν : ℕ} {α : E} {V : W → M → Dom → E} (hS : κ + t + ν < S.card)
    (hr : finrank E (Gn (κ + t) S (t + 1) V) ≤
      finrank E (RS (κ + t) S : Submodule E (M → Dom → E)) + ν)
    (hα : ∀ i, V i ∈ RS (κ + t + 1) S ⊔ (Gn (κ + t) S (t + 1) V).map (pm (X - C α))) :
    ∃ D : E[X], D ≠ 0 ∧ D.natDegree ≤ ν ∧ ∀ i, pm D (V i) ∈ RS (κ + ν) S := by
  obtain ⟨D, h0, h1, h2⟩ := cayley (α := α) _ le_sup_left hr (_root_.sup_le
    ((RS_mono (Nat.le_succ _)).trans le_sup_left) (span_le.2 (by
      rintro _ ⟨i, p, hp, rfl⟩
      rw [pm_split p α]
      exact add_mem (smul_mem _ _ (hα i)) (mem_sup_right (mem_map_of_mem
        (mem_Gn i ((degree_divByMonic_le _ _).trans_lt hp)))))))
  refine ⟨D, h0, h1, fun i => lower (t := t) (fun j hj => ?_) (by omega)⟩
  rw [pm_pm, mul_comm, ← pm_pm, add_right_comm]
  exact h2 _ (mem_Gn i (by rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_of_le hj))

/-- **Relations** for rank `ν ≤ t`: a common denominator of degree at most `ν` -/
theorem rel_small [Infinite E] [Fintype W] {κ t ν : ℕ} {V : W → M → Dom → E} (hν : ν ≤ t)
    (hS : κ + t + ν < S.card) (hr : finrank E (Gn (κ + t) S (t + 1) V) ≤
      finrank E (RS (κ + t) S : Submodule E (M → Dom → E)) + ν) :
    ∃ D : E[X], D ≠ 0 ∧ D.natDegree ≤ ν ∧ ∀ i, pm D (V i) ∈ RS (κ + ν) S := by
  have h1 : ∀ i, ∃ p : E[X], p ≠ 0 ∧ p.degree < (t + 1 : ℕ) ∧ pm p (V i) ∈ RS (κ + t) S := fun i => by
    by_contra hc
    push Not at hc
    have := rank_of_indep (fun j : ℕ => pm (X ^ j) (V i)) (RS (κ + t) S) (range (t + 1))
      (fun c h j hj => by
        by_contra hne
        refine hc (∑ j ∈ range (t + 1), c j • X ^ j) (fun e => hne ?_) (deg_sum_lt _ fun j hj =>
          (degree_smul_le _ _).trans_lt ?_) (by simpa only [map_sum, map_smul, LinearMap.sum_apply,
            LinearMap.smul_apply] using h)
        · simpa [coeff_X_pow, hj] using congrArg (fun p => p.coeff j) e
        · rw [degree_X_pow]; exact_mod_cast mem_range.1 hj)
      (Gn (κ + t) S (t + 1) V) le_sup_left fun j hj =>
        mem_Gn i (by rw [degree_X_pow]; exact_mod_cast mem_range.1 hj)
    rw [card_range] at this
    omega
  choose p h0 hp h2 using h1
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset (∏ i, p i).roots.toFinset
  rw [Multiset.mem_toFinset, mem_roots (prod_ne_zero_iff.2 fun i _ => h0 i), IsRoot, eval_prod,
    ← Ne, prod_ne_zero_iff] at hα
  refine rel (α := α) hS hr fun i => (smul_mem_iff _ (hα i (mem_univ _))).1 ?_
  rw [eq_sub_of_add_eq (pm_split (p i) α (V i)).symm]
  exact sub_mem (mem_sup_left (RS_mono (Nat.le_succ _) (h2 i))) (mem_sup_right (mem_map_of_mem
    (mem_Gn i ((degree_divByMonic_le _ _).trans_lt (hp i)))))

section Desc
variable {E' : Type} [Field E'] [Algebra B E']
noncomputable def desc (f : E →ₗ[B] E') (P : E[X]) : E'[X] := P.sum fun n a => monomial n (f a)

lemma desc_coeff (f : E →ₗ[B] E') (P : E[X]) (n : ℕ) : (desc f P).coeff n = f (P.coeff n) := by
  simp only [desc, sum_def, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

lemma desc_deg (f : E →ₗ[B] E') (P : E[X]) : (desc f P).degree ≤ P.degree := by
  rw [degree_le_iff_coeff_zero]
  intro m hm
  rw [desc_coeff, coeff_eq_zero_of_degree_lt hm, map_zero]

lemma desc_ev (f : E →ₗ[B] E') (P : E[X]) (x : Dom) : ev (desc f P) x = f (ev P x) := by
  rw [ev, ev, eval_eq_sum (p := P)]
  simp only [desc, sum_def, eval_finsetSum, eval_monomial, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← map_pow, ← map_pow, mul_comm (P.coeff n), mul_comm, ← Algebra.smul_def, ← Algebra.smul_def,
    map_smul]

omit [Fintype M] in
lemma RS_map (f : E →ₗ[B] E') {V : M → Dom → E} (h : V ∈ RS N S) : (fun c x => f (V c x)) ∈ RS N S :=
  let ⟨P, hP⟩ := h
  ⟨fun c => desc f (P c), fun c => ⟨(desc_deg f _).trans_lt (hP c).1, fun x hx => by
    rw [desc_ev, ← (hP c).2 x hx]⟩⟩

omit [Fintype M] in
/-- **Descent**: a common denominator over an extension gives one over the base field -/
lemma descend {k r : ℕ} {U : W → M → Dom → B} {D : E[X]}
    (h : ∀ i, Denom k r S (fun c x => algebraMap B E (U i c x)) D) : CommonDenom k r U S := by
  by_cases hD : D = 0
  · exact ⟨0, fun i => let ⟨_, hs⟩ := h i; absurd hD hs.ne⟩
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero B (leadingCoeff_ne_zero.2 hD)
  refine ⟨desc f D, fun i => ?_⟩
  obtain ⟨P, h⟩ := h i
  refine ⟨fun c => desc f (P c), fun e => hf ?_,
    (natDegree_le_natDegree (desc_deg f D)).trans h.degD,
    fun c => (desc_deg f _).trans_lt (h.degP c), fun c x hx => ?_⟩
  · rw [leadingCoeff, ← desc_coeff, e, coeff_zero]
  · rw [desc_ev, desc_ev, ← h.eq c x hx, mul_comm (ev D x), ← Algebra.smul_def, map_smul,
      smul_eq_mul, mul_comm]
end Desc
end PolyMultLevels
end

-- ===== module PolyMultipliers.CommonDenominatorLemmas =====
section
/-! From one denominator per combination to a common denominator, at `|S| ≥ k + 3r`. -/
open Polynomial Finset
open scoped Classical
namespace PolyMultLevels
variable {B E : Type} [Field B] [Field E] [Algebra B E] {Dom : Finset B} {M W : Type}
  {k : ℕ} {S : Finset Dom}

/-- the denominator of a least-weight fraction divides every other denominator -/
lemma Frac.dvd {m d : ℕ} {V : M → Dom → E} {D0 D : E[X]} {P0 P : M → E[X]}
    (h0 : Frac k m S V D0 P0) (hmin : ∀ m' < m, ¬ ∃ D P, Frac k m' S V D P)
    (h : Frac k d S V D P) (hS : k + m + d ≤ S.card) : D0 ∣ D := by
  have hc := h0.cross h hS
  set g := EuclideanDomain.gcd D0 D with hg
  have hb := EuclideanDomain.gcd_eq_gcd_ab D0 D
  rw [← hg] at hb
  set u := EuclideanDomain.gcdA D0 D
  set v := EuclideanDomain.gcdB D0 D
  obtain ⟨e, he⟩ : g ∣ D0 := EuclideanDomain.gcd_dvd_left _ _
  have hgD : g ∣ D := EuclideanDomain.gcd_dvd_right _ _
  have hg0 : g ≠ 0 := fun h => h0.ne (by rw [he, h, zero_mul])
  have he0 : e ≠ 0 := fun h => h0.ne (by rw [he, h, mul_zero])
  have hP : ∀ c, P0 c = e * (P0 c * u + P c * v) := fun c => by
    apply mul_left_cancel₀ hg0
    rw [← mul_assoc, ← he]
    linear_combination P0 c * hb - v * hc c
  have hdeg : D0.natDegree = g.natDegree + e.natDegree := by
    conv_lhs => rw [he]
    exact natDegree_mul hg0 he0
  by_cases hed : e.natDegree = 0
  · have : IsUnit e := by
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree he0, hed]; rfl
    rw [he]
    exact (this.mul_right_dvd).2 hgD
  · exfalso
    have h1 := h0.degD
    refine hmin (m - 1) (by omega) ⟨g, fun c => P0 c * u + P c * v, hg0, by omega, fun c => ?_,
      fun c x hx => ?_⟩
    · have h2 := h0.degP c
      rw [deg_lt_iff] at h2 ⊢
      by_cases hz : P0 c * u + P c * v = 0
      · exact Or.inl hz
      · right
        have h3 : (P0 c).natDegree = e.natDegree + (P0 c * u + P c * v).natDegree := by
          conv_lhs => rw [hP c]
          exact natDegree_mul he0 hz
        rcases h2 with h2 | h2
        · exact absurd ((hP c).symm.trans h2) (mul_ne_zero he0 hz)
        · omega
    · rw [hb]
      simp only [ev_add, ev_mul, ← h.eq c x hx, ← h0.eq c x hx]; ring

lemma Frac.smul {d : ℕ} {V : M → Dom → E} {D : E[X]} {P : M → E[X]} (h : Frac k d S V D P) {a : E}
    (ha : a ≠ 0) : Frac k d S V (D * C a) fun c => C a * P c :=
  ⟨mul_ne_zero h.ne (C_ne_zero.2 ha), by rw [natDegree_mul_C ha]; exact h.degD,
    fun c => deg_mul_lt (d := 0) (by simp) (h.degP c) (by omega), fun c x hx => by
      simp only [ev_mul, ev_C, ← h.eq c x hx]; ring⟩

lemma Frac.comb {d : ℕ} {V V' : M → Dom → E} {D : E[X]} {P P' : M → E[X]} (h : Frac k d S V D P)
    (h' : Frac k d S V' D P') (s t : E) :
    Frac k d S (s • V + t • V') D fun c => C s * P c + C t * P' c :=
  ⟨h.ne, h.degD, fun c => deg_add_lt (deg_mul_lt (d := 0) (by simp) (h.degP c) (by omega))
    (deg_mul_lt (d := 0) (by simp) (h'.degP c) (by omega)), fun c x hx => by
      simp only [ev_add, ev_mul, ev_C, ← h.eq c x hx, ← h'.eq c x hx, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; ring⟩

theorem three_points [Infinite E] {r : ℕ} (hS : k + 3 * r ≤ S.card) (L : Submodule E (M → Dom → E))
    (h : ∀ V ∈ L, ∃ D, Denom k r S V D) : ∃ D, ∀ V ∈ L, Denom k r S V D := by
  have hex : ∀ V : L, ∃ m, ∃ D P, Frac k m S V.1 D P := fun V => ⟨r, h V V.2⟩
  let wt : L → ℕ := fun V => Nat.find (hex V)
  have hwr : ∀ V, wt V ≤ r := fun V => Nat.find_min' (hex V) (h V V.2)
  have hmin : ∀ V : L, ∀ m' < wt V, ¬ ∃ D P, Frac k m' S V.1 D P :=
    fun V m' hm => Nat.find_min (hex V) hm
  have hmon : ∀ V : L, ∃ D P, D.Monic ∧ Frac k (wt V) S V.1 D P := by
    intro V
    obtain ⟨D, P, hs⟩ := Nat.find_spec (hex V)
    exact ⟨_, _, monic_mul_leadingCoeff_inv hs.ne,
      hs.smul (inv_ne_zero (leadingCoeff_ne_zero.2 hs.ne))⟩
  choose Dm Pm hM hs using hmon
  obtain ⟨a, ha⟩ : ∃ a : L, ∀ V, wt V ≤ wt a := by
    have hb : ∃ n, ∃ a : L, r - wt a = n := ⟨_, 0, rfl⟩
    obtain ⟨a, ha⟩ := Nat.find_spec hb
    refine ⟨a, fun V => ?_⟩
    have := Nat.find_min' hb ⟨V, rfl⟩
    have := hwr V; have := hwr a
    omega
  refine ⟨Dm a, fun V hV => ?_⟩
  let b : L := ⟨V, hV⟩
  have hprod : ∀ t : E, Dm (a + t • b) ∣ Dm a * Dm b := by
    intro t
    have ha' := (hs a).mono (hwr a)
    have hb' := (hs b).mono (hwr b)
    refine (hs _).dvd (hmin _) (d := r + r) (P := fun c => Dm b * Pm a c + C t * (Dm a * Pm b c))
      ⟨mul_ne_zero ha'.ne hb'.ne, natDegree_mul_le.trans (add_le_add ha'.degD hb'.degD),
        fun c => ?_, fun c x hx => ?_⟩ (by have := hwr (a + t • b); omega)
    · exact deg_add_lt (deg_mul_lt hb'.degD (ha'.degP c) (by omega))
        (deg_mul_lt (d := 0) (by simp) (deg_mul_lt ha'.degD (hb'.degP c) le_rfl) (by omega))
    · simp only [ev_add, ev_mul, ev_C, ← ha'.eq c x hx, ← hb'.eq c x hx, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul]; ring
  have := fintypeSubtypeMonicDvd (Dm a * Dm b) (mul_ne_zero (hs a).ne (hs b).ne)
  obtain ⟨t1, t2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun t : E => (⟨Dm (a + t • b), hM _, hprod t⟩ : {g : E[X] // g.Monic ∧ g ∣ Dm a * Dm b}))
  have heq' : Dm (a + t1 • b) = Dm (a + t2 • b) := congrArg Subtype.val heq
  have h1 := (hs (a + t1 • b)).mono (ha _)
  have h2 := (hs (a + t2 • b)).mono (ha _)
  rw [← heq'] at h2
  have hd : t1 - t2 ≠ 0 := sub_ne_zero.2 hne
  have hA := h1.comb h2 (-t2 / (t1 - t2)) (t1 / (t1 - t2))
  have hB := h1.comb h2 (1 / (t1 - t2)) (-1 / (t1 - t2))
  have eA : (-t2 / (t1 - t2)) • (a + t1 • b : L).1 + (t1 / (t1 - t2)) • (a + t2 • b : L).1 = a.1 := by
    funext c x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul]
    field_simp; ring
  have eB : (1 / (t1 - t2)) • (a + t1 • b : L).1 + (-1 / (t1 - t2)) • (a + t2 • b : L).1 = V := by
    funext c x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul, b]
    field_simp; ring
  rw [eA] at hA; rw [eB] at hB
  have hw := hwr a
  have d1 := (hs a).dvd (hmin a) hA (by omega)
  have d2 := hA.dvd (hmin a) (hs a) (by omega)
  have : Dm a = Dm (a + t1 • b) :=
    eq_of_monic_of_associated (hM _) (hM _) (associated_of_dvd_dvd d1 d2)
  rw [this]
  exact ⟨_, hB.mono hw⟩
end PolyMultLevels
end

-- ===== module PolyMultipliers.CommonDenominator =====
section
/-! A common denominator for a space of words with coefficients in a finite field. -/
open Polynomial Finset
open scoped Classical
namespace PolyMultLevels
variable {B K E : Type} [Field B] [Field K] [Field E] [Algebra B E] [Algebra K E] {Dom : Finset B}
  {M : Type} {k : ℕ} {S : Finset Dom} {V : M → Dom → E}

lemma Frac.mul {d d' : ℕ} {D : E[X]} {P : M → E[X]} (h : Frac k d S V D P) {G : E[X]} (hG : G ≠ 0)
    (hd : G.natDegree + d ≤ d') : Frac k d' S V (G * D) fun c => G * P c :=
  ⟨mul_ne_zero hG h.ne, natDegree_mul_le.trans (by have := h.degD; omega),
    fun c => deg_mul_lt le_rfl (h.degP c) (by omega), fun c x hx => by
      rw [ev_mul, ev_mul, mul_assoc, h.eq c x hx]⟩

/-- a least solution divides every other one, also at infinity -/
lemma Frac.dvd' {m d : ℕ} {D₀ D : E[X]} {P₀ P : M → E[X]} (h₀ : Frac k m S V D₀ P₀)
    (hmin : ∀ m' < m, ¬ ∃ D P, Frac k m' S V D P) (h : Frac k d S V D P) (hS : k + m + d ≤ S.card) :
    D₀ ∣ D ∧ D.natDegree + m ≤ d + D₀.natDegree := by
  refine ⟨h₀.dvd hmin h hS, by_contra fun hc => ?_⟩
  have h1 := h.degD
  refine hmin (m - 1) (by omega) ⟨D₀, P₀, h₀.ne, by omega, fun c => ?_, h₀.eq⟩
  refine (deg_lt_iff _ _).2 (or_iff_not_imp_left.2 fun h0 => ?_)
  have e := h₀.cross h hS c
  have hP : P c ≠ 0 := right_ne_zero_of_mul (e ▸ mul_ne_zero h.ne h0)
  have h2 := ((deg_lt_iff _ _).1 (h.degP c)).resolve_left hP
  have := congrArg natDegree e
  rw [natDegree_mul h₀.ne hP, natDegree_mul h.ne h0] at this
  omega

theorem three_points_fin [IsAlgClosed E] [Fintype K] {r : ℕ} (hK : r + 1 < Fintype.card K)
    (hS : k + 3 * r ≤ S.card) (L : Submodule K (M → Dom → E)) (h : ∀ V ∈ L, ∃ D, Denom k r S V D) :
    ∃ D, ∀ V ∈ L, Denom k r S V D := by
  have hex : ∀ V : L, ∃ m, ∃ D P, Frac k m S V.1 D P := fun V => ⟨r, h V V.2⟩
  let wt : L → ℕ := fun V => Nat.find (hex V)
  have hwr : ∀ V, wt V ≤ r := fun V => Nat.find_min' (hex V) (h V V.2)
  choose Dm Pm hs using fun V : L => Nat.find_spec (hex V)
  obtain ⟨a, ha⟩ : ∃ a : L, ∀ V, wt V ≤ wt a := by
    have hb : ∃ n, ∃ a : L, r - wt a = n := ⟨_, 0, rfl⟩
    obtain ⟨a, ha⟩ := Nat.find_spec hb
    refine ⟨a, fun V => ?_⟩
    have := Nat.find_min' hb ⟨V, rfl⟩
    have := hwr V; have := hwr a
    omega
  have hw := hwr a
  have h0 : Frac k (wt a) S a.1 (Dm a) (Pm a) := hs a
  refine ⟨Dm a, fun V hV => by_contra fun hn => ?_⟩
  let D : K → E[X] := fun t => Dm (a + t • ⟨V, hV⟩)
  have ht : ∀ t : K, Frac k (wt a) S (a.1 + algebraMap K E t • V) (D t) (Pm (a + t • ⟨V, hV⟩)) :=
    fun t => by simpa [D] using (hs (a + t • ⟨V, hV⟩)).mono (ha _)
  have line : ∀ t t', t ≠ t' → ∀ {G G' : E[X]} {d : ℕ}, G ≠ 0 → G * D t = G' * D t' →
      G.natDegree ≤ d → G'.natDegree ≤ d → d ≤ r →
      Dm a ∣ G * D t ∧ G.natDegree + (D t).natDegree ≤ d + (Dm a).natDegree := by
    intro t t' hne G G' d hG e h1 h2 h3
    have hd : algebraMap K E t - algebraMap K E t' ≠ 0 := sub_ne_zero.2 ((algebraMap K E).injective.ne hne)
    have f1 := (ht t).mul (d' := d + wt a) hG (by omega)
    have f2 := (ht t').mul (d' := d + wt a) (left_ne_zero_of_mul (e ▸ f1.ne)) (by omega)
    have f := f1.comb (e ▸ f2) (-algebraMap K E t' / (algebraMap K E t - algebraMap K E t'))
      (algebraMap K E t / (algebraMap K E t - algebraMap K E t'))
    rw [show _ • (a.1 + _) + _ • (a.1 + _) = a.1 by
      funext c x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring] at f
    have := h0.dvd' (fun _ => Nat.find_min (hex a)) f (by omega)
    rw [natDegree_mul hG (ht t).ne] at this
    exact ⟨this.1, by omega⟩
  let big : Finset K := {t | (Dm a).natDegree < (D t).natDegree}
  have hbig : big.card + (Dm a).natDegree ≤ wt a := by
    rcases big.eq_empty_or_nonempty with e | ⟨t, h1⟩
    · simpa [e] using h0.degD
    have : big.card ≤ 1 := card_le_one.2 fun t h1 t' h2 => by_contra fun hne => by
      have a1 := (mem_filter.1 h1).2; have a2 := (mem_filter.1 h2).2
      have a3 := (ht t).degD; have a4 := (ht t').degD
      have := (line t t' hne (ht t').ne (mul_comm _ _) (le_max_left _ _) (le_max_right _ _)
        (by omega)).2
      omega
    have := (mem_filter.1 h1).2; have := (ht t).degD
    omega
  have key : ∀ t ∈ univ.erase 0 \ big, ∃ θ, (D t).rootMultiplicity θ < (Dm a).rootMultiplicity θ := by
    intro t h1
    by_contra hc
    push Not at hc
    obtain ⟨q, e⟩ := (IsAlgClosed.splits (Dm a)).dvd_of_roots_le_roots (g := D t) h0.ne
      (Multiset.le_iff_count.2 fun θ => by simpa only [count_roots] using hc θ)
    simp only [big, mem_sdiff, mem_erase, mem_filter, mem_univ, true_and, and_true] at h1
    have hq : q ≠ 0 := right_ne_zero_of_mul (e ▸ (ht t).ne)
    rw [e, natDegree_mul h0.ne hq] at h1
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (show q.natDegree = 0 by omega)
    have hc0 : c ≠ 0 := C_ne_zero.1 hq
    have f := (ht t).smul (inv_ne_zero hc0)
    rw [e, mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, mul_one] at f
    have h2 : algebraMap K E t ≠ 0 := by simpa using h1.1
    have g := f.comb h0 (1 / algebraMap K E t) (-1 / algebraMap K E t)
    rw [show _ • (a.1 + _) + _ • a.1 = V by
      funext c x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring] at g
    exact hn ⟨_, g.mono hw⟩
  choose! θ hθ using key
  have aux : ∀ t t' x, t ≠ t' → (D t).rootMultiplicity x ≤ (D t').rootMultiplicity x →
      (Dm a).rootMultiplicity x ≤ (D t').rootMultiplicity x := by
    intro t t' x hne hle
    obtain ⟨F, e, hF⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (D t) (ht t).ne x
    obtain ⟨G, e'⟩ := (pow_dvd_pow _ hle).trans (pow_rootMultiplicity_dvd (D t') x)
    have hF0 : F ≠ 0 := fun h => hF (h ▸ dvd_zero _)
    have a1 := natDegree_le_of_dvd (Dvd.intro_left _ e.symm) (ht t).ne
    have a2 := natDegree_le_of_dvd (Dvd.intro_left _ e'.symm) (ht t').ne
    have a3 := (ht t).degD; have a4 := (ht t').degD
    have := (line t' t hne.symm (G := F) (G' := G) (d := r) hF0 (by
      linear_combination F * e' - G * e) (by omega) (by omega) le_rfl).1
    have := rootMultiplicity_le_rootMultiplicity_of_dvd (mul_ne_zero hF0 (ht t').ne) this x
    rwa [rootMultiplicity_mul (mul_ne_zero hF0 (ht t').ne),
      rootMultiplicity_eq_zero (mt dvd_iff_isRoot.2 hF), zero_add] at this
  have h1 := card_le_card_of_injOn (s := univ.erase 0 \ big) (t := (Dm a).roots.toFinset) θ
    (fun t h1 => by
      simpa [h0.ne] using (rootMultiplicity_pos h0.ne).1 ((Nat.zero_le _).trans_lt (hθ t h1)))
    fun t h1 t' h2 e => by_contra fun hne => by
      have a1 := hθ t h1; have a2 := hθ t' h2
      have a3 := aux t t' (θ t') hne; have a4 := aux t' t (θ t') (Ne.symm hne)
      rw [e] at a1
      omega
  have h2 := (Multiset.toFinset_card_le _).trans (card_roots' (Dm a))
  have h3 := le_card_sdiff big (univ.erase 0)
  rw [card_erase_of_mem (mem_univ _), card_univ] at h3
  omega
end PolyMultLevels
end

-- ===== module PolyMultipliers.ProductSpaces =====
section
/-! Product spaces, directions, polynomials from coefficients. -/
open Polynomial Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
section
variable {α β β' : Type} [Fintype α] [Fintype β] [Fintype β']
lemma Pr_prod_mono {E : α × β → Prop} {E' : α × β' → Prop}
    (h : ∀ a, Pr (fun b => E (a, b)) ≤ Pr fun b => E' (a, b)) : Pr E ≤ Pr E' := by
  rw [Pr_prod, Pr_prod]
  gcongr with a
  exact h a

lemma Pr_swap (E : α × β → Prop) : Pr E = Pr fun c : β × α => E c.swap :=
  (Pr_equiv (Equiv.prodComm β α) E).symm

lemma Pr_snd_eq [Nonempty α] (E : β → Prop) : Pr (fun c : α × β => E c.2) = Pr E := by
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Pr_prod]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ this]

lemma Pr_both {E : α → Prop} {E' : β → Prop} : Pr (fun c : α × β => E c.1 ∧ E' c.2) ≤ Pr E * Pr E' := by
  simpa using Pr_prod_le (E := fun c : α × β => E c.1 ∧ E' c.2) (Bad := E) (Pr_nonneg E') le_rfl
    (fun _ _ => Pr_mono fun _ h => h.2) fun _ h => (Pr_false fun _ h' => h h'.1).le

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [AddCommGroup α] [AddCommGroup β]
/-- an affine condition is no likelier than its homogeneous form along a direction -/
lemma Pr_dir (ι : β → α) (hι : ∀ p q, ι (p + q) = ι p + ι q) (f : α → V)
    (hf : ∀ x y, f (x + y) = f x + f y) (N : Submodule E V) (b : V) :
    Pr (fun x => b + f x ∈ N) ≤ Pr fun p => f (ι p) ∈ N := by
  rw [← Pr_snd_eq (α := β), ← Pr_equiv (Equiv.prodShear (Equiv.refl β) fun p => Equiv.addRight (ι p)),
    Pr_swap]
  refine Pr_prod_le' (Pr_nonneg _) fun x => ?_
  show Pr (fun p => b + f (x + ι p) ∈ N) ≤ _
  by_cases h : ∃ p, b + f (x + ι p) ∈ N
  · obtain ⟨p₀, h⟩ := h
    rw [← Pr_equiv (Equiv.addRight p₀)]
    refine Pr_mono fun p hp => ?_
    have := N.sub_mem hp h
    simp only [Equiv.coe_addRight, hι, hf] at this
    convert this using 1
    abel
  · exact (Pr_false fun p hp => h ⟨p, hp⟩).trans_le (Pr_nonneg _)
end

variable {K : Type} [Field K] {ρ e r : ℕ}
lemma poly_add (c c' : Fin ρ → K) : poly (c + c') = poly c + poly c' := by
  simp [poly, add_mul, sum_add_distrib]
lemma poly_smul (a : K) (c : Fin ρ → K) : poly (a • c) = C a * poly c := by
  simp [poly, mul_sum, mul_assoc]
lemma poly_degree (c : Fin ρ → K) : (poly c).degree < ρ := degree_sum_fin_lt c
lemma poly_inj : Function.Injective (poly : (Fin ρ → K) → K[X]) := fun c c' h => funext fun j => by
  simpa [poly, coeff_X_pow, Fin.val_inj] using congrArg (fun p => p.coeff j) h

end PolyMultLevels
end

-- ===== module PolyMultipliers.LateMultipliers =====
section
/-! Tools for multipliers drawn late. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B F I W O St Ch : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W]
  [Fintype Ch] {Dom : Finset B} {μ H : ℕ}

lemma rbr_scale {ι : Type} {A : Finset ι} {ℓ : ℕ} (hA : A.card ≤ ℓ) {good : ι → O → Prop} (π : Proto O)
    (h : ∀ i ∈ A, π.RBR (good i)) : (π.times ℓ).RBR fun o => ∀ i ∈ A, good i o := by
  induction π with
  | done o => exact h
  | send _ _ ih => exact fun m => ih m fun i hi => h i hi m
  | coin ε C next ih =>
    have h' : ∀ i ∈ A, ∃ bad : C → Prop, Pr bad ≤ ε ∧ ∀ c, ¬ bad c → (next c).RBR (good i) := h
    choose! bad b1 b2 using h'
    refine ⟨fun c => ∃ i ∈ A, bad i c, (Pr_union A bad b1).trans ?_,
      fun c hc => ih c fun i hi => b2 i hi c fun hb => hc ⟨i, hi, hb⟩⟩
    push_cast
    gcongr

/-- the second polynomial for a denominator `n(σ) D` -/
theorem second_sound_masked (σ : Split B B I μ) {c d : ℕ} {n D : B[X]} {P : W → B[X]} (hn : n ≠ 0)
    (hc : n.natDegree ≤ c) (hD : D ≠ 0) (hd : D.natDegree ≤ d)
    (hP : ∀ i, (P i).degree < (μ * H + c * μ + d : ℕ)) (y : W × I → F) {h : F[X]} (hh : h.degree < H)
    (hne : rat h ≠ foldRat y fun j => σ.cmpRat (rat (P j.1) / rat (aeval σ.sg n * D)) j.2) :
    ∃ bad : Finset F, bad.card ≤ H + c + d - 1 ∧ ∀ ζ ∉ bad, ∀ d' Φ Mu, Realises σ ζ y d' Φ Mu →
      ∀ g, Φ g = h.eval ζ → rat g ≠ ∑ i, rat (Mu i) * (rat (P i) / rat (aeval σ.sg n * D)) := by
  have hs := σ.aeval_ne hn
  obtain ⟨bad, b1, b2⟩ := second_sound σ (H := H + c) hD hd (fun i => by
      rw [mul_add, mul_comm μ c]; exact hP i)
    (φ := fun j => rat n * σ.cmpRat (rat (P j.1) / rat (aeval σ.sg n * D)) j.2) (fun i => by
      have := σ.asmRat_cmpRat (rat (P i) / rat (aeval σ.sg n * D))
      simp only [Split.asmRat, subst_eq σ.sg_pos, map_mul (substHom _), substHom_rat,
        mul_left_comm _ (rat (aeval σ.sg n)), ← mul_sum] at this ⊢
      have a := rat_ne hs
      have b := rat_ne hD
      rw [this, show rat (aeval σ.sg n * D) = rat (aeval σ.sg n) * rat D from map_mul _ _ _]
      field_simp)
    y (h := n.map (algebraMap B F) * h) (deg_mul_lt (natDegree_map_le.trans hc) hh le_rfl)
    fun e => hne (mul_left_cancel₀ (rat_ne (map_ne_zero (f := algebraMap B F) hn)) (by
      have hX : 0 < (X : F[X]).natDegree := by simp
      refine ((map_mul _ _ _).symm.trans e).trans ?_
      simp only [foldRat, subst_eq hX, map_mul (substHom _), substHom_rat, aeval_X_left_eq_map, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _))
  refine ⟨bad, by simpa using b1, fun ζ hζ d' Φ Mu hR g hg e => b2 ζ hζ d' Φ Mu hR
    (aeval σ.sg n * g) (by rw [hR.semi, hg, eval_mul, eval_map_algebraMap]) ?_⟩
  rw [rat_eq_iff (mul_ne_zero hs hD)] at e
  rw [rat_eq_iff hD, ← e]
  ring

variable [FiniteDimensional B F] (σ : Split B B I μ)
lemma mask_deg (ζ : F) : (aeval σ.sg (minpoly B ζ)).natDegree ≤ finrank B F * μ := by
  rw [natDegree_aeval, σ.deg]
  exact Nat.mul_le_mul_right _ (minpoly.natDegree_le _)

lemma mask_ne (ζ : F) : aeval σ.sg (minpoly B ζ) ≠ 0 := σ.aeval_ne (minpoly.ne_zero_of_finite B ζ)

lemma mask_root {ζ : F} (h : ζ ∉ Set.range (algebraMap B F)) (x : Dom) :
    ev (aeval σ.sg (minpoly B ζ)) x ≠ 0 := fun e =>
  h ⟨_, minpoly.root (IsIntegral.of_finite B ζ) (y := σ.sg.eval x.1) (by
    simpa [ev, ← comp_eq_aeval, eval_comp] using e)⟩

variable {σ} in
lemma Realises.late {ζ : F} {y : W × I → F} {t : ℕ} {Φ : B[X] → F} {Mu z : W → B[X]}
    (h : Realises σ ζ y (finrank B F * μ + t) Φ Mu) (hz : ∀ i, (z i).natDegree ≤ t) :
    Realises σ ζ y (finrank B F * μ + t) Φ fun i => Mu i + aeval σ.sg (minpoly B ζ) * z i :=
  ⟨h.add, h.semi, fun i => natDegree_add_le_of_degree_le (h.deg i)
    (natDegree_mul_le_of_le (mask_deg σ ζ) (hz i)), fun i u => by
      rw [add_mul, h.add, h.weight, mul_assoc, h.semi, minpoly.aeval, zero_mul, add_zero]⟩

lemma Frac.unmask {k δ d : ℕ} {S : Finset Dom} {U : W → Dom → B} {m D : B[X]} {P : W → B[X]}
    (h : Frac (k + δ) d S (fun i x => ev m x * U i x) D P) (m0 : m ≠ 0) (hm : m.natDegree ≤ δ) :
    Frac k (δ + d) S U (m * D) P :=
  ⟨mul_ne_zero m0 h.ne, natDegree_mul_le_of_le hm h.degD, fun i => add_assoc k δ d ▸ h.degP i,
    fun i x hx => by rw [← h.eq i x hx, ev_mul]; ring⟩

end PolyMultLevels
end

-- ===== module PolyMultipliers.LightTuples =====
section
/-! Light tuples: a fixed tuple of fractions rarely survives. -/
open Polynomial Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B W : Type} [Field B] [Fintype W] {Dom : Finset B} {e : ℕ}

lemma poly_coeffs {p : B[X]} (hp : p.degree < e) : poly (fun j : Fin e => p.coeff j) = p :=
  (sum_fin (fun n a => C a * X ^ n) (by simp) hp).trans (sum_C_mul_X_pow_eq _)

/-- a common denominator without a common root -/
lemma lowest_terms (φ : W → RatFunc B) : ∃ (D : B[X]) (P : W → B[X]), D ≠ 0 ∧
    (∀ a, φ a = rat (P a) / rat D) ∧
    ∀ α : AlgebraicClosure B, aeval α D = 0 → (fun a => aeval α (P a)) ≠ 0 := by
  have ex : ∃ n, ∃ (D : B[X]) (P : W → B[X]), D.natDegree = n ∧ D ≠ 0 ∧
      ∀ i, φ i = rat (P i) / rat D :=
    let ⟨D, P, h1, h2⟩ := common_denom φ; ⟨_, D, P, rfl, h1.ne_zero, h2⟩
  obtain ⟨D, P, hn, hD, hP⟩ := Nat.find_spec ex
  refine ⟨D, P, hD, hP, fun α h0 h1 => ?_⟩
  have hi : IsIntegral B α := Algebra.IsIntegral.isIntegral α
  obtain ⟨D', e⟩ := minpoly.dvd B α h0
  choose P' hP' using fun a => minpoly.dvd B α (congrFun h1 a)
  have hD' : D' ≠ 0 := fun h0 => hD (by rw [e, h0, mul_zero])
  refine Nat.find_min ex (m := D'.natDegree) ?_ ⟨D', P', rfl, hD', fun i => ?_⟩
  · rw [← hn, e, natDegree_mul (minpoly.ne_zero hi) hD']
    exact Nat.lt_add_of_pos_left (minpoly.natDegree_pos hi)
  · rw [hP i, hP' i, e, rat, rat, map_mul, map_mul, mul_div_mul_left _ _ (rat_ne (minpoly.ne_zero hi))]

variable [Fintype B]

lemma Pr_poly_onto {A : Type} [AddCommGroup A] [Fintype A] (f : (W → B[X]) → A)
    (hf : ∀ q q', f (q + q') = f q + f q') (onto : ∀ v, ∃ q : W → B[X], (∀ a, (q a).degree < e) ∧ f q = v)
    (v : A) : Pr (fun z : W → Fin e → B => f (fun a => poly (z a)) = v) = 1 / Fintype.card A := by
  refine Pr_onto (AddMonoidHom.mk' (fun z : W → Fin e → B => f fun a => poly (z a)) fun z z' => ?_)
    (fun v => ?_) v
  · rw [← hf]
    exact congrArg f (_root_.funext fun a => poly_add _ _)
  · obtain ⟨q, h1, h2⟩ := onto v
    exact ⟨fun a j => (q a).coeff j, (congrArg f (_root_.funext fun a => poly_coeffs (h1 a))).trans h2⟩

/-- the events "`ψ(x)·w_x = 0`" are `e`-wise independent -/
theorem accidental {J : ℕ} (heJ : e ≤ J + 1) (M : W → B[X]) {m : B[X]} (hm : ∀ x : Dom, ev m x ≠ 0)
    (w : Dom → W → B) :
    Pr (fun z : W → Fin e → B =>
      J < #{x : Dom | w x ≠ 0 ∧ ∑ a, ev (lateMult M m z a) x * w x a = 0}) ≤
      (Dom.card).choose e * (1 / Fintype.card B) ^ e / (J + 1).choose e := by
  refine (Pr_count (powersetCard e univ) (fun (T : Finset Dom) (z : W → Fin e → B) =>
    ∀ x ∈ T, w x ≠ 0 ∧ ∑ a, ev (lateMult M m z a) x * w x a = 0) (Nat.choose_pos heJ)
    fun z hz => ?_).trans ?_
  · refine (Nat.choose_le_choose e hz).trans ?_
    rw [← card_powersetCard]
    refine card_le_card fun T hT => ?_
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hT ⊢
    exact ⟨hT.2, fun x hx => by simpa using hT.1 hx⟩
  gcongr
  refine (sum_le_card_nsmul _ _ ((1 / Fintype.card B : ℝ) ^ e) fun T hT => ?_).trans_eq (by simp)
  have hT := (mem_powersetCard.1 hT).2
  by_cases h : ∀ x ∈ T, w x ≠ 0
  swap
  · exact (Pr_false fun z hz => h fun x hx => (hz x hx).1).trans_le (by positivity)
  choose a ha using fun x : T => Function.ne_iff.1 (h x x.2)
  have hi : Set.InjOn (fun x : T => (x.1 : B)) (univ : Finset T) :=
    (Subtype.val_injective.comp Subtype.val_injective).injOn
  have := Pr_poly_onto (e := e) (fun (q : W → B[X]) (x : T) => ∑ a, ev m x.1 * ev (q a) x.1 * w x a)
    (fun q q' => by funext x; simp [mul_add, add_mul, sum_add_distrib]) (fun v => ⟨fun b =>
      Lagrange.interpolate univ (fun x : T => (x.1 : B))
        fun x => if b = a x then v x / (ev m x.1 * w x (a x)) else 0, fun b => by
          simpa [hT] using Lagrange.degree_interpolate_lt _ hi, by
      funext x
      have h1 := hm x.1
      have h2 : w x (a x) ≠ 0 := ha x
      have h3 : ∀ r : T → B, ev (Lagrange.interpolate univ (fun x : T => (x.1 : B)) r) x.1 = r x :=
        fun r => Lagrange.eval_interpolate_at_node r hi (mem_univ x)
      simp only [h3, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq', mem_univ, ite_true]
      field_simp⟩) fun x => -∑ a, ev (M a) x.1 * w x a
  rw [Fintype.card_fun, Fintype.card_coe, hT, Nat.cast_pow, ← one_div_pow] at this
  refine le_trans ?_ this.le
  apply Pr_mono
  intro z hz
  funext x
  have := (hz x x.2).2
  simp only [lateMult, ev_add, ev_mul, add_mul, sum_add_distrib] at this
  exact eq_neg_of_add_eq_zero_right this

lemma avoid_vectors {Ω : Type} [Field Ω] [Algebra B Ω] (Vs : Finset (W → Ω)) (h0 : ∀ v ∈ Vs, v ≠ 0)
    (h : Vs.card < Fintype.card B) : ∃ l : W → B, ∀ v ∈ Vs, ∑ a, l a • v a ≠ 0 := by
  have := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt (univ : Finset Vs)
    (fun v => LinearMap.ker (Fintype.linearCombination B v.1)) (fun v e => h0 v v.2 (by
      funext a
      have : Pi.single a 1 ∈ LinearMap.ker (Fintype.linearCombination B v.1) := e ▸ Submodule.mem_top
      simpa using this)) (by simpa using h)
  obtain ⟨l, -, hl⟩ := Set.exists_of_ssubset this
  simp only [mem_univ, Set.iUnion_true, Set.mem_iUnion, not_exists] at hl
  exact ⟨l, fun v hv e => hl ⟨v, hv⟩ e⟩

/-- a tuple of weight at least `c` gives a polynomial of low degree with probability `Q^(-c)` -/
lemma heavy {c k' : ℕ} (h0 : 0 < c) (he : c ≤ e) (hQ : c < Fintype.card B) (M : W → B[X]) {m D : B[X]}
    {P : W → B[X]} (m0 : m ≠ 0) (hD : D ≠ 0)
    (hco : ∀ α : AlgebraicClosure B, aeval α D = 0 → (fun a => aeval α (P a)) ≠ 0)
    (h : ¬ (D.natDegree ≤ c - 1 ∧ ∀ a, (P a).degree < (k' + (c - 1) : ℕ))) :
    Pr (fun z : W → Fin e → B => ∃ G : B[X], G.degree < (k' + e - 1 : ℕ) ∧
      m * D * G = ∑ a, lateMult M m z a * P a) ≤ (1 / Fintype.card B) ^ c := by
  let φ := algebraMap B (AlgebraicClosure B)
  have hr : (D.map φ).roots.card = D.natDegree :=
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (natDegree_map _)
  obtain ⟨l, s, s1, s2, s3, s4⟩ : ∃ (l : W → B) (s : Multiset (AlgebraicClosure B)), s.card ≤ c ∧
      s ≤ (D.map φ).roots ∧ (∀ α ∈ s, aeval α (∑ a, l a • P a) ≠ 0) ∧ (s.card < c →
        s.card = D.natDegree ∧ ∃ n, k' + (c - 1) ≤ n ∧ (∑ a, l a • P a).coeff n ≠ 0) := by
    have hv : ∀ s ≤ (D.map φ).roots, ∀ v ∈ s.toFinset.image fun α a => aeval α (P a), v ≠ 0 := by
      intro s hs v hv
      obtain ⟨α, hα, rfl⟩ := mem_image.1 hv
      have := (mem_roots (map_ne_zero hD)).1 (Multiset.mem_of_le hs (Multiset.mem_toFinset.1 hα))
      exact hco α (by rwa [IsRoot, eval_map_algebraMap] at this)
    by_cases hc : c ≤ D.natDegree
    · obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < (Multiset.powersetCard c
        (D.map φ).roots).card by rw [Multiset.card_powersetCard, hr]; exact Nat.choose_pos hc)
      obtain ⟨a1, a2⟩ := Multiset.mem_powersetCard.1 hs
      obtain ⟨l, hl⟩ := avoid_vectors (B := B) _ (hv s a1)
        ((card_image_le.trans (Multiset.toFinset_card_le _)).trans_lt (by omega))
      exact ⟨l, s, a2.le, a1, fun α hα => by
        simpa using hl _ (mem_image_of_mem _ (Multiset.mem_toFinset.2 hα)), by omega⟩
    · obtain ⟨a, n, hn, ha⟩ : ∃ a n, k' + (c - 1) ≤ n ∧ (P a).coeff n ≠ 0 := by
        by_contra hn
        push Not at hn
        exact h ⟨by omega, fun a => (degree_lt_iff_coeff_zero _ _).2 (hn a)⟩
      obtain ⟨l, hl⟩ := avoid_vectors (B := B) (insert (fun a => φ ((P a).coeff n))
        ((D.map φ).roots.toFinset.image fun α a => aeval α (P a))) (fun v h =>
          (mem_insert.1 h).elim (fun e e' => ha (by simpa [e] using congrFun e' a)) (hv _ le_rfl v))
        ((card_insert_le _ _).trans_lt (by
          have := (card_image_le (f := fun α a => aeval α (P a))).trans
            (Multiset.toFinset_card_le (D.map φ).roots)
          omega))
      refine ⟨l, _, by omega, le_rfl, fun α hα => by simpa using hl _ (mem_insert_of_mem
        (mem_image_of_mem _ (Multiset.mem_toFinset.2 hα))), fun _ => ⟨hr, n, hn, fun e => ?_⟩⟩
      refine hl _ (mem_insert_self _ _) ?_
      have := congrArg φ e
      simpa [φ, Algebra.smul_def] using this
  generalize hV : ∑ a, l a • P a = V at s3 s4
  let ex : Fin c → ℕ := fun i => if i < s.card then i else e - c + i
  have hex : ex.Injective := fun i j h => Fin.ext (by simp only [ex] at h; split_ifs at h <;> omega)
  let q : (Fin c → B) → B[X] := fun p => ∑ i, monomial (ex i) (p i)
  have hq : ∀ p, (q p).degree < e := fun p => deg_sum_lt _ fun i _ =>
    (degree_monomial_le _ _).trans_lt (by
      have := i.2
      exact_mod_cast (by simp only [ex]; split_ifs <;> omega : ex i < e))
  have h1 := Pr_dir (fun (p : Fin c → B) a (j : Fin e) => (l a • q p).coeff j) (fun p p' => by
      funext a j; simp [q, sum_add_distrib])
    (fun z : W → Fin e → B => ∑ a, m * poly (z a) * P a) (fun z z' => by
      simp [poly_add, mul_add, add_mul, sum_add_distrib])
    ((degreeLT B (k' + e - 1)).map (LinearMap.mulLeft B (m * D))) (∑ a, M a * P a)
  refine le_trans ?_ (h1.trans ((Pr_le_of_card (n := 1) (card_le_one_iff_subset_singleton.2
    ⟨0, fun p hp => mem_singleton.2 (by_contra fun hp0 => ?_)⟩)).trans_eq (by simp)))
  · apply Pr_mono
    rintro z ⟨G, g1, g2⟩
    exact ⟨G, mem_degreeLT.2 g1, g2.trans (by simp only [lateMult, add_mul, sum_add_distrib])⟩
  simp only [mem_filter, mem_univ, true_and] at hp
  obtain ⟨G, g1, g2⟩ := hp
  have e1 : D * G = q p * V := by
    refine mul_left_cancel₀ m0 ?_
    rw [← mul_assoc, ← hV, mul_sum, mul_sum]
    refine Eq.trans g2 (sum_congr rfl fun a _ => ?_)
    rw [poly_coeffs ((degree_smul_le _ _).trans_lt (hq p))]
    simp [mul_assoc]
  have hq0 : q p ≠ 0 := fun e => hp0 (_root_.funext fun i => by
    simpa [q, coeff_monomial, Finsupp.single_apply, hex.eq_iff] using congrArg (fun p => p.coeff (ex i)) e)
  have hV0 : V ≠ 0 := by
    rintro rfl
    rcases s1.eq_or_lt with h | h
    · obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.1 (h ▸ h0)
      exact s3 α hα (map_zero _)
    · obtain ⟨-, n, -, hn⟩ := s4 h
      exact hn (coeff_zero _)
  have hG : G ≠ 0 := right_ne_zero_of_mul (e1 ▸ mul_ne_zero hq0 hV0)
  have h2 : s.card ≤ (q p).natDegree := by
    refine (Multiset.card_le_card (t := ((q p).map φ).roots) (Multiset.le_iff_count.2 fun α => ?_)).trans
      ((card_roots' _).trans natDegree_map_le)
    by_cases hα : α ∈ s
    swap
    · simp [hα]
    have hne := mul_ne_zero (map_ne_zero (f := φ) hq0) (map_ne_zero (f := φ) hV0)
    have := rootMultiplicity_le_rootMultiplicity_of_dvd (p := D.map φ) hne
      ⟨G.map φ, by rw [← Polynomial.map_mul, ← e1, Polynomial.map_mul]⟩ α
    rw [rootMultiplicity_mul hne, rootMultiplicity_eq_zero (p := V.map φ) (by
      rw [IsRoot, eval_map_algebraMap]; exact s3 α hα), add_zero] at this
    rw [count_roots]
    exact (Multiset.le_iff_count.1 s2 α).trans ((count_roots _).trans_le this)
  obtain ⟨i, hi⟩ : ∃ i, ex i = (q p).natDegree := by
    by_contra hn
    push Not at hn
    refine leadingCoeff_ne_zero.2 hq0 ?_
    rw [leadingCoeff]
    generalize (q p).natDegree = n at hn
    simp [q, coeff_monomial, hn]
  have h3 := i.2
  have h4 := ((deg_lt_iff _ _).1 (mem_degreeLT.1 g1)).resolve_left hG
  have h5 := congrArg natDegree e1
  rw [natDegree_mul hD hG, natDegree_mul hq0 hV0] at h5
  simp only [ex] at hi
  split_ifs at hi with h6
  · omega
  obtain ⟨h7, n, h8, h9⟩ := s4 (by omega)
  have := le_natDegree_of_ne_zero h9
  omega

theorem light {F T : Type} [Field F] [Fintype F] [Algebra B F] {c k' As J : ℕ} (hc : finrank B F = c)
    (he : c ≤ e) (hQ : c < Fintype.card B) (heJ : e ≤ J + 1)
    (hJ : ((Dom.card).choose e * (1 / Fintype.card B) ^ e / (J + 1).choose e : ℝ) ≤ 1 / Fintype.card F)
    (U : W → Dom → B) {χ : T → F} (hχ : ∀ j, IsGenerator B (χ j)) (υ : W → T → F) (M : W → B[X])
    {m : B[X]} (m0 : m ≠ 0) (hm : ∀ x : Dom, ev m x ≠ 0) (hmχ : ∀ j, aeval (χ j) m ≠ 0)
    (φ : W → RatFunc B) (hφ : ¬ ∃ S D P, As - J ≤ S.card ∧
      Frac k' (c - 1) S (fun a x => ev m x * U a x) D P ∧ (∀ a, φ a = rat (P a) / rat (m * D)) ∧
      ∀ a j, aeval (χ j) (P a) = υ a j * aeval (χ j) (m * D)) :
    Pr (fun z : W → Fin e → B => ∃ G, rat G = ∑ a, rat (lateMult M m z a) * φ a ∧
      Survives U (k' + e - 1) As χ υ (lateMult M m z) G) ≤ 1 / Fintype.card F := by
  obtain ⟨D, P, hD, h1, hco⟩ := lowest_terms fun a => rat m * φ a
  have h2 : ∀ a, φ a = rat (P a) / rat (m * D) := fun a => by
    rw [show rat (m * D) = rat D * rat m from (map_mul _ _ _).trans (mul_comm _ _), ← div_div, ← h1 a,
      mul_div_cancel_left₀ _ (rat_ne m0)]
  simp only [h2, rat_eq_iff (mul_ne_zero m0 hD)]
  by_cases h3 : D.natDegree ≤ c - 1 ∧ ∀ a, (P a).degree < (k' + (c - 1) : ℕ)
  swap
  · refine le_trans ?_ ((heavy (hc ▸ finrank_pos) he hQ M m0 hD hco h3).trans_eq (by
      rw [Module.card_eq_pow_finrank (K := B) (V := F), hc, Nat.cast_pow, one_div_pow]))
    apply Pr_mono
    exact fun z ⟨G, g1, g2⟩ => ⟨G, g2.1, g1⟩
  let w : Dom → W → B := fun x a => ev (P a) x - ev D x * (ev m x * U a x)
  let Fit : Finset Dom := {x | w x = 0}
  by_cases h4 : As - J ≤ Fit.card
  swap
  · refine le_trans ?_ ((accidental heJ M hm w).trans hJ)
    apply Pr_mono
    rintro z ⟨G, g1, -, -, g2⟩
    have h5 := le_card_sdiff Fit (passing univ U (lateMult M m z) G)
    refine lt_of_lt_of_le (by omega)
      (card_le_card (s := passing univ U (lateMult M m z) G \ Fit) fun x hx => ?_)
    simp only [Fit, passing, mem_sdiff, mem_filter, mem_univ, true_and] at hx ⊢
    refine ⟨hx.2, ?_⟩
    have := congrArg (ev · x) g1
    simp only [ev_mul, ev_sum, hx.1, mul_sum] at this
    simp only [w, mul_sub, sum_sub_distrib, ← this, sub_eq_zero]
    exact sum_congr rfl fun a _ => by ring
  obtain ⟨a, j, h5⟩ : ∃ a j, aeval (χ j) (P a) - υ a j * aeval (χ j) (m * D) ≠ 0 := by
    by_contra hn
    push Not at hn
    refine hφ ⟨_, D, P, h4, ⟨hD, h3.1, h3.2, fun a x hx => ?_⟩, h2, fun a j => sub_eq_zero.1 (hn a j)⟩
    simp only [Fit, mem_filter, mem_univ, true_and] at hx
    exact (sub_eq_zero.1 (congrFun hx a)).symm
  have := Pr_poly_onto (e := e) (fun q : W → B[X] => ∑ a, aeval (χ j) m * aeval (χ j) (q a) *
      (aeval (χ j) (P a) - υ a j * aeval (χ j) (m * D)))
    (fun q q' => by simp only [Pi.add_apply, map_add, mul_add, add_mul, sum_add_distrib])
    (fun v => ⟨fun b => if b = a then rep B (χ j)
      (v / (aeval (χ j) m * (aeval (χ j) (P a) - υ a j * aeval (χ j) (m * D)))) else 0, fun b => by
        dsimp only
        split_ifs
        · exact deg_lt_mono (rep_spec (hχ j) _).1 (by omega)
        · simp, by
      have := hmχ j
      simp only [apply_ite (aeval (χ j)), map_zero, (rep_spec (hχ j) _).2, mul_ite, ite_mul, mul_zero,
        zero_mul, sum_ite_eq', mem_univ, ite_true]
      field_simp⟩)
    (-∑ a, aeval (χ j) (M a) * (aeval (χ j) (P a) - υ a j * aeval (χ j) (m * D)))
  refine le_trans ?_ this.le
  apply Pr_mono
  rintro z ⟨G, g1, -, g2, -⟩
  have := congrArg (aeval (χ j)) g1
  rw [map_mul, g2 j, map_sum, mul_sum, eq_comm, ← sub_eq_zero, ← sum_sub_distrib] at this
  rw [eq_neg_iff_add_eq_zero, ← sum_add_distrib, ← this]
  exact sum_congr rfl fun a _ => by simp only [lateMult, map_add, map_mul]; ring
end PolyMultLevels
end

-- ===== module PolyMultipliers.NonzeroDeterminants =====
section
/-! Counting tuples of survivors with a nonzero determinant. -/
open Polynomial Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
section
variable {α β : Type} [Fintype α] [Fintype β]

lemma markov_prod (E : α × β → Prop) {ε : ℝ} (hε : 0 < ε) :
    Pr (fun a => ε ≤ Pr fun b => E (a, b)) ≤ Pr E / ε := by
  rw [le_div_iff₀ hε, Pr_prod E, Pr_eq_sum, div_mul_eq_mul_div, sum_mul]
  gcongr with a
  split_ifs with h
  · rwa [one_mul]
  · rw [zero_mul]; exact Pr_nonneg _

lemma Pr_prod_ge {G : α → Prop} {E : α × β → Prop} {p : ℝ} (hp : 0 < p)
    (h : ∀ a, G a → p ≤ Pr fun b => E (a, b)) : Pr G * p ≤ Pr E :=
  (le_div_iff₀ hp).1 ((Pr_mono h).trans (markov_prod E hp))

lemma Pr_some [Nonempty β] (E : α × β → Prop) :
    Pr (fun a => ∃ b, E (a, b)) * (1 / Fintype.card β) ≤ Pr E := by
  refine Pr_prod_ge (by positivity) ?_
  rintro a ⟨b, h⟩
  rw [Pr]
  gcongr
  exact_mod_cast card_pos.2 ⟨b, by simpa using h⟩

lemma many_indep_tuples {E V : Type} [Field E] [AddCommGroup V] [Module E V] (P : α → Prop)
    (v : α → V) {b : ℝ} (hb : 0 < b)
    (h : ∀ N : Submodule E V, N ≠ ⊤ → b ≤ Pr fun a => P a ∧ v a ∉ N) : ∀ i ≤ finrank E V,
      b ^ i ≤ Pr fun t : Fin i → α => (∀ j, P (t j)) ∧ LinearIndependent E fun j => v (t j) := by
  intro i
  induction i with
  | zero => exact fun _ => by simp [Pr]
  | succ i ih =>
    intro hi
    rw [pow_succ, ← Pr_equiv (Fin.consEquiv fun _ => α), Pr_swap]
    refine (mul_le_mul_of_nonneg_right (ih (by omega)) hb.le).trans (Pr_prod_ge hb fun t ht => ?_)
    refine (h (Submodule.span E (Set.range fun j => v (t j))) fun e => ?_).trans ?_
    · have := finrank_range_le_card (R := E) fun j => v (t j)
      rw [Set.finrank, e, finrank_top, Fintype.card_fin] at this
      omega
    · apply Pr_mono
      intro a ha
      refine ⟨fun j => Fin.cases ha.1 ht.1 j, ?_⟩
      have := (linearIndependent_finCons (x := v a)).2 ⟨ht.2, ha.2⟩
      convert this using 1
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
end

variable {B F : Type} [Field B] [Field F] [Algebra B F] {Dom : Finset B}

lemma enumerate {A : Set B[X]} {n L : ℕ} (h : A.encard ≤ L) (hd : ∀ G ∈ A, G.degree < n) :
    ∃ en : Fin L → B[X], (∀ i, (en i).degree < n) ∧ ∀ G ∈ A, ∃ i, en i = G := by
  have hf := Set.finite_of_encard_le_coe h
  rw [hf.encard_eq_coe_toFinset_card, Nat.cast_le] at h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := hf.toFinset) (β := Fin L) (by simpa using h)
  refine ⟨Function.extend f Subtype.val 0, fun i => ?_, fun G hG =>
    ⟨f ⟨G, hf.mem_toFinset.2 hG⟩, f.injective.extend_apply _ _ _⟩⟩
  by_cases hi : ∃ a, f a = i
  · obtain ⟨a, rfl⟩ := hi
    rw [f.injective.extend_apply]
    exact hd _ (hf.mem_toFinset.1 a.2)
  · rw [Function.extend_apply' _ _ _ hi]
    simp

lemma Pr_all_roots {p : B[X]} (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree ≤ d) (Z : Finset F) (τ : ℕ) :
    Pr (fun χ : Fin τ → Z => ∀ j, aeval (χ j : F) p = 0) ≤ ((d : ℝ) / Z.card) ^ τ := by
  have h1 : Pr (fun x : Z => aeval (x : F) p = 0) ≤ (d : ℝ) / Z.card := by
    have := Pr_le_of_card (E := fun x : Z => aeval (x : F) p = 0) (n := d)
      ((card_le_card_of_injOn (t := (p.aroots F).toFinset) Subtype.val (fun x hx => by
        simpa [hp] using hx) Subtype.val_injective.injOn).trans ((Multiset.toFinset_card_le _).trans
          ((card_roots' _).trans (natDegree_map_le.trans hd))))
    simpa using this
  refine le_trans ?_ (pow_le_pow_left₀ (Pr_nonneg _) h1 τ)
  rw [← Fin.prod_const, ← Pr_pi]
  convert le_rfl

variable [Fintype B] {c e : ℕ}

lemma flat {W : Type} [Fintype W] [DecidableEq W] (M : W → B[X]) {m : B[X]} (m0 : m ≠ 0)
    {a : W → RatFunc B} (ha : a ≠ 0) :
    Pr (fun z : W → Fin e → B => ∑ i, rat (lateMult M m z i) * a i = 0) ≤ (1 / Fintype.card B) ^ e := by
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 ha
  have := Pr_dir (E := RatFunc B) (fun p : Fin e → B => (Pi.single i₀ p : W → Fin e → B))
    (fun p q => Pi.single_add _ _ _) (fun z : W → Fin e → B => ∑ i, rat (m * poly (z i)) * a i)
    (fun x y => by simp only [Pi.add_apply, poly_add, mul_add, rat, map_add, add_mul, sum_add_distrib]) ⊥ (∑ i, rat (M i) * a i)
  refine le_trans (le_of_eq (Pr_congr fun z => ?_)) (this.trans ?_)
  · simp only [Submodule.mem_bot, lateMult, rat, map_add, add_mul, sum_add_distrib]
  · refine (Pr_le_of_card (n := 1) ((card_le_card (t := {0}) fun p hp => ?_).trans (by simp))).trans_eq
      (by simp)
    simp only [mem_filter, mem_univ, true_and, Submodule.mem_bot] at hp
    rw [sum_eq_single i₀ (fun j _ hj => by simp only [Pi.single_eq_of_ne hj, poly, Pi.zero_apply, map_zero, zero_mul, sum_const_zero, mul_zero, rat]) (fun hn => (hn (mem_univ _)).elim),
      Pi.single_eq_same] at hp
    have h1 : poly p = 0 := by_contra fun h => mul_ne_zero (rat_ne (mul_ne_zero m0 h)) hi hp
    exact mem_singleton.2 (poly_inj (h1.trans (by simp only [poly, Pi.zero_apply, map_zero, zero_mul, sum_const_zero])))

theorem rich {τ N₁ As dψ L₄ : ℕ} {Zt : Type} [Fintype Zt] (U : Fin c → Dom → B)
    (M : Zt → Fin c → B[X]) (m : Zt → B[X]) (m0 : ∀ ζ, m ζ ≠ 0)
    (hd : ∀ ζ (z : Fin c → Fin e → B) a, (lateMult (M ζ) (m ζ) z a).natDegree ≤ dψ) (Z : Finset F)
    (hN : N₁ ≤ As) (hL : pack Dom As N₁ ≤ L₄) {εz εζ β : ℝ} (hz : 0 < εz) (hζ : 0 < εζ)
    (hβ : (1 / Fintype.card B) ^ e ≤ β) :
    Pr (fun χ : Fin τ → Z => εζ < Pr fun ζ : Zt =>
      ∃ (υ : Fin c → Fin τ → F) (Ex : (Fin c → RatFunc B) → Prop),
        (∀ φ, ¬ Ex φ → Pr (fun z : Fin c → Fin e → B => ∃ G,
          rat G = ∑ a, rat (lateMult (M ζ) (m ζ) z a) * φ a ∧
          Survives U N₁ As (fun j => (χ j : F)) υ (lateMult (M ζ) (m ζ) z) G) ≤ β) ∧
        εz + β < Pr fun z : Fin c → Fin e → B => ∃ G,
          Survives U N₁ As (fun j => (χ j : F)) υ (lateMult (M ζ) (m ζ) z) G ∧
          ∀ φ, Ex φ → rat G ≠ ∑ a, rat (lateMult (M ζ) (m ζ) z a) * φ a) ≤
      ((N₁ + c * dψ : ℕ) / Z.card) ^ τ * (L₄ / εz) ^ (c + 1) / εζ := by
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  have hen : ∀ ψ : Fin c → B[X], ∃ en : Fin L₄ → B[X], (∀ i, (en i).degree < N₁) ∧
      ∀ G ∈ {G : B[X] | G.degree < N₁ ∧ As ≤ (passing univ U ψ G).card}, ∃ i, en i = G := fun ψ => by
    let Sψ : Set B[X] := {G : B[X] | G.degree < N₁ ∧ As ≤ (passing univ U ψ G).card}
    have hcard : Sψ.encard ≤ L₄ :=
      (encard_le_pack (A := Sψ) (passing univ U ψ) hN (fun _ h => h.2) fun G hG G' hG' h =>
        sub_eq_zero.1 (eq_zero_of_ev (deg_lt_mono (deg_sub_lt hG.1 hG'.1) h) fun x hx => by
          simp only [passing, mem_inter, mem_filter] at hx
          rw [ev_sub, hx.1.2, hx.2.2, sub_self])).trans (by exact_mod_cast hL)
    exact enumerate hcard fun _ h => h.1
  choose en hen1 hen2 using hen
  rcases Nat.eq_zero_or_pos L₄ with rfl | hL4
  · refine (Pr_false fun χ h => ?_).trans_le (by positivity)
    rw [Pr_false] at h
    · exact absurd h hζ.le.not_gt
    rintro ζ ⟨υ, Ex, -, h2⟩
    rw [Pr_false] at h2
    · linarith
    rintro z ⟨G, hG, -⟩
    exact (hen2 _ G ⟨hG.1, hG.2.2⟩).choose.elim0
  have : Nonempty (Fin L₄) := ⟨⟨0, hL4⟩⟩
  have hL4' : (0 : ℝ) < L₄ := by exact_mod_cast hL4
  obtain ⟨row, hrow⟩ : ∃ row : Zt → (Fin c → Fin e → B) × Fin L₄ → Fin (c + 1) → B[X], ∀ ζ x,
    row ζ x = Fin.cons (en (lateMult (M ζ) (m ζ) x.1) x.2) (lateMult (M ζ) (m ζ) x.1) := ⟨_, fun _ _ => rfl⟩
  let E : ((Fin τ → Z) × Zt) × (Fin (c + 1) → (Fin c → Fin e → B) × Fin L₄) → Prop := fun q =>
    (Matrix.of fun i => row q.1.2 (q.2 i)).det ≠ 0 ∧
      ∀ j, aeval (q.1.1 j : F) (Matrix.of fun i => row q.1.2 (q.2 i)).det = 0
  have hE : Pr E ≤ ((N₁ + c * dψ : ℕ) / Z.card) ^ τ := by
    rw [Pr_swap]
    refine Pr_prod_le' (by positivity) fun t => ?_
    rw [Pr_swap]
    refine Pr_prod_le' (by positivity) fun ζ => ?_
    by_cases h0 : (Matrix.of fun i => row ζ (t i)).det = 0
    · exact (Pr_false fun χ h => h.1 h0).trans_le (by positivity)
    refine le_trans ?_ (Pr_all_roots h0 ?_ Z τ)
    · apply Pr_mono
      exact fun χ h => h.2
    rw [Matrix.det_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans
      ((natDegree_prod_le _ _).trans ?_)
    rw [Fin.sum_univ_succ]
    simp only [Matrix.of_apply, hrow, Fin.cons_zero, Fin.cons_succ]
    exact add_le_add (natDegree_le_of_degree_le (hen1 _ _).le)
      ((sum_le_card_nsmul _ _ _ fun a _ => hd _ _ a).trans_eq (by simp))
  have hb : (0 : ℝ) < εz / L₄ := by positivity
  have h1 := (markov_prod E (pow_pos hb (c + 1))).trans
    (div_le_div_of_nonneg_right hE (pow_pos hb _).le)
  have h2 := (markov_prod (fun q : (Fin τ → Z) × Zt => (εz / L₄) ^ (c + 1) ≤ Pr fun t => E (q, t))
    hζ).trans (div_le_div_of_nonneg_right h1 hζ.le)
  refine le_trans ?_ (h2.trans_eq (by rw [div_eq_mul_inv (_ ^ τ), ← inv_pow, inv_div]))
  apply Pr_mono
  intro χ h
  refine h.le.trans ?_
  apply Pr_mono
  rintro ζ ⟨υ, Ex, h3, h4⟩
  let P : (Fin c → Fin e → B) × Fin L₄ → Prop := fun x =>
    Survives U N₁ As (fun j => (χ j : F)) υ (lateMult (M ζ) (m ζ) x.1) (row ζ x 0) ∧
      ∀ φ, Ex φ → rat (row ζ x 0) ≠ ∑ a, rat (lateMult (M ζ) (m ζ) x.1 a) * φ a
  refine (many_indep_tuples (E := RatFunc B) P (fun x j => rat (row ζ x j)) hb (fun N hN => ?_)
    (c + 1) (by simp)).trans ?_
  · obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top N (lt_top_iff_ne_top.2 hN)
    have key : ∀ x, (fun j => rat (row ζ x j)) ∈ N → rat (row ζ x 0) * f (Pi.single 0 1) +
        ∑ a, rat (lateMult (M ζ) (m ζ) x.1 a) * f (Pi.single a.succ 1) = 0 := fun x hx => by
      have := LinearMap.mem_ker.1 (hker hx)
      rw [pi_eq_sum_univ' fun j => rat (row ζ x j), map_sum, Fin.sum_univ_succ] at this
      simpa only [map_smul, smul_eq_mul, hrow, Fin.cons_succ] using this
    have h5 : Pr (fun z : Fin c → Fin e → B => ∃ i, P (z, i) ∧ (fun j => rat (row ζ (z, i) j)) ∈ N) ≤
        β := by
      by_cases h0 : f (Pi.single 0 1) = 0
      · refine le_trans ?_ ((flat (e := e) (M ζ) (m0 ζ) (a := fun a => f (Pi.single a.succ 1))
          fun e0 => hf (LinearMap.pi_ext' fun j => ?_)).trans hβ)
        · apply Pr_mono
          rintro z ⟨i, -, hi⟩
          simpa only [h0, mul_zero, zero_add] using key _ hi
        · ext
          simpa using Fin.cases h0 (congrFun e0) j
      have h6 : ∀ x, (fun j => rat (row ζ x j)) ∈ N → rat (row ζ x 0) = ∑ a,
          rat (lateMult (M ζ) (m ζ) x.1 a) * (-f (Pi.single a.succ 1) / f (Pi.single 0 1)) :=
        fun x hx => by
          simp only [← mul_div_assoc, ← sum_div, mul_neg, sum_neg_distrib]
          rw [eq_div_iff h0, eq_neg_iff_add_eq_zero, key x hx]
      by_cases hx : Ex fun a => -f (Pi.single a.succ 1) / f (Pi.single 0 1)
      · exact (Pr_false fun z ⟨i, a, b⟩ => a.2 _ hx (h6 _ b)).trans_le hβ0
      · refine le_trans ?_ (h3 _ hx)
        apply Pr_mono
        rintro z ⟨i, a, b⟩
        exact ⟨row ζ (z, i) 0, h6 (z, i) b, a.1⟩
    have h7 := Pr_some fun x => P x ∧ (fun j => rat (row ζ x j)) ∉ N
    rw [Fintype.card_fin, mul_one_div] at h7
    refine le_trans (div_le_div_of_nonneg_right ?_ hL4'.le) h7
    have h8 := Pr_or_le (fun z : Fin c → Fin e → B => ∃ i, P (z, i) ∧ (fun j => rat (row ζ (z, i) j)) ∉ N)
      fun z => ∃ i, P (z, i) ∧ (fun j => rat (row ζ (z, i) j)) ∈ N
    have h9 := h4.le.trans (le_trans (by
      apply Pr_mono
      rintro z ⟨G, a, b⟩
      obtain ⟨i, rfl⟩ := hen2 _ G ⟨a.1, a.2.2⟩
      have hp : P (z, i) := by simpa only [P, hrow, Fin.cons_zero] using And.intro a b
      exact (em' _).imp (fun h => ⟨i, hp, h⟩) fun h => ⟨i, hp, h⟩) h8)
    linarith
  · apply Pr_mono
    rintro t ⟨a, b⟩
    refine ⟨fun h0 => ?_, fun j => ?_⟩
    · have := ((Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.linearIndependent_rows_iff_isUnit
        (A := (algebraMap B[X] (RatFunc B)).mapMatrix (Matrix.of fun i => row ζ (t i)))).1 b)).ne_zero
      rw [← RingHom.map_det, h0, map_zero] at this
      exact this rfl
    · rw [AlgHom.map_det]
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨Fin.cons (-1) fun a => υ a j,
        fun e0 => by simpa using congrFun e0 0, funext fun i => ?_⟩
      have := (a i).1.2.1 j
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, AlgHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, this, Pi.zero_apply]
      simp only [hrow, Fin.cons_succ]
      ring
end PolyMultLevels
end


section StepHFracList
open Polynomial Finset Module
open scoped Classical
namespace PolyMultLevels
lemma fracList_le {B : Type} [Field B] {Dom : Finset B} {k : ℕ} {R : Type} (U : R → Dom → B)
    {d a : ℕ} (h : k + 2 * d ≤ a) [Fintype R] :
    (fracList k d a U).encard ≤ pack Dom a (k + 2 * d) := by
  choose! S D P hS using fun φ (h : φ ∈ fracList k d a U) => h
  exact encard_le_pack S h (fun φ hφ => (hS φ hφ).1) fun φ hφ φ' hφ' hc => (hS φ hφ).2.2.trans
    ((funext (((hS φ hφ).2.1.subset inter_subset_left).fracs_eq
      ((hS φ' hφ').2.1.subset inter_subset_right) hc)).trans (hS φ' hφ').2.2.symm)
end PolyMultLevels
end StepHFracList

-- ===== module PolyMultipliers.Projection =====
section
/-! The projection. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B F I O : Type} [Field B] [Field F] [Algebra B F] [Fintype I] {Dom : Finset B} {μ : ℕ}

lemma gen_ne [FiniteDimensional B F] {χ : F} (h : IsGenerator B χ) {D : B[X]} (hD : D ≠ 0)
    (hd : D.natDegree < finrank B F) : aeval χ D ≠ 0 := fun e => by
  have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero B χ hD e)
  rw [(Field.primitive_element_iff_minpoly_natDegree_eq B χ).1 h] at this
  omega

lemma conj_few [FiniteDimensional B F] (α : F) :
    ∃ T : Finset F, T.card ≤ finrank B F ∧ ∀ ζ : F, aeval α (minpoly B ζ) = 0 → ζ ∈ T :=
  ⟨((minpoly B α).aroots F).toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    (natDegree_map_le.trans (minpoly.natDegree_le _))), fun ζ h => by
    have hi := IsIntegral.of_finite B ζ
    rw [← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) h (minpoly.monic hi)]
    simp [minpoly.ne_zero hi]⟩

lemma Pr_inst {α : Type} (i i' : Fintype α) (E : α → Prop) : @Pr α i E = @Pr α i' E := by
  rw [Subsingleton.elim i i']

theorem projection_sound [Fintype B] [Fintype F] (σ : Split B B I μ) {w e τ H As J ℒ₄ ℒ₅ : ℕ}
    {εz εζ : ℝ} {ε₁ ε₂ ε₃ : ℝ≥0} (U : Fin w → Dom → B) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    {π : Proto O} {y : O → Fin w × I → F} {Adm : O → Set F[X]} {Rel : Table B (Fin w × I) H → Prop}
    (s1 : S1 Rel π y Adm) (s2 : S2 B π y) {Φ : O → F → B[X] → F} {Mu : F → Fin w → B[X]}
    {c δ N₁ : ℕ} (hc : finrank B F = c) (hδ : δ = c * μ) (hN₁ : N₁ = μ * H + δ + e - 1)
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (δ + (e - 1)) (Φ o ζ) (Mu ζ))
    (h2 : 2 ≤ c) (he : c ≤ e) (heJ : e ≤ J + 1)
    (hJ : ((Dom.card).choose e * (1 / Fintype.card B) ^ e / (J + 1).choose e : ℝ) ≤ 1 / Fintype.card F)
    (hN : N₁ ≤ As) (h₄ : pack Dom As N₁ ≤ ℒ₄) (hA : μ * H + δ + 2 * (c - 1) ≤ As - J)
    (h₅ : pack Dom (As - J) (μ * H + δ + 2 * (c - 1)) ≤ ℒ₅) (hz : 0 < εz) (hζ : 0 < εζ)
    (hε₁ : ((N₁ + w * (δ + e) : ℕ) / Z.card : ℝ) ^ τ * ((Z.card * ℒ₅) ^ 2 + (ℒ₄ / εz) ^ (w + 1) / εζ) ≤ ε₁)
    (hε₂ : εζ + (H + 2 * c - 2 + c * τ : ℕ) / Z.card ≤ ε₂) (hε₃ : εz + 2 / Fintype.card F ≤ ε₃) :
    ∃ wit : (Fin τ → F) → (Fin w → Fin τ → F) → Table B (Fin w × I) H,
      (projection B w e τ H Z ε₁ π ε₂ ε₃).RBR fun p =>
        let ψ := lateMult (Mu p.ζ) (aeval σ.sg (minpoly B p.ζ)) p.z
        ∀ G, Survives U N₁ As p.χ p.υ ψ G → p.h ∈ Adm p.out → Φ p.out p.ζ G = p.h.eval p.ζ →
          Rel (wit p.χ p.υ) ∧ #{x ∈ passing univ U ψ G |
            ∃ a, ev (σ.asm fun u => wit p.χ p.υ (a, u)) x ≠ U a x} ≤ J := by
  by_cases hQ : c < Fintype.card B
  swap
  · refine ⟨fun _ _ => 0, Proto.rbr_of_forall (fun p G hG => (hQ ?_).elim) _⟩
    have a := hG.2.2.trans ((card_le_univ _).trans (Fintype.card_le_of_injective _
      (Subtype.val_injective (p := (· ∈ Dom)))))
    have b := Nat.le_mul_of_pos_right c σ.pos
    omega
  have := Module.finite_of_finrank_pos (R := B) (M := F) (by omega)
  subst hc
  let m : F → B[X] := fun ζ => aeval σ.sg (minpoly B ζ)
  have md : ∀ ζ, (m ζ).natDegree ≤ δ := fun ζ => hδ ▸ mask_deg σ ζ
  have mr : ∀ ζ ∈ Z, ∀ x : Dom, ev (m ζ) x ≠ 0 := fun ζ h => mask_root σ fun ⟨b, e⟩ =>
    gen_ne (hZ ζ h) (X_sub_C_ne_zero b) (by simp; omega) (by simp [e])
  have hl : ∀ o, ∀ ζ ∈ Z, ∀ z : Fin w → Fin e → B,
      Realises σ ζ (y o) (δ + (e - 1)) (Φ o ζ) (lateMult (Mu ζ) (m ζ) z) := fun o ζ h z => by
    subst hδ
    exact (hR o ζ h).late fun a => natDegree_le_pred (poly_degree (z a))
  let Match : (Fin τ → F) → (Fin w → Fin τ → F) → (Fin w → RatFunc B) → Prop := fun χ υ φ =>
    ∃ ζ ∈ Z, ∃ S D P, As - J ≤ S.card ∧
      Frac (μ * H + δ) (finrank B F - 1) S (fun a x => ev (m ζ) x * U a x) D P ∧
      (∀ a, φ a = rat (P a) / rat (m ζ * D)) ∧ (∀ j, aeval (χ j) (m ζ * D) ≠ 0) ∧
      ∀ a j, aeval (χ j) (P a) = υ a j * aeval (χ j) (m ζ * D)
  have hwit : ∀ χ υ, ∃ f : Table B (Fin w × I) H, ∀ f' : Table B (Fin w × I) H,
      Match χ υ (fun a => rat (σ.asm fun u => f' (a, u))) →
        Match χ υ fun a => rat (σ.asm fun u => f (a, u)) := fun χ υ => by
    by_cases h : ∃ f : Table B (Fin w × I) H, Match χ υ fun a => rat (σ.asm fun u => f (a, u))
    · exact h.imp fun _ h _ _ => h
    · exact ⟨0, fun f hf => (h ⟨f, hf⟩).elim⟩
  choose wit hwit using hwit
  -- at most one tuple matches
  have uniq : Pr (fun χ : Fin τ → Z => ∃ υ φ φ', Match (fun j => χ j) υ φ ∧ Match (fun j => χ j) υ φ' ∧
      φ ≠ φ') ≤ ((N₁ + w * (δ + e) : ℕ) / Z.card : ℝ) ^ τ * (Z.card * ℒ₅) ^ 2 := by
    have hf := fun ζ => (fracList_le (fun a x => ev (m ζ) x * U a x) hA).trans (Nat.cast_le.2 h₅)
    let Ls := Z.biUnion fun ζ => (Set.finite_of_encard_le_coe (hf ζ)).toFinset.image
      fun φ a => φ a / rat (m ζ)
    have hL : Ls.card ≤ Z.card * ℒ₅ := card_biUnion_le_card_mul _ _ _ fun ζ _ => card_image_le.trans (by
      have := hf ζ
      rwa [(Set.finite_of_encard_le_coe (hf ζ)).encard_eq_coe_toFinset_card, Nat.cast_le] at this)
    have hm : ∀ χ υ φ, Match χ υ φ → φ ∈ Ls := fun χ υ φ ⟨ζ, h, S, D, P, a, b, c, _⟩ =>
      mem_biUnion.2 ⟨ζ, h, mem_image.2 ⟨_, (Set.Finite.mem_toFinset _).2 ⟨S, D, P, a, b, rfl⟩,
        _root_.funext fun i => by rw [c, div_div, mul_comm (m ζ)]; exact congrArg _ (map_mul _ _ _).symm⟩⟩
    refine le_trans ?_ ((Pr_union (Ls ×ˢ Ls) (fun x (χ : Fin τ → Z) => ∃ υ,
      Match (fun j => χ j) υ x.1 ∧ Match (fun j => χ j) υ x.2 ∧ x.1 ≠ x.2)
      (ε := ((N₁ + w * (δ + e) : ℕ) / Z.card : ℝ) ^ τ) fun x _ => ?_).trans ?_)
    · apply Pr_mono
      exact fun χ ⟨υ, φ, φ', a, b, c⟩ => ⟨(φ, φ'), mem_product.2 ⟨hm _ _ _ a, hm _ _ _ b⟩, υ, a, b, c⟩
    · by_cases h : ∃ χ υ, Match χ υ x.1 ∧ Match χ υ x.2 ∧ x.1 ≠ x.2
      swap
      · exact (Pr_false fun χ h' => h ⟨_, h'⟩).trans_le (by positivity)
      obtain ⟨-, -, ⟨ζ, -, S, D, P, -, b, c, -⟩, ⟨ζ', -, S', D', P', -, b', c', -⟩, hne⟩ := h
      obtain ⟨a, hne⟩ := Function.ne_iff.1 hne
      replace b := b.unmask (mask_ne σ ζ) (md ζ)
      replace b' := b'.unmask (mask_ne σ ζ') (md ζ')
      have cross : ∀ {p q p' q' : B[X]}, q ≠ 0 → q' ≠ 0 →
          (rat p / rat q = rat p' / rat q' ↔ p * q' = p' * q) := fun hq hq' => by
        rw [div_eq_div_iff (rat_ne hq) (rat_ne hq'), ← rat_inj.eq_iff]; simp only [rat, map_mul]
      have h0 : m ζ' * D' * P a - m ζ * D * P' a ≠ 0 := fun e => hne (by
        rw [c, c', cross b.ne b'.ne]; linear_combination e)
      have hw := Nat.mul_le_mul_right (δ + e) a.pos
      refine le_trans ?_ (Pr_all_roots h0 ((natDegree_le_pred (deg_sub_lt (deg_mul_lt b'.degD
        (b.degP a) le_rfl) (deg_mul_lt b.degD (b'.degP a) le_rfl))).trans (by omega)) Z τ)
      apply Pr_mono
      rintro χ ⟨υ, h, h', -⟩ j
      have key : ∀ {φ} {E Q : B[X]}, Match (fun j => χ j) υ φ → E ≠ 0 → φ a = rat Q / rat E →
          aeval (χ j : F) Q = υ a j * aeval (χ j : F) E := fun ⟨ξ, _, _, D, P, _, b, c, d, e⟩ hE h => by
        have := congrArg (aeval (χ j : F))
          ((cross hE (mul_ne_zero (mask_ne σ ξ) b.ne)).1 (h.symm.trans (c a)))
        rw [map_mul, map_mul (aeval _) (P a), e a j, mul_right_comm] at this
        exact mul_right_cancel₀ (d j) this
      rw [map_sub, map_mul _ _ (P a), map_mul _ _ (P' a), key h b.ne (c a), key h' b'.ne (c' a)]
      ring
    · rw [card_product, mul_comm, ← sq, Nat.cast_pow]
      gcongr
      exact_mod_cast hL
  have hβ : (1 / Fintype.card B : ℝ) ^ e ≤ 1 / Fintype.card F := by
    rw [Module.card_eq_pow_finrank (K := B) (V := F), Nat.cast_pow, ← one_div_pow]
    exact pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀
      (by exact_mod_cast Fintype.card_pos) (by positivity)) he
  rcases isEmpty_or_nonempty O with hO | ⟨⟨o₀⟩⟩
  · exact ⟨wit, Proto.rbr_of_forall (fun p => isEmptyElim p.out) _⟩
  have hrich := rich (τ := τ) (dψ := δ + e) U (fun ζ : Z => Mu ζ) (fun ζ => m ζ) (fun ζ => mask_ne σ _)
    (fun ζ z a => ((hl o₀ ζ ζ.2 z).deg a).trans (by omega)) Z hN h₄ hz hζ hβ
  refine ⟨wit, _, (Pr_or_le _ _).trans ((add_le_add uniq hrich).trans (le_trans (le_of_eq (by ring)) hε₁)),
    fun χ hχ υ => (Proto.rbr_bind _ _).2 ?_⟩
  rw [not_or, not_lt] at hχ
  obtain ⟨c1, c2⟩ := hχ
  have one : ∀ {φ φ'}, Match (fun j => χ j) υ φ → Match (fun j => χ j) υ φ' → φ = φ' :=
    fun a b => by_contra fun h => c1 ⟨υ, _, _, a, b, h⟩
  let f := wit (fun j => χ j) υ
  have claims : π.RBR fun o => ∀ h : degreeLT F H, h.1 ∈ Adm o → ∃ bad : Finset F,
      bad.card ≤ H + 2 * finrank B F - 2 ∧ ∀ ζ ∉ bad, ∀ d' Φ Mu, Realises σ ζ (y o) d' Φ Mu → ∀ g φ,
        Φ g = h.1.eval ζ → Match (fun j => χ j) υ φ → rat g = ∑ i, rat (Mu i) * φ i →
          (φ = fun a => rat (σ.asm fun u => f (a, u))) ∧ Rel f := by
    by_cases h : ∃ φ, Match (fun j => χ j) υ φ ∧
      ¬ ((φ = fun a => rat (σ.asm fun u => f (a, u))) ∧ Rel f)
    swap
    · exact Proto.rbr_of_forall (fun o _ _ => ⟨∅, by simp, fun _ _ _ _ _ _ _ φ _ a _ =>
        by_contra fun b => h ⟨φ, a, b⟩⟩) _
    obtain ⟨φ, a, b⟩ := h
    refine (avoid_fold s1 s2 (φ := fun j => σ.cmpRat (φ j.1) j.2) fun f' hf' hr => b ?_).mono
      fun o ho h hh => ?_
    · have e : φ = fun a => rat (σ.asm fun u => f' (a, u)) := _root_.funext fun i => by
        rw [← σ.asmRat_cmpRat (φ i), ← σ.asmRat_rat]; congr 1; funext u; exact hf' (i, u)
      have e' := one a (hwit _ _ f' (e ▸ a))
      have e2 : f' = f := Option.some_inj.1 ((σ.table_eq.2 (congrFun e)).symm.trans
        (σ.table_eq.2 (congrFun e')))
      exact ⟨e', e2 ▸ hr⟩
    · have h0 := ho h hh
      obtain ⟨ζ, -, S, D, P, -, b, c, -⟩ := id a
      simp only [c] at h0
      obtain ⟨bad, b1, b2⟩ := second_sound_masked σ (minpoly.ne_zero_of_finite B ζ)
        (minpoly.natDegree_le _) b.ne b.degD (hδ ▸ b.degP) _ (mem_degreeLT.1 h.2) h0
      refine ⟨bad, by omega, fun ξ hξ d' Φ Mu hR g φ' hg a' e => (b2 ξ hξ d' Φ Mu hR g hg ?_).elim⟩
      simpa only [one a' a, c] using e
  refine claims.mono fun o ho h => ?_
  by_cases hh : h.1 ∈ Adm o
  swap
  · refine Proto.rbr_coin_of_forall fun ζ => Proto.rbr_coin_of_forall fun z => ?_
    exact fun G _ ha => (hh ha).elim
  obtain ⟨bad, b1, b2⟩ := ho h hh
  choose T t1 t2 using fun j => conj_few (B := B) (aeval (χ j : F) σ.sg)
  refine ⟨_, (Pr_or_le _ fun ζ : Z => ζ.1 ∈ bad ∪ univ.biUnion T).trans
    ((add_le_add c2 ?_).trans hε₂), fun ζ hζ => ?_⟩
  · rw [Pr_mem]
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
    refine (card_le_card inter_subset_right).trans ((card_union_le _ _).trans (add_le_add b1 ?_))
    exact (card_biUnion_le_card_mul univ T _ fun j _ => t1 j).trans_eq (by rw [card_fin, mul_comm])
  rw [not_or, mem_union, not_or] at hζ
  obtain ⟨d1, d2, d3⟩ := hζ
  have hmχ : ∀ j, aeval (χ j : F) (m ζ) ≠ 0 := fun j e =>
    d3 (mem_biUnion.2 ⟨j, mem_univ _, t2 j _ (by rwa [aeval_algHom_apply])⟩)
  have h3 := not_lt.1 fun h => d1 ⟨υ, Match (fun j => χ j) υ, fun φ hφ => by
    have := light (k' := μ * H + δ) (As := As) rfl he hQ heJ hJ U (fun j => hZ _ (χ j).2) υ (Mu ζ)
      (mask_ne σ _) (mr _ ζ.2) hmχ φ fun ⟨S, D, P, a, b, c, d⟩ =>
      hφ ⟨ζ, ζ.2, S, D, P, a, b, c, fun j => by
        rw [map_mul]
        exact mul_ne_zero (hmχ j) (gen_ne (hZ _ (χ j).2) b.ne (by have := b.degD; omega)), d⟩
    rw [← hN₁] at this
    exact (Pr_inst _ _ _).trans_le this, h⟩
  have h4 := (Pr_inst inferInstance _ _).trans_le ((accidental heJ (Mu ζ) (mr _ ζ.2)
    fun x a => ev (σ.asm fun u => f (a, u)) x - U a x).trans hJ)
  refine ⟨_, (Pr_or_le _ _).trans ((add_le_add h3 h4).trans (le_trans (le_of_eq (by ring)) hε₃)),
    fun z hz G hG _ hΦ => ?_⟩
  rw [not_or, not_lt] at hz
  obtain ⟨φ, a, b⟩ : ∃ φ, Match (fun j => χ j) υ φ ∧
      rat G = ∑ a, rat (lateMult (Mu ζ) (m ζ) z a) * φ a :=
    by_contra fun hn => hz.1 ⟨G, hG, fun φ a b => hn ⟨φ, a, b⟩⟩
  obtain ⟨rfl, hr⟩ := b2 ζ d2 _ _ _ (hl o ζ ζ.2 z) G φ hΦ a b
  refine ⟨hr, le_trans (card_le_card fun x hx => ?_) hz.2⟩
  have e : G = ∑ a, lateMult (Mu ζ) (m ζ) z a * σ.asm fun u => f (a, u) :=
    rat_inj (by simpa only [rat, map_sum, map_mul] using b)
  simp only [passing, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨h1, i, hi⟩ := hx
  refine ⟨fun h0 => hi (sub_eq_zero.1 (congrFun h0 i)), ?_⟩
  simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
  exact Eq.trans (by rw [e, ev_sum]; simp only [ev_mul]) h1

variable [Fintype F] {V : Type} [AddCommGroup V] [Module F V]
lemma sumcheck_avoid : ∀ (n : ℕ) (w : (Fin n → Bool) → Dual F V) (v : F) (a : (Fin n → Bool) → F),
    a ≠ 0 → (cubeRounds n w v).RBR fun o => ∑ b, eqw o.1 b • a b ≠ 0
  | 0, w, v, a, h => fun h' => h (_root_.funext fun b => by
      simpa [eqw, Fintype.sum_subsingleton _ b, - univ_unique] using h')
  | n + 1, w, v, a, h => fun q => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 h
    let p : F[X] := (1 - X) * C (a (Fin.cons false (Fin.tail b))) + X * C (a (Fin.cons true (Fin.tail b)))
    have hp : p ≠ 0 := fun h0 => hb (by
      have h1 := congrArg (eval 0) h0
      have h2 := congrArg (eval 1) h0
      rw [← Fin.cons_self_tail b]
      cases b 0
      exacts [by simpa [p] using h1, by simpa [p] using h2])
    refine ⟨fun ξ => p.eval ξ = 0, ?_, fun ξ hξ => (Proto.rbr_bind _ _).2 ((sumcheck_avoid n _ _
      (fun b => (1 - ξ) • a (Fin.cons false b) + ξ • a (Fin.cons true b)) fun h0 => hξ ?_).mono
        fun o ho => ?_)⟩
    · exact_mod_cast Pr_zero hp (d := 2) (by simp only [p]; compute_degree!)
    · simpa only [p, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C, smul_eq_mul,
        Pi.zero_apply] using congrFun h0 (Fin.tail b)
    · simpa only [Proto.RBR, sum_eqw_cons] using ho

theorem projection_rounds {w l n H : ℕ} {θ : Fin w → F} (hθ : LinearIndependent B θ)
    (ω : (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : (Fin l → Bool) → F) :
    S1 (fun f : Table B (Fin w × (Fin n → Bool)) H =>
        ∀ c, ∑ u, ω c u (fold θ fun a => (f (a, u) : B[X])) = v c)
      (handDown 0 (fun _ : Unit => ω) fun _ => v) (fun o j => θ j.1 * eqw o.1 j.2)
      (fun o => {h | o.2.1 h = o.2.2}) ∧
    S2 B (handDown 0 (fun _ : Unit => ω) fun _ => v)
      fun o (j : Fin w × (Fin n → Bool)) => θ j.1 * eqw o.1 j.2 := by
  refine ⟨fun f hf => (handDown_sound _ _ (fun u => fold θ fun a => (f (a, u) : B[X]))
    (Pr_false fun _ => hf).le).mono fun o ho e => ho (Eq.trans ?_ e), fun a ha =>
    Proto.rbr_coin_of_forall fun c => (sumcheck_avoid n _ _
      (fun u => ∑ i, a (i, u) • θ i) fun h0 => ha (_root_.funext fun j =>
        Fintype.linearIndependent_iff.1 hθ _ (congrFun h0 j.2) j.1)).mono fun o ho e => ho (Eq.trans ?_ e)⟩
  · simp only [fold, Fintype.sum_prod_type_right, C_mul', smul_sum, smul_smul, mul_comm]
  · simp only [Fintype.sum_prod_type_right, smul_eq_mul, mul_sum, Algebra.smul_def]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end PolyMultLevels
end

-- ===== module RowLevels.PaddedPinProjection =====
section
/-! projection_sound with a padded response, with k' for μ H. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels
variable {B F I O : Type} [Field B] [Field F] [Algebra B F] [Fintype I] {Dom : Finset B} {μ : ℕ}

theorem pins_padded [Fintype B] [Fintype F] (σ : Split B B I μ) {w e τ H As J ℒ₄ ℒ₅ k' H' : ℕ}
    (hH : H ≤ H') (hk : k' ≤ μ * H')
    {εz εζ : ℝ} {ε₁ ε₂ ε₃ : ℝ≥0} (U : Fin w → Dom → B) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    {π : Proto O} {y : O → Fin w × I → F} {Adm : O → Set F[X]} {Rel : Table B (Fin w × I) H → Prop}
    (s1 : S1 Rel π y Adm) (s2 : S2 B π y) {Φ : O → F → B[X] → F} {Mu : F → Fin w → B[X]}
    {c δ N₁ : ℕ} (hc : finrank B F = c) (hδ : δ = c * μ) (hN₁ : N₁ = k' + δ + e - 1)
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (δ + (e - 1)) (Φ o ζ) (Mu ζ))
    (h2 : 2 ≤ c) (he : c ≤ e) (heJ : e ≤ J + 1)
    (hJ : ((Dom.card).choose e * (1 / Fintype.card B) ^ e / (J + 1).choose e : ℝ) ≤ 1 / Fintype.card F)
    (hN : N₁ ≤ As) (h₄ : pack Dom As N₁ ≤ ℒ₄) (hA : k' + δ + 2 * (c - 1) ≤ As - J)
    (h₅ : pack Dom (As - J) (k' + δ + 2 * (c - 1)) ≤ ℒ₅) (hz : 0 < εz) (hζ : 0 < εζ)
    (hε₁ : ((N₁ + w * (δ + e) : ℕ) / Z.card : ℝ) ^ τ * ((Z.card * ℒ₅) ^ 2 + (ℒ₄ / εz) ^ (w + 1) / εζ) ≤ ε₁)
    (hε₂ : εζ + (H' + 2 * c - 2 + c * τ : ℕ) / Z.card ≤ ε₂) (hε₃ : εz + 2 / Fintype.card F ≤ ε₃) :
    ∃ wit : (Fin τ → F) → (Fin w → Fin τ → F) → Table B (Fin w × I) H,
      (projection B w e τ H Z ε₁ π ε₂ ε₃).RBR fun p =>
        let ψ := lateMult (Mu p.ζ) (aeval σ.sg (minpoly B p.ζ)) p.z
        ∀ G, Survives U N₁ As p.χ p.υ ψ G → p.h ∈ Adm p.out → Φ p.out p.ζ G = p.h.eval p.ζ →
          Rel (wit p.χ p.υ) ∧ #{x ∈ passing univ U ψ G |
            ∃ a, ev (σ.asm fun u => wit p.χ p.υ (a, u)) x ≠ U a x} ≤ J := by
  by_cases hQ : c < Fintype.card B
  swap
  · refine ⟨fun _ _ => 0, Proto.rbr_of_forall (fun p G hG => (hQ ?_).elim) _⟩
    have a := hG.2.2.trans ((card_le_univ _).trans (Fintype.card_le_of_injective _
      (Subtype.val_injective (p := (· ∈ Dom)))))
    have b := Nat.le_mul_of_pos_right c σ.pos
    omega
  have := Module.finite_of_finrank_pos (R := B) (M := F) (by omega)
  subst hc
  let m : F → B[X] := fun ζ => aeval σ.sg (minpoly B ζ)
  have md : ∀ ζ, (m ζ).natDegree ≤ δ := fun ζ => hδ ▸ mask_deg σ ζ
  have mr : ∀ ζ ∈ Z, ∀ x : Dom, ev (m ζ) x ≠ 0 := fun ζ h => mask_root σ fun ⟨b, e⟩ =>
    gen_ne (hZ ζ h) (X_sub_C_ne_zero b) (by simp; omega) (by simp [e])
  have hl : ∀ o, ∀ ζ ∈ Z, ∀ z : Fin w → Fin e → B,
      Realises σ ζ (y o) (δ + (e - 1)) (Φ o ζ) (lateMult (Mu ζ) (m ζ) z) := fun o ζ h z => by
    subst hδ
    exact (hR o ζ h).late fun a => natDegree_le_pred (poly_degree (z a))
  let Match : (Fin τ → F) → (Fin w → Fin τ → F) → (Fin w → RatFunc B) → Prop := fun χ υ φ =>
    ∃ ζ ∈ Z, ∃ S D P, As - J ≤ S.card ∧
      Frac (k' + δ) (finrank B F - 1) S (fun a x => ev (m ζ) x * U a x) D P ∧
      (∀ a, φ a = rat (P a) / rat (m ζ * D)) ∧ (∀ j, aeval (χ j) (m ζ * D) ≠ 0) ∧
      ∀ a j, aeval (χ j) (P a) = υ a j * aeval (χ j) (m ζ * D)
  have hwit : ∀ χ υ, ∃ f : Table B (Fin w × I) H, ∀ f' : Table B (Fin w × I) H,
      Match χ υ (fun a => rat (σ.asm fun u => f' (a, u))) →
        Match χ υ fun a => rat (σ.asm fun u => f (a, u)) := fun χ υ => by
    by_cases h : ∃ f : Table B (Fin w × I) H, Match χ υ fun a => rat (σ.asm fun u => f (a, u))
    · exact h.imp fun _ h _ _ => h
    · exact ⟨0, fun f hf => (h ⟨f, hf⟩).elim⟩
  choose wit hwit using hwit
  -- at most one tuple matches
  have uniq : Pr (fun χ : Fin τ → Z => ∃ υ φ φ', Match (fun j => χ j) υ φ ∧ Match (fun j => χ j) υ φ' ∧
      φ ≠ φ') ≤ ((N₁ + w * (δ + e) : ℕ) / Z.card : ℝ) ^ τ * (Z.card * ℒ₅) ^ 2 := by
    have hf := fun ζ => (fracList_le (fun a x => ev (m ζ) x * U a x) hA).trans (Nat.cast_le.2 h₅)
    let Ls := Z.biUnion fun ζ => (Set.finite_of_encard_le_coe (hf ζ)).toFinset.image
      fun φ a => φ a / rat (m ζ)
    have hL : Ls.card ≤ Z.card * ℒ₅ := card_biUnion_le_card_mul _ _ _ fun ζ _ => card_image_le.trans (by
      have := hf ζ
      rwa [(Set.finite_of_encard_le_coe (hf ζ)).encard_eq_coe_toFinset_card, Nat.cast_le] at this)
    have hm : ∀ χ υ φ, Match χ υ φ → φ ∈ Ls := fun χ υ φ ⟨ζ, h, S, D, P, a, b, c, _⟩ =>
      mem_biUnion.2 ⟨ζ, h, mem_image.2 ⟨_, (Set.Finite.mem_toFinset _).2 ⟨S, D, P, a, b, rfl⟩,
        _root_.funext fun i => by rw [c, div_div, mul_comm (m ζ)]; exact congrArg _ (map_mul _ _ _).symm⟩⟩
    refine le_trans ?_ ((Pr_union (Ls ×ˢ Ls) (fun x (χ : Fin τ → Z) => ∃ υ,
      Match (fun j => χ j) υ x.1 ∧ Match (fun j => χ j) υ x.2 ∧ x.1 ≠ x.2)
      (ε := ((N₁ + w * (δ + e) : ℕ) / Z.card : ℝ) ^ τ) fun x _ => ?_).trans ?_)
    · apply Pr_mono
      exact fun χ ⟨υ, φ, φ', a, b, c⟩ => ⟨(φ, φ'), mem_product.2 ⟨hm _ _ _ a, hm _ _ _ b⟩, υ, a, b, c⟩
    · by_cases h : ∃ χ υ, Match χ υ x.1 ∧ Match χ υ x.2 ∧ x.1 ≠ x.2
      swap
      · exact (Pr_false fun χ h' => h ⟨_, h'⟩).trans_le (by positivity)
      obtain ⟨-, -, ⟨ζ, -, S, D, P, -, b, c, -⟩, ⟨ζ', -, S', D', P', -, b', c', -⟩, hne⟩ := h
      obtain ⟨a, hne⟩ := Function.ne_iff.1 hne
      replace b := b.unmask (mask_ne σ ζ) (md ζ)
      replace b' := b'.unmask (mask_ne σ ζ') (md ζ')
      have cross : ∀ {p q p' q' : B[X]}, q ≠ 0 → q' ≠ 0 →
          (rat p / rat q = rat p' / rat q' ↔ p * q' = p' * q) := fun hq hq' => by
        rw [div_eq_div_iff (rat_ne hq) (rat_ne hq'), ← rat_inj.eq_iff]; simp only [rat, map_mul]
      have h0 : m ζ' * D' * P a - m ζ * D * P' a ≠ 0 := fun e => hne (by
        rw [c, c', cross b.ne b'.ne]; linear_combination e)
      have hw := Nat.mul_le_mul_right (δ + e) a.pos
      refine le_trans ?_ (Pr_all_roots h0 ((natDegree_le_pred (deg_sub_lt (deg_mul_lt b'.degD
        (b.degP a) le_rfl) (deg_mul_lt b.degD (b'.degP a) le_rfl))).trans (by omega)) Z τ)
      apply Pr_mono
      rintro χ ⟨υ, h, h', -⟩ j
      have key : ∀ {φ} {E Q : B[X]}, Match (fun j => χ j) υ φ → E ≠ 0 → φ a = rat Q / rat E →
          aeval (χ j : F) Q = υ a j * aeval (χ j : F) E := fun ⟨ξ, _, _, D, P, _, b, c, d, e⟩ hE h => by
        have := congrArg (aeval (χ j : F))
          ((cross hE (mul_ne_zero (mask_ne σ ξ) b.ne)).1 (h.symm.trans (c a)))
        rw [map_mul, map_mul (aeval _) (P a), e a j, mul_right_comm] at this
        exact mul_right_cancel₀ (d j) this
      rw [map_sub, map_mul _ _ (P a), map_mul _ _ (P' a), key h b.ne (c a), key h' b'.ne (c' a)]
      ring
    · rw [card_product, mul_comm, ← sq, Nat.cast_pow]
      gcongr
      exact_mod_cast hL
  have hβ : (1 / Fintype.card B : ℝ) ^ e ≤ 1 / Fintype.card F := by
    rw [Module.card_eq_pow_finrank (K := B) (V := F), Nat.cast_pow, ← one_div_pow]
    exact pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀
      (by exact_mod_cast Fintype.card_pos) (by positivity)) he
  rcases isEmpty_or_nonempty O with hO | ⟨⟨o₀⟩⟩
  · exact ⟨wit, Proto.rbr_of_forall (fun p => isEmptyElim p.out) _⟩
  have hrich := rich (τ := τ) (dψ := δ + e) U (fun ζ : Z => Mu ζ) (fun ζ => m ζ) (fun ζ => mask_ne σ _)
    (fun ζ z a => ((hl o₀ ζ ζ.2 z).deg a).trans (by omega)) Z hN h₄ hz hζ hβ
  refine ⟨wit, _, (Pr_or_le _ _).trans ((add_le_add uniq hrich).trans (le_trans (le_of_eq (by ring)) hε₁)),
    fun χ hχ υ => (Proto.rbr_bind _ _).2 ?_⟩
  rw [not_or, not_lt] at hχ
  obtain ⟨c1, c2⟩ := hχ
  have one : ∀ {φ φ'}, Match (fun j => χ j) υ φ → Match (fun j => χ j) υ φ' → φ = φ' :=
    fun a b => by_contra fun h => c1 ⟨υ, _, _, a, b, h⟩
  let f := wit (fun j => χ j) υ
  have claims : π.RBR fun o => ∀ h : degreeLT F H, h.1 ∈ Adm o → ∃ bad : Finset F,
      bad.card ≤ H' + 2 * finrank B F - 2 ∧ ∀ ζ ∉ bad, ∀ d' Φ Mu, Realises σ ζ (y o) d' Φ Mu → ∀ g φ,
        Φ g = h.1.eval ζ → Match (fun j => χ j) υ φ → rat g = ∑ i, rat (Mu i) * φ i →
          (φ = fun a => rat (σ.asm fun u => f (a, u))) ∧ Rel f := by
    by_cases h : ∃ φ, Match (fun j => χ j) υ φ ∧
      ¬ ((φ = fun a => rat (σ.asm fun u => f (a, u))) ∧ Rel f)
    swap
    · exact Proto.rbr_of_forall (fun o _ _ => ⟨∅, by simp, fun _ _ _ _ _ _ _ φ _ a _ =>
        by_contra fun b => h ⟨φ, a, b⟩⟩) _
    obtain ⟨φ, a, b⟩ := h
    refine (avoid_fold s1 s2 (φ := fun j => σ.cmpRat (φ j.1) j.2) fun f' hf' hr => b ?_).mono
      fun o ho h hh => ?_
    · have e : φ = fun a => rat (σ.asm fun u => f' (a, u)) := _root_.funext fun i => by
        rw [← σ.asmRat_cmpRat (φ i), ← σ.asmRat_rat]; congr 1; funext u; exact hf' (i, u)
      have e' := one a (hwit _ _ f' (e ▸ a))
      have e2 : f' = f := Option.some_inj.1 ((σ.table_eq.2 (congrFun e)).symm.trans
        (σ.table_eq.2 (congrFun e')))
      exact ⟨e', e2 ▸ hr⟩
    · have h0 := ho h hh
      obtain ⟨ζ, -, S, D, P, -, b, c, -⟩ := id a
      simp only [c] at h0
      obtain ⟨bad, b1, b2⟩ := second_sound_masked (H := H') σ (minpoly.ne_zero_of_finite B ζ)
        (minpoly.natDegree_le _) b.ne b.degD (fun i => deg_lt_mono (b.degP i) (by omega)) _
        (deg_lt_mono (mem_degreeLT.1 h.2) hH) h0
      refine ⟨bad, by omega, fun ξ hξ d' Φ Mu hR g φ' hg a' e => (b2 ξ hξ d' Φ Mu hR g hg ?_).elim⟩
      simpa only [one a' a, c] using e
  refine claims.mono fun o ho h => ?_
  by_cases hh : h.1 ∈ Adm o
  swap
  · refine Proto.rbr_coin_of_forall fun ζ => Proto.rbr_coin_of_forall fun z => ?_
    exact fun G _ ha => (hh ha).elim
  obtain ⟨bad, b1, b2⟩ := ho h hh
  choose T t1 t2 using fun j => conj_few (B := B) (aeval (χ j : F) σ.sg)
  refine ⟨_, (Pr_or_le _ fun ζ : Z => ζ.1 ∈ bad ∪ univ.biUnion T).trans
    ((add_le_add c2 ?_).trans hε₂), fun ζ hζ => ?_⟩
  · rw [Pr_mem]
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
    refine (card_le_card inter_subset_right).trans ((card_union_le _ _).trans (add_le_add b1 ?_))
    exact (card_biUnion_le_card_mul univ T _ fun j _ => t1 j).trans_eq (by rw [card_fin, mul_comm])
  rw [not_or, mem_union, not_or] at hζ
  obtain ⟨d1, d2, d3⟩ := hζ
  have hmχ : ∀ j, aeval (χ j : F) (m ζ) ≠ 0 := fun j e =>
    d3 (mem_biUnion.2 ⟨j, mem_univ _, t2 j _ (by rwa [aeval_algHom_apply])⟩)
  have h3 := not_lt.1 fun h => d1 ⟨υ, Match (fun j => χ j) υ, fun φ hφ => by
    have := light (k' := k' + δ) (As := As) rfl he hQ heJ hJ U (fun j => hZ _ (χ j).2) υ (Mu ζ)
      (mask_ne σ _) (mr _ ζ.2) hmχ φ fun ⟨S, D, P, a, b, c, d⟩ =>
      hφ ⟨ζ, ζ.2, S, D, P, a, b, c, fun j => by
        rw [map_mul]
        exact mul_ne_zero (hmχ j) (gen_ne (hZ _ (χ j).2) b.ne (by have := b.degD; omega)), d⟩
    rw [← hN₁] at this
    exact (Pr_inst _ _ _).trans_le this, h⟩
  have h4 := (Pr_inst inferInstance _ _).trans_le ((accidental heJ (Mu ζ) (mr _ ζ.2)
    fun x a => ev (σ.asm fun u => f (a, u)) x - U a x).trans hJ)
  refine ⟨_, (Pr_or_le _ _).trans ((add_le_add h3 h4).trans (le_trans (le_of_eq (by ring)) hε₃)),
    fun z hz G hG _ hΦ => ?_⟩
  rw [not_or, not_lt] at hz
  obtain ⟨φ, a, b⟩ : ∃ φ, Match (fun j => χ j) υ φ ∧
      rat G = ∑ a, rat (lateMult (Mu ζ) (m ζ) z a) * φ a :=
    by_contra fun hn => hz.1 ⟨G, hG, fun φ a b => hn ⟨φ, a, b⟩⟩
  obtain ⟨rfl, hr⟩ := b2 ζ d2 _ _ _ (hl o ζ ζ.2 z) G φ hΦ a b
  refine ⟨hr, le_trans (card_le_card fun x hx => ?_) hz.2⟩
  have e : G = ∑ a, lateMult (Mu ζ) (m ζ) z a * σ.asm fun u => f (a, u) :=
    rat_inj (by simpa only [rat, map_sum, map_mul] using b)
  simp only [passing, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨h1, i, hi⟩ := hx
  refine ⟨fun h0 => hi (sub_eq_zero.1 (congrFun h0 i)), ?_⟩
  simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
  exact Eq.trans (by rw [e, ev_sum]; simp only [ev_mul]) h1

end PolyMultLevels
end

-- ===== module PolyMultipliers.OracleProofDefinitions =====
section
/-!
# Definitions: oracle proofs, hashed names, folds, halves, towers, merging
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels
section Embed
variable {Pos Col Out Out' : Type}

/-- A protocol that uses no oracle. -/
def Iop.lift : Proto Out → Iop Pos Col Out
  | .done o => .done o
  | .send Msg next => .send Msg fun m => lift (next m)
  | @Proto.coin _ ε Ch _ next => .coin ε Ch fun c => lift (next c)

/-- One oracle proof after another. -/
def Iop.bind : Iop Pos Col Out → (Out → Iop Pos Col Out') → Iop Pos Col Out'
  | .done o, f => f o
  | .send Msg next, f => .send Msg fun m => bind (next m) f
  | @Iop.coin _ _ _ ε Ch _ next, f => .coin ε Ch fun c => bind (next c) f
  | .commit next, f => .commit (bind next f)
  | .read j x next, f => .read j x fun c => bind (next c) f

/-- All labels multiplied by `ℓ`. -/
def Iop.times (ℓ : ℕ) : Iop Pos Col Out → Iop Pos Col Out
  | .done o => .done o
  | .send Msg next => .send Msg fun m => times ℓ (next m)
  | @Iop.coin _ _ _ ε Ch _ next => .coin (ℓ * ε) Ch fun c => times ℓ (next c)
  | .commit next => .commit (times ℓ next)
  | .read j x next => .read j x fun c => times ℓ (next c)

variable [Inhabited Col]

/-- Read the listed columns of oracle `j`; the other columns get a default value. -/
noncomputable def Iop.readAll (j : ℕ) : List Pos → Iop Pos Col (Pos → Col)
  | [] => .done default
  | x :: xs => .read j x fun c => (readAll j xs).bind fun cols => .done (Function.update cols x c)

/-- With the oracles `Us`, the oracle proof `ι` is the protocol `π`, and it adds no oracle. -/
def Iop.Runs (ι : Iop Pos Col Out) (Us : List (Pos → Col)) (π : Proto Out) : Prop :=
  ι.toProto Us = π.bind fun o => .done (o, Us)

variable {B K F L V W M Ch Uu Ξ Y Y' Q St O : Type} [Field B] [Field K] [Field F] [Field L]
  [Algebra B K] [Algebra B L] [AddCommGroup V] [Module F V] [Fintype F] [Fintype W] [Fintype M]
  [Fintype Ch] [Fintype Uu] [Fintype Ξ] [Fintype Q] {Dom : Finset B} {s : ℕ}

/-- The plain compiled proof as the last level: its oracle has number `j`, its points sit at the
positions `pos x`, and the inner proof `ι` may read earlier oracles. It ends with the clear
transcript and the decision on the opened columns. -/
noncomputable def Iop.last (j : ℕ) (pos : Dom → Pos) (off : Col → Fin s → M → K)
    (row : Col → W → M → B) (ε₁ : ℝ≥0) (z : Ch → Fin s → W → K[X]) (N : ℕ)
    (ι : Ch → St → Iop Pos Col (Final (W × M) L)) (εq : ℝ≥0) (pts : Q → List Dom) :
    Iop Pos Col (Transcript K L W M Ch Q St s N × Prop) :=
  .commit <| .coin ε₁ Ch fun χ =>
  .send (Fin s → M → degreeLT K N) fun g =>
  .send St fun st =>
  (ι χ st).bind fun o =>
  .coin εq Q fun q =>
  (readAll j ((pts q).map pos)).bind fun cols =>
  .done (⟨χ, g, st, o, q⟩,
    (Transcript.state ⟨χ, g, st, o, q⟩ z off row (cols ∘ pos)).accepts {x | x ∈ pts q})

/-- The named level as an oracle proof. It ends with its clear transcript. -/
def Iop.named (Ch Uu Y Ξ Y' : Type) [Fintype Ch] [Fintype Uu] [Fintype Ξ] (ε₁ ε₂ : ℝ≥0)
    (ι : St → Iop Pos Col O) : Iop Pos Col ((Ch × Uu) × Y × Ξ × Y' × St × O) :=
  .commit <| .coin ε₁ (Ch × Uu) fun c => .send Y fun y => .coin ε₂ Ξ fun ξ => .send Y' fun y' =>
  .send St fun st => (ι st).bind fun o => .done (c, y, ξ, y', st, o)

/-- The state of the named level for the columns `cols` and a clear transcript. -/
def Iop.state {N : ℕ} (z : Ch → Fin s → W → K[X]) (name : Uu → Resp K M s N → Y)
    (name' : Ξ → Resp K M s N → Y') (off : Col → Fin s → M → K) (row : Col → W → M → B)
    (cols : Dom → Col) : (Ch × Uu) × Y × Ξ × Y' × St × O → Stage St K W M O Dom s N
  | (c, y, ξ, y', st, o) => ⟨st, fun a m x => off (cols x) a m, fun i m x => row (cols x) i m, z c.1,
      fun g => name c.2 g = y ∧ name' ξ g = y', o⟩

/-- The rounds of `handDown` as an oracle proof: the values `v` come from the opened columns. -/
noncomputable def Iop.down {l n : ℕ} (j : ℕ) (pts : Q → List Pos) (εq : ℝ≥0)
    (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F V) (v : Q → (Pos → Col) → (Fin l → Bool) → F) :
    Iop Pos Col ((Fin n → F) × Dual F V × F) :=
  .coin (εq + l / Fintype.card F) (Q × (Fin l → F)) fun c =>
  (readAll j (pts c.1)).bind fun cols =>
  lift (cubeRounds n (fun b => ∑ a, eqw c.2 a • w c.1 a b) (∑ a, eqw c.2 a * v c.1 cols a))
end Embed

section
variable {B K W M R Ch Uu Ky Ξ Y Y' St O : Type} [Field B] [Field K] [Fintype R] [Fintype Ch]
  [Fintype Uu] [Fintype Ky] [Fintype Ξ] {Dom : Finset B} {s N kt : ℕ}

/-- As `longLevel`, but the fresh key hashes the first name, whose rows are indexed by `Fin 1 × R`. -/
noncomputable def longLevel' (Off : Set (Fin s → M → Dom → K)) (Dom' : Finset B) (ε₁ : ℝ≥0)
    (z : Ch → Fin s → W → K[X]) (name : Uu → Resp K M s N → Resp B R 1 kt) (ε₂ : ℝ≥0)
    (hash : Ky → Resp B R 1 kt → Y) (ε₃ : ℝ≥0) (name' : Ξ → Resp K M s N → Y') (π : St → Proto O) :
    Proto (Stage St K W M O Dom s N × (Resp K M s N → Finset Dom')) :=
  .send (Off × (W → M → Dom → B)) fun U =>
  .coin ε₁ (Ch × Uu) fun c =>
  .send (Fin 1 → R → Dom' → B) fun Ut =>
  .coin ε₂ Ky fun κ =>
  .send Y fun y =>
  .coin ε₃ Ξ fun ξ =>
  .send Y' fun y' =>
  .send St fun st =>
  (π st).bind fun o =>
  .done (⟨st, U.1.1, U.2, z c.1, fun g => hash κ (name c.2 g) = y ∧ name' ξ g = y', o⟩,
    fun g => {x | ∀ a i, ev (name c.2 g a i).1 x = Ut a i x})
end

section FixedParams
variable {F V C X T : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup C] [Module F C]
  [Fintype X]

/-- At the coin `α` some table `f` has the moved values `a + α s` and fits the folded oracle on `A`
points, but is not the fold of a pair with values `a`, slopes `s` that fits all but `j` of them. -/
def Breaks (col : X → V →ₗ[F] C) (W₀ W₁ : X → C) (val : T → V →ₗ[F] F) (a s : T → F) (A j : ℕ)
    (α : F) : Prop :=
  ∃ f, (∀ t, val t f = a t + α * s t) ∧ A ≤ #{x | col x f = W₀ x + α • W₁ x} ∧
    ¬ ∃ f₀ f₁, (∀ t, val t f₀ = a t ∧ val t f₁ = s t) ∧ f = f₀ + α • f₁ ∧
      #{x | col x f = W₀ x + α • W₁ x ∧ ¬ (col x f₀ = W₀ x ∧ col x f₁ = W₁ x)} ≤ j

/-- `i` rounds of a message and a coin with the label `η`; the output is the list of coins. -/
def coins (Msg A : Type) [Fintype A] (η : ℝ≥0) : (i : ℕ) → Proto (Fin i → A)
  | 0 => .done ![]
  | i + 1 => .send Msg fun _ => .coin η A fun c => (coins Msg A η i).bind fun o => .done (Fin.cons c o)

/-- `R` binary folds of the oracle `W`: values and slopes, then a coin. The output says that no fold
was broken. The threshold grows by `j` a fold; `val R` reads tables with `R` folds left. -/
noncomputable def folds [Fintype F] (col : X → V →ₗ[F] C)
    (val : ∀ R : ℕ, T → ((Fin R → Bool) → V) →ₗ[F] F) (ε : ℝ≥0) (j : ℕ) :
    (R : ℕ) → ℕ → (X → (Fin R → Bool) → C) → Proto Prop
  | 0, _, _ => .done True
  | R + 1, A, W => .send ((T → F) × (T → F)) fun m => .coin ε F fun α =>
    (folds col val ε j R (A + j) fun x => (fun b => W x (Fin.cons false b)) +
      α • fun b => W x (Fin.cons true b) - W x (Fin.cons false b)).bind fun ok =>
    .done (¬ Breaks (fun x => (col x).compLeft _) (fun x b => W x (Fin.cons false b))
      (fun x b => W x (Fin.cons true b) - W x (Fin.cons false b)) (val R) m.1 m.2 (A + j) j α ∧ ok)
end FixedParams

section Moves
variable {F V C X T : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup C] [Module F C]

/-- `R` binary folds with slopes only: the values `v` move from the coordinate `pt R` of the pins to
the coin. The output is the fold of tables, the folded oracle and the last values. -/
noncomputable def moved [Fintype F] (V : Type) [AddCommGroup V] [Module F V] (pt : ℕ → T → F)
    (ε : ℝ≥0) : (R : ℕ) → (X → (Fin R → Bool) → C) → (T → F) →
      Proto ((((Fin R → Bool) → V) → (Fin 0 → Bool) → V) × (X → (Fin 0 → Bool) → C) × (T → F))
  | 0, W, v => .done (id, W, v)
  | R + 1, W, v => .send (T → F) fun s => .coin ε F fun α =>
    (moved V pt ε R (fun x => (fun b => W x (Fin.cons false b)) +
      α • fun b => W x (Fin.cons true b) - W x (Fin.cons false b))
      fun t => v t - pt R t * s t + α * s t).bind fun o =>
    .done (fun f => o.1 ((fun b => f (Fin.cons false b)) +
      α • fun b => f (Fin.cons true b) - f (Fin.cons false b)), o.2)
end Moves

section Multilinear
variable {B F : Type} [Field B] [Field F] [Algebra B F] {Dom : Finset B} {k l R : ℕ}

/-- The multilinear extension, at the point `(ξ, ζ)`, of the table whose row `b` has the cells
`cells (f b)`. -/
noncomputable def tableExt (cells : degreeLT F k →ₗ[F] (Fin l → Bool) → F) (ξ : Fin R → F) (ζ : Fin l → F)
    (f : (Fin R → Bool) → degreeLT F k) : F := ∑ b, eqw ξ b * ∑ u, eqw ζ u * cells (f b) u

/-- The points where all rows of the table `f` fit the oracle `W`. -/
noncomputable def fitSet (f : (Fin R → Bool) → degreeLT F k) (W : Dom → (Fin R → Bool) → F) :
    Finset Dom := {x | ∀ b, ev (f b).1 x = W x b}
end Multilinear

section Tower
variable {B F V T I : Type} [Field B] [Field F] [Algebra B F] [AddCommGroup V] [Module F V]

/-- Folds that are the row rounds for the claim `∑_b w_b(f_b) = c`: slopes and the round
polynomial, then one coin. They end as `cubeRounds` does, and with the moved values. -/
noncomputable def foldRounds [Fintype F] (pt : ℕ → T → F) (ε : ℝ≥0) : (R : ℕ) →
    ((Fin R → Bool) → Dual F V) → F → (T → F) → Proto (((Fin R → F) × Dual F V × F) × (T → F))
  | 0, w, c, v => .done ((![], w ![], c), v)
  | R + 1, w, c, v =>
    .send ((T → F) × {q : F[X] // q.natDegree ≤ 2 ∧ q.eval 0 + q.eval 1 = c}) fun m =>
    .coin (ε + 2 / Fintype.card F) F fun α =>
    (foldRounds pt ε R (fun b => (1 - α) • w (Fin.cons false b) + α • w (Fin.cons true b))
      (m.2.1.eval α) fun t => v t - pt R t * m.1 t + α * m.1 t).bind fun o =>
    .done ((Fin.cons α o.1.1, o.1.2), o.2)

/-- The word `∑ θ_a f_a` over `F` of a table. -/
noncomputable def Split.word [Fintype I] {μ H w : ℕ} (σ : Split B B I μ) (θ : Fin w → F)
    (f : Table B (Fin w × I) H) : F[X] :=
  ∑ a, C (θ a) * (σ.asm fun u => f (a, u)).map (algebraMap B F)
end Tower

section Halves
variable {B W A : Type} [Field B]

/-- The halves `λ_a φ_i + λ'_a φ̄_i` of the fractions `φ_i = P_i / E`; the bar is the conjugation `τ`. -/
noncomputable def halves (τ : B →+* B) (lam lam' : A → B) (E : B[X]) (P : W → B[X]) (j : W × A) :
    RatFunc B :=
  rat (C (lam j.2)) * (rat (P j.1) / rat E) + rat (C (lam' j.2)) * (rat ((P j.1).map τ) / rat (E.map τ))
end Halves

section Whole
/-- The end of the last level: the cells in clear, then the points. -/
def clearLast {Pts Q Cells : Type} [Fintype Q] (εq : ℝ≥0) (pts : Q → Set Pts) (eqs : Cells → Prop)
    (pass : Cells → Pts → Prop) : Proto (Outcome Unit Cells) :=
  .send Cells fun f => .coin εq Q fun q => .done ⟨(), eqs f ∧ ∀ x ∈ pts q, pass f x, some f⟩

/-- A level `first` on top of the levels `next`; the extractor runs from the last level up. -/
def Proto.onTop {P St St' Wit Wit' : Type} (first : Proto P) (st : P → St)
    (ext : P → Wit' → Option Wit) (next : P → Proto (Outcome St' Wit')) : Proto (Outcome St Wit) :=
  first.bind fun p => (next p).bind fun o => .done ⟨st p, o.accept, o.extracted.bind (ext p)⟩

/-- A tower: clear cells and points, or a level whose valid cells give a witness on top of towers for
the predicate "valid". -/
inductive Tower : {St Wit : Type} → (St → Wit → Prop) → Proto (Outcome St Wit) → Prop
  | last {B Q Cells : Type} [Field B] [Fintype Q] {Dom : Finset B} {Θ : ℕ} {εq : ℝ≥0}
      {pts : Q → Set Dom} (eqs : Cells → Prop) (pass : Cells → Dom → Prop) : LastRound pts Θ εq →
      Tower (fun _ f => eqs f ∧ Θ < #{x | pass f x}) (clearLast εq pts eqs pass)
  | step {P St St' Wit Wit' : Type} {Rel : St → Wit → Prop} {first : Proto P} {st : P → St}
      {valid : P → Wit' → Prop} {ext : P → Wit' → Option Wit} {next : P → Proto (Outcome St' Wit')} :
      (first.RBR fun p => ∀ f, valid p f → ∃ w ∈ ext p f, Rel (st p) w) →
      (∀ p, Tower (fun _ => valid p) (next p)) → Tower Rel (first.onTop st ext next)

/-- The parameters of a one-row level with the hypotheses of the lemma that denominators give a list, a solver and a projection. -/
structure OneRow (F I W Ch : Type) {B : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W]
    [Fintype Ch] (Dom : Finset B) (H : ℕ) where
  (μ t d As ℒ : ℕ)
  (εz ε : ℝ≥0)
  σ : Split B B I μ
  z : Ch → W → B[X]
  Z : Finset F
  pr : Projection B H
  sol : Solver (μ * H + finrank B F * μ) d Dom W Unit
  hz : ∀ χ i, (z χ i).natDegree ≤ t
  hd : d ≤ t
  hA : μ * H + t + 2 * (finrank B F * μ) + d ≤ As
  hℒ : pack Dom As (μ * H + 2 * (finrank B F * μ + d)) ≤ ℒ
  hC : ∀ (U₀ : Fin 1 → Unit → Dom → B) (U : W → Unit → Dom → B), Shift U₀ U t (finrank B F * μ) →
    Pr (fun χ => ¬ ForAllResponses (μ * H + finrank B F * μ + t) As U₀ U (fun _ => z χ)
      (CommonDenom (μ * H + finrank B F * μ) d U)) ≤ εz
  hZ : ∀ ζ ∈ Z, IsGenerator B ζ ∧ ζ ∉ Set.range (algebraMap B F)
  hε : ℒ * (((H + finrank B F + d - 1 : ℕ) : ℝ) / Z.card) + εz ≤ ε

variable {B F I W Ch St O : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W] [Fintype Ch]
  {Dom : Finset B} {H : ℕ} (lv : OneRow F I W Ch Dom H)

/-- The row that is handed down: degree below `N₁`. -/
abbrev OneRow.Row : Type := degreeLT B (lv.μ * H + finrank B F * lv.μ + lv.t)

/-- The rounds of the level for the claim protocol `π`. -/
noncomputable def OneRow.run (π : St → Proto O) : Proto (Late St W O F Ch Dom) :=
  late W Dom (fun st => (π st).times lv.ℒ) H lv.ε lv.Z Ch

/-- The checks without points, for the column weights `y''`: `h ∈ 𝒞` and `Φ(G) = h(ζ)`. -/
def OneRow.eqs (y'' : O → I → F) (Adm : O → Set F[X]) (p : Late St W O F Ch Dom) (G : lv.Row) : Prop :=
  (p.ζ ∈ lv.Z ∧ p.h ∈ Adm p.out) ∧ ∑ u, y'' p.out u * aeval p.ζ (lv.σ.cmp G u) = p.h.eval p.ζ

/-- The point test `G(x) = ψ·U(x)`, `ψ_i = [y'_i](σ) + m z_i`. -/
def OneRow.pass (y' : O → W → F) (p : Late St W O F Ch Dom) (G : lv.Row) (x : Dom) : Prop :=
  ev G.1 x = ∑ i, ev (aeval lv.σ.sg (rep B p.ζ (y' p.out i)) +
    aeval lv.σ.sg (minpoly B p.ζ) * lv.z p.χ i) x * p.U i x

/-- Solve `D m U = P` on the passing points and read the table off `P / (D m)`. -/
noncomputable def OneRow.solve (y' : O → W → F) (p : Late St W O F Ch Dom) (G : lv.Row) :
    Table B (W × I) H := fun j =>
  lv.pr.pr (lv.σ.cmpRat (lv.sol.fracs (fun i _ x => ev (aeval lv.σ.sg (minpoly B p.ζ)) x * p.U i x)
    {x | lv.pass y' p G x} (j.1, ()) / rat (aeval lv.σ.sg (minpoly B p.ζ))) j.2)
end Whole

section Merge
variable {F V Q A Γ : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype F] [Fintype Q] [Fintype A]
  [Fintype Γ]

/-- The weights `cf γ` kill a nonzero vector of errors with probability at most `ε`. -/
def Merges (cf : Γ → A → F) (ε : ℝ) : Prop := ∀ e : A → F, e ≠ 0 → Pr (fun γ => ∑ a, cf γ a * e a = 0) ≤ ε

/-- As `handDown`, with any merging coin `γ` and weights `cf γ` on the equations `a ∈ A`. -/
noncomputable def handDownBy {n : ℕ} (εq εm : ℝ≥0) (cf : Γ → A → F)
    (w : Q → A → (Fin n → Bool) → Dual F V) (v : Q → A → F) : Proto ((Fin n → F) × Dual F V × F) :=
  .coin (εq + εm) (Q × Γ) fun c =>
  cubeRounds n (fun b => ∑ a, cf c.2 a • w c.1 a b) (∑ a, cf c.2 a * v c.1 a)
end Merge

section Deferred
variable {F V Q T : Type} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

/-- Two fixed vectors on the cube of the variables `uses` among the `n` variables of the rounds. An
inner product with further bits is a sum of such terms, one for each value of those bits. -/
structure Term (F : Type) (n : ℕ) where
  uses : Finset (Fin n)
  p : (uses → Bool) → F
  q : (uses → Bool) → F

/-- The inner product `⟨p, q⟩`. -/
noncomputable def Term.value (τ : Term F n) : F := ∑ c, τ.p c * τ.q c

/-- The product of the two multilinear extensions at `ξ`, times each variable that the term lacks. -/
noncomputable def Term.at (τ : Term F n) (ξ : Fin n → F) : F :=
  (∑ c, (∏ i : τ.uses, if c i then ξ i else 1 - ξ i) * τ.p c) *
    (∑ c, (∏ i : τ.uses, if c i then ξ i else 1 - ξ i) * τ.q c) * ∏ i ∈ τ.usesᶜ, ξ i

/-- As `handDownBy`, for the equations `∑_b w(q, a)_b(f_b) + ∑_t ⟨p, q⟩ = v(q, a)`. The inner products are
not computed; their folded values shift the last value. -/
noncomputable def handDownDeferred {A Γ : Type} [Fintype F] [Fintype Q] [Fintype T] [Fintype A]
    [Fintype Γ] (εq εm : ℝ≥0) (cf : Γ → A → F) (w : Q → A → (Fin n → Bool) → Dual F V)
    (tm : Q → A → T → Term F n) (v : Q → A → F) : Proto ((Fin n → F) × Dual F V × F) :=
  .coin (εq + εm) (Q × Γ) fun c =>
  (cubeRounds n (fun b => ∑ a, cf c.2 a • w c.1 a b) (∑ a, cf c.2 a * v c.1 a)).bind fun o =>
  .done (o.1, o.2.1, o.2.2 - ∑ a, cf c.2 a * ∑ t, (tm c.1 a t).at o.1)
end Deferred
end PolyMultLevels
end

-- ===== module FoldTower.TowerDefinitions =====
section
/-!
# Opening tests of folded Reed-Solomon towers: definitions

`Pr`, `ev`, `Proto`, `RBR`, `Knowledge`, `Doomed`, `Complete` are the shared definitions for interactive protocols.
The error of a round is the label of its coin in the protocol tree.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels

/-! ## Tables and folds -/

/-- `2^h` entries. -/
abbrev Tab (h : ℕ) (V : Type) := (Fin h → Bool) → V

section Fold
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {h : ℕ}

def lo (f : Tab (h + 1) V) : Tab h V := fun b => f (Fin.cons false b)
def hi (f : Tab (h + 1) V) : Tab h V := fun b => f (Fin.cons true b)

/-- `f''`; `lag` selects the Lagrange basis, otherwise monomials. -/
def slope (lag : Bool) (f : Tab (h + 1) V) : Tab h V := if lag then hi f - lo f else hi f

/-- `f_y = f' + y f''`. -/
def fold (lag : Bool) (y : F) (f : Tab (h + 1) V) : Tab h V := lo f + y • slope lag f

/-- All variables folded: the value of the multilinear polynomial. -/
def foldAll (lag : Bool) : {h : ℕ} → (Fin h → F) → Tab h V → V
  | 0, _, f => f ![]
  | _ + 1, y, f => foldAll lag (Fin.tail y) (fold lag (y 0) f)

/-- A table of height `h` as the half `c` of a table of height `h + 1`. -/
def half (F : Type) [Field F] [Module F V] (c : Bool) : Tab h V →ₗ[F] Tab (h + 1) V where
  toFun g b := if b 0 = c then g (Fin.tail b) else 0
  map_add' g g' := by funext b; by_cases e : b 0 = c <;> simp [e]
  map_smul' a g := by funext b; by_cases e : b 0 = c <;> simp [e]

/-- Weights folded to match: `(1-y) w' + y w''`, or `y w' + w''` for monomials. -/
def foldW (lag : Bool) (y : F) (w : Dual F (Tab (h + 1) V)) : Dual F (Tab h V) :=
  if lag then (1 - y) • w.comp (half F false) + y • w.comp (half F true)
  else y • w.comp (half F false) + w.comp (half F true)
end Fold

/-! ## The numbers of the bounds -/

def cc (n a j : ℕ) : ℕ := 1 + (n - a) / (j + 1)
def JJ (n k a : ℕ) : ℕ := n * (a - k + 1) / (a ^ 2 - n * (k - 1))
def GG (n k a : ℕ) : ℕ := 3 * n / (2 * a - n - k + 1)
/-- The integer part of `N₀`. -/
def N0 (n k a d₁ d₂ : ℕ) : ℕ :=
  2 * d₁ * d₂ + d₁ * (1 + 4 * (k - 1) * d₂) * (n - (k - 1)) / (a - (k - 1))
/-- The hypotheses of the counting lemma; no subtraction in the bound is truncated. -/
def Star (n k a ω d₁ d₂ : ℕ) : Prop :=
  1 ≤ ω ∧ 1 ≤ d₁ ∧ d₁ ≤ d₂ ∧ ω ≤ d₂ + 1 ∧ (k - 1) * d₁ < ω * a ∧
  n * ∑ i ∈ range ω, (ω - i) * (d₂ + 1 - i) < ∑ i ∈ range (d₁ + 1), (ω * a - (k - 1) * i) * (d₂ + 1 - i)
noncomputable def eta (q J D R : ℕ) (κ : ℝ≥0) : ℝ≥0 :=
  ∑ i ∈ range R, (((q * J : ℝ≥0) / D) ^ 3 * κ) ^ ((i + 1 : ℕ) : ℝ)⁻¹

/-- The three ways. -/
inductive Way
  | values (D : ℕ) (κ : ℝ≥0)
  | unique
  | count (ω d₁ d₂ : ℕ)

def Way.L (n k a : ℕ) : Way → ℕ
  | count .. => JJ n k a
  | _ => 1
noncomputable def Way.η (q n k a R : ℕ) : Way → ℝ≥0
  | values D κ => eta q (JJ n k a) D R κ
  | _ => 0
noncomputable def Way.ε (q n k a j R : ℕ) : Way → ℝ≥0
  | values D κ => (D + cc n a j : ℕ) / q + eta q (JJ n k a) D R κ
  | unique => (max (cc n a j) (GG n k a) : ℕ) / q
  | count _ d₁ d₂ => (N0 n k a d₁ d₂ + d₁ * cc n a j : ℕ) / q
/-- The error at the points. -/
noncomputable def ptsErr (q n A t L m : ℕ) : ℝ≥0 := ((A - 1 : ℕ) / n) ^ t + L * m / q
/-- The error at the extra value. -/
noncomputable def zetaErr (q k L : ℕ) : ℝ≥0 := L.choose 2 * (k - 1 : ℕ) / q

/-! ## Rows, columns, values -/

/-- Domain, basis, and the `2^ν` cells that hold a row (any injective linear layout). -/
structure Code (B F : Type) [Field B] [Field F] where
  Dom : Finset B
  (k ν : ℕ)
  X : Fin k → B[X]
  deg : ∀ I, (X I).degree < k
  ind : LinearIndependent B X
  cells : (Fin k → F) →ₗ[F] Tab ν F
  inj : Function.Injective cells
  lag : Bool
  two : 2 ≤ k
  lt : k < Dom.card

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

namespace Code
variable (c : Code B F) {h τ : ℕ}
abbrev n := c.Dom.card
abbrev Row := Fin c.k → F
abbrev Oracle (h : ℕ) := c.Dom → Tab h F
/-- `τ` points with `h` row coordinates and `ν` others. -/
abbrev Pts (τ h : ℕ) := Fin τ → (Fin h → F) × (Fin c.ν → F)

noncomputable def poly (g : c.Row) : F[X] := ∑ I, C (g I) * (c.X I).map (algebraMap B F)
noncomputable def col (f : Tab h c.Row) (x : c.Dom) : Tab h F := fun b => ev (c.poly (f b)) x
/-- `S(f, U)`. -/
noncomputable def fit (f : Tab h c.Row) (U : c.Oracle h) : Finset c.Dom := {x | c.col f x = U x}
noncomputable def fitRow (g : c.Row) (W : c.Dom → F) : Finset c.Dom := {x | ev (c.poly g) x = W x}
/-- The multilinear extension of a row. -/
def ext (z : Fin c.ν → F) (g : c.Row) : F := foldAll true z (c.cells g)
/-- The value of a table. -/
def val (z : (Fin h → F) × (Fin c.ν → F)) (f : Tab h c.Row) : F := c.ext z.2 (foldAll c.lag z.1 f)
def foldO (y : F) (U : c.Oracle (h + 1)) : c.Oracle h := fun x => fold c.lag y (U x)
/-- The remaining coordinates. -/
def rest (z : c.Pts τ (h + 1)) : c.Pts τ h := fun p => (Fin.tail (z p).1, (z p).2)
/-- The values after a fold. -/
def move (z : c.Pts τ (h + 1)) (v s : Fin τ → F) (y : F) : Fin τ → F :=
  fun p => v p + (y - (z p).1 0) * s p
def Has (z : c.Pts τ h) (v : Fin τ → F) (f : Tab h c.Row) : Prop := ∀ p, c.val (z p) f = v p
def InFormat (W : Submodule B (Tab h F)) (f : Tab h c.Row) : Prop := ∀ I, (fun b => f b I) ∈ W

def Survivor (a : ℕ) (U : c.Oracle (h + 1)) (z : c.Pts τ (h + 1)) (v s : Fin τ → F) (y : F)
    (g : Tab h c.Row) : Prop :=
  a ≤ #(c.fit g (c.foldO y U)) ∧ c.Has (c.rest z) (c.move z v s y) g

/-- `(λ, D)`-lined. -/
def Lined (a lam D : ℕ) (U : c.Oracle (h + 1)) (z : c.Pts τ (h + 1)) : Prop :=
  ∀ v s, ∃ (L : Finset (Tab (h + 1) c.Row)) (E : Finset F), L.card ≤ lam ∧ E.card ≤ D ∧
    ∀ y ∉ E, ∀ g, c.Survivor a U z v s y g → ∃ l ∈ L, g = fold c.lag y l

/-- Every fold is `(λ, D)`-lined for a pair with `P λ D` when it is reached, off bad sets of density `η`. -/
def AllLined (a : ℕ) (P : ℕ → ℕ → Prop) (η : ℝ≥0) : {h : ℕ} → c.Oracle h → c.Pts τ h → Prop
  | 0, _, _ => True
  | _ + 1, U, z => (∃ lam D, P lam D ∧ c.Lined a lam D U z) ∧
      ∃ bad : F → Prop, Pr bad ≤ η ∧ ∀ y, ¬ bad y → AllLined a P η (c.foldO y U) (c.rest z)

/-- Each nonzero multilinear polynomial in all coordinates but the first vanishes at all samples with
probability at most `κ`. -/
def Kills {Ξ : Type} [Fintype Ξ] (z : Ξ → c.Pts τ (h + 1)) (κ : ℝ≥0) : Prop :=
  ∀ T : Tab h (Tab c.ν F), T ≠ 0 →
    Pr (fun ξ => ∀ p, foldAll true (z ξ p).2 (foldAll c.lag (Fin.tail (z ξ p).1) T) = 0) ≤ κ

/-- Any unique decoder: it finds a row that misses at most `(|S| - k)/2` points of `S`. -/
def Decodes (dec : (c.Dom → F) → Finset c.Dom → c.Row) : Prop :=
  ∀ W S g, c.k + 2 * #(S \ c.fitRow g W) ≤ S.card → dec W S = g
end Code

/-- All points fall in a fixed set `T` with probability at most `(|T|/n)^t`. -/
def Spread {X Q : Type} [Fintype X] [Fintype Q] {t : ℕ} (pts : Q → Fin t → X) : Prop :=
  ∀ T : Finset X, Pr (fun q => ∀ i, pts q i ∈ T) ≤ ((T.card : ℝ) / Fintype.card X) ^ t

/-- Merging coins of degree `m`; the claim has weight 1. -/
def Merge {Γ I : Type} [Fintype Γ] [Fintype I] (cf : Γ → I → F) (m : ℕ) : Prop :=
  ∀ (e₀ : F) (e : I → F), e₀ ≠ 0 ∨ e ≠ 0 → Pr (fun γ => e₀ + ∑ i, cf γ i * e i = 0) ≤ m / Fintype.card F
end FoldTowerTests
end

-- ===== module RowLevels.FoldedStepDefinitions =====
section
/-! Definitions for folded_step_sound. In the intended instance B = K, θ = (1, 𝗒, 𝗒²), τ = word 0, Z = F°. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldedRowStep
open PolyMultLevels
variable {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype F] [AddCommGroup Rd] [Module F Rd] {ν μ : ℕ}

/-- What the opening rounds leave. -/
structure End (F Rd : Type) [Field F] [AddCommGroup Rd] [Module F Rd] (ν : ℕ) where
  χ : Fin 5 → F
  π : Fin 3 → Fin 5 → F
  out : (Fin ν → F) × Dual F (F[X] × Rd) × F
  h : F[X]
  ζ : F
  Z : Fin 4 → F

/-- χ; π; ν sum rounds for the claim Σ_u ω_u(f_u, p_u) = c, where p is the public table of the older riders;
h; then ζ and Z in one draw. -/
noncomputable def stepH (H : ℕ) (Z : Finset F) (ω : (Fin ν → Bool) → Dual F (F[X] × Rd)) (c : F) (ε₁ ε₂ : ℝ≥0) :
    Proto (End F Rd ν) :=
  .coin ε₁ (Fin 5 → Z) fun χ => .send (Fin 3 → Fin 5 → F) fun π => (cubeRounds ν ω c).bind fun o =>
  .send (degreeLT F H) fun h => .coin ε₂ (Z × (Fin 4 → F)) fun a => .done ⟨fun j => χ j, π, o, h, a.1, a.2⟩

/-- ψ_a = [θ_a](σ) + m z_a, z_a = Σ_l τ(Z_l θ_a) X_l. -/
noncomputable def psi (σ : Split B B (Fin ν → Bool) μ) (θ : Fin 3 → F) (τ : F →ₗ[B] B) (Xs : Fin 4 → B[X])
    (ζ : F) (Z : Fin 4 → F) (a : Fin 3) : B[X] :=
  aeval σ.sg (rep B ζ (θ a)) + aeval σ.sg (minpoly B ζ) * ∑ l, C (τ (Z l * θ a)) * Xs l

variable {Dom : Finset B} (σ : Split B B (Fin ν → Bool) μ) (θ : Basis (Fin 3) B F) (τ : F →ₗ[B] B)
  (Xs : Fin 4 → B[X]) (V : Dom → F) (p : (Fin ν → Bool) → Rd)

/-- G is valid: it survives, Φ(G) = h(ζ), and the old claim holds on h and the older riders. -/
def End.Valid (o : End F Rd ν) (N As : ℕ) (G : B[X]) : Prop :=
  Survives (fun a x => θ.repr (V x) a) N As o.χ o.π (psi σ θ τ Xs o.ζ o.Z) G ∧
    ∑ u, eqw o.out.1 u * aeval o.ζ (σ.cmp G u) = o.h.eval o.ζ ∧
    o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u) = o.out.2.2

/-- The data of the next-table test. The next table T has an entry in B[Y] for each b of a cube, G = Σ_b cell_b(T_b); cellF and Φ
are cell and Φ over F; (val, v) is the value that names G (0, 0 if none); the old claim rides as Σ_b ra_b(rp_b), with
public entries rp_b in a module Rn: one product of two tables for Rn = F, several products for Rn = F^J. -/
structure Next (Rn : Type) [AddCommGroup Rn] [Module F Rn] (o : End F Rd ν) (n : ℕ) where
  cell : (Fin n → Bool) → B[X] → B[X]
  cellF : (Fin n → Bool) → F[X] →ₗ[F] F[X]
  cell_map : ∀ b g, cellF b (g.map (algebraMap B F)) = (cell b g).map (algebraMap B F)
  Φ : Dual F F[X]
  Φ_map : ∀ G : B[X], Φ (G.map (algebraMap B F)) = ∑ u, eqw o.out.1 u * aeval o.ζ (σ.cmp G u)
  val : Dual F F[X]
  v : F
  ra : (Fin n → Bool) → Dual F Rn
  rp : (Fin n → Bool) → Rn
  ride : ∑ b, ra b (rp b) = o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u)

variable {σ p} {Rn : Type} [AddCommGroup Rn] [Module F Rn] {o : End F Rd ν} {n t : ℕ} (x : Next σ p Rn o n)
/-- The next-table test: points and γ in one draw; the value, the pins, the points and h(ζ) join c with the weights
γ, γ², …, γ^(t+7); then sum rounds on the cube, the riders beside the table. -/
noncomputable def Next.test {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) (ε : ℝ≥0) :
    Proto ((Fin n → F) × Dual F (F[X] × Rn) × F) :=
  .coin ε (Q × F) fun c =>
  let q := c.1
  let γ := c.2
  let ψ := psi σ θ τ Xs o.ζ o.Z
  let W : Dual F F[X] := γ • x.val + ∑ j : Fin 5, γ ^ (2 + j : ℕ) • leval (o.χ j) +
    ∑ s : Fin t, γ ^ (7 + s : ℕ) • leval (algebraMap B F (pts q s)) + γ ^ (7 + t) • x.Φ
  cubeRounds n (fun b => (W ∘ₗ x.cellF b).coprod (x.ra b))
    (o.out.2.2 + γ * x.v + ∑ j : Fin 5, γ ^ (2 + j : ℕ) * ∑ a, aeval (o.χ j) (ψ a) * o.π a j +
      ∑ s : Fin t, γ ^ (7 + s : ℕ) * algebraMap B F (∑ a, ev (ψ a) (pts q s) * θ.repr (V (pts q s)) a) +
      γ ^ (7 + t) * o.h.eval o.ζ)
end FoldedRowStep
end

-- ===== module RowLevels.FoldedStepSound =====
section
/-! folded_step_sound. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldedRowStep.FoldedRowProofs
open PolyMultLevels FoldTowerTests

lemma pack_JJ {B : Type} [Field B] {Dom : Finset B} {a k : ℕ} (h0 : 0 < k) (hk : k ≤ a) (h : Dom.card * (k - 1) < a ^ 2) :
    pack Dom a k ≤ JJ Dom.card k a := by
  have hd : (0 : ℝ) < (a : ℝ) ^ 2 - Dom.card * (k - 1) := by
    rw [sub_pos, ← Nat.cast_pred h0]; exact_mod_cast h
  have := pack_le (Dom := Dom) (j := 0) h0 hk (by simpa using hd)
  simp only [Nat.choose_zero_right, Nat.cast_one, div_one, one_mul, Nat.cast_zero, sub_zero] at this
  rw [le_div_iff₀ hd] at this
  rw [JJ, Nat.le_div_iff_mul_le (by omega), ← Nat.cast_le (α := ℝ)]
  push_cast [h.le, hk, h0]
  exact this

lemma zmap {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] (θ : Basis (Fin 3) B F)
    {τ : F →ₗ[B] B} (hτ : τ ≠ 0) {Xs : Fin 4 → B[X]} (hX : ∀ l, (Xs l).degree = (l : ℕ)) :
    ∃ e : (Fin 4 → F) ≃ (Fin 3 → Fin 4 → B), ∀ Z a, poly (e Z a) = ∑ l, C (τ (Z l * θ a)) * Xs l := by
  have hp : ∀ (Z : Fin 4 → F) a, poly (fun j : Fin 4 => (∑ l, C (τ (Z l * θ a)) * Xs l).coeff j) = _ := fun Z a =>
    poly_coeffs (deg_sum_lt _ fun l _ => deg_mul_lt (d := 0) (n := 4) (natDegree_C _).le
      (by rw [hX]; exact_mod_cast l.2) le_rfl)
  have li : ∀ c : Fin 4 → B, ∑ l, C (c l) * Xs l = 0 → ∀ l, c l = 0 := fun c hc => by
    have z : ∀ l m : Fin 4, l < m → (Xs l).coeff m = 0 := fun l m h =>
      coeff_eq_zero_of_degree_lt (by rw [hX]; exact_mod_cast h)
    have n : ∀ l : Fin 4, (Xs l).coeff l ≠ 0 := fun l => coeff_ne_zero_of_eq_degree (hX l)
    have co := fun m : Fin 4 => congrArg (fun p => p.coeff m) hc
    simp only [Fin.sum_univ_four, coeff_add, coeff_C_mul, coeff_zero] at co
    have c3 : c 3 = 0 := by simpa only [z 0 3 (by decide), z 1 3 (by decide), z 2 3 (by decide), mul_zero,
      zero_add, mul_eq_zero, n 3, or_false] using co 3
    have c2 : c 2 = 0 := by simpa only [z 0 2 (by decide), z 1 2 (by decide), c3, mul_zero, zero_mul, add_zero,
      zero_add, mul_eq_zero, n 2, or_false] using co 2
    have c1 : c 1 = 0 := by simpa only [z 0 1 (by decide), c2, c3, mul_zero, zero_mul, add_zero,
      zero_add, mul_eq_zero, n 1, or_false] using co 1
    have c0 : c 0 = 0 := by simpa only [c1, c2, c3, zero_mul, add_zero, mul_eq_zero, n 0, or_false] using co 0
    intro l; fin_cases l <;> assumption
  refine ⟨Equiv.ofBijective (fun Z a (j : Fin 4) => (∑ l, C (τ (Z l * θ a)) * Xs l).coeff j)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun Z Z' h => funext fun l => by_contra fun hn => hτ ?_,
      by simp [Module.card_fintype θ, ← pow_mul]⟩), hp⟩
  have : τ ∘ₗ LinearMap.mulLeft B (Z l - Z' l) = 0 := θ.ext fun a =>
    li (fun l => τ ((Z l - Z' l) * θ a)) (by
      simp only [sub_mul, map_sub, sum_sub_distrib, sub_eq_zero]
      exact (hp Z a).symm.trans ((congrArg poly (congrFun h a)).trans (hp Z' a))) l
  ext x
  simpa [mul_div_cancel₀ _ (sub_ne_zero.2 hn)] using LinearMap.congr_fun this (x / (Z l - Z' l))

theorem folded_step_sound {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd]
    [Module F Rd] {ν μ H N As j₁ : ℕ} {Dom : Finset B} (σ : Split B B (Fin ν → Bool) μ) (θ : Basis (Fin 3) B F)
    {τ : F →ₗ[B] B} (hτ : τ ≠ 0) (Xs : Fin 4 → B[X]) (hX : ∀ l, (Xs l).degree = (l : ℕ)) {Z : Finset F}
    (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) (hN : μ * H + 3 * μ + 3 ≤ N) (hA : N ≤ As) (hn : As ≤ Dom.card)
    (hj : (Dom.card).choose 4 * Fintype.card F ≤ (j₁ + 1).choose 4 * Fintype.card B ^ 4)
    (hJ : Dom.card * N < (As - j₁) ^ 2) {ε ε₁ ε₂ : ℝ≥0} (hε : 0 < ε)
    (h₁ : ((N + 9 * μ + 12 : ℕ) / Z.card) ^ 5 * ((Fintype.card F * JJ Dom.card (N + 1) (As - j₁)) ^ 2 +
      JJ Dom.card N As ^ 4 / ε ^ 5) ≤ ε₁) (h₂ : 2 * ε + (N / μ + 23 : ℕ) / Z.card ≤ ε₂)
    (V : Dom → F) (ω : (Fin ν → Bool) → Dual F (F[X] × Rd)) (p : (Fin ν → Bool) → Rd) (c : F) :
    ∃ f : (Fin 5 → F) → (Fin 3 → Fin 5 → F) → Table B (Fin 3 × (Fin ν → Bool)) H,
      (stepH H Z ω c ε₁ ε₂).RBR fun o =>
        ∀ G, Survives (fun a x => θ.repr (V x) a) N As o.χ o.π (psi σ θ τ Xs o.ζ o.Z) G →
          ∑ u, eqw o.out.1 u * aeval o.ζ (σ.cmp G u) = o.h.eval o.ζ →
          o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u) = o.out.2.2 →
          ∑ u, ω u (PolyMultLevels.fold θ fun a => (f o.χ o.π (a, u) : B[X]), p u) = c ∧
          #{x ∈ passing univ (fun a x => θ.repr (V x) a) (psi σ θ τ Xs o.ζ o.Z) G |
            ev (σ.word θ (f o.χ o.π)) x ≠ V x} ≤ j₁ := by
  have : Module.Finite B F := Module.Finite.of_finite
  have hc : finrank B F = 3 := by rw [finrank_eq_card_basis θ, Fintype.card_fin]
  have hμ := σ.pos
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hZF : (Z.card : ℝ) ≤ Fintype.card F := by exact_mod_cast card_le_univ Z
  have hε' : (0 : ℝ) < ε := hε
  have hlt : N < As - j₁ := by
    by_contra h
    exact absurd hJ (not_lt.2 (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)))
  have hj4 : 0 < (j₁ + 1).choose 4 := Nat.pos_of_mul_pos_right
    ((Nat.mul_pos (Nat.choose_pos (by omega)) Fintype.card_pos).trans_le hj)
  have hq : H + 3 ≤ N / μ := (Nat.le_div_iff_mul_le hμ).2 (by rw [add_mul, mul_comm H]; omega)
  obtain ⟨e, he⟩ := zmap θ hτ hX
  rcases Z.eq_empty_or_nonempty with rfl | hZ0
  · exact ⟨0, fun _ => False, by rw [Pr_false fun _ h => h]; positivity, fun χ => (notMem_empty _ (χ 0).2).elim⟩
  have hZ1 : (0 : ℝ) < Z.card := by exact_mod_cast card_pos.2 hZ0
  obtain ⟨f, hf⟩ := pins_padded σ (e := 4) (τ := 5) (H := H) (As := As) (J := j₁) (k' := N - 3 * μ - 3)
    (H' := N / μ) (by omega) (by have := Nat.div_add_mod N μ; have := Nat.mod_lt N hμ; omega)
    (εz := ε) (εζ := ε) (ε₁ := ε₁) (ε₂ := ε + (N / μ + 19 : ℕ) / Z.card) (ε₃ := ε + 2 / Fintype.card F)
    (fun a x => θ.repr (V x) a) hZ (π := cubeRounds ν ω c) (y := fun o j => θ j.1 * eqw o.1 j.2)
    (Adm := fun o => {h | o.2.1 (h, ∑ u, eqw o.1 u • p u) = o.2.2})
    (Rel := fun f => ∑ u, ω u (PolyMultLevels.fold θ fun a => (f (a, u) : B[X]), p u) = c)
    (fun f hf => (cube_sound _ _ _ _ hf).mono fun o ho e => ho (Eq.trans (congrArg _ (Prod.ext (by
      simp only [Prod.fst_sum, Prod.smul_fst, PolyMultLevels.fold, Fintype.sum_prod_type_right, C_mul', smul_sum, smul_smul,
        mul_comm]) (by simp only [Prod.snd_sum, Prod.smul_snd]))) e))
    (fun a ha => (sumcheck_avoid ν _ _ (fun u => ∑ i, a (i, u) • θ i) fun h0 => ha (funext fun j =>
      Fintype.linearIndependent_iff.1 θ.linearIndependent _ (congrFun h0 j.2) j.1)).mono fun o ho e =>
        ho (Eq.trans (by
          simp only [Fintype.sum_prod_type_right, smul_eq_mul, mul_sum, Algebra.smul_def]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) e))
    (Φ := fun o ζ g => ∑ u, eqw o.1 u * aeval ζ (σ.cmp g u)) (Mu := fun ζ a => aeval σ.sg (rep B ζ (θ a)))
    (N₁ := N) hc rfl (by omega) (fun o ζ h =>
      have h := realises_product σ (hZ ζ h) θ (eqw o.1)
      ⟨h.add, h.semi, fun i => (h.deg i).trans (by rw [hc]; omega), h.weight⟩)
    (by norm_num) (by norm_num) (by by_contra h; rw [Nat.choose_eq_zero_of_lt (by omega)] at hj4; omega)
    (by
      rw [one_div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) hF, one_mul, mul_comm (_ ^ 4 : ℝ)]
      exact_mod_cast hj)
    hA (pack_JJ (by omega) hA ((Nat.mul_le_mul_left _ (by omega)).trans_lt
      (hJ.trans_le (Nat.pow_le_pow_left (by omega) 2)))) (by omega)
    (ℒ₅ := JJ Dom.card (N + 1) (As - j₁)) (by
      rw [show N - 3 * μ - 3 + 3 * μ + 2 * (3 - 1) = N + 1 by omega]
      exact pack_JJ (by omega) hlt hJ) hε' hε'
    (by
      refine le_trans ?_ (NNReal.coe_le_coe.2 h₁)
      rw [show N + 3 * (3 * μ + 4) = N + 9 * μ + 12 by omega, div_pow _ (ε : ℝ), div_div, ← pow_succ]
      push_cast
      gcongr)
    (by rw [show N / μ + 2 * 3 - 2 + 3 * 5 = N / μ + 19 by omega]; simp) (by simp)
  obtain ⟨b1, p1, g1⟩ := hf
  refine ⟨f, b1, p1, fun χ hχ π => (Proto.rbr_bind _ _).2
    (((Proto.rbr_bind _ _).1 (g1 χ hχ π)).mono fun o ho h => ?_)⟩
  obtain ⟨b2, p2, g2⟩ := ho h
  choose! b3 p3 g3 using g2
  refine ⟨fun a => b2 a.1 ∨ b3 a.1 (e a.2), (Pr_prod_le (Bad := b2) zero_le_one (NNReal.coe_nonneg _)
    (fun _ _ => Pr_le_one _) fun ζ hζ => (Pr_mono fun _ h => h.resolve_left hζ).trans
      ((Pr_equiv e (b3 ζ)).trans_le ((Pr_inst _ _ _).trans_le (p3 ζ hζ)))).trans ?_, fun a ha G hG h1 h2 => ?_⟩
  · refine le_trans ?_ (NNReal.coe_le_coe.2 h₂)
    have a1 : (2 : ℝ) / Fintype.card F ≤ 4 / Z.card := by gcongr; norm_num
    rw [show N / μ + 23 = N / μ + 19 + 4 by omega, Nat.cast_add _ 4, add_div]
    push_cast at p2 ⊢
    linarith
  rw [not_or] at ha
  have e1 : psi σ θ τ Xs a.1 a.2 = lateMult (fun i => aeval σ.sg (rep B a.1.1 (θ i)))
      (aeval σ.sg (minpoly B a.1.1)) (e a.2) := funext fun i => by rw [psi, lateMult, he]
  simp only [e1] at hG ⊢
  obtain ⟨r1, r2⟩ := g3 a.1 ha.1 _ ha.2 G hG h2 h1
  refine ⟨r1, le_trans (card_le_card fun x hx => ?_) r2⟩
  simp only [mem_filter] at hx ⊢
  refine ⟨hx.1, by_contra fun hn => hx.2 ?_⟩
  simp only [not_exists, not_not] at hn
  rw [Split.word, ev_sum, ← θ.sum_repr (V x)]
  exact sum_congr rfl fun i _ => by rw [ev_mul, ev_C, ev_map, hn, Algebra.smul_def, mul_comm]
end FoldedRowStep.FoldedRowProofs
end

-- ===== module RowLevels.FixedWordTest =====
section
/-! The next-table test. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldedRowStep.FoldedRowProofs
open PolyMultLevels
variable {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd]
  [Module F Rd] {ν μ : ℕ} {Dom : Finset B} {σ : Split B B (Fin ν → Bool) μ} (θ : Basis (Fin 3) B F)
  (τ : F →ₗ[B] B) (Xs : Fin 4 → B[X]) (V : Dom → F) {p : (Fin ν → Bool) → Rd} {o : End F Rd ν} {n t N As : ℕ}
  {Rn : Type} [AddCommGroup Rn] [Module F Rn]

theorem stepFixedWord (x : Next σ p Rn o n) {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) {εq : ℝ≥0}
    (cov : ∀ S : Finset Dom, S.card < As → Pr (fun q => ∀ s, pts q s ∈ S) ≤ εq) (T : (Fin n → Bool) → B[X])
    (hT : (∑ b, x.cell b (T b)).degree < N) :
    (x.test θ τ Xs V pts (εq + (t + 7 : ℕ) / Fintype.card F)).RBR fun e =>
      e.2.1 (∑ b, eqw e.1 b • (T b).map (algebraMap B F), ∑ b, eqw e.1 b • x.rp b) = e.2.2 →
      o.Valid σ θ τ Xs V p N As (∑ b, x.cell b (T b)) ∧
        x.val ((∑ b, x.cell b (T b)).map (algebraMap B F)) = x.v := by
  set G := ∑ b, x.cell b (T b) with hG
  set ψ := psi σ θ τ Xs o.ζ o.Z
  by_cases hv : o.Valid σ θ τ Xs V p N As G ∧ x.val (G.map (algebraMap B F)) = x.v
  · exact Proto.rbr_of_forall (fun _ _ => hv) _
  let d0 := o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u) - o.out.2.2
  let d1 := x.val (G.map (algebraMap B F)) - x.v
  let d2 := fun j => aeval (o.χ j) G - ∑ a, aeval (o.χ j) (ψ a) * o.π a j
  let d3 := fun y : Dom => algebraMap B F (ev G y - ∑ a, ev (ψ a) y * θ.repr (V y) a)
  let d4 := ∑ u, eqw o.out.1 u * aeval o.ζ (σ.cmp G u) - o.h.eval o.ζ
  let P : Q → F[X] := fun q => C d0 + monomial 1 d1 + ∑ j : Fin 5, monomial (2 + j : ℕ) (d2 j) +
    ∑ s : Fin t, monomial (7 + s : ℕ) (d3 (pts q s)) + monomial (7 + t) d4
  have dP : ∀ q, (P q).natDegree ≤ t + 7 := fun q => by
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (by simp) ?_) (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_))
      (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_)) ?_ <;> exact (natDegree_monomial_le _).trans (by omega)
  refine ⟨fun a => (P a.1).eval a.2 = 0, (Pr_prod_le (E := fun a : Q × F => (P a.1).eval a.2 = 0)
    (Bad := fun q => P q = 0) (q := (t + 7 : ℕ) / Fintype.card F) zero_le_one (by positivity)
    (fun _ _ => Pr_le_one _) fun q hq => Pr_zero hq (dP q)).trans ?_, fun a ha => (cube_sound _ _ _
      (fun b => ((T b).map (algebraMap B F), x.rp b)) fun e => ha ?_).mono fun e he h => (he ?_).elim⟩
  · rw [mul_one]
    push_cast
    refine add_le_add ?_ le_rfl
    have co : ∀ q, P q = 0 → ∀ m : ℕ, (if m = 0 then d0 else 0) + (if 1 = m then d1 else 0) +
        ∑ j : Fin 5, (if 2 + j = m then d2 j else 0) + ∑ s : Fin t, (if 7 + s = m then d3 (pts q s) else 0) +
        (if 7 + t = m then d4 else 0) = 0 := fun q hq m => by
      simpa only [P, coeff_add, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, coeff_C, coeff_zero] using congrArg (fun p => p.coeff m) hq
    by_cases hA : As ≤ #(passing univ (fun a x => θ.repr (V x) a) ψ G)
    · refine (Pr_false fun q hq => hv ⟨⟨⟨hT, fun j => sub_eq_zero.1 ?_, hA⟩, sub_eq_zero.1 ?_, sub_eq_zero.1 ?_⟩,
        sub_eq_zero.1 ?_⟩).trans_le εq.2
      · have := co q hq (2 + j)
        rwa [if_neg (by omega), if_neg (by omega), sum_eq_single j (fun _ _ h => if_neg (by omega)) (by simp),
          if_pos rfl, sum_eq_zero fun _ _ => if_neg (by omega), if_neg (by omega), add_zero, add_zero, add_zero,
          zero_add] at this
      · have := co q hq (7 + t)
        rwa [if_neg (by omega), if_neg (by omega), sum_eq_zero fun _ _ => if_neg (by omega),
          sum_eq_zero fun _ _ => if_neg (by omega), if_pos rfl, add_zero, add_zero, add_zero, zero_add] at this
      · have := co q hq 0
        rwa [if_pos rfl, if_neg (by omega), sum_eq_zero fun _ _ => if_neg (by omega),
          sum_eq_zero fun _ _ => if_neg (by omega), if_neg (by omega), add_zero, add_zero, add_zero, add_zero] at this
      · have := co q hq 1
        rwa [if_neg (by omega), if_pos rfl, sum_eq_zero fun _ _ => if_neg (by omega),
          sum_eq_zero fun _ _ => if_neg (by omega), if_neg (by omega), add_zero, add_zero, add_zero, zero_add] at this
    · refine (Pr_mono fun q hq s => ?_).trans (cov _ (not_le.1 hA))
      rw [passing, mem_filter]
      refine ⟨mem_univ _, sub_eq_zero.1 ((map_eq_zero (algebraMap B F)).1 ?_)⟩
      have := co q hq (7 + s)
      rwa [if_neg (by omega), if_neg (by omega), sum_eq_zero fun _ _ => if_neg (by omega),
        sum_eq_single s (fun _ _ h => if_neg (by omega)) (by simp), if_pos rfl, if_neg (by omega), add_zero,
        add_zero, add_zero, zero_add] at this
  · simp only [LinearMap.coprod_apply, LinearMap.comp_apply, x.cell_map, sum_add_distrib, ← map_sum,
      ← Polynomial.map_sum, ← hG, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, x.ride] at e
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, leval_apply,
      eval_map_algebraMap, x.Φ_map, aeval_algebraMap_apply_eq_algebraMap_eval] at e
    simp only [P, d0, d1, d2, d3, d4, eval_add, eval_finsetSum, eval_monomial, eval_C, map_sub (algebraMap B F),
      mul_comm _ (a.2 ^ _), mul_sub, sum_sub_distrib, pow_one, show ∀ y : Dom, ev G y = G.eval y.1 from fun _ => rfl]
    linear_combination e
  · rw [← h]
    exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
end FoldedRowStep.FoldedRowProofs
end

-- ===== module StepHGen (generic c >= 2, e >= 2*c - 1, tau >= 1 for B32 ⊂ E2) =====
section StepHGen
/-!
# Generic Step H (`folded-row-per-level`) for arbitrary `(c, e, τ)` (`B32 ⊂ E2`, `c = 4`)

Generalizes `FoldedRowStep` (`c = 3, e = 4, τ = 5`) to arbitrary `(c, e, τ)` with `2 ≤ c`,
`2 * (c - 1) ≤ e - 1`, `e ≤ j₁ + 1`, instantiable for:
- `final-P1-560`: `Dom = 2^23, μ = 1024, H = 64, N = 71680, As = 787000, c = 4, e = 15, j₁ = 14, τ = 8`
- `final-P1-545`: `Dom = 2^23, μ = 1024, H = 64, N = 69760, As = 773000, c = 4, e = 15, j₁ = 14, τ = 8`
- `final-P2-592`: `Dom = 2^23, μ = 2048, H = 32, N = 75776, As = 808000, c = 4, e = 15, j₁ = 14, τ = 8`
- `every-P1-560`: `Dom = 2^20, μ = 2048, H = 64, N = 143360, As = 394000, c = 4, e = 11, j₁ = 10, τ = 8`
- `every-P1-545`: `Dom = 2^20, μ = 2048, H = 64, N = 139520, As = 389000, c = 4, e = 11, j₁ = 10, τ = 8`
-/

open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldedRowStepGen
open PolyMultLevels FoldTowerTests FoldedRowStep.FoldedRowProofs

variable {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype F] [AddCommGroup Rd] [Module F Rd]

/-- Opening-round transcript for generic `(c, e, τ, ν)`. -/
structure EndGen (F Rd : Type) [Field F] [AddCommGroup Rd] [Module F Rd] (c e τ ν : ℕ) where
  χ : Fin τ → F
  π : Fin c → Fin τ → F
  out : (Fin ν → F) × Dual F (F[X] × Rd) × F
  h : F[X]
  ζ : F
  Z : Fin e → F

/-- Generic `stepH`: `χ ∈ Z^τ`; `π ∈ F^{c × τ}`; `ν` sumcheck rounds; `h ∈ F[X]_{< H}`; `(ζ, Z) ∈ Z × F^e`. -/
noncomputable def stepHGen {c e τ ν : ℕ} (H : ℕ) (Z : Finset F)
    (ω : (Fin ν → Bool) → Dual F (F[X] × Rd)) (val : F) (ε₁ ε₂ : ℝ≥0) :
    Proto (EndGen F Rd c e τ ν) :=
  .coin ε₁ (Fin τ → Z) fun χ =>
  .send (Fin c → Fin τ → F) fun π =>
  (cubeRounds ν ω val).bind fun o =>
  .send (degreeLT F H) fun h =>
  .coin ε₂ (Z × (Fin e → F)) fun a =>
  .done ⟨fun j => χ j, π, o, h, a.1, a.2⟩

/-- Generic `ψ_a = [θ_a](σ) + m(σ) · Σ_{l < e} τ(Z_l · θ_a) X_l`. -/
noncomputable def psiGen {c e ν μ : ℕ} (σ : Split B B (Fin ν → Bool) μ) (θ : Fin c → F)
    (τ_proj : F →ₗ[B] B) (Xs : Fin e → B[X]) (ζ : F) (Z : Fin e → F) (a : Fin c) : B[X] :=
  aeval σ.sg (rep B ζ (θ a)) + aeval σ.sg (minpoly B ζ) * ∑ l, C (τ_proj (Z l * θ a)) * Xs l

/-- Validity of `G` for generic `(c, e, τ, ν)`. -/
def EndGen.Valid {Dom : Finset B} {c e τ ν μ : ℕ} (σ : Split B B (Fin ν → Bool) μ)
    (θ : Basis (Fin c) B F) (τ_proj : F →ₗ[B] B) (Xs : Fin e → B[X]) (V : Dom → F)
    (p : (Fin ν → Bool) → Rd) (o : EndGen F Rd c e τ ν) (N As : ℕ) (G : B[X]) : Prop :=
  Survives (fun a x => θ.repr (V x) a) N As o.χ o.π (psiGen σ θ τ_proj Xs o.ζ o.Z) G ∧
    ∑ u, eqw o.out.1 u * aeval o.ζ (σ.cmp G u) = o.h.eval o.ζ ∧
    o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u) = o.out.2.2

/-- Generic bijection `(Fin e → F) ≃ (Fin c → Fin e → B)` for any `c, e : ℕ`. -/
lemma zmapGen {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]
    {c e : ℕ} (θ : Basis (Fin c) B F) {τ_proj : F →ₗ[B] B} (hτ : τ_proj ≠ 0)
    {Xs : Fin e → B[X]} (hX : ∀ l, (Xs l).degree = (l : ℕ)) :
    ∃ equ : (Fin e → F) ≃ (Fin c → Fin e → B),
      ∀ Z a, poly (equ Z a) = ∑ l, C (τ_proj (Z l * θ a)) * Xs l := by
  have hp : ∀ (Z : Fin e → F) a,
      poly (fun j : Fin e => (∑ l, C (τ_proj (Z l * θ a)) * Xs l).coeff j) = _ := fun Z a =>
    poly_coeffs (deg_sum_lt _ fun l _ => deg_mul_lt (d := 0) (n := e) (natDegree_C _).le
      (by rw [hX]; exact_mod_cast l.2) le_rfl)
  have li : ∀ g : Fin e → B, ∑ l, C (g l) * Xs l = 0 → ∀ l, g l = 0 := fun g hg => by
    by_contra hne
    obtain ⟨l₀, hl₀, hmax⟩ := exists_max_image ({l : Fin e | g l ≠ 0} : Finset (Fin e)) (fun l => (l : ℕ))
      (let ⟨l, hl⟩ := not_forall.1 hne; ⟨l, by simpa using hl⟩)
    simp only [mem_filter, mem_univ, true_and] at hl₀ hmax
    have hco := congrArg (fun p => p.coeff (l₀ : ℕ)) hg
    simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at hco
    rw [sum_eq_single l₀ (fun l _ hl => ?_) (by simp)] at hco
    · exact mul_ne_zero hl₀ (coeff_ne_zero_of_eq_degree (hX l₀)) hco
    · by_cases hgl : g l = 0
      · simp [hgl]
      · have hlt : (l : ℕ) < (l₀ : ℕ) := (hmax l hgl).lt_of_ne (Fin.val_ne_of_ne hl)
        rw [coeff_eq_zero_of_degree_lt (by rw [hX]; exact_mod_cast hlt), mul_zero]
  refine ⟨Equiv.ofBijective (fun Z a (j : Fin e) => (∑ l, C (τ_proj (Z l * θ a)) * Xs l).coeff j)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun Z Z' h => funext fun l => by_contra fun hn => hτ ?_,
      by simp [Module.card_fintype θ, ← pow_mul, mul_comm]⟩), hp⟩
  have : τ_proj ∘ₗ LinearMap.mulLeft B (Z l - Z' l) = 0 := θ.ext fun a =>
    li (fun l => τ_proj ((Z l - Z' l) * θ a)) (by
      simp only [sub_mul, map_sub, sum_sub_distrib, sub_eq_zero]
      exact (hp Z a).symm.trans ((congrArg poly (congrFun h a)).trans (hp Z' a))) l
  ext x
  simpa [mul_div_cancel₀ _ (sub_ne_zero.2 hn)] using LinearMap.congr_fun this (x / (Z l - Z' l))

/-- **Generic Step H soundness (`folded_step_sound_gen`)** for any `c ≥ 2`, `2*(c-1) ≤ e-1`, `e ≤ j₁+1`,
arbitrary `τ, ν, μ, H, N, As, j₁`, and decoupled `εz, εζ`. -/
theorem folded_step_sound_gen {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]
    [AddCommGroup Rd] [Module F Rd] {c e τ ν μ H N As j₁ : ℕ} {Dom : Finset B}
    (σ : Split B B (Fin ν → Bool) μ) (θ : Basis (Fin c) B F) {τ_proj : F →ₗ[B] B} (hτ : τ_proj ≠ 0)
    (Xs : Fin e → B[X]) (hX : ∀ l, (Xs l).degree = (l : ℕ)) {Z : Finset F}
    (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    (hc2 : 2 ≤ c) (hce : 2 * (c - 1) ≤ e - 1) (heJ : e ≤ j₁ + 1) (hτ0 : 0 < τ)
    (hN : μ * H + c * μ + (e - 1) ≤ N) (hA : N ≤ As) (hn : As ≤ Dom.card)
    (hj : Dom.card.choose e * Fintype.card F ≤ (j₁ + 1).choose e * Fintype.card B ^ e)
    (hJ : Dom.card * N < (As - j₁) ^ 2)
    {εz εζ ε₁ ε₂ : ℝ≥0} (hεz : 0 < εz) (hεζ : 0 < εζ)
    (h₁ : ((N + c * (c * μ + e) : ℕ) / Z.card) ^ τ *
      ((Z.card * JJ Dom.card (N + 2 * (c - 1) - (e - 1)) (As - j₁)) ^ 2 +
        (JJ Dom.card N As / εz) ^ (c + 1) / εζ) ≤ ε₁)
    (h₂ : εz + εζ + ((N + μ - 1) / μ + 2 * c - 2 + c * τ + 2 : ℕ) / Z.card ≤ ε₂)
    (V : Dom → F) (ω : (Fin ν → Bool) → Dual F (F[X] × Rd)) (p : (Fin ν → Bool) → Rd) (val : F) :
    ∃ f : (Fin τ → F) → (Fin c → Fin τ → F) → Table B (Fin c × (Fin ν → Bool)) H,
      (stepHGen (c := c) (e := e) (τ := τ) H Z ω val ε₁ ε₂).RBR fun o =>
        ∀ G, Survives (fun a x => θ.repr (V x) a) N As o.χ o.π (psiGen σ θ τ_proj Xs o.ζ o.Z) G →
          ∑ u, eqw o.out.1 u * aeval o.ζ (σ.cmp G u) = o.h.eval o.ζ →
          o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u) = o.out.2.2 →
          ∑ u, ω u (PolyMultLevels.fold θ fun a => (f o.χ o.π (a, u) : B[X]), p u) = val ∧
          ({x ∈ passing univ (fun a x => θ.repr (V x) a) (psiGen σ θ τ_proj Xs o.ζ o.Z) G |
            ev (σ.word θ (f o.χ o.π)) x ≠ V x} : Finset Dom).card ≤ j₁ := by
  have : Module.Finite B F := Module.Finite.of_finite
  have hc : finrank B F = c := by rw [finrank_eq_card_basis θ, Fintype.card_fin]
  have hμ := σ.pos
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hZF : (Z.card : ℝ) ≤ Fintype.card F := by exact_mod_cast card_le_univ Z
  have hεz' : (0 : ℝ) < εz := hεz
  have hεζ' : (0 : ℝ) < εζ := hεζ
  have hlt : N < As - j₁ := by
    by_contra h
    exact absurd hJ (not_lt.2 (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)))
  have hN5_le : N + 2 * (c - 1) - (e - 1) ≤ N := by omega
  have hN5_pos : 0 < N + 2 * (c - 1) - (e - 1) := by
    have : 1 ≤ c * μ := Nat.mul_pos (by omega) hμ
    omega
  have hH' : H ≤ (N + μ - 1) / μ := (Nat.le_div_iff_mul_le hμ).2 (by rw [mul_comm H]; omega)
  have hk' : N - c * μ - (e - 1) ≤ μ * ((N + μ - 1) / μ) := by
    have := Nat.div_add_mod (N + μ - 1) μ
    have := Nat.mod_lt (N + μ - 1) hμ
    omega
  have hje : 0 < (j₁ + 1).choose e := Nat.pos_of_mul_pos_right
    ((Nat.mul_pos (Nat.choose_pos (by omega)) Fintype.card_pos).trans_le hj)
  obtain ⟨equ, he⟩ := zmapGen θ hτ hX
  rcases Z.eq_empty_or_nonempty with rfl | hZ0
  · exact ⟨0, fun _ => False, by rw [Pr_false fun _ h => h]; positivity,
      fun χ => (notMem_empty _ (χ ⟨0, by omega⟩).2).elim⟩
  have hZ1 : (0 : ℝ) < Z.card := by exact_mod_cast card_pos.2 hZ0
  obtain ⟨f, hf⟩ := pins_padded σ (w := c) (e := e) (τ := τ) (H := H) (As := As) (J := j₁)
    (k' := N - c * μ - (e - 1)) (H' := (N + μ - 1) / μ) hH' hk'
    (εz := εz) (εζ := εζ) (ε₁ := ε₁)
    (ε₂ := εζ + ((N + μ - 1) / μ + 2 * c - 2 + c * τ : ℕ) / Z.card)
    (ε₃ := εz + 2 / Fintype.card F)
    (fun a x => θ.repr (V x) a) hZ (π := cubeRounds ν ω val) (y := fun o j => θ j.1 * eqw o.1 j.2)
    (Adm := fun o => {h | o.2.1 (h, ∑ u, eqw o.1 u • p u) = o.2.2})
    (Rel := fun f => ∑ u, ω u (PolyMultLevels.fold θ fun a => (f (a, u) : B[X]), p u) = val)
    (fun f hf => (cube_sound _ _ _ _ hf).mono fun o ho eq0 => ho (Eq.trans (congrArg _ (Prod.ext (by
      simp only [Prod.fst_sum, Prod.smul_fst, PolyMultLevels.fold, Fintype.sum_prod_type_right, C_mul',
        smul_sum, smul_smul, mul_comm]) (by simp only [Prod.snd_sum, Prod.smul_snd]))) eq0))
    (fun a ha => (sumcheck_avoid ν _ _ (fun u => ∑ i, a (i, u) • θ i) fun h0 => ha (funext fun j =>
      Fintype.linearIndependent_iff.1 θ.linearIndependent _ (congrFun h0 j.2) j.1)).mono fun o ho eq0 =>
        ho (Eq.trans (by
          simp only [Fintype.sum_prod_type_right, smul_eq_mul, mul_sum, Algebra.smul_def]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) eq0))
    (Φ := fun o ζ g => ∑ u, eqw o.1 u * aeval ζ (σ.cmp g u))
    (Mu := fun ζ a => aeval σ.sg (rep B ζ (θ a)))
    (N₁ := N) hc rfl (by omega)
    (fun o ζ h =>
      have h := realises_product σ (hZ ζ h) θ (eqw o.1)
      have hcm : (c - 1) * μ ≤ c * μ := Nat.mul_le_mul_right μ (by omega)
      ⟨h.add, h.semi, fun i => (h.deg i).trans (by rw [hc]; omega), h.weight⟩)
    hc2 (by omega) heJ
    (by
      rw [one_div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) hF, one_mul, mul_comm (_ ^ e : ℝ)]
      exact_mod_cast hj)
    hA (pack_JJ (by have : 1 ≤ c * μ := Nat.mul_pos (by omega) hμ; omega) hA
      ((Nat.mul_le_mul_left _ (by omega)).trans_lt (hJ.trans_le (Nat.pow_le_pow_left (by omega) 2))))
    (by omega)
    (ℒ₅ := JJ Dom.card (N + 2 * (c - 1) - (e - 1)) (As - j₁)) (by
      rw [show N - c * μ - (e - 1) + c * μ + 2 * (c - 1) = N + 2 * (c - 1) - (e - 1) by omega]
      exact pack_JJ hN5_pos (by omega) ((Nat.mul_le_mul_left _ (by omega)).trans_lt hJ))
    hεz' hεζ'
    (by
      refine le_trans ?_ (NNReal.coe_le_coe.2 h₁)
      have : ((N + c * (c * μ + e) : ℕ) : ℝ) = ((N + c * (c * μ + e) : ℕ) : ℝ) := rfl
      push_cast
      exact le_rfl)
    (by simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast]; exact le_rfl) (by simp)
  obtain ⟨b1, p1, g1⟩ := hf
  refine ⟨f, b1, p1, fun χ hχ π => (Proto.rbr_bind _ _).2
    (((Proto.rbr_bind _ _).1 (g1 χ hχ π)).mono fun o ho h => ?_)⟩
  obtain ⟨b2, p2, g2⟩ := ho h
  choose! b3 p3 g3 using g2
  refine ⟨fun a => b2 a.1 ∨ b3 a.1 (equ a.2), (Pr_prod_le (Bad := b2) zero_le_one (NNReal.coe_nonneg _)
    (fun _ _ => Pr_le_one _) fun ζ hζ => (Pr_mono fun _ h => h.resolve_left hζ).trans
      ((Pr_equiv equ (b3 ζ)).trans_le ((Pr_inst _ _ _).trans_le (p3 ζ hζ)))).trans ?_, fun a ha G hG h1 h2 => ?_⟩
  · refine le_trans ?_ (NNReal.coe_le_coe.2 h₂)
    have a1 : (2 : ℝ) / Fintype.card F ≤ 2 / Z.card := by gcongr
    have hsum : ((N + μ - 1) / μ + 2 * c - 2 + c * τ + 2 : ℕ) =
        ((N + μ - 1) / μ + 2 * c - 2 + c * τ) + 2 := by omega
    rw [hsum, Nat.cast_add _ 2, add_div]
    push_cast at p2 ⊢
    linarith
  rw [not_or] at ha
  have e1 : psiGen σ θ τ_proj Xs a.1 a.2 = lateMult (fun i => aeval σ.sg (rep B a.1.1 (θ i)))
      (aeval σ.sg (minpoly B a.1.1)) (equ a.2) := funext fun i => by rw [psiGen, lateMult, he]
  simp only [e1] at hG ⊢
  obtain ⟨r1, r2⟩ := g3 a.1 ha.1 _ ha.2 G hG h2 h1
  refine ⟨r1, le_trans (card_le_card fun x hx => ?_) r2⟩
  simp only [mem_filter] at hx ⊢
  refine ⟨hx.1, by_contra fun hn => hx.2 ?_⟩
  simp only [not_exists, not_not] at hn
  rw [Split.word, ev_sum, ← θ.sum_repr (V x)]
  exact sum_congr rfl fun i _ => by rw [ev_mul, ev_C, ev_map, hn, Algebra.smul_def, mul_comm]

/-! ## Exact integer parameter verifier (`decide +kernel`) for `final` and `every` tracks -/

/-- Exact integer check of all `folded_step_sound_gen` numeric hypotheses at `B = B32`, `F = E2` (`c = 4`),
`Z = GensD` (`|Z| = 2^128 - 2^64`), `εz = εζ = 2^-epsLog`, target `ε₁ ≤ 2023 * 2^-139` (`g_chi = 0`)
and `ε₂ ≤ 2023 * 2^gZeta * 2^-139` (`gZeta`-bit PoW on `(ζ, Z)`). -/
def stepHC4Check (domLog μ H N As j₁ e τ epsLog gZeta : ℕ) : Bool :=
  let Dom := 2 ^ domLog
  let B := 2 ^ 32
  let F := 2 ^ 128
  let Z := F - 2 ^ 64
  let H' := (N + μ - 1) / μ
  let N5 := N + 6 - (e - 1)
  let L4 := JJ Dom N As
  let L5 := JJ Dom N5 (As - j₁)
  decide (6 ≤ e - 1) &&
  decide (e ≤ j₁ + 1) &&
  decide (μ * H + 4 * μ + (e - 1) ≤ N) &&
  decide (N ≤ As) &&
  decide (As ≤ Dom) &&
  decide (Dom ^ e * F ≤ B ^ e) &&
  decide (Dom * N < (As - j₁) ^ 2) &&
  decide (epsLog ≤ 139) &&
  decide (((N + 4 * (4 * μ + e)) ^ τ) * ((Z * L5) ^ 2 + L4 ^ 5 * 2 ^ (6 * epsLog)) * 2 ^ 139 ≤ 2023 * Z ^ τ) &&
  decide ((2 * Z + (H' + 6 + 4 * τ + 2) * 2 ^ epsLog) * 2 ^ (139 - epsLog) ≤ 2023 * 2 ^ gZeta * Z)

/-- Certified `final-P1-560`: `Dom=2^23, μ=1024, H=64, N=71680 (=128*560), As=787000, j₁=14, e=15, τ=8, gZeta=10b`. -/
theorem stepHC4_final_P1_560 : stepHC4Check 23 1024 64 71680 787000 14 15 8 120 10 = true := by
  decide +kernel

/-- Certified `final-P1-545`: `Dom=2^23, μ=1024, H=64, N=69760 (=128*545), As=773000, j₁=14, e=15, τ=8, gZeta=10b`. -/
theorem stepHC4_final_P1_545 : stepHC4Check 23 1024 64 69760 773000 14 15 8 120 10 = true := by
  decide +kernel
theorem stepHC4_final_P1_546 : stepHC4Check 23 1024 64 69888 773357 14 15 8 120 10 = true := by
  decide +kernel
theorem stepHC4_final_P1_546_dom25 : stepHC4Check 25 1024 64 69888 1563868 18 19 8 120 10 = true := by
  decide +kernel
theorem stepHC4_final_P1_546_dom24 : stepHC4Check 24 1024 64 69888 1098681 15 16 8 120 10 = true := by
  decide +kernel

/-- Certified `final-P2-592`: `Dom=2^23, μ=2048, H=32, N=75776 (=128*592), As=808000, j₁=14, e=15, τ=8, gZeta=11b`. -/
theorem stepHC4_final_P2_592 : stepHC4Check 23 2048 32 75776 808000 14 15 8 119 11 = true := by
  decide +kernel

/-- Certified `every-P1-560` (2^20 domain parameter set): `Dom=2^20, μ=2048, H=64, N=143360, As=394000, j₁=10, e=11, τ=8, gZeta=10b`. -/
theorem stepHC4_every_P1_560 : stepHC4Check 20 2048 64 143360 394000 10 11 8 120 10 = true := by
  decide +kernel

/-- Certified `every-P1-545` (2^20 domain parameter set): `Dom=2^20, μ=2048, H=64, N=139520, As=389000, j₁=10, e=11, τ=8, gZeta=10b`. -/
theorem stepHC4_every_P1_545 : stepHC4Check 20 2048 64 139520 389000 10 11 8 120 10 = true := by
  decide +kernel

/-- Negative control: `τ = 7` at `final-P1-560` is REJECTED by the kernel checker. -/
theorem stepHC4_final_P1_560_tau7_fails : stepHC4Check 23 1024 64 71680 787000 14 15 7 120 10 = false := by
  decide +kernel

end FoldedRowStepGen
end StepHGen

section StepHGenNext
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldedRowStepGen
open PolyMultLevels FoldTowerTests FoldedRowStep.FoldedRowProofs

variable {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]
  [AddCommGroup Rd] [Module F Rd]

/-- Data of the next-table test for generic `(c, e, τ, ν)`. -/
structure NextGen {c e τ ν μ : ℕ} (σ : Split B B (Fin ν → Bool) μ)
    (p : (Fin ν → Bool) → Rd) (Rn : Type) [AddCommGroup Rn] [Module F Rn]
    (o : EndGen F Rd c e τ ν) (n : ℕ) where
  cell : (Fin n → Bool) → B[X] → B[X]
  cellF : (Fin n → Bool) → F[X] →ₗ[F] F[X]
  cell_map : ∀ b g, cellF b (g.map (algebraMap B F)) = (cell b g).map (algebraMap B F)
  Φ : Dual F F[X]
  Φ_map : ∀ G : B[X], Φ (G.map (algebraMap B F)) = ∑ u, eqw o.out.1 u * aeval o.ζ (σ.cmp G u)
  val : Dual F F[X]
  v : F
  ra : (Fin n → Bool) → Dual F Rn
  rp : (Fin n → Bool) → Rn
  ride : ∑ b, ra b (rp b) = o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u)

/-- Generic next-table test: points `q ∈ Q` and `γ ∈ F` in one draw, combining `val`, `τ` pins,
`t` opened positions, and `h(ζ)` with powers `γ, γ², …, γ^(2 + τ + t)`, then `n` sumcheck rounds. -/
noncomputable def NextGen.test {Dom : Finset B} {c e τ ν μ n t : ℕ} {σ : Split B B (Fin ν → Bool) μ}
    {p : (Fin ν → Bool) → Rd} {Rn : Type} [AddCommGroup Rn] [Module F Rn]
    {o : EndGen F Rd c e τ ν} (x : NextGen σ p Rn o n) (θ : Basis (Fin c) B F)
    (τ_proj : F →ₗ[B] B) (Xs : Fin e → B[X]) (V : Dom → F)
    {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) (ε : ℝ≥0) :
    Proto ((Fin n → F) × Dual F (F[X] × Rn) × F) :=
  .coin ε (Q × F) fun ch =>
  let q := ch.1
  let γ := ch.2
  let ψ := psiGen σ θ τ_proj Xs o.ζ o.Z
  let W : Dual F F[X] := γ • x.val + ∑ j : Fin τ, γ ^ (2 + j : ℕ) • leval (o.χ j) +
    ∑ s : Fin t, γ ^ (2 + τ + s : ℕ) • leval (algebraMap B F (pts q s)) + γ ^ (2 + τ + t) • x.Φ
  cubeRounds n (fun b => (W ∘ₗ x.cellF b).coprod (x.ra b))
    (o.out.2.2 + γ * x.v + ∑ j : Fin τ, γ ^ (2 + j : ℕ) * ∑ a, aeval (o.χ j) (ψ a) * o.π a j +
      ∑ s : Fin t, γ ^ (2 + τ + s : ℕ) * algebraMap B F (∑ a, ev (ψ a) (pts q s) * θ.repr (V (pts q s)) a) +
      γ ^ (2 + τ + t) * o.h.eval o.ζ)

omit [Fintype B] in
/-- **Generic next-table test soundness (`stepFixedWord_gen`)** for any `(c, e, τ, ν, n, t)`. -/
theorem stepFixedWord_gen {Dom : Finset B} {c e τ ν μ n t N As : ℕ}
    {σ : Split B B (Fin ν → Bool) μ} (θ : Basis (Fin c) B F) (τ_proj : F →ₗ[B] B)
    (Xs : Fin e → B[X]) (V : Dom → F) {p : (Fin ν → Bool) → Rd} {o : EndGen F Rd c e τ ν}
    {Rn : Type} [AddCommGroup Rn] [Module F Rn] (x : NextGen σ p Rn o n)
    {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) {εq : ℝ≥0}
    (cov : ∀ S : Finset Dom, S.card < As → Pr (fun q => ∀ s, pts q s ∈ S) ≤ εq)
    (T : (Fin n → Bool) → B[X]) (hT : (∑ b, x.cell b (T b)).degree < N) :
    (x.test θ τ_proj Xs V pts (εq + (t + (2 + τ) : ℕ) / Fintype.card F)).RBR fun ev_out =>
      ev_out.2.1 (∑ b, eqw ev_out.1 b • (T b).map (algebraMap B F), ∑ b, eqw ev_out.1 b • x.rp b) =
        ev_out.2.2 →
      o.Valid σ θ τ_proj Xs V p N As (∑ b, x.cell b (T b)) ∧
        x.val ((∑ b, x.cell b (T b)).map (algebraMap B F)) = x.v := by
  set G := ∑ b, x.cell b (T b) with hG
  set ψ := psiGen σ θ τ_proj Xs o.ζ o.Z
  by_cases hv : o.Valid σ θ τ_proj Xs V p N As G ∧ x.val (G.map (algebraMap B F)) = x.v
  · exact Proto.rbr_of_forall (fun _ _ => hv) _
  let d0 := o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u) - o.out.2.2
  let d1 := x.val (G.map (algebraMap B F)) - x.v
  let d2 := fun j => aeval (o.χ j) G - ∑ a, aeval (o.χ j) (ψ a) * o.π a j
  let d3 := fun y : Dom => algebraMap B F (ev G y - ∑ a, ev (ψ a) y * θ.repr (V y) a)
  let d4 := ∑ u, eqw o.out.1 u * aeval o.ζ (σ.cmp G u) - o.h.eval o.ζ
  let P : Q → F[X] := fun q => C d0 + monomial 1 d1 + ∑ j : Fin τ, monomial (2 + j : ℕ) (d2 j) +
    ∑ s : Fin t, monomial (2 + τ + s : ℕ) (d3 (pts q s)) + monomial (2 + τ + t) d4
  have dP : ∀ q, (P q).natDegree ≤ t + (2 + τ) := fun q => by
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (by simp) ?_) (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_))
      (natDegree_sum_le_of_forall_le _ _ fun s _ => ?_)) ?_ <;> exact (natDegree_monomial_le _).trans (by omega)
  refine ⟨fun a => (P a.1).eval a.2 = 0, (Pr_prod_le (E := fun a : Q × F => (P a.1).eval a.2 = 0)
    (Bad := fun q => P q = 0) (q := (t + (2 + τ) : ℕ) / Fintype.card F) zero_le_one (by positivity)
    (fun _ _ => Pr_le_one _) fun q hq => Pr_zero hq (dP q)).trans ?_, fun a ha => (cube_sound _ _ _
      (fun b => ((T b).map (algebraMap B F), x.rp b)) fun e_eq => ha ?_).mono fun ev_out he h => (he ?_).elim⟩
  · rw [mul_one]
    push_cast
    refine add_le_add ?_ le_rfl
    have co : ∀ q, P q = 0 → ∀ m : ℕ, (if m = 0 then d0 else 0) + (if 1 = m then d1 else 0) +
        ∑ j : Fin τ, (if 2 + j = m then d2 j else 0) +
        ∑ s : Fin t, (if 2 + τ + s = m then d3 (pts q s) else 0) +
        (if 2 + τ + t = m then d4 else 0) = 0 := fun q hq m => by
      simpa only [P, coeff_add, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, coeff_C, coeff_zero] using
        congrArg (fun p => p.coeff m) hq
    by_cases hA : As ≤ (passing univ (fun a x => θ.repr (V x) a) ψ G).card
    · refine (Pr_false fun q hq => hv ⟨⟨⟨hT, fun j => sub_eq_zero.1 ?_, hA⟩, sub_eq_zero.1 ?_, sub_eq_zero.1 ?_⟩,
        sub_eq_zero.1 ?_⟩).trans_le εq.2
      · have := co q hq (2 + j)
        rwa [ite_eq_right (by omega), ite_eq_right (by omega),
          sum_eq_single j (fun _ _ h => ite_eq_right (by omega)) (by simp),
          ite_eq_left rfl, sum_eq_zero fun _ _ => ite_eq_right (by omega),
          ite_eq_right (by omega), add_zero, add_zero, add_zero, zero_add] at this
      · have := co q hq (2 + τ + t)
        rwa [ite_eq_right (by omega), ite_eq_right (by omega),
          sum_eq_zero fun _ _ => ite_eq_right (by omega),
          sum_eq_zero fun _ _ => ite_eq_right (by omega),
          ite_eq_left rfl, add_zero, add_zero, add_zero, zero_add] at this
      · have := co q hq 0
        rwa [ite_eq_left rfl, ite_eq_right (by omega),
          sum_eq_zero fun _ _ => ite_eq_right (by omega),
          sum_eq_zero fun _ _ => ite_eq_right (by omega),
          ite_eq_right (by omega), add_zero, add_zero, add_zero, add_zero] at this
      · have := co q hq 1
        rwa [ite_eq_right (by omega), ite_eq_left rfl,
          sum_eq_zero fun _ _ => ite_eq_right (by omega),
          sum_eq_zero fun _ _ => ite_eq_right (by omega),
          ite_eq_right (by omega), add_zero, add_zero, add_zero, zero_add] at this
    · refine (Pr_mono fun q hq s => ?_).trans (cov _ (not_le.1 hA))
      rw [passing, mem_filter]
      refine ⟨mem_univ _, sub_eq_zero.1 ((map_eq_zero (algebraMap B F)).1 ?_)⟩
      have := co q hq (2 + τ + s)
      rwa [ite_eq_right (by omega), ite_eq_right (by omega),
        sum_eq_zero fun _ _ => ite_eq_right (by omega),
        sum_eq_single s (fun _ _ h => ite_eq_right (by omega)) (by simp),
        ite_eq_left rfl, ite_eq_right (by omega), add_zero, add_zero, add_zero, zero_add] at this
  · simp only [LinearMap.coprod_apply, LinearMap.comp_apply, x.cell_map, sum_add_distrib, ← map_sum,
      ← Polynomial.map_sum, ← hG, x.ride] at e_eq
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, leval_apply,
      eval_map_algebraMap, x.Φ_map, aeval_algebraMap_apply_eq_algebraMap_eval] at e_eq
    simp only [P, d0, d1, d2, d3, d4, eval_add, eval_finsetSum, eval_monomial, eval_C, map_sub (algebraMap B F),
      mul_comm _ (a.2 ^ _), mul_sub, sum_sub_distrib, pow_one, show ∀ y : Dom, ev G y = G.eval y.1 from fun _ => rfl]
    linear_combination e_eq
  · rw [← h]
    exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))

/-- Generic symbolic arithmetic bridge (parameterized by `Z0` and `p139` so `ring`/`push_cast` never
expand `2^128 - 2^64` or `2^139` into numerals). -/
private theorem stepHC4Check_sound_aux {Z0 p139 domLog μ N As j₁ e τ epsLog gZeta : ℕ}
    (hZ0pos : 0 < Z0) (heps : epsLog ≤ p139)
    (h1n : (N + 4 * (4 * μ + e)) ^ τ *
      ((Z0 * JJ (2 ^ domLog) (N + 6 - (e - 1)) (As - j₁)) ^ 2 +
        JJ (2 ^ domLog) N As ^ 5 * 2 ^ (6 * epsLog)) * 2 ^ p139 ≤ 2023 * Z0 ^ τ)
    (h2n : (2 * Z0 + ((N + μ - 1) / μ + 6 + 4 * τ + 2) * 2 ^ epsLog) *
      2 ^ (p139 - epsLog) ≤ 2023 * 2 ^ gZeta * Z0) :
    (((N + 4 * (4 * μ + e) : ℕ) : ℝ≥0) / (Z0 : ℝ≥0)) ^ τ *
      (((Z0 : ℝ≥0) * (JJ (2 ^ domLog) (N + 6 - (e - 1)) (As - j₁) : ℝ≥0)) ^ 2 +
        ((JJ (2 ^ domLog) N As : ℝ≥0) / ((2 : ℝ≥0)⁻¹ ^ epsLog)) ^ 5 / ((2 : ℝ≥0)⁻¹ ^ epsLog)) ≤
      (2023 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ p139 ∧
    (2 : ℝ≥0)⁻¹ ^ epsLog + (2 : ℝ≥0)⁻¹ ^ epsLog +
      (((N + μ - 1) / μ + 6 + 4 * τ + 2 : ℕ) : ℝ≥0) / (Z0 : ℝ≥0) ≤
      (2023 : ℝ≥0) * (2 : ℝ≥0) ^ gZeta * (2 : ℝ≥0)⁻¹ ^ p139 := by
  have hZpos : (0 : ℝ≥0) < (Z0 : ℝ≥0) := Nat.cast_pos.2 hZ0pos
  have hEpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ epsLog := by positivity
  have h2pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ p139 := by positivity
  refine ⟨?_, ?_⟩
  · have h1r : ((((N + 4 * (4 * μ + e)) ^ τ *
        ((Z0 * JJ (2 ^ domLog) (N + 6 - (e - 1)) (As - j₁)) ^ 2 +
          JJ (2 ^ domLog) N As ^ 5 * 2 ^ (6 * epsLog)) * 2 ^ p139 : ℕ) : ℝ≥0)) ≤
        (((2023 * Z0 ^ τ : ℕ) : ℝ≥0)) := Nat.cast_le.2 h1n
    have hpow6 : ((2 : ℝ≥0) ^ (6 * epsLog)) = ((2 : ℝ≥0) ^ epsLog) ^ 5 * (2 : ℝ≥0) ^ epsLog := by
      rw [show 6 * epsLog = epsLog * 5 + epsLog by omega, pow_add, pow_mul]
    rw [div_pow, inv_pow, inv_pow, ← div_eq_mul_inv (2023 : ℝ≥0), div_eq_mul_inv _ ((2 : ℝ≥0) ^ epsLog)⁻¹, inv_inv,
      div_eq_mul_inv _ ((2 : ℝ≥0) ^ epsLog)⁻¹, inv_inv, div_mul_eq_mul_div,
      div_le_div_iff₀ (pow_pos hZpos τ) h2pos]
    calc ((N + 4 * (4 * μ + e) : ℕ) : ℝ≥0) ^ τ *
          (((Z0 : ℝ≥0) * (JJ (2 ^ domLog) (N + 6 - (e - 1)) (As - j₁) : ℝ≥0)) ^ 2 +
            ((JJ (2 ^ domLog) N As : ℝ≥0) * (2 : ℝ≥0) ^ epsLog) ^ 5 * (2 : ℝ≥0) ^ epsLog) * (2 : ℝ≥0) ^ p139
        = ((((N + 4 * (4 * μ + e)) ^ τ *
            ((Z0 * JJ (2 ^ domLog) (N + 6 - (e - 1)) (As - j₁)) ^ 2 +
              JJ (2 ^ domLog) N As ^ 5 * 2 ^ (6 * epsLog)) * 2 ^ p139 : ℕ) : ℝ≥0)) := by
          push_cast; rw [hpow6, mul_pow]; ring
      _ ≤ (((2023 * Z0 ^ τ : ℕ) : ℝ≥0)) := h1r
      _ = 2023 * (Z0 : ℝ≥0) ^ τ := by push_cast; ring
  · have hsplit : (2 : ℝ≥0) ^ p139 = (2 : ℝ≥0) ^ epsLog * (2 : ℝ≥0) ^ (p139 - epsLog) := by
      rw [← pow_add, Nat.add_sub_cancel' heps]
    have h2r : (((2 * Z0 + ((N + μ - 1) / μ + 6 + 4 * τ + 2) * 2 ^ epsLog) *
        2 ^ (p139 - epsLog) : ℕ) : ℝ≥0) ≤
        ((2023 * 2 ^ gZeta * Z0 : ℕ) : ℝ≥0) := Nat.cast_le.2 h2n
    rw [inv_pow, inv_pow, ← div_eq_mul_inv ((2023 : ℝ≥0) * (2 : ℝ≥0) ^ gZeta)]
    have hlhs : ((2 : ℝ≥0) ^ epsLog)⁻¹ + ((2 : ℝ≥0) ^ epsLog)⁻¹ +
        (((N + μ - 1) / μ + 6 + 4 * τ + 2 : ℕ) : ℝ≥0) / (Z0 : ℝ≥0) =
        (2 * (Z0 : ℝ≥0) + (((N + μ - 1) / μ + 6 + 4 * τ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0) ^ epsLog) /
          ((2 : ℝ≥0) ^ epsLog * (Z0 : ℝ≥0)) := by
      field_simp [hEpos.ne', hZpos.ne']
      ring
    rw [hlhs, div_le_div_iff₀ (mul_pos hEpos hZpos) h2pos, hsplit]
    have hmul : (2 * (Z0 : ℝ≥0) + (((N + μ - 1) / μ + 6 + 4 * τ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0) ^ epsLog) *
        ((2 : ℝ≥0) ^ epsLog * (2 : ℝ≥0) ^ (p139 - epsLog)) =
        (2 : ℝ≥0) ^ epsLog *
          ((((2 * Z0 + ((N + μ - 1) / μ + 6 + 4 * τ + 2) * 2 ^ epsLog) * 2 ^ (p139 - epsLog) : ℕ) : ℝ≥0)) := by
      push_cast; ring
    rw [hmul]
    calc (2 : ℝ≥0) ^ epsLog *
          ((((2 * Z0 + ((N + μ - 1) / μ + 6 + 4 * τ + 2) * 2 ^ epsLog) * 2 ^ (p139 - epsLog) : ℕ) : ℝ≥0))
        ≤ (2 : ℝ≥0) ^ epsLog * ((2023 * 2 ^ gZeta * Z0 : ℕ) : ℝ≥0) := by gcongr
      _ = 2023 * (2 : ℝ≥0) ^ gZeta * ((2 : ℝ≥0) ^ epsLog * (Z0 : ℝ≥0)) := by push_cast; ring

private theorem stepHC4_choose_aux {D F B e J : ℕ} (heJ : e ≤ J + 1) (hpow : D ^ e * F ≤ B ^ e) :
    D.choose e * F ≤ (J + 1).choose e * B ^ e := by
  have hch1 : D.choose e ≤ D ^ e := Nat.choose_le_pow D e
  have hch2 : 1 ≤ (J + 1).choose e := Nat.choose_pos heJ
  calc D.choose e * F ≤ D ^ e * F := Nat.mul_le_mul_right F hch1
    _ ≤ B ^ e := hpow
    _ = 1 * B ^ e := (one_mul _).symm
    _ ≤ (J + 1).choose e * B ^ e := Nat.mul_le_mul_right (B ^ e) hch2

/-- **Soundness bridge**: `stepHC4Check = true` proves all numeric hypotheses of `folded_step_sound_gen`
at `c = 4`, `|B| = 2^32`, `|F| = 2^128`, `|Z| = 2^128 - 2^64`, `εz = εζ = 2^-epsLog`,
`ε₁ = 2023 * 2^-139` (`g_chi = 0`) and `ε₂ = 2023 * 2^gZeta * 2^-139` (`gZeta`-bit PoW). -/
theorem stepHC4Check_sound {domLog μ H N As j₁ e τ epsLog gZeta : ℕ}
    (h : stepHC4Check domLog μ H N As j₁ e τ epsLog gZeta = true) :
    6 ≤ e - 1 ∧ e ≤ j₁ + 1 ∧ μ * H + 4 * μ + (e - 1) ≤ N ∧ N ≤ As ∧ As ≤ 2 ^ domLog ∧
    (2 ^ domLog).choose e * 2 ^ 128 ≤ (j₁ + 1).choose e * (2 ^ 32) ^ e ∧
    2 ^ domLog * N < (As - j₁) ^ 2 ∧
    (((N + 4 * (4 * μ + e) : ℕ) : ℝ≥0) / ((2 ^ 128 - 2 ^ 64 : ℕ) : ℝ≥0)) ^ τ *
      ((((2 ^ 128 - 2 ^ 64 : ℕ) : ℝ≥0) * (JJ (2 ^ domLog) (N + 6 - (e - 1)) (As - j₁) : ℝ≥0)) ^ 2 +
        ((JJ (2 ^ domLog) N As : ℝ≥0) / ((2 : ℝ≥0)⁻¹ ^ epsLog)) ^ 5 / ((2 : ℝ≥0)⁻¹ ^ epsLog)) ≤
      (2023 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 ∧
    (2 : ℝ≥0)⁻¹ ^ epsLog + (2 : ℝ≥0)⁻¹ ^ epsLog +
      (((N + μ - 1) / μ + 6 + 4 * τ + 2 : ℕ) : ℝ≥0) / ((2 ^ 128 - 2 ^ 64 : ℕ) : ℝ≥0) ≤
      (2023 : ℝ≥0) * (2 : ℝ≥0) ^ gZeta * (2 : ℝ≥0)⁻¹ ^ 139 := by
  unfold stepHC4Check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hce, heJ⟩, hN⟩, hA⟩, hn⟩, hpow⟩, hJ⟩, heps⟩, h1n⟩, h2n⟩ := h
  have hZ0pos : 0 < 2 ^ 128 - 2 ^ 64 :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hreal := stepHC4Check_sound_aux hZ0pos heps h1n h2n
  exact ⟨hce, heJ, hN, hA, hn, stepHC4_choose_aux heJ hpow, hJ, hreal.1, hreal.2⟩

end FoldedRowStepGen
end StepHGenNext
