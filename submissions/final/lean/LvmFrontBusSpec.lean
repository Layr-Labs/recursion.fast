import LvmFrontMech
import PackedBundle0102
import LvmSumcheckRound
import LvmSpineInstance
import LvmKeccakRmfeLit
import PackedBundle0041
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Basic.ENNReal.Inv
import PackedBundle0063Part2
import LvmGrandProductSecurity
import LvmCpAmbientStacking
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Lagrange
import PackedBundle0095Part1
import PackedBundle0059
import Mathlib.Algebra.BigOperators.Fin
import PackedBundle0048Part1
section
section
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Protocol
open scoped NNReal ENNReal
section
section Say
variable {S T : Type} {ι : Type} {O : ι → Type}
  {relIn : Set ((S × ∀ i, O i) × Unit)} {relOut : Set ((T × ∀ i, O i) × Unit)}
end Say
section Draw
variable {S T : Type} {ι : Type} {O : ι → Type} {f : E → T}
  {relIn : Set ((S × ∀ i, O i) × Unit)} {relOut : Set ((T × ∀ i, O i) × Unit)}
end Draw
end
end LeanVM.Protocol.EndToEnd.Front
end
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open scoped NNReal ENNReal
section
variable {εmax T : ENNReal}
section Round
variable {I : M3Instance} {X : Type} {d : ℕ}
  (Φ : SumcheckRound.Family E X (TheOracle I) Unit d) (j : ℕ)
end Round
section Sumcheck
variable {I : M3Instance} {X : Type} {d : ℕ} (Φ : SumcheckRound.Family E X (TheOracle I) Unit d)
  (cands : Word → Set (∀ i, TheOracle I i))
def vecOf (m : ℕ) (l : List E) : Vector E m := Vector.ofFn fun i ↦ l.getD i 0
variable {εmax T : ENNReal}
end Sumcheck
end
end LeanVM.Protocol.EndToEnd.Front
end
section
section
namespace LeanVM.Protocol
open LeanVM.Parameters CompPoly CMlPolynomialEval
open scoped NNReal
section
namespace Bus
variable {I : M3Instance}
end Bus
end
end LeanVM.Protocol
end
section
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval Polynomial
section
variable {R : Type*} [CommRing R] {n : ℕ}
namespace DegreeLEAt
variable {f g : Vector R n → R} {k d e : ℕ}
end DegreeLEAt
end
end LeanVM.Protocol
end
section
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open CompPoly CMlPolynomialEval
open scoped NNReal ENNReal
section
variable {εmax : ℝ≥0∞}
def abProg : VerifierProgram (List E × E) :=
  (VerifierProgram.sampleChallenges 4).bind fun as ↦ VerifierProgram.sampleChallenge.bind fun b ↦
      VerifierProgram.ret (as, b)
section Challenges
variable (I : M3Instance) (cands : Word → Set (∀ i, TheOracle I i)) (input : I.Stmt)
variable {εmax : ℝ≥0∞}
end Challenges
section Gkr
variable (I : M3Instance) (cands : Word → Set (∀ i, TheOracle I i))
  (data : Bus.Data I)
variable {εmax : ℝ≥0∞}
end Gkr
section Phase
variable (I : M3Instance) (hI : Bus.Conditions I) (cands : Word → Set (∀ i, TheOracle I i))
  (input : I.Stmt) (tables : List Verifier.Table) (layout : Verifier.Layout)
variable {εmax : ℝ≥0∞}
end Phase
end
end LeanVM.Protocol.EndToEnd.Front
end
section
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval
open scoped Polynomial
section
namespace Sumcheck
section Def
variable {F : Type} [Field F] {X : Type} {ι : Type} {O : ι → Type} {W : Type} {n m : ℕ}
structure Virtual (F X : Type) {ι : Type} (O : ι → Type) (W : Type) (n m : ℕ) [Field F] where
  tables : SumcheckRound.Ctx X O W → Fin m → CMlPolynomialEval F n
  formula : X → Vector F n → Vector F m → F
namespace Virtual
variable (V : Virtual F X O W n m)
end Virtual
abbrev CoordWeights (F X : Type) (n : ℕ) : Type := X → Fin n → F × F
variable [DecidableEq F]
end Def
section Complete
variable {F : Type} [Field F] {X : Type} {ι : Type} {O : ι → Type} {W : Type} {n m : ℕ}
  (V : Virtual F X O W n m) (wt : CoordWeights F X n)
variable {d : ℕ} (nodes : Fin (d + 1) → F)
variable (side : SumcheckRound.Ctx X O W → Prop)
variable [DecidableEq F]
end Complete
section Security
variable {F : Type} [Field F] [DecidableEq F]
  {X : Type} {ι : Type} {O : ι → Type} {W : Type}
  {n m : ℕ} (V : Virtual F X O W n m) (wt : CoordWeights F X n) {d : ℕ}
  (nodes : Fin (d + 1) → F) (side : SumcheckRound.Ctx X O W → Prop)
variable (inv : SumcheckRound.Ctx X O W → (j : ℕ) → Vector F j → Prop)
end Security
section Wire
variable {F : Type} [Field F] {d : ℕ}
variable {X : Type} {ι : Type} {O : ι → Type}
end Wire
end Sumcheck
end
end LeanVM.Protocol
end
section
namespace LeanVM.Protocol
open LeanVM.Parameters CompPoly CMlPolynomialEval
open scoped NNReal
noncomputable section
namespace TableSumcheck
variable (I : M3Instance)
def onSumcheck (f : Fin I.ntab → ℕ) (j : Fin I.ntab) : ℕ := if I.SumcheckTable j then f j else 0
theorem sum_onSumcheck (f : Fin I.ntab → ℕ) :
    ∑ j, onSumcheck I f j = ∑ j : I.SumcheckTables, f j.1 := by
  simp only [onSumcheck]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun j ↦ by simp) f
variable {I} in
theorem sumcheckTable_of_lt {f : Fin I.ntab → ℕ} {j : Fin I.ntab} {i : ℕ}
    (hi : i < onSumcheck I f j) : I.SumcheckTable j := by
  by_contra h
  simp [onSumcheck, h] at hi
def sigmaOnSumcheck (f : Fin I.ntab → ℕ) :
    (Σ j : I.SumcheckTables, Fin (f j.1)) ≃ Σ j : Fin I.ntab, Fin (onSumcheck I f j) where
  toFun p := ⟨p.1.1, Fin.cast (by simp [onSumcheck, p.1.2]) p.2⟩
  invFun p := ⟨⟨p.1, sumcheckTable_of_lt p.2.isLt⟩,
    Fin.cast (by simp [onSumcheck, sumcheckTable_of_lt p.2.isLt]) p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def position (f : Fin I.ntab → ℕ) :
    (Σ j : I.SumcheckTables, Fin (f j.1)) ≃ Fin (∑ j : I.SumcheckTables, f j.1) :=
  (sigmaOnSumcheck I f).trans (finSigmaFinEquiv.trans (finCongr (sum_onSumcheck I f)))
abbrev columnPos : (Σ t : I.SumcheckTables, Fin (I.width t.1)) ≃ Fin I.tableColumns :=
  position I I.width
abbrev Data : Type := (I.Stmt × BusOut I) × E
variable {I} in
noncomputable def evalRow {j : Fin I.ntab} (P : MvPolynomial (Fin (I.width j)) K)
    (e : Fin (I.width j) → E) : E :=
  MvPolynomial.eval₂ (algebraMap K E) e P
variable {I} in
def formAt {j : Fin I.ntab} (f : I.Form j) (e : Fin (I.width j) → E) : E :=
  (f.map fun p ↦ p.1 * evalRow p.2.1 e).sum
def finalClaim (r : Vector E I.τmax) (v : Vector E I.tableColumns) (k : Fin I.tableColumns) :
    ColumnClaim I :=
  ⟨⟨((columnPos I).symm k).1.1, ((columnPos I).symm k).2⟩, I.lowPoint r ((columnPos I).symm k).1,
    v[k]⟩
def finalClaims (r : Vector E I.τmax) (v : Vector E I.tableColumns) :
    Vector (ColumnClaim I) I.tableColumns :=
  Vector.ofFn (finalClaim I r v)
def tableOut (s : SumcheckRound.Stmt (Data I) E I.τmax) (v : Vector E I.tableColumns) :
    I.Stmt × TableOut I :=
  (s.1.1.1, ⟨s.1.1.2.columns ++ finalClaims I s.2.1.reverse v, s.2.1.reverse⟩)
end TableSumcheck
end
end LeanVM.Protocol
end
section
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.TableSumcheck
open CompPoly CMlPolynomialEval
open scoped NNReal ENNReal
section
variable (I : M3Instance)
end
end LeanVM.Protocol.EndToEnd.Front
end
section
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open scoped ENNReal
section
variable {εmax : ℝ≥0∞}
end
end LeanVM.Protocol.EndToEnd.Front
end
section
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.TableSumcheck
open CompPoly CMlPolynomialEval
open scoped NNReal ENNReal
section
variable (tables : List Table)
variable (I : M3Instance) (hI : Bus.Conditions I) (cands : Word → Set (∀ i, TheOracle I i))
  (input : I.Stmt) (layout : Verifier.Layout)
variable {εmax : ℝ≥0∞}
end
end LeanVM.Protocol.EndToEnd.Front
end
section
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open scoped NNReal ENNReal
section
variable (I : M3Instance) (hI : Bus.Conditions I) (cands : Word → Set (∀ i, TheOracle I i))
  (input : I.Stmt) (tables : List Table) (layout : Verifier.Layout) {εmax : ℝ≥0∞}
end
end LeanVM.Protocol.EndToEnd.Front
end
section
namespace Lvm.M3
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front CompPoly CMlPolynomialEval
open scoped NNReal ENNReal
section Conditions
variable (L : Lay) (tabs : List Tab) (hτ : ∀ t ∈ tabs, t.τ ≤ L.μ)
end Conditions
structure LBus where
  alphas : List E
  beta : E
  point : List E
  values : List E
def lvmBusProg (μ : ℕ) : VerifierProgram LBus :=
  abProg.bind fun ab ↦ (verifyGkrGrandProducts μ).bind fun r ↦
    (VerifierProgram.require (r.1 ≠ 0)).bind fun _ ↦ VerifierProgram.readScalar.bind fun z ↦
      (VerifierProgram.require (z = 0)).bind fun _ ↦ VerifierProgram.ret ⟨ab.1, ab.2, r.2.1, r.2.2⟩
section Bus
variable (I : M3Instance) (hI : Bus.Conditions I) (cands : Word → Set (∀ i, TheOracle I i))
  (input : I.Stmt)
variable {εmax : ℝ≥0∞}
end Bus
section Table
open LeanVM.Protocol.TableSumcheck
variable (tables : List Verifier.Table) (I : M3Instance) (hI : Bus.Conditions I)
  (cands : Word → Set (∀ i, TheOracle I i)) (layout : Verifier.Layout)
variable {εmax : ℝ≥0∞}
end Table
section Compose
variable (tables : List Verifier.Table) (I : M3Instance) (hI : Bus.Conditions I)
  (cands : Word → Set (∀ i, TheOracle I i)) (input : I.Stmt) (layout : Verifier.Layout)
  {εmax : ℝ≥0∞}
def lvmBusTableProg (μ : ℕ) (busRes : LBus → BusResult) : VerifierProgram (List Verifier.ColumnClaim) :=
  (lvmBusProg μ).bind fun b ↦ tablePhaseClaims tables layout (busRes b)
end Compose
section Errors
end Errors
end Lvm.M3
end
namespace Lvm.M3
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
def kE (c : FK) : E := ofK (FK.toBF64 c)
def CPoly.evalV (v : ℕ → E) (P : CPoly) : E :=
  (P.map fun m ↦ kE m.1 * (m.2.map v).foldl (· * ·) 1).foldl (· + ·) 0
def AllSc (tabs : List Tab) : Prop := ∀ t ∈ tabs, t.reads ≠ [] ∨ t.seeds ≠ []
def vTable (j : ℕ) (t : Tab) : Table where
  opcode := j
  columns := List.replicate t.w ""
  flushes := {}
  constraints ev := t.cons.map (CPoly.evalV fun i ↦ ev.getD i 0)
  padding := []
def vTables (tabs : List Tab) : List Table := tabs.zipIdx.map fun (t, j) ↦ vTable j t
def vLayout (tabs : List Tab) : Layout where
  logMemory := 0
  logBytecode := 0
  bytecode := []
  push := []
  pull := []
  count := []
  placements := []
  stackLog := 0
  tableLogHeights := tabs.map (·.τ)
noncomputable def colOfL (L : Lay) (tabs : List Tab) (hτ : ∀ t ∈ tabs, t.τ ≤ L.μ) :
    (inst L tabs hτ).ColumnId → ℕ :=
  fun c ↦ (globalColumnBases (vTables tabs)).getD c.1.val 0 + c.2.val
def cpolyFormV (w : E) (P : CPoly) : Form := ⟨P.map fun m ↦ (m.2, w * kE m.1)⟩
def formSumV (fs : List Form) : Form := ⟨fs.flatMap (·.terms)⟩
def leafFormV (eqα : List E) (β : E) (k : Key) (cnt : CPoly) : Form :=
  formSumV ([Form.const (β + eqα.getD 0 0 * kE k.sep), cpolyFormV (eqα.getD 1 0) k.addr,
    cpolyFormV (eqα.getD 2 0) cnt] ++ k.val.zipIdx.map fun (P, l) ↦ cpolyFormV (eqα.getD (3 + l) 0) P)
structure VBlock where
  tab : ℕ
  κ : ℕ
  form : Form
def sideBlocksV (tabs : List Tab) (eqα : List E) (β : E) : List (List VBlock) :=
  let ts := tabs.zipIdx
  [ts.flatMap fun (t, j) ↦
      t.reads.map (fun r ↦ ⟨j, t.τ, leafFormV eqα β r.1 [(FK.x, [r.2])]⟩) ++
        t.seeds.map (fun s ↦ ⟨j, t.τ, leafFormV eqα β s.1 (CPoly.const 1)⟩),
   ts.flatMap fun (t, j) ↦
      t.reads.map (fun r ↦ ⟨j, t.τ, leafFormV eqα β r.1 (CPoly.var r.2)⟩) ++
        t.seeds.map (fun s ↦ ⟨j, t.τ, leafFormV eqα β s.1 (CPoly.var s.2)⟩),
   ts.flatMap fun (t, j) ↦ t.counts.map fun c ↦ ⟨j, t.τ, Form.col c.val⟩]
def stackBlocksV (bs : List VBlock) : List (VBlock × ℕ) :=
  let sorted := bs.mergeSort fun a b ↦ decide (b.κ ≤ a.κ)
  (sorted.foldl (fun (acc : List (VBlock × ℕ) × ℕ) b ↦ (acc.1 ++ [(b, acc.2)], acc.2 + 2 ^ b.κ))
    ([], 0)).1
def blockWeightV (ζ : List E) (κ off : ℕ) : E := ({ variableCount := κ, index := off } : Placement).eqAbove ζ
def sidesV (tabs : List Tab) (alphas : List E) (β : E) (ζ : List E) : List (List (VBlock × E)) :=
  (sideBlocksV tabs (eqKernel alphas) β).map fun bs ↦
    (stackBlocksV bs).map fun (b, off) ↦ (b, blockWeightV ζ b.κ off)
def bucketV (s : List (VBlock × E)) (j : ℕ) : List (List ℕ × E) :=
  ((s.filter fun bw ↦ bw.1.tab == j).reverse).flatMap fun bw ↦
    bw.1.form.terms.map fun t ↦ (t.1, bw.2 * t.2)
def busFinalV (tabs : List Tab) (alphas : List E) (β : E) (ζ values : List E) : BusResult :=
  let sides := sidesV tabs alphas β ζ
  ⟨[], ζ, (List.range tabs.length).map (fun j ↦ sides.map fun s ↦ (⟨bucketV s j⟩ : Form)),
    (List.range 3).map fun k ↦ values.getD k 0 + 1 + sumE ((sides.getD k []).map (·.2))⟩
def busResV (tabs : List Tab) (b : LBus) : BusResult := busFinalV tabs b.alphas b.beta b.point b.values
def FixOk (tabs : List Tab) : Prop :=
  ∀ t ∈ tabs, ∀ f ev, ColSrc.fix f ev ∈ t.cols → ∀ r : List FE, r.length = t.τ →
    ev r = Loop.mle r fun x ↦ FE.ofK (f x)
end Lvm.M3
end
