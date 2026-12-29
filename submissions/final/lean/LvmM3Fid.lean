import LvmCpMultilinear
import LvmSpineInstance
import LvmSpineKeccakZero
import LvmGrandProduct
import LvmCpFingerprint
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import LvmProtoField
import Mathlib.Basic.ENNReal.Inv
import LvmCpAmbientStacking
import LvmLoopTable
import LvmGrandProductSecurity
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import LvmFrontBusGkr
import LvmSumcheckRound
import Mathlib.LinearAlgebra.Lagrange
import LvmCpPowerBatching
import Mathlib.Algebra.BigOperators.Fin
import LvmFrontBusSpec
import LvmBTableClaims
import LvmClaims
import LvmFrontCommitDoom
import LvmM3Inst

-- LvmCpWeightedCube.lean
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToCompPoly/WeightedCube.lean` (formal rev 40f877dc) as `LvmCpWeightedCube` for lvm (WP-2).
/-
  LeanVM.Protocol.ToCompPoly.WeightedCube
  Sums over the Boolean cube against a product of per-coordinate weights, split one coordinate
  at a time. Candidate for CompPoly.
-/

namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval
section
variable {R:Type*} [CommRing R]
def bitWeight (w:R × R) (b:Bool):R:=if b then w.2 else w.1
def cubeWeight {k:ℕ} (w:Fin k→R × R) (x:Fin (2 ^ k)):R :=
  ∏ a:Fin k,bitWeight (w a) (x.val.testBit a)
def weightedCubeSum {k:ℕ} (w:Fin k→R × R) (g:Vector R k→R):R :=
  ∑ x:Fin (2 ^ k),cubeWeight w x * g (boolVec x)
theorem weightedCubeSum_zero (w:Fin 0→R × R) (g:Vector R 0→R) :
    weightedCubeSum w g=g #v[]:=by
  have:Unique (Fin (2 ^ 0)):=⟨⟨0,by decide⟩,fun x ↦ Fin.ext (by have:=x.isLt; omega)⟩
  rw [weightedCubeSum,Fintype.sum_unique,cubeWeight,Finset.univ_eq_empty,Finset.prod_empty,
    one_mul]
  congr 1
private theorem boolVec_cubeIndex_push {k:ℕ} (i:Fin (2 ^ k)) (b:Fin (2 ^ 1)) :
    (boolVec (cubeIndex i b):Vector R (k + 1)) =
      (boolVec i:Vector R k).push (if b.val.testBit 0 then 1 else 0):=by
  rw [← boolVec_append]
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_append,Vector.getElem_push]
  by_cases h:a < k
  · simp only [h,dite_true]
  · simp only [h,dite_false,boolVec,Vector.getElem_ofFn]
    have hak:a - k=0:=by omega
    simp only [hak]
theorem weightedCubeSum_succ {k:ℕ} (w:Fin (k + 1)→R × R) (g:Vector R (k + 1)→R) :
    weightedCubeSum w g =
      (w (Fin.last k)).1 * weightedCubeSum (fun a ↦ w a.castSucc) (fun v ↦ g (v.push 0)) +
        (w (Fin.last k)).2 * weightedCubeSum (fun a ↦ w a.castSucc) (fun v ↦ g (v.push 1)):=by
  rw [weightedCubeSum,sum_cube_split (k:=k) (m:=1)]
  erw [Fin.sum_univ_two]
  rw [weightedCubeSum,weightedCubeSum,Finset.mul_sum,Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    rw [boolVec_cubeIndex_push,cubeWeight,Fin.prod_univ_castSucc,cubeWeight] <;>
    simp only [testBit_cubeIndex,Fin.val_last,Fin.val_castSucc,Fin.is_lt,ite_true,
      lt_irrefl,ite_false,Nat.sub_self,bitWeight] <;>
    simp <;> ring
theorem weightedCubeSum_cast {k k':ℕ} (h:k=k') (w:Fin k→R × R) (g:Vector R k→R) :
    weightedCubeSum w g =
      weightedCubeSum (fun a:Fin k' ↦ w (Fin.cast h.symm a))
        fun v ↦ g (Vector.cast h.symm v):=by
  subst h
  rfl
theorem weightedCubeSum_one {k:ℕ} (g:Vector R k→R) :
    weightedCubeSum (fun _ ↦ ((1:R),(1:R))) g = ∑ x:Fin (2 ^ k),g (boolVec x):=by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [cubeWeight,Finset.prod_eq_one fun a _ ↦ by unfold bitWeight; split <;> rfl,one_mul]
theorem weightedCubeSum_eq {k:ℕ} (r:Vector R k) (g:Vector R k→R) :
    weightedCubeSum (fun a ↦ (1 - r[a],r[a])) g =
      ∑ x:Fin (2 ^ k),(lagrangeBasis r)[x] * g (boolVec x):=by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [cubeWeight,Fin.getElem_fin,lagrangeBasis_getElem_nat _ x.isLt]
  rfl
theorem weightedCubeSum_finsetSum {k:ℕ} {ι:Type*} (s:Finset ι) (w:Fin k→R × R)
    (g:ι→Vector R k→R) :
    weightedCubeSum w (fun z ↦ ∑ i∈s,g i z) = ∑ i∈s,weightedCubeSum w (g i):=by
  simp only [weightedCubeSum,Finset.mul_sum]
  exact Finset.sum_comm
def prodWeight {k:ℕ} (w:Fin k→R × R) (z:Vector R k):R :=
  ∏ a:Fin k,((1 - z[a]) * (w a).1 + z[a] * (w a).2)
theorem prodWeight_boolVec {k:ℕ} (w:Fin k→R × R) (x:Fin (2 ^ k)) :
    prodWeight w (boolVec x)=cubeWeight w x:=by
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp only [boolVec,Fin.getElem_fin,Vector.getElem_ofFn,bitWeight]
  split <;> simp
theorem weightedCubeSum_one_prodWeight {k:ℕ} (w:Fin k→R × R) (g:Vector R k→R) :
    weightedCubeSum (fun _ ↦ ((1:R),(1:R))) (fun z ↦ prodWeight w z * g z) =
      weightedCubeSum w g:=by
  rw [weightedCubeSum_one]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [prodWeight_boolVec]
theorem weightedCubeSum_lowCoords {k n:ℕ} (h:k≤n) (w:Fin n→R × R)
    (hw : ∀ b:Fin n,k≤b.val→w b=(0,1)) (g:Vector R k→R) :
    weightedCubeSum w (fun z ↦ g (lowCoords h z)) =
      weightedCubeSum (fun a:Fin k ↦ w (Fin.castLE h a)) g:=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le h
  induction m with
  | zero =>
    congr 1
    funext z
    congr 1
    apply Vector.ext
    intro a ha
    rw [getElem_lowCoords _ _ ha]
  | succ m ih =>
    rw [weightedCubeSum_succ (k:=k + m),hw (Fin.last (k + m)) (by simp),zero_mul,zero_add,
      one_mul]
    have hlow : ∀ v:Vector R (k + m),lowCoords h (v.push 1) =
        lowCoords (Nat.le_add_right k m) v:=fun v ↦ by
      apply Vector.ext
      intro a ha
      rw [getElem_lowCoords _ _ ha,getElem_lowCoords _ _ ha,Vector.getElem_push_lt]
    simp only [hlow]
    exact ih (Nat.le_add_right k m) _ (fun b hb ↦ hw _ hb)
end
end LeanVM.Protocol
end

-- LvmSpineErrors.lean
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Spine/Errors.lean` (formal rev 40f877dc) as `LvmSpineErrors` for lvm (WP-2).
/-
  LeanVM.Protocol.Spine.Errors
  Knowledge errors as fractions of the challenge field's size.
-/

/-!
# Errors as fractions of `|E|`
Every knowledge error of the protocol is a count of bad challenges over the size of the challenge
field `E`: `overE c = c / |E|`, with the arithmetic the slots' bounds use. The slots, their
schedules and the errors charged to each challenge are in `LeanVM.Protocol.Spine.Slots`.
-/
namespace LeanVM.Protocol
open LeanVM.Parameters
open scoped NNReal
section
noncomputable def overE (c:ℕ):ℝ≥0:=(c:ℝ≥0) / (Fintype.card E:ℝ≥0)
end
end LeanVM.Protocol
end

-- LvmSpineSeams.lean
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Spine/Seams.lean` (formal rev 40f877dc) as `LvmSpineSeams` for lvm (WP-2).
/-
  LeanVM.Protocol.Spine.Seams
  The claims that travel between the phases, and the seam relations: the output relation of
  each phase, which is the input relation of the next by definition.
-/

/-!
# Claims and seams
The oracle protocol's front is four phases, `commit ⟫ bus ⟫ table ⟫ pub`, then the Keccak
reduction, ring switching and the opening, each a
reduction from a statement to a statement over the one committed stack `q`. The statement
types between phases and the relations on them are fixed here, so a phase is built and proved
knowing only its two seams.
Two kinds of claim, each a statement about an extension read off `q` at a point of `E`:
* a `ColumnClaim`: one column's extension at a point equals a value;
* a `WeightedClaim`: `Σ_x W(x)·q(x)` over the stack equals a value, with `W` a weight of the
  stack's oracle interface (`LeanVM.Protocol.Field`): its cube values and an evaluator the
  verifier can run (§3, Definition 3.13).
The bus phase hands on more than claims: the point `ζ` it ended at, since the table sumcheck
runs at it (§5.5), and the *forms* it built, one per side and sumcheck table, each a weighted
sum of row polynomials of the table (`Form`); the forms' values at `ζ` must add up, side by
side, to the totals the bus phase computed (`totals`). A row polynomial is one of the instance's
degree, at most `d` by type: the table sumcheck's round polynomials have degree `d + 1`, so its
completeness is owed only on terms within the bound. No polynomial with coefficients in `E` is
built: the row polynomials are over `K` and the weights carry `E`.
* `commit`: the statement is the public input; it holds when `M3Holds` of the oracle itself.
  Completeness starts from `commitHonest`, which also asks the padding rows to be honest
  (`M3Honest`): soundness cannot extract them.
* `bus`: the point, the forms and totals, and the boundary claims; it holds when every
  constraint's extension is zero at the point, the forms sum to the totals, every claim holds,
  and so do the public lines and the Keccak predicate.
* `table`: column claims and the table sumcheck's point; it holds when every claim and the public
  lines hold, and the Keccak predicate along the point (`M3Instance.auxAt`: the table sumcheck
  turns the predicate on the cube into its multilinear test at the point it draws,
  `Spine/KeccakZero.lean`).
* `pub`: column claims and the point; it holds when every claim holds, and the Keccak predicate
  along the point.
* `done`: nothing, and holds.
The claim pools have the sizes the instance fixes (`busClaims`, `tableClaims`, `pubClaims`): one
claim per boundary column, then per column of each sumcheck table, then per public line. A seam says which
claims hold, not which values a phase pools: that is fixed by the phase's knowledge soundness.
Seams carry no challenge; the escape "violated on the cube, zero at `ζ`" is charged to the bus
phase, where `ζ` is drawn (§5.5).
-/
namespace LeanVM.Protocol
open LeanVM.Parameters CompPoly CMlPolynomialEval
section
structure ColumnClaim (I:M3Instance) where
  col:I.ColumnId
  point:Vector E (I.κ col)
  value:E
def ColumnClaim.Holds {I:M3Instance} (q:Column I.μ) (c:ColumnClaim I):Prop :=
  eval₂Mle (I.column q c.col).values (algebraMap K E) c.point=c.value
structure WeightedClaim (I:M3Instance) where
  weight:Weight E I.μ
  value:E
def WeightedClaim.Holds {I:M3Instance} (q:Column I.μ) (c:WeightedClaim I):Prop :=
  c.weight.pair (algebraMap K E) q.values=c.value
namespace M3Instance
variable (I:M3Instance)
abbrev RowPoly (j:Fin I.ntab):Type :=
  {p:MvPolynomial (Fin (I.width j)) K // p.totalDegree≤I.d}
abbrev Form (j:Fin I.ntab):Type:=List (E × I.RowPoly j)
def virtualTable (q:Column I.μ) (j:Fin I.ntab) (P:MvPolynomial (Fin (I.width j)) K) :
    CMlPolynomialEval E (I.τ j) :=
  Vector.ofFn fun x ↦ ofK (MvPolynomial.eval (I.row q j x) P)
def Form.eval {j:Fin I.ntab} (f:I.Form j) (q:Column I.μ) (z:Vector E (I.τ j)):E :=
  (f.map fun t ↦ t.1 * evalMle (I.virtualTable q j t.2.1) z).sum
def lowPoint (p:Vector E I.τmax) (j:I.SumcheckTables):Vector E (I.τ j.1) :=
  Vector.cast (min_eq_left (I.τ_le_τmax j)) (p.take (I.τ j.1))
end M3Instance
/-- What the bus phase hands on, in the shape of leanVM's `BusVerify`: the point `ζ` the bus
phase ended at, the forms it built per side (push, pull, count) and sumcheck table, their
totals per side, and the boundary columns' claims. -/
structure BusOut (I:M3Instance) where
  point:Vector E I.τmax
  forms:Fin 3→(j:I.SumcheckTables)→I.Form j.1
  totals:Fin 3→E
  columns:Vector (ColumnClaim I) I.busClaims
structure TableOut (I:M3Instance) where
  columns:Vector (ColumnClaim I) I.tableClaims
  point:Vector E I.τmax
structure PubOut (I:M3Instance) where
  columns:Vector (ColumnClaim I) I.pubClaims
  point:Vector E I.τmax
abbrev theStack {I:M3Instance} (o : ∀ i,TheOracle I i):Column I.μ:=o 0
namespace Seam
variable (I:M3Instance)
def of {S:Type} (P:S→Column I.μ→Prop):Set ((S × ∀ i,TheOracle I i) × Unit) :=
  {p | P p.1.1 (theStack p.1.2)}
def commit:=of I (M3Holds I)
def commitHonest:=of I (M3Honest I)
def bus:=of I fun (s:I.Stmt × BusOut I) q ↦
  (∀ j:I.SumcheckTables,∀ C∈I.constraints j.1,
    evalMle (I.virtualTable q j.1 C) (I.lowPoint s.2.point j)=0) ∧
  (∀ side,∑ j:I.SumcheckTables,
    M3Instance.Form.eval I (s.2.forms side j) q (I.lowPoint s.2.point j)=s.2.totals side) ∧
  (∀ c∈s.2.columns.toList,c.Holds q)∧I.PublicLinesHold s.1 q∧I.aux q
def table:=of I fun (s:I.Stmt × TableOut I) q ↦
  (∀ c∈s.2.columns.toList,c.Holds q)∧I.PublicLinesHold s.1 q∧I.auxAt s.2.point.toList q
def pub:=of I fun (s:I.Stmt × PubOut I) q ↦
  (∀ c∈s.2.columns.toList,c.Holds q)∧I.auxAt s.2.point.toList q
def done:=of I fun (_:Unit) _ ↦ True
end Seam
end
end LeanVM.Protocol
end

-- LvmBus.lean
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Bus.lean` (formal rev 40f877dc) as `LvmBus` for lvm (WP-2).
/-
  LeanVM.Protocol.Bus
  The bus phase: the fingerprint challenges, the roots of the three product trees, the
  grand-product argument down to their leaves, and the boundary columns' values, after which the
  leaf claims are owed by the tables' forms. Definition and perfect completeness.
-/












section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToArkLib/GrandProductPoly.lean` (formal rev 40f877dc) as `LvmGrandProductPoly` for lvm (WP-2).
/-
  LeanVM.Protocol.ToArkLib.GrandProductPoly
  The grand-product polynomial of a multiset of tuples: it determines the multiset, and two
  different multisets give equal values at few points of a finite field. Candidate for ArkLib.
-/
/-!
# Grand products of multilinear fingerprints
A tuple is a table on `n` variables, and its fingerprint is the symbolic multilinear extension
`fingerprintPoly` (`LeanVM.Protocol.ToCompPoly.Fingerprint`). The grand product of a multiset
`M` of tuples is `grandProductPoly M = Π_{t ∈ M} (X − fingerprint(t))`, a polynomial in the `n`
fingerprint variables and one more, `X`, indexed by `none`.
* Over an integral domain the polynomial determines the multiset, multiplicities included
  (`grandProductPoly_injective`): read as a polynomial in `X` over the fingerprint variables, it
  is monic and its roots are the fingerprints, and fingerprints determine their tuples. No bound
  relates the characteristic to the multiset's size.
* Each factor has total degree at most `max 1 n`, so two different multisets of at most `cap`
  tuples differ by a nonzero polynomial of degree at most `max 1 n · cap`, which vanishes at no
  more than `max 1 n · cap · |F|ⁿ` of the `|F|ⁿ⁺¹` points over a finite field `F`
  (`card_grandProduct_collision_le`, by the counting Schwartz-Zippel). The multisets are
  fixed before the point.
lvm (WP-2): ArkLib's counting Schwartz-Zippel (`ArkLib.Data.MvPolynomial.SchwartzZippelCounting`,
outside lvm's imports) is restated here from Mathlib's `MvPolynomial.schwartz_zippel_totalDegree`
(`card_zeros_mul_card_le_fin`, `card_zeros_le_of_totalDegree_le_fin`,
`card_zeros_le_of_totalDegree_le`, in `LeanVM.Protocol`, same statements as ArkLib's
`MvPolynomial.card_zeros_le_of_totalDegree_le{,_fin}`).
The fingerprint is derived from leanth PR 16, revision
`23929f8c922cd4461ab22dbfaa6520f3ad23a3b2`, as attributed in `ToCompPoly/Fingerprint.lean`; the
product argument is new and uses Mathlib's `Polynomial.roots_multiset_prod_X_sub_C`. Requested
upstream as [ArkLib #901](https://github.com/Verified-zkEVM/ArkLib/issues/901).
-/
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval
section
section ZeroCount
open Finset
theorem card_zeros_mul_card_le_fin {F:Type*} [Field F] [Fintype F] [DecidableEq F] {s:ℕ}
    (f:MvPolynomial (Fin s) F) (hf:f≠0) {D:ℕ} (hd:f.totalDegree≤D) :
    #{x:Fin s→F | MvPolynomial.eval x f=0} * Fintype.card F ≤
      D * Fintype.card F ^ s:=by
  have h:=MvPolynomial.schwartz_zippel_totalDegree hf (Finset.univ:Finset F)
  simp only [Fintype.piFinset_univ,Finset.card_univ] at h
  have hq:(0:ℚ≥0) < Fintype.card F:=by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (by positivity) hq] at h
  have h' : #{x:Fin s→F | MvPolynomial.eval x f=0} * Fintype.card F ≤
      f.totalDegree * Fintype.card F ^ s:=by exact_mod_cast h
  exact h'.trans (Nat.mul_le_mul_right _ hd)
/-- Counting Schwartz-Zippel over all of a finite field: a nonzero polynomial in `s` variables of
total degree at most `D` has at most `D * |F| ^ (s - 1)` zeros in `Fin s → F` (lvm: restated from
ArkLib's `MvPolynomial.card_zeros_le_of_totalDegree_le_fin`, same statement). -/
theorem card_zeros_le_of_totalDegree_le_fin
    {F:Type*} [Field F] [Fintype F] [DecidableEq F] {s:ℕ}
    (f:MvPolynomial (Fin s) F) (hf:f≠0) {D:ℕ} (hd:f.totalDegree≤D) :
    #{x:Fin s→F | MvPolynomial.eval x f=0}≤D * Fintype.card F ^ (s - 1):=by
  have hq:0 < Fintype.card F:=Fintype.card_pos
  have key:=card_zeros_mul_card_le_fin f hf hd
  rcases s with _ | t
  · simp only [pow_zero,mul_one,Nat.zero_sub] at key ⊢
    exact le_trans (Nat.le_mul_of_pos_right _ hq) key
  · refine Nat.le_of_mul_le_mul_right ?_ hq
    simpa [pow_succ,mul_assoc] using key
/-- Counting Schwartz-Zippel over all of a finite field, for an arbitrary finite index type of
variables: a nonzero polynomial in the variables `ι` of total degree at most `D` has at most
`D * |F| ^ (|ι| - 1)` zeros in `ι → F` (lvm: restated from ArkLib's
`MvPolynomial.card_zeros_le_of_totalDegree_le`, same statement and proof). -/
theorem card_zeros_le_of_totalDegree_le
    {F:Type*} [Field F] [Fintype F] [DecidableEq F] {ι:Type*} [Fintype ι] [DecidableEq ι]
    (f:MvPolynomial ι F) (hf:f≠0) {D:ℕ} (hd:f.totalDegree≤D) :
    #{x:ι→F | MvPolynomial.eval x f=0}≤D * Fintype.card F ^ (Fintype.card ι - 1):=by
  classical
  set e:=Fintype.equivFin ι
  have hg:MvPolynomial.rename (e:ι→Fin (Fintype.card ι)) f≠0:=fun h =>
    hf (MvPolynomial.rename_injective _ e.injective (by simpa using h))
  have hgd:(MvPolynomial.rename (e:ι→Fin (Fintype.card ι)) f).totalDegree≤D :=
    le_trans (MvPolynomial.totalDegree_rename_le _ _) hd
  refine le_trans (le_of_eq ?_) (card_zeros_le_of_totalDegree_le_fin _ hg hgd)
  refine Finset.card_nbij' (fun x => x ∘ e.symm) (fun y => y ∘ e) ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp_all [MvPolynomial.eval_rename,Function.comp_assoc]
end ZeroCount
variable {R:Type*} [CommRing R] {n:ℕ}
noncomputable def grandProductUnivariate (M:Multiset (CMlPolynomialEval R n)) :
    Polynomial (MvPolynomial (Fin n) R) :=
  (M.map fun t ↦ Polynomial.X - Polynomial.C (fingerprintPoly t)).prod
noncomputable def grandProductPoly (M:Multiset (CMlPolynomialEval R n)) :
    MvPolynomial (Option (Fin n)) R :=
  (M.map fingerprintFactorPoly).prod
noncomputable def fingerprintProdPoly (U:Multiset (CMlPolynomialEval R n)) :
    MvPolynomial (Option (Fin n)) R :=
  (U.map fun u ↦ MvPolynomial.rename some (fingerprintPoly u)).prod
/-- A grand product times a product of fingerprints: a bus side whose padding leaves are the
fingerprints of `U` (`doc/leanvm`, Proposition `prop:pad`). -/
noncomputable def paddedProductPoly (U M:Multiset (CMlPolynomialEval R n)) :
    MvPolynomial (Option (Fin n)) R :=
  fingerprintProdPoly U * grandProductPoly M
private theorem optionEquivLeft_rename_some {R σ:Type*} [CommSemiring R]
    (p:MvPolynomial σ R) :
    MvPolynomial.optionEquivLeft R σ (MvPolynomial.rename some p) =
      Polynomial.C p:=by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp]
theorem optionEquivLeft_grandProductPoly (M:Multiset (CMlPolynomialEval R n)) :
    MvPolynomial.optionEquivLeft R (Fin n) (grandProductPoly M) =
      grandProductUnivariate M:=by
  simp [grandProductPoly,grandProductUnivariate,map_multiset_prod,
    Multiset.map_map,Function.comp_def,fingerprintFactorPoly,
    optionEquivLeft_rename_some]
theorem eval₂_grandProductPoly {S:Type*} [CommRing S]
    (M:Multiset (CMlPolynomialEval R n)) (φ:R →+* S) (z:Vector S n) (β:S) :
    MvPolynomial.eval₂ φ (fun i ↦ i.elim β (fun j ↦ z[j])) (grandProductPoly M) =
      (M.map fun t ↦ β - eval₂Mle t φ z).prod:=by
  rw [← MvPolynomial.coe_eval₂Hom]
  simp only [grandProductPoly,map_multiset_prod,Multiset.map_map,Function.comp_def,
    MvPolynomial.coe_eval₂Hom,eval₂_fingerprintFactorPoly]
theorem eval₂_fingerprintProdPoly {S:Type*} [CommRing S]
    (U:Multiset (CMlPolynomialEval R n)) (φ:R →+* S) (z:Vector S n) (β:S) :
    MvPolynomial.eval₂ φ (fun i ↦ i.elim β (fun j ↦ z[j])) (fingerprintProdPoly U) =
      (U.map fun u ↦ eval₂Mle u φ z).prod:=by
  rw [← MvPolynomial.coe_eval₂Hom]
  simp only [fingerprintProdPoly,map_multiset_prod,Multiset.map_map,Function.comp_def,
    MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_rename]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun u _ ↦ eval₂_fingerprintPoly u φ z)
theorem map_fingerprintProdPoly {S:Type*} [CommRing S]
    (φ:R →+* S) (U:Multiset (CMlPolynomialEval R n)) :
    MvPolynomial.map φ (fingerprintProdPoly U) =
      fingerprintProdPoly (U.map (CMlPolynomialEval.map φ)):=by
  simp [fingerprintProdPoly,map_multiset_prod,Multiset.map_map,MvPolynomial.map_rename,
    map_fingerprintPoly]
theorem map_grandProductPoly {S:Type*} [CommRing S]
    (φ:R →+* S) (M:Multiset (CMlPolynomialEval R n)) :
    MvPolynomial.map φ (grandProductPoly M) =
      grandProductPoly (M.map (CMlPolynomialEval.map φ)):=by
  simp [grandProductPoly,map_multiset_prod,Multiset.map_map,Function.comp_def,
    fingerprintFactorPoly,MvPolynomial.map_rename,map_fingerprintPoly]
theorem map_tupleMultiset_injective {R S:Type*} [Semiring R] [Semiring S]
    (φ:R →+* S) (hφ:Function.Injective φ) :
    Function.Injective (Multiset.map (CMlPolynomialEval.map (n:=n) φ)):=by
  exact Multiset.map_injective fun _ _ h ↦
    (Vector.map_inj_right fun _ _ h ↦ hφ h).mp h
theorem totalDegree_grandProductPoly (M:Multiset (CMlPolynomialEval R n)) :
    (grandProductPoly M).totalDegree≤max 1 n * M.card:=by
  refine (MvPolynomial.totalDegree_multiset_prod _).trans ?_
  simp only [Multiset.map_map,Function.comp_def]
  simpa [Nat.mul_comm] using
    (Multiset.sum_le_card_nsmul
      (M.map fun t ↦ (fingerprintFactorPoly t).totalDegree) (max 1 n)
      (by simpa using fun t (_:t∈M) ↦ totalDegree_fingerprintFactorPoly t))
theorem totalDegree_fingerprintProdPoly (U:Multiset (CMlPolynomialEval R n)) :
    (fingerprintProdPoly U).totalDegree≤n * U.card:=by
  refine (MvPolynomial.totalDegree_multiset_prod _).trans ?_
  simp only [Multiset.map_map,Function.comp_def]
  simpa [Nat.mul_comm] using
    (Multiset.sum_le_card_nsmul
      (U.map fun u ↦ (MvPolynomial.rename some (fingerprintPoly u)).totalDegree) n
      (by simpa using fun u (_:u∈U) ↦
        (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_fingerprintPoly u)))
theorem totalDegree_paddedProductPoly (U M:Multiset (CMlPolynomialEval R n)) :
    (paddedProductPoly U M).totalDegree≤max 1 n * (U.card + M.card):=by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hU:=totalDegree_fingerprintProdPoly U
  have hM:=totalDegree_grandProductPoly M
  have:n * U.card≤max 1 n * U.card:=Nat.mul_le_mul_right _ (le_max_right _ _)
  rw [Nat.mul_add]
  omega
theorem fingerprintPoly_ne_zero {u:CMlPolynomialEval R n} {i:Fin (2 ^ n)} (hu:u[i]≠0) :
    fingerprintPoly u≠0:=by
  intro h
  have:=eval_fingerprintPoly_boolVec u i
  rw [h,map_zero] at this
  exact hu this.symm
section Domain
variable [IsDomain R]
theorem roots_grandProductUnivariate (M:Multiset (CMlPolynomialEval R n)) :
    (grandProductUnivariate M).roots=M.map fingerprintPoly:=by
  have h:=Polynomial.roots_multiset_prod_X_sub_C (M.map fingerprintPoly)
  simpa only [Multiset.map_map,Function.comp_def,grandProductUnivariate] using h
theorem grandProductPoly_injective :
    Function.Injective (grandProductPoly (R:=R) (n:=n)):=by
  intro M N h
  have hu:=congrArg (MvPolynomial.optionEquivLeft R (Fin n)) h
  rw [optionEquivLeft_grandProductPoly,optionEquivLeft_grandProductPoly] at hu
  have hr:=congrArg Polynomial.roots hu
  rw [roots_grandProductUnivariate,roots_grandProductUnivariate] at hr
  exact Multiset.map_injective fingerprintPoly_injective hr
theorem grandProduct_difference_ne_zero
    {M N:Multiset (CMlPolynomialEval R n)} (h:M≠N) :
    grandProductPoly M - grandProductPoly N≠0:=by
  intro hz
  exact h (grandProductPoly_injective (sub_eq_zero.mp hz))
/-- **Padded grand products determine their unpadded tuples** (`doc/leanvm`, Proposition
`prop:pad`): if no padding tuple is zero, equal padded products have equal multisets of tuples,
whatever the padding. As a polynomial in `X`, a padded product is a nonzero constant times the
grand product, so it has the same roots. -/
theorem paddedProductPoly_eq {U V M N:Multiset (CMlPolynomialEval R n)}
    (hU : ∀ u∈U,∃ i:Fin (2 ^ n),u[i]≠0)
    (hV : ∀ v∈V,∃ i:Fin (2 ^ n),v[i]≠0)
    (h:paddedProductPoly U M=paddedProductPoly V N):M=N:=by
  have hc (W:Multiset (CMlPolynomialEval R n)) (hW : ∀ w∈W,∃ i:Fin (2 ^ n),w[i]≠0) :
      MvPolynomial.optionEquivLeft R (Fin n) (fingerprintProdPoly W) =
        Polynomial.C (W.map fingerprintPoly).prod∧(W.map fingerprintPoly).prod≠0:=by
    refine ⟨?_,Multiset.prod_ne_zero fun h0 ↦ ?_⟩
    · simp [fingerprintProdPoly,map_multiset_prod,Multiset.map_map,optionEquivLeft_rename_some]
    · obtain ⟨w,hw,h0⟩:=Multiset.mem_map.mp h0
      obtain ⟨i,hi⟩:=hW w hw
      exact fingerprintPoly_ne_zero hi h0
  have hu:=congrArg (MvPolynomial.optionEquivLeft R (Fin n)) h
  simp only [paddedProductPoly,map_mul,(hc U hU).1,(hc V hV).1,
    optionEquivLeft_grandProductPoly] at hu
  have hr:=congrArg Polynomial.roots hu
  rw [Polynomial.roots_C_mul _ (hc U hU).2,Polynomial.roots_C_mul _ (hc V hV).2,
    roots_grandProductUnivariate,roots_grandProductUnivariate] at hr
  exact Multiset.map_injective fingerprintPoly_injective hr
end Domain
theorem totalDegree_grandProduct_difference_le
    (M N:Multiset (CMlPolynomialEval R n)) {cap:ℕ}
    (hM:M.card≤cap) (hN:N.card≤cap) :
    (grandProductPoly M - grandProductPoly N).totalDegree≤max 1 n * cap:=by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_grandProductPoly M).trans (Nat.mul_le_mul_left _ hM)
  · exact (totalDegree_grandProductPoly N).trans (Nat.mul_le_mul_left _ hN)
section FiniteField
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
theorem card_grandProduct_collision_le
    (M N:Multiset (CMlPolynomialEval F n)) (hne:M≠N) {cap:ℕ}
    (hM:M.card≤cap) (hN:N.card≤cap) :
    (Finset.univ.filter fun x:Option (Fin n)→F ↦
      MvPolynomial.eval x (grandProductPoly M) =
        MvPolynomial.eval x (grandProductPoly N)).card ≤
      (max 1 n * cap) * Fintype.card F ^ n:=by
  have h:=card_zeros_le_of_totalDegree_le
    (grandProductPoly M - grandProductPoly N)
    (grandProduct_difference_ne_zero hne)
    (totalDegree_grandProduct_difference_le M N hM hN)
  simpa only [MvPolynomial.eval_sub,sub_eq_zero,Fintype.card_option,
    Fintype.card_fin,Nat.add_sub_cancel] using h
theorem card_paddedProduct_collision_le
    {U V M N:Multiset (CMlPolynomialEval F n)} (hU : ∀ u∈U,∃ i:Fin (2 ^ n),u[i]≠0) (hV : ∀ v∈V,∃ i:Fin (2 ^ n),v[i]≠0)
    (hne:M≠N) {cap:ℕ} (hM:U.card + M.card≤cap) (hN:V.card + N.card≤cap) :
    (Finset.univ.filter fun x:Option (Fin n)→F ↦
      MvPolynomial.eval x (paddedProductPoly U M) =
        MvPolynomial.eval x (paddedProductPoly V N)).card ≤
      (max 1 n * cap) * Fintype.card F ^ n:=by
  have hd:paddedProductPoly U M - paddedProductPoly V N≠0 :=
    fun hz ↦ hne (paddedProductPoly_eq hU hV (sub_eq_zero.mp hz))
  have hdeg:(paddedProductPoly U M - paddedProductPoly V N).totalDegree≤max 1 n * cap :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((totalDegree_paddedProductPoly U M).trans (Nat.mul_le_mul_left _ hM))
      ((totalDegree_paddedProductPoly V N).trans (Nat.mul_le_mul_left _ hN)))
  have h:=card_zeros_le_of_totalDegree_le _ hd hdeg
  simpa only [MvPolynomial.eval_sub,sub_eq_zero,Fintype.card_option,
    Fintype.card_fin,Nat.add_sub_cancel] using h
end FiniteField
end
end LeanVM.Protocol
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Fingerprint.lean` (formal rev 40f877dc) as `LvmFingerprint` for lvm (WP-2).
/-
  LeanVM.Protocol.Fingerprint
  The fingerprint of a bus tuple and the product of one side of the bus at the challenges
  `(α, β)`, with the two facts the bus rests on: the product polynomial determines the multiset
  of tuples (Lemma 5.2), and unequal multisets of at most `N` tuples give equal products at no
  more than a `4·N / |E|` fraction of the challenges (Theorem 5.1).
-/
/-!
# Fingerprints and the products of the bus
Specification §5.2 (`doc/leanvm/body/05-arithmetization.tex:22-59` at leanVM
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`). A bus tuple is sixteen elements of `K`. The verifier
draws `α ∈ E⁴` and maps a tuple `t` to `π_α(t) = Σ_{i<16} eq(α, i)·t_i` (`fingerprint`), where
`eq(α, i)` is the equality kernel at `α` and the four bits of `i`, low bit first: the tuple read
as a table on four variables and evaluated at `α`. The bit order is the one §5.2 now states
(`:24-26`), the specification's convention for an integer's bits (Annex D,
`d-novel-basis.tex:6`; §8, `08-end-to-end-protocol.tex:9`), and that of the deployed weights (the
prover's `crates/leanvm_core/src/leaf.rs:81-90`, the verifier's `eq_kernel`,
`crates/verifier/src/multilinear.rs:7-19`, at `crates/verifier/src/bus.rs:114`). It then draws
`β ∈ E`, and a side of the bus with the multiset `P` of tuples has the product
`Π_{t ∈ P} (β − π_α(t))` (`sideProduct`).
Over the five formal variables `A_0, …, A_3, X` the product is the polynomial
`Π_P = grandProductPoly P` of `LeanVM.Protocol.ToArkLib.GrandProductPoly`, with coefficients in
`K`; `sideProduct` is its value at `(α, β)` (`sideProduct_eq_eval₂`).
* Lemma 5.2 (`sideProduct_poly_eq_iff`): `Π_P = Π_Q` exactly when `P = Q`, multiplicities
  included. The specification leaves its proof `TODO`; it is unique factorization, carried out
  on the roots of `Π_P` as a polynomial in `X`.
* Theorem 5.1 (`card_sideProduct_collision_le`, `sideProduct_collision`): for `P ≠ Q` of at most
  `N` tuples each, at most `4·N·|E|⁴` of the `|E|⁵` challenges give equal products, so a uniform
  challenge does with probability at most `4·N / |E|`. The `4` is the total degree of a factor
  `β − π_α(t)` in `(α, β)`: `π_α` is multilinear in the four coordinates of `α`, and `β` is a
  separate term of degree one. The bound is nearly attained: a tuple whose fingerprint is
  `α_0 α_1 α_2 α_3` and the zero tuple collide at more than `3·|E|⁴` challenges. The multisets
  are fixed before the challenge is drawn.
* Proposition `prop:pad` (`card_paddedSideProduct_collision_le`): a side whose padding rows add
  leaves `π_α(u)` (`padProduct`) for tuples `u` that are not zero collides with another at no
  more than the same `4·N·|E|⁴` challenges when its tuples `P ≠ Q`, `N` now counting the padding
  leaves too: a padded product is a nonzero polynomial in `α` times `Π_P`, so it still determines
  `P` (`paddedProductPoly_eq`). The padding tuples may be anything else, chosen by the prover.
Written from the specification; the bit order of the weights was then checked against the
deployed verifier.
-/
namespace LeanVM.Protocol
open LeanVM.Parameters CompPoly CMlPolynomialEval
open scoped ENNReal
section
def fingerprintWeights (α:Fin 4→E):CMlPolynomialEval E 4:=lagrangeBasis (Vector.ofFn α)
def fingerprint (α:Fin 4→E) (t:Vector K 16):E :=
  let w:=fingerprintWeights α
  ∑ i:Fin 16,w[i.val] * ofK t[i]
theorem fingerprint_eq_eval₂Mle (α:Fin 4→E) (t:Vector K 16) :
    fingerprint α t=eval₂Mle (n:=4) t (algebraMap K E) (Vector.ofFn α):=by
  simp only [fingerprint,fingerprintWeights]
  rw [eval₂Mle,evalMle_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [CMlPolynomialEval.map,Fin.getElem_fin,Vector.getElem_map,
    Extension.Ext.algebraMap_eq_ofBase]
  exact mul_comm _ _
def sideProduct (α:Fin 4→E) (β:E) (P:Multiset (Vector K 16)):E :=
  (P.map fun t ↦ β - fingerprint α t).prod
theorem sideProduct_eq_eval₂ (α:Fin 4→E) (β:E) (P:Multiset (Vector K 16)) :
    sideProduct α β P =
      MvPolynomial.eval₂ (algebraMap K E) (fun i ↦ i.elim β α) (grandProductPoly (n:=4) P):=by
  have h:=eval₂_grandProductPoly (n:=4) P (algebraMap K E) (Vector.ofFn α) β
  have hpt:(fun i:Option (Fin 4) ↦ i.elim β fun j ↦ (Vector.ofFn α)[j]) =
      fun i ↦ i.elim β α :=
    funext fun i ↦ by cases i <;> simp
  rw [hpt] at h
  rw [h,sideProduct]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun t _ ↦ by rw [fingerprint_eq_eval₂Mle])
theorem fingerprint_one_sub_add (α:Fin 4→E) (a b:Vector K 16) :
    fingerprint α (Vector.ofFn fun i ↦ 1 - a[i] + b[i]) =
      1 - fingerprint α a + fingerprint α b:=by
  have hw : ∑ i:Fin 16,(fingerprintWeights α)[i.val]'i.isLt=1:=by
    have h1:=sumCube_lagrangeBasis (Vector.ofFn α)
    simpa [sumCube,fingerprintWeights] using h1
  have hk (i:Fin 16):ofK (1 - a[i.val]'i.isLt + b[i.val]'i.isLt)=1 - ofK (a[i.val]'i.isLt) + ofK (b[i.val]'i.isLt):=by
    change algebraMap K E _=_
    rw [map_add,map_sub,map_one]
    rfl
  simp only [fingerprint,Fin.getElem_fin,Vector.getElem_ofFn]
  simp only [hk,mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,hw]
/-- The product of the fingerprints of a multiset of tuples: a side's padding leaves
(`doc/leanvm`, Proposition `prop:pad`). -/
def padProduct (α:Fin 4→E) (U:Multiset (Vector K 16)):E :=
  (U.map (fingerprint α)).prod
theorem padProduct_eq_eval₂ (α:Fin 4→E) (β:E) (U:Multiset (Vector K 16)) :
    padProduct α U =
      MvPolynomial.eval₂ (algebraMap K E) (fun i ↦ i.elim β α) (fingerprintProdPoly (n:=4) U):=by
  have h:=eval₂_fingerprintProdPoly (n:=4) U (algebraMap K E) (Vector.ofFn α) β
  have hpt:(fun i:Option (Fin 4) ↦ i.elim β fun j ↦ (Vector.ofFn α)[j]) =
      fun i ↦ i.elim β α :=
    funext fun i ↦ by cases i <;> simp
  rw [hpt] at h
  rw [h,padProduct]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun t _ ↦ by rw [fingerprint_eq_eval₂Mle])
private def challengeEquiv:(Fin 4→E) × E ≃ (Option (Fin 4)→E) where
  toFun ab:=fun i ↦ i.elim ab.2 ab.1
  invFun x:=(fun i ↦ x (some i),x none)
  left_inv _:=rfl
  right_inv x:=funext fun i ↦ by cases i <;> rfl
theorem card_sideProduct_collision_le {P Q:Multiset (Vector K 16)} (hne:P≠Q) {N:ℕ}
    (hP:P.card≤N) (hQ:Q.card≤N) :
    Nat.card {ab:(Fin 4→E) × E // sideProduct ab.1 ab.2 P=sideProduct ab.1 ab.2 Q} ≤
      4 * N * Nat.card E ^ 4:=by
  classical
  let φ:=algebraMap K E
  let P':=P.map (CMlPolynomialEval.map (n:=4) φ)
  let Q':=Q.map (CMlPolynomialEval.map (n:=4) φ)
  have hne':P'≠Q':=fun h ↦ hne (map_tupleMultiset_injective φ φ.injective h)
  have hval (ab:(Fin 4→E) × E) (M:Multiset (Vector K 16)) :
      sideProduct ab.1 ab.2 M=MvPolynomial.eval (challengeEquiv ab)
        (grandProductPoly (M.map (CMlPolynomialEval.map (n:=4) φ))):=by
    rw [sideProduct_eq_eval₂,← map_grandProductPoly,MvPolynomial.eval_map]
    rfl
  have hcount:=card_grandProduct_collision_le P' Q' hne' (cap:=N) (by simpa [P'] using hP)
    (by simpa [Q'] using hQ)
  rw [Nat.card_congr (challengeEquiv.subtypeEquiv (q:=fun x ↦
      MvPolynomial.eval x (grandProductPoly P')=MvPolynomial.eval x (grandProductPoly Q'))
      fun ab ↦ by rw [hval,hval]),
    Nat.card_eq_fintype_card,Fintype.card_subtype,Nat.card_eq_fintype_card]
  exact hcount.trans_eq (by simp)
theorem card_paddedSideProduct_collision_le {P Q U V:Multiset (Vector K 16)} (hne:P≠Q)
    (hU : ∀ u∈U,∃ i:Fin 16,u[i]≠0) (hV : ∀ v∈V,∃ i:Fin 16,v[i]≠0) {N:ℕ}
    (hP:U.card + P.card≤N) (hQ:V.card + Q.card≤N) :
    Nat.card {ab:(Fin 4→E) × E // sideProduct ab.1 ab.2 P * padProduct ab.1 U =
      sideProduct ab.1 ab.2 Q * padProduct ab.1 V}≤4 * N * Nat.card E ^ 4:=by
  classical
  let φ:=algebraMap K E
  let m:=Multiset.map (CMlPolynomialEval.map (n:=4) φ)
  have hne':m P≠m Q:=fun h ↦ hne (map_tupleMultiset_injective φ φ.injective h)
  have hnz (W:Multiset (Vector K 16)) (hW : ∀ w∈W,∃ i:Fin 16,w[i]'i.isLt≠0) :
      ∀ w∈m W,∃ i:Fin (2 ^ 4),w[i]'i.isLt≠0:=by
    intro w' hw'
    obtain ⟨w,hw,rfl⟩:=Multiset.mem_map.mp hw'
    obtain ⟨i,hi⟩:=hW w hw
    refine ⟨i,?_⟩
    simp only [CMlPolynomialEval.map,Fin.getElem_fin,Vector.getElem_map]
    exact fun h0 ↦ hi (φ.injective (h0.trans (map_zero φ).symm))
  have hval (ab:(Fin 4→E) × E) (M W:Multiset (Vector K 16)) :
      sideProduct ab.1 ab.2 M * padProduct ab.1 W =
        MvPolynomial.eval (challengeEquiv ab) (paddedProductPoly (m W) (m M)):=by
    rw [sideProduct_eq_eval₂ _ ab.2,padProduct_eq_eval₂ _ ab.2,paddedProductPoly,
      MvPolynomial.eval_mul,← map_grandProductPoly,← map_fingerprintProdPoly,
      MvPolynomial.eval_map,MvPolynomial.eval_map,mul_comm]
    rfl
  have hcount:=card_paddedProduct_collision_le (hnz U hU) (hnz V hV) hne' (cap:=N)
    (by simpa [m] using hP) (by simpa [m] using hQ)
  rw [Nat.card_congr (challengeEquiv.subtypeEquiv (q:=fun x ↦
      MvPolynomial.eval x (paddedProductPoly (m U) (m P)) =
        MvPolynomial.eval x (paddedProductPoly (m V) (m Q)))
      fun ab ↦ by rw [hval,hval]),
    Nat.card_eq_fintype_card,Fintype.card_subtype,Nat.card_eq_fintype_card]
  exact hcount.trans_eq (by simp)
end
end LeanVM.Protocol
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Stack.lean` (formal rev 40f877dc) as `LvmStack` for lvm (WP-2).
/-
  LeanVM.Protocol.Stack
  Aligned stacking on leanVM's columns: `K`-columns stacked into one committed column, read back
  block by block, and evaluated at points of `E`.
-/
/-!
# The stack of columns
The generic stacking of `ToCompPoly/Stacking.lean`, specialised to the two fields of leanVM: the
blocks are columns over `K`, the stack is the one committed column, and every evaluation is at a
point of `E` (specification §4.1).
* `Blocks.stackColumn` is the witness stack: block `b` at its window, zero past the last block.
* `Blocks.readColumn` reads block `b` off *any* column of the stack's height, honest or not.
  `Blocks.readColumn_eval` is the stacking identity `q̃(z, sel_b) = P̃_b(z)`, for every `q`.
* `Blocks.layout` packages the lift of a point and that identity as a `Layout`, the reading law
  an `M3Instance` carries; the reader is derived from the lift. A layout is sizes only, so it
  names no table.
  `Layout.comap` renames its columns, which is how a layout indexed by blocks becomes one
  indexed by the columns of an instance.
* `Blocks.stridedLayout` reads the strided slots of one block: the low `k` coordinates of the
  block are frozen to the bits of a column's slot, and a point `z` of the column lifts to
  `(slot bits, z, sel_b)`. `Layout.piecewise` joins two layouts on the sum of their column
  types, which is how the aligned columns and the strided slots become one layout.
* `Blocks.stack_eval_ambient_one` is the one-padded stack over `E` at an arbitrary point, with
  the padding term written as the specification writes it in characteristic two,
  `1 + Σ_b eq(sel_b, ζ_hi)` (§5.4, equation (2)).
Written from the specification, except the strided slots, whose shape is the
Rust's (`crates/pcs/src/stack_open.rs:74-87`, `crates/leanvm_core/src/cpu/mod.rs:718-724` at
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`). Which columns the blocks are, and in which order
equal sizes come, is the instance's to say, not this module's.
## Wrong readings excluded
* The reading law quantifies over every column `q`, not only over honest stacks: a knowledge
  extractor reads the blocks off whatever the prover committed.
* The padding term of the one-padded stack is the weight of the *uncovered* part of the cube,
  not the constant `1`; it vanishes when the blocks fill the stack.
-/
namespace LeanVM.Protocol
open LeanVM.Parameters CompPoly CMlPolynomialEval
section
namespace Blocks
section Columns
variable (B:Blocks) {μ:ℕ}
def readColumn (hμ:B.total≤2 ^ μ) (q:Column μ) (b:Fin B.n):Column (B.size b) :=
  ⟨B.unstack hμ q.values b⟩
theorem readColumn_eval (hμ:B.total≤2 ^ μ) (q:Column μ) (b:Fin B.n)
    (z:Vector E (B.size b)) :
    eval₂Mle (B.readColumn hμ q b).values (algebraMap K E) z =
      eval₂Mle q.values (algebraMap K E) (B.extendPoint hμ b z) :=
  (B.unstack_eval₂ (algebraMap K E) hμ q.values b z).symm
private theorem readWith_extendPoint (hμ:B.total≤2 ^ μ) (q:Column μ) (b:Fin B.n) :
    Layout.readWith (B.extendPoint hμ) q b=B.readColumn hμ q b:=by
  unfold Layout.readWith readColumn
  congr 1
  apply Vector.ext
  intro x hx
  rw [B.unstack_getElem hμ q.values b hx]
  simp only [Vector.getElem_ofFn,extendPoint,boolVec_append,boolIndex_cast,boolIndex_boolVec,
    Vector.get_eq_getElem,Fin.val_cast,cubeIndex_val,selector_val]
  congr 1
  exact congrArg (x + ·) (Nat.mul_div_cancel' (B.pow_size_dvd_offset b))
def layout (hμ:B.total≤2 ^ μ):Layout μ (Fin B.n) B.size where
  extend:=B.extendPoint hμ
  read_eval:=fun q b z ↦ by rw [readWith_extendPoint]; exact B.readColumn_eval hμ q b z
private theorem readWith_strided (hμ:B.total≤2 ^ μ) (b:Fin B.n) (k:ℕ) {ι:Type}
    {κ:ι→ℕ} (slot:ι→Fin (2 ^ k)) (h : ∀ c,B.size b=k + κ c) (q:Column μ)
    (c:ι) :
    (Layout.readWith (fun c (z:Vector E (κ c)) ↦
        B.extendPoint hμ b (Vector.cast (h c).symm ((boolVec (slot c):Vector E k) ++ z)))
        q c).values =
      sliceLow (Vector.cast (congrArg (2 ^ ·) (h c)) (B.readColumn hμ q b).values) (slot c):=by
  have key : ∀ y:Fin (2 ^ B.size b),
      q.values.get (boolIndex (B.extendPoint hμ b (boolVec y:Vector E (B.size b)))) =
        (B.readColumn hμ q b).values[y]:=by
    intro y
    rw [← B.readWith_extendPoint hμ q b]
    simp [Layout.readWith]
  apply Vector.ext
  intro x hx
  simp only [Layout.readWith,Vector.getElem_ofFn,boolVec_append,boolVec_cast,key,sliceLow,
    Fin.getElem_fin,Vector.getElem_cast,Fin.val_cast]
def stridedLayout (hμ:B.total≤2 ^ μ) (b:Fin B.n) (k:ℕ) {ι:Type} {κ:ι→ℕ}
    (slot:ι→Fin (2 ^ k)) (h : ∀ c,B.size b=k + κ c):Layout μ ι κ where
  extend:=fun c z ↦
    B.extendPoint hμ b (Vector.cast (h c).symm ((boolVec (slot c):Vector E k) ++ z))
  read_eval:=fun q c z ↦ by
    rw [B.readWith_strided hμ b k slot h q c,← B.readColumn_eval hμ q b,
      ← eval₂Mle_cast (algebraMap K E) (h c)]
    simp only [Vector.cast_cast,Vector.cast_rfl]
    rw [eval₂Mle,eval₂Mle,sliceLow_map,evalMle_boolVec_append]
private theorem readWith_slice (hμ:B.total≤2 ^ μ) (b:Fin B.n) (k:ℕ) {ι:Type}
    {κ:ι→ℕ} (slot:ι→Fin (2 ^ k)) (h : ∀ c,B.size b=κ c + k) (q:Column μ)
    (c:ι) :
    (Layout.readWith (fun c (z:Vector E (κ c)) ↦
        B.extendPoint hμ b (Vector.cast (h c).symm (z ++ (boolVec (slot c):Vector E k))))
        q c).values =
      slice (Vector.cast (congrArg (2 ^ ·) (h c)) (B.readColumn hμ q b).values) (slot c):=by
  have key : ∀ y:Fin (2 ^ B.size b),
      q.values.get (boolIndex (B.extendPoint hμ b (boolVec y:Vector E (B.size b)))) =
        (B.readColumn hμ q b).values[y]:=by
    intro y
    rw [← B.readWith_extendPoint hμ q b]
    simp [Layout.readWith]
  apply Vector.ext
  intro x hx
  simp only [Layout.readWith,Vector.getElem_ofFn,boolVec_append,boolVec_cast,key,slice,
    Fin.getElem_fin,Vector.getElem_cast,Fin.val_cast]
/-- The slices of block `b`, one column per slot: the high `k` coordinates of the block are
frozen to the bits of the column's slot, and a point `z` of the column lifts to the stack's
point `(z, slot bits, selector bits of b)`. The column is the block's cells
`offset_b + slot · 2 ^ κ + x`: for leanVM, a lane of `q_keccak`
(`crates/verifier/src/layout.rs:559-563`). -/
def sliceLayout (hμ:B.total≤2 ^ μ) (b:Fin B.n) (k:ℕ) {ι:Type} {κ:ι→ℕ}
    (slot:ι→Fin (2 ^ k)) (h : ∀ c,B.size b=κ c + k):Layout μ ι κ where
  extend:=fun c z ↦
    B.extendPoint hμ b (Vector.cast (h c).symm (z ++ (boolVec (slot c):Vector E k)))
  read_eval:=fun q c z ↦ by
    rw [B.readWith_slice hμ b k slot h q c,← B.readColumn_eval hμ q b,
      ← eval₂Mle_cast (algebraMap K E) (h c)]
    simp only [Vector.cast_cast,Vector.cast_rfl]
    rw [eval₂Mle,eval₂Mle,slice_map,evalMle_append_boolVec]
end Columns
theorem stack_eval_ambient_one (B:Blocks) (t:B.Tables E) {μ:ℕ} (hμ:B.total≤2 ^ μ)
    (ζ:Vector E μ) :
    evalMle (B.stackAt t μ 1) ζ =
      (∑ b:Fin B.n,B.selectorWeight hμ b ζ * evalMle (t b) (B.lowPoint hμ b ζ)) +
        (1 + ∑ b:Fin B.n,B.selectorWeight hμ b ζ):=by
  rw [B.stack_eval_ambient t hμ 1 ζ,one_mul,CharTwo.sub_eq_add]
end Blocks
end
end LeanVM.Protocol
end
/-! lvm (WP-2): cut, as ArkLib's typed front (`ToArkLib.Typed.*`): `challengeStep`, `rootsStep`,
`valuesStep`, their completeness `challengeComplete`, `rootsComplete`, `valuesComplete`, the phase
`busPhase` and `busComplete` (typed at `Spine.Slots`' `busSlot`). Kept: every definition and fact
they are built from, the honest steps `challenge_honest`, `roots_honest`, `values_honest`
included. Row polynomials are Mathlib `MvPolynomial`s (see `LvmSpineInstance`). -/
/-!
# The bus phase
Specification §5.2 to §5.4 and §8.3 (`doc/leanvm/body/05-arithmetization.tex`,
`08-end-to-end-protocol.tex` at leanVM `3a37fb6e1c7423e36b67d1cac4eda70c3ad4dd45`), over an
abstract instance `I`.
The bus has three sides: the pushed tuples, the pulled tuples, and the count columns. Each side's
tuples come in *blocks*: a boundary block's `2 ^ κ` tuples, one flush of one table (a tuple per
row), one count column (a cell per row) (`Source`). A block's *leaves* are `β − π_α(t)` for its
tuples `t`, with `π_α` the fingerprint, and a count column's leaves are its cells; on a padding
row of a table (§8.3) a leaf is `φ(x) + 1 − φ(p)` instead, `φ` the executed leaf and `p` the
public padding row, so `1` on an honest one and in general the fingerprint of
`1 − t + t(p)`, a nonzero tuple when the separator is constant (`Conditions.separator`). The
verifier evaluates `(1 − φ(p))·pad_{rows}(z)` itself (`Source.padTerm`, part of
`Source.publicValue`), `pad_n` the extension of `[x ≥ n]` (`padWeight`). Each side's
blocks are stacked largest first at aligned offsets, ties in the order of `sources` (on the
push or pull side, its boundary blocks, then each table's flushes of that side; on the count
side, each table's count columns), and padded with `1` to the depth `μ_bus` of the push side
(`sideLeaves`; `pushLeaves`, `pullLeaves`, `countLeaves`). The product of a side's leaves is the
product of its blocks' leaves (`Blocks.prod_stackAt`), so the push and pull roots agree when the
bus balances, and the count root is nonzero when every count cell is.
The phase (`busPhase`), a typed front component at the slot `busSlot I`:
1. the verifier draws `(α, β)`;
2. the prover sends the roots `(R, R_c)`: one scalar for push and pull, which share their root,
   and the count root; the verifier rejects `R_c = 0`;
3. the grand-product argument `gkr` on the three leaf stacks, read off the stack and `(α, β)`,
   ends at a point `ζ` with one claim per side, `Ṽ_s(ζ) = v_s`;
4. the prover sends the values at `ζ` of the boundary columns (`I.boundaryColumns`), and the
   verifier hands on (`busOut`): the point `ζ_{<τ_max}`, the boundary columns' claims, and per
   side the *forms* and their *total*. By the stacking identity at `ζ` (`leaf_decomposition`,
   equation (2) of §5.4) a side's claim is the sum over its blocks of the selector weight
   `eq(sel_b, ζ_{≥κ_b})` times the block's leaf extension at `ζ_{<κ_b}`, plus the pad's weight.
   The verifier evaluates the boundary blocks' part from the values sent and subtracts it and the
   pad's from `v_s`: the remainder is the total, `rem_s` of §5.4. The tables' blocks are owed as
   forms, one per side and sumcheck table: for a flush block, the weight times `β` against the
   constant row polynomial `1` and the weight times `−eq(α, i)` against coordinate `i`'s flush
   polynomial; for a count column, the weight against the column's variable.
The grand-product argument carries the constraint polynomials of the tables as *riders*, tables
whose extension must vanish at the final point (`riders`): that is how the zerocheck of §5.5 is
paid inside the bus phase (`ζ` is drawn after the stack is committed). One more rider, on no
variable, is zero exactly when the public lines and the Keccak predicate hold of the statement and
the stack (`linesRider`): the predicates the grand-product argument does not touch travel through
it this way.
The phase's side conditions (`Conditions`): the degree bound is at least one (a count column's
form is its variable); a table with a constraint fits in the leaf stacks' depth, so that `ζ` has
a point for it (the verifier reads `ζ` at every variable below the tallest table's height,
`crates/verifier/src/bus.rs:221-230`; its explicit rejection of a shorter `ζ`,
`crates/lean_vm/src/constraints.rs:250-253` at `a386121f`, is removed at `127510d1`); and the pull
and count sides fit in `2 ^ μ_bus`, the push side's depth, which the deployed prover asserts of
its layouts (`crates/leanvm_core/src/leaf.rs:115-130`, called at `:628`; the verifier's own call,
`leaf.rs:875` at `a386121f`, is removed at `127510d1`).
Perfect completeness (`busComplete`), from `Seam.commitHonest` to `Seam.bus`: on a stack
satisfying `M3Holds` with honest padding rows (their leaves `1`), the products of the push and
pull sides agree at every `(α, β)` (balance is a permutation), the count root is nonzero (counts
are nonzero), every rider is zero (constraints vanish, lines and Keccak predicate hold), and at
the end the honest values make every claim true and the forms sum to the totals.
Written from the specification; the layout and its tie order, the count blocks and the order of
the messages are transcribed from `crates/leanvm_core/src/leaf.rs` at the pin (the layout
`:141-148`, the leaves `:179-255`, the decomposition `:381-451`), the verifier
`crates/verifier/src/bus.rs:107-209` (`verify_bus_balance`), the prover's grand product
`crates/leanvm_core/src/gkr.rs:299-418` and its verifier `crates/verifier/src/bus.rs:12-49`.
-/
namespace LeanVM.Protocol
open LeanVM.Parameters CompPoly CMlPolynomialEval
open scoped NNReal
noncomputable section
namespace Bus
variable (I:M3Instance)
inductive Source
  | boundary (b:BoundaryBlock I.toShape)
  | flush (j:Fin I.ntab) (f:Fin (I.flushes j).length)
  | count (j:Fin I.ntab) (c:Fin (I.width j))
variable {I}
def Source.κ:Source I→ℕ
  | .boundary b => b.κ
  | .flush j _ => I.τ j
  | .count j _ => I.τ j
abbrev flushPolys (j:Fin I.ntab) (f:Fin (I.flushes j).length) :
    Vector (MvPolynomial (Fin (I.width j)) K) 16 :=
  (I.flushes j)[f].2
def Source.tuple (q:Column I.μ):(src:Source I)→Fin (2 ^ src.κ)→Vector K 16
  | .boundary b,x => b.coords.map fun co ↦ I.coordCell q co x
  | .flush j f,x => (flushPolys j f).map fun P ↦ MvPolynomial.eval (I.row q j x) P
  | .count j c,x => Vector.ofFn fun i ↦ if i.val=0 then (I.column q ⟨j,c⟩).values.get x else 0
def padInd (j:Fin I.ntab) (x:Fin (2 ^ I.τ j)):E:=if I.rows j≤x.val then 1 else 0
def padTuple (j:Fin I.ntab) (f:Fin (I.flushes j).length):Vector K 16 :=
  (flushPolys j f).map fun P ↦ MvPolynomial.eval (I.padRow j) P
def Source.leaf (α:Fin 4→E) (β:E) (q:Column I.μ):(src:Source I)→Fin (2 ^ src.κ)→E
  | .boundary b,x => β - fingerprint α ((Source.boundary b).tuple q x)
  | .flush j f,x => β - fingerprint α ((Source.flush j f).tuple q x) +
    padInd j x * (1 - (β - fingerprint α (padTuple j f)))
  | .count j c,x => ofK ((I.column q ⟨j,c⟩).values.get x) +
    padInd j x * (1 - ofK (I.padRow j c))
variable (I)
def sideSources (s:Side):List (Source I) :=
  (I.boundary.filter fun b ↦ decide (b.side=s)).map .boundary ++
    (List.finRange I.ntab).flatMap fun j ↦
      ((List.finRange (I.flushes j).length).filter fun f ↦ decide ((I.flushes j)[f].1=s)).map
        (.flush j)
def countSources:List (Source I) :=
  (List.finRange I.ntab).flatMap fun j ↦ (I.counts j).map (.count j)
def sources (k:Fin 3):List (Source I) :=
  ![sideSources I .push,sideSources I .pull,countSources I] k
def leafCount (k:Fin 3):ℕ:=((sources I k).map fun src ↦ 2 ^ src.κ).sum
def sorted (k:Fin 3):List (Source I) :=
  (sources I k).mergeSort fun a b ↦ decide (b.κ≤a.κ)
theorem sorted_antitone (k:Fin 3) :
    Antitone fun b:Fin (sorted I k).length ↦ ((sorted I k)[b]).κ:=by
  intro a b hab
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · have hp:=List.pairwise_mergeSort (le:=fun a b:Source I ↦ decide (b.κ≤a.κ))
      (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) (sources I k)
    exact of_decide_eq_true (List.pairwise_iff_getElem.mp hp a.val b.val a.isLt b.isLt h)
def blocks (k:Fin 3):Blocks where
  n:=(sorted I k).length
  size b:=((sorted I k)[b]).κ
  descending:=sorted_antitone I k
def tables (k:Fin 3) (α:Fin 4→E) (β:E) (q:Column I.μ):(blocks I k).Tables E :=
  fun b ↦ Vector.ofFn (((sorted I k)[b]).leaf α β q)
def sideLeaves (k:Fin 3) (α:Fin 4→E) (β:E) (q:Column I.μ) :
    CMlPolynomialEval E I.μBus :=
  (blocks I k).stackAt (tables I k α β q) I.μBus 1
structure Conditions:Prop where
  one_le_d:1≤I.d
  constrained : ∀ j,I.constraints j≠[]→I.τ j≤I.μBus
  pull_fits:leafCount I 1≤2 ^ I.μBus
  count_fits:leafCount I 2≤2 ^ I.μBus
  separator : ∀ j (f:Fin (I.flushes j).length) (r r':Fin (I.width j)→K),
    MvPolynomial.eval r ((flushPolys j f)[0])=MvPolynomial.eval r' ((flushPolys j f)[0])
end Bus
abbrev pushLeaves (I:M3Instance) (α:Fin 4→E) (β:E) (q:Column I.μ) :
    CMlPolynomialEval E I.μBus :=
  Bus.sideLeaves I 0 α β q
abbrev pullLeaves (I:M3Instance) (α:Fin 4→E) (β:E) (q:Column I.μ) :
    CMlPolynomialEval E I.μBus :=
  Bus.sideLeaves I 1 α β q
namespace Bus
variable (I:M3Instance)
theorem sideSources_map_κ (s:Side) :
    (sideSources I s).map Source.κ =
      (I.boundary.filter fun b ↦ decide (b.side=s)).map (·.κ) ++
        (List.finRange I.ntab).flatMap fun j ↦
          List.replicate ((I.flushes j).filter fun f ↦ decide (f.1=s)).length (I.τ j):=by
  rw [sideSources,List.map_append,List.map_map,List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun j _ ↦ ?_
  rw [List.map_map]
  simp only [Function.comp_def,Source.κ,List.map_const']
  congr 1
  conv_rhs => rw [← List.map_getElem_finRange (I.flushes j)]
  rw [List.filter_map,List.length_map]
  rfl
theorem countSources_map_κ :
    (countSources I).map Source.κ =
      (List.finRange I.ntab).flatMap fun j ↦ List.replicate (I.counts j).length (I.τ j):=by
  rw [countSources,List.map_flatMap]
  refine List.flatMap_congr fun j _ ↦ ?_
  simp only [List.map_map,Function.comp_def,Source.κ,List.map_const']
theorem blocks_total (k:Fin 3):(blocks I k).total=leafCount I k:=by
  rw [Blocks.total_eq_sum]
  change ∑ b:Fin (sorted I k).length,2 ^ ((sorted I k)[b.1]).κ=_
  rw [Fin.sum_univ_fun_getElem (sorted I k) fun src ↦ 2 ^ src.κ,leafCount]
  exact ((List.mergeSort_perm _ _).map _).sum_eq
private theorem length_filter_finRange {α:Type} (l:List α) (p:α→Bool) :
    ((List.finRange l.length).filter fun i ↦ p l[i]).length=(l.filter p).length:=by
  conv_rhs => rw [← List.map_getElem_finRange l]
  rw [List.filter_map,List.length_map]
  rfl
private theorem sum_flatMap {α:Type} (l:List α) (f:α→List ℕ) :
    (l.flatMap f).sum=(l.map fun a ↦ (f a).sum).sum:=by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.sum_append,ih,List.map_cons,List.sum_cons]
private theorem leafCount_push:leafCount I 0=I.pushLeaves:=by
  rw [leafCount,M3Instance.pushLeaves]
  change ((sideSources I .push).map _).sum=_
  rw [sideSources,List.map_append,List.sum_append,List.map_map]
  congr 1
  rw [List.map_flatMap,sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun j _ ↦ ?_)
  rw [List.map_map]
  simp only [Function.comp_def,Source.κ,List.map_const',List.sum_replicate,smul_eq_mul]
  rw [length_filter_finRange (I.flushes j) fun f ↦ decide (f.1=Side.push)]
theorem push_fits:(blocks I 0).total≤2 ^ I.μBus:=by
  rw [blocks_total,leafCount_push]
  exact Nat.le_pow_clog one_lt_two _
variable {I}
theorem Conditions.fits (h:Conditions I) (k:Fin 3):(blocks I k).total≤2 ^ I.μBus:=by
  fin_cases k
  · exact push_fits I
  · exact (blocks_total I 1).trans_le h.pull_fits
  · exact (blocks_total I 2).trans_le h.count_fits
private theorem κ_le_of_mem {k:Fin 3} (hfit:leafCount I k≤2 ^ I.μBus) {src:Source I}
    (hs:src∈sources I k):src.κ≤I.μBus:=by
  have h2:2 ^ src.κ≤leafCount I k :=
    List.le_sum_of_mem (List.mem_map_of_mem (f:=fun src:Source I ↦ 2 ^ src.κ) hs)
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp (h2.trans hfit)
theorem Conditions.κ_le (h:Conditions I) {k:Fin 3} {src:Source I}
    (hs:src∈sources I k):src.κ≤I.μBus :=
  κ_le_of_mem (by rw [← blocks_total]; exact h.fits k) hs
theorem Conditions.τmax_le (h:Conditions I):I.τmax≤I.μBus:=by
  refine Finset.sup_le fun j _ ↦ ?_
  obtain ⟨j,hj⟩:=j
  rcases hj with hc | hf | hc
  · exact h.constrained j hc
  · obtain ⟨f,hfm⟩:=List.exists_mem_of_ne_nil _ hf
    obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hfm
    have hmem (s:Side) (hs:(I.flushes j)[i].1=s) :
        Source.flush j ⟨i,hi⟩∈sideSources I s:=by
      simp only [sideSources,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_filter,
        List.mem_finRange,true_and,decide_eq_true_eq]
      exact Or.inr ⟨j,⟨i,hi⟩,hs,rfl⟩
    cases hside:(I.flushes j)[i].1
    · exact h.κ_le (k:=0) (hmem .push hside)
    · exact h.κ_le (k:=1) (hmem .pull hside)
  · obtain ⟨c,hcm⟩:=List.exists_mem_of_ne_nil _ hc
    have hmem:Source.count j c∈sources I 2:=by
      change _∈countSources I
      simp only [countSources,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and]
      exact ⟨j,c,hcm,rfl⟩
    exact h.κ_le hmem
theorem Conditions.κ_le_of_boundaryColumn (h:Conditions I) {c:I.ColumnId}
    (hc:c∈I.boundaryColumns):I.κ c≤I.μBus:=by
  simp only [M3Instance.boundaryColumns,List.mem_eraseDups,List.mem_flatMap,List.mem_cons,
    List.not_mem_nil,or_false,List.mem_filter,decide_eq_true_eq,List.mem_filterMap] at hc
  obtain ⟨s,hs,b,⟨hb,rfl⟩,co,-,hco⟩:=hc
  cases co with
  | const _ => cases hco
  | known _ => cases hco
  | committed c' hτ =>
    cases hco
    have hmem (k:Fin 3) (hk:sources I k=sideSources I b.side) :
        Source.boundary b∈sources I k:=by
      rw [hk]
      simp only [sideSources,List.mem_append,List.mem_map,List.mem_filter,
        decide_eq_true_eq]
      exact Or.inl ⟨b,⟨hb,rfl⟩,rfl⟩
    change I.τ _≤I.μBus
    rw [hτ]
    rcases hs with hs | hs
    · exact h.κ_le (hmem 0 (by rw [hs]; rfl))
    · exact h.κ_le (hmem 1 (by rw [hs]; rfl))
variable (I)
abbrev src (k:Fin 3) (b:Fin (blocks I k).n):Source I:=(sorted I k)[b.1]'b.isLt
variable {I}
def coordEval (q:Column I.μ) {κ:ℕ}:Coord I.toShape κ→Vector E κ→E
  | .const c,_ => ofK c
  | .known col,z => eval₂Mle col.values (algebraMap K E) z
  | .committed c h,z => eval₂Mle (I.column q c).values (algebraMap K E) (Vector.cast h.symm z)
def padWeight {m:ℕ} (n:ℕ) (z:Vector E m):E :=
  evalMle (Vector.ofFn fun x:Fin (2 ^ m) ↦ if n≤x.val then (1:E) else 0) z
def Source.padTerm (α:Fin 4→E) (β:E):(src:Source I)→Vector E src.κ→E
  | .boundary _,_ => 0
  | .flush j f,z => (1 - (β - fingerprint α (padTuple j f))) * padWeight (I.rows j) z
  | .count j c,z => (1 - ofK (I.padRow j c)) * padWeight (I.rows j) z
def Source.leafEval (α:Fin 4→E) (β:E) (q:Column I.μ) :
    (src:Source I)→Vector E src.κ→E
  | .boundary b,z =>
    let w:=fingerprintWeights α
    β - ∑ i:Fin 16,w[i.val] * coordEval q b.coords[i] z
  | .flush j f,z =>
    let w:=fingerprintWeights α
    β - ∑ i:Fin 16,w[i.val] * evalMle (I.virtualTable q j (flushPolys j f)[i]) z +
      (Source.flush j f).padTerm α β z
  | .count j c,z => eval₂Mle (I.column q ⟨j,c⟩).values (algebraMap K E) z +
    (Source.count j c).padTerm α β z
private theorem evalMle_add_padInd {m:ℕ} (a:Fin (2 ^ m)→E) (n:ℕ) (c:E)
    (z:Vector E m) :
    evalMle (Vector.ofFn fun x ↦ a x + (if n≤x.val then (1:E) else 0) * c) z =
      evalMle (Vector.ofFn a) z + c * padWeight n z:=by
  simp only [padWeight,evalMle_eq_sum,Fin.getElem_fin,Vector.getElem_ofFn,add_mul,
    Finset.sum_add_distrib,Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun x _ ↦ by ring)
private theorem evalMle_affine {n:ℕ} (β:E) (w:Fin 16→E) (g:Fin 16→Fin (2 ^ n)→E)
    (z:Vector E n) :
    evalMle (Vector.ofFn fun x ↦ β - ∑ i,w i * g i x) z =
      β - ∑ i,w i * evalMle (Vector.ofFn (g i)) z:=by
  simp only [evalMle_eq_sum,Fin.getElem_fin,Vector.getElem_ofFn,sub_mul,Finset.sum_sub_distrib,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm (f:=fun x i ↦ w i * (g i x * (lagrangeBasis z)[x.val]))]
  congr 1
  rw [← Finset.mul_sum]
  have h1:=sumCube_lagrangeBasis z
  simp only [sumCube,Fin.getElem_fin] at h1
  rw [h1,mul_one]
private theorem evalMle_coordCell (q:Column I.μ) {κ:ℕ} (co:Coord I.toShape κ)
    (z:Vector E κ) :
    evalMle (Vector.ofFn fun x ↦ ofK (I.coordCell q co x)) z=coordEval q co z:=by
  cases co with
  | const c =>
    rw [show (Vector.ofFn fun x:Fin (2 ^ κ) ↦ ofK (I.coordCell q (.const c) x)) =
      Vector.replicate (2 ^ κ) (ofK c) from Vector.ext fun i hi ↦ by simp [M3Instance.coordCell]]
    exact evalMle_replicate _ z
  | known col =>
    refine congrArg (evalMle · z) (Vector.ext fun i hi ↦ ?_)
    simp [M3Instance.coordCell,CMlPolynomialEval.map,Extension.Ext.algebraMap_eq_ofBase,
      Vector.get_eq_getElem]
  | committed c h =>
    have ht:(Vector.ofFn fun x ↦ ofK (I.coordCell q (.committed c h) x)) =
        Vector.cast (congrArg (2 ^ ·) h)
          (CMlPolynomialEval.map (algebraMap K E) (I.column q c).values) :=
      Vector.ext fun i hi ↦ by
        simp [M3Instance.coordCell,CMlPolynomialEval.map,Extension.Ext.algebraMap_eq_ofBase,
          Vector.get_eq_getElem]
    rw [ht,coordEval,eval₂Mle,← evalMle_cast h _ (Vector.cast h.symm z),Vector.cast_cast,
      Vector.cast_rfl]
private theorem evalMle_leaf_boundary (α:Fin 4→E) (β:E) (q:Column I.μ)
    (b:BoundaryBlock I.toShape) (z:Vector E b.κ) :
    evalMle (n:=b.κ) (Vector.ofFn ((Source.boundary b).leaf α β q)) z =
      β - ∑ i:Fin 16,(fingerprintWeights α)[i.val] * coordEval q b.coords[i] z:=by
  show evalMle (Vector.ofFn fun x:Fin (2 ^ b.κ) ↦
    β - fingerprint α (b.coords.map fun co ↦ I.coordCell q co x)) z=_
  have ht:(Vector.ofFn fun x:Fin (2 ^ b.κ) ↦
      β - fingerprint α (b.coords.map fun co ↦ I.coordCell q co x)) =
      Vector.ofFn fun x ↦
        β - ∑ i:Fin 16,(fingerprintWeights α)[i.val]'i.isLt * ofK (I.coordCell q (b.coords[i]'i.isLt) x) :=
    congrArg Vector.ofFn (funext fun x ↦ congrArg (β - ·) (Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.getElem_fin,Vector.getElem_map]; rfl))
  rw [ht,evalMle_affine]
  exact congrArg (β - ·) (Finset.sum_congr rfl fun i _ ↦ by rw [evalMle_coordCell])
private theorem evalMle_leaf_flush (α:Fin 4→E) (β:E) (q:Column I.μ) (j:Fin I.ntab)
    (f:Fin (I.flushes j).length) (z:Vector E (I.τ j)) :
    evalMle (n:=I.τ j) (Vector.ofFn ((Source.flush j f).leaf α β q)) z =
      β - ∑ i:Fin 16,
        (fingerprintWeights α)[i.val] * evalMle (I.virtualTable q j (flushPolys j f)[i]) z +
        (Source.flush j f).padTerm α β z:=by
  show evalMle (Vector.ofFn fun x:Fin (2 ^ I.τ j) ↦
    β - fingerprint α ((flushPolys j f).map fun P ↦ MvPolynomial.eval (I.row q j x) P) +
      (if I.rows j≤x.val then (1:E) else 0) * (1 - (β - fingerprint α (padTuple j f)))) z=_
  refine (evalMle_add_padInd _ _ _ z).trans (congrArg (· + _) ?_)
  have ht:(Vector.ofFn fun x:Fin (2 ^ I.τ j) ↦
      β - fingerprint α ((flushPolys j f).map fun P ↦ MvPolynomial.eval (I.row q j x) P)) =
      Vector.ofFn fun x ↦ β - ∑ i:Fin 16,
        (fingerprintWeights α)[i.val]'i.isLt * ofK (MvPolynomial.eval (I.row q j x) ((flushPolys j f)[i]'i.isLt)) :=
    congrArg Vector.ofFn (funext fun x ↦ congrArg (β - ·) (Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.getElem_fin,Vector.getElem_map]; rfl))
  rw [ht,evalMle_affine]
  rfl
private theorem evalMle_leaf_count (α:Fin 4→E) (β:E) (q:Column I.μ) (j:Fin I.ntab)
    (c:Fin (I.width j)) (z:Vector E (I.τ j)) :
    evalMle (n:=I.τ j) (Vector.ofFn ((Source.count j c).leaf α β q)) z =
      eval₂Mle (I.column q ⟨j,c⟩).values (algebraMap K E) z +
        (Source.count j c).padTerm α β z:=by
  show evalMle (Vector.ofFn fun x:Fin (2 ^ I.τ j) ↦
    ofK ((I.column q ⟨j,c⟩).values.get x) +
      (if I.rows j≤x.val then (1:E) else 0) * (1 - ofK (I.padRow j c))) z=_
  refine (evalMle_add_padInd _ _ _ z).trans (congrArg (· + _) ?_)
  refine congrArg (evalMle · z) (Vector.ext fun i hi ↦ ?_)
  simp [CMlPolynomialEval.map,Extension.Ext.algebraMap_eq_ofBase,Vector.get_eq_getElem]
private theorem Source.evalMle_leaf (α:Fin 4→E) (β:E) (q:Column I.μ) (src:Source I)
    (z:Vector E src.κ) :
    evalMle (Vector.ofFn (src.leaf α β q)) z=src.leafEval α β q z:=by
  cases src with
  | boundary b => exact evalMle_leaf_boundary α β q b z
  | flush j f => exact evalMle_leaf_flush α β q j f z
  | count j c => exact evalMle_leaf_count α β q j c z
def flushTuple (q:Column I.μ) (j:Fin I.ntab) (f:Fin (I.flushes j).length)
    (x:Fin (2 ^ I.τ j)):Vector K 16 :=
  (flushPolys j f).map fun P ↦ MvPolynomial.eval (I.row q j x) P
def Source.busTuples (q:Column I.μ):Source I→List (Vector K 16)
  | .boundary b => (List.finRange (2 ^ b.κ)).map fun x ↦ b.coords.map fun co ↦ I.coordCell q co x
  | .flush j f => (I.executed j).map (flushTuple q j f)
  | .count _ _ => []
def padRows (j:Fin I.ntab):List (Fin (2 ^ I.τ j)) :=
  (List.finRange (2 ^ I.τ j)).filter fun x ↦ decide (I.rows j≤x.val)
def padDiff (q:Column I.μ) (j:Fin I.ntab) (f:Fin (I.flushes j).length)
    (x:Fin (2 ^ I.τ j)):Vector K 16 :=
  Vector.ofFn fun i ↦ 1 - (flushTuple q j f x)[i] + (padTuple j f)[i]
def Source.padTuples (q:Column I.μ):Source I→List (Vector K 16)
  | .flush j f => (padRows j).map (padDiff q j f)
  | _ => []
variable (I)
def sideTuples (q:Column I.μ) (s:Side):List (Vector K 16) :=
  (sideSources I s).flatMap (·.busTuples q)
def sidePadTuples (q:Column I.μ) (s:Side):List (Vector K 16) :=
  (sideSources I s).flatMap (·.padTuples q)
variable {I}
private theorem prod_flatMap {M α β:Type} [CommMonoid M] (l:List α) (f:α→List β)
    (g:β→M):((l.flatMap f).map g).prod=(l.map fun a ↦ ((f a).map g).prod).prod:=by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,List.prod_append,ih,List.map_cons,List.prod_cons]
private theorem prod_map_filter {M α:Type} [CommMonoid M] (l:List α) (p:α→Bool)
    (g:α→M) :
    (l.map g).prod=((l.filter p).map g).prod * ((l.filter fun a ↦ !p a).map g).prod:=by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp:p a <;> simp [hp,ih] <;> ac_rfl
private theorem padRows_eq (j:Fin I.ntab) :
    padRows j=(List.finRange (2 ^ I.τ j)).filter fun x ↦ !decide (x.val < I.rows j) :=
  List.filter_congr fun x _ ↦ by
    by_cases h:x.val < I.rows j
    · simp [h,Nat.not_le.mpr h]
    · simp [h,Nat.le_of_not_lt h]
private theorem prod_rows {M:Type} [CommMonoid M] (j:Fin I.ntab) (g:Fin (2 ^ I.τ j)→M) :
    ∏ x,g x=((I.executed j).map g).prod * ((padRows j).map g).prod:=by
  rw [Fin.prod_univ_def,prod_map_filter _ fun x ↦ decide (x.val < I.rows j),padRows_eq]
  rfl
private theorem length_rows (j:Fin I.ntab) :
    (I.executed j).length + (padRows j).length=2 ^ I.τ j:=by
  have h:=List.length_eq_length_filter_add (l:=List.finRange (2 ^ I.τ j))
    (fun x ↦ decide (x.val < I.rows j))
  rw [List.length_finRange] at h
  rw [padRows_eq]
  exact h.symm
private theorem sideTuples_eq (q:Column I.μ) (s:Side) :
    sideTuples I q s=I.boundaryTuples q s ++ I.flushTuples q s:=by
  rw [sideTuples,sideSources,List.flatMap_append,List.flatMap_map,List.flatMap_assoc]
  congr 1
  refine congrArg (List.flatMap · (List.finRange I.ntab)) (funext fun j ↦ ?_)
  conv_rhs => rw [← List.map_getElem_finRange (I.flushes j)]
  rw [List.flatMap_map,List.filter_map,List.flatMap_map]
  rfl
theorem sideTuples_perm (q:Column I.μ) (s:Side):(sideTuples I q s).Perm (I.tuples q s):=by
  rw [sideTuples_eq,M3Instance.tuples]
  exact List.perm_append_comm
theorem prod_sideLeaves (k:Fin 3) (α:Fin 4→E) (β:E) (q:Column I.μ)
    (hfit:(blocks I k).total≤2 ^ I.μBus) :
    ∏ x:Fin (2 ^ I.μBus),(sideLeaves I k α β q)[x] =
      ((sources I k).map fun src ↦ ∏ y,src.leaf α β q y).prod:=by
  rw [sideLeaves,Blocks.prod_stackAt _ _ hfit,one_pow,mul_one,
    ← ((List.mergeSort_perm (sources I k) _).map _).prod_eq,
    ← Fin.prod_univ_fun_getElem]
  exact Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun y _ ↦ Vector.getElem_ofFn ..
private theorem prod_leaf_boundary (α:Fin 4→E) (β:E) (q:Column I.μ)
    (b:BoundaryBlock I.toShape) :
    ∏ y:Fin (2 ^ b.κ),(β - fingerprint α (b.coords.map fun co ↦ I.coordCell q co y)) =
      (((List.finRange (2 ^ b.κ)).map fun x ↦ b.coords.map fun co ↦ I.coordCell q co x).map
        fun t ↦ β - fingerprint α t).prod * (([]:List (Vector K 16)).map (fingerprint α)).prod:=by
  rw [Fin.prod_univ_def,List.map_map,List.map_nil,List.prod_nil,mul_one]
  rfl
private theorem prod_leaf_flush (α:Fin 4→E) (β:E) (q:Column I.μ) (j:Fin I.ntab)
    (f:Fin (I.flushes j).length) :
    ∏ y:Fin (2 ^ I.τ j),(β - fingerprint α (flushTuple q j f y) +
        padInd j y * (1 - (β - fingerprint α (padTuple j f)))) =
      (((I.executed j).map (flushTuple q j f)).map fun t ↦ β - fingerprint α t).prod *
        (((padRows j).map (padDiff q j f)).map (fingerprint α)).prod:=by
  rw [prod_rows,List.map_map,List.map_map]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg List.prod (List.map_congr_left fun x hx ↦ ?_)
    have hx:x.val < I.rows j:=of_decide_eq_true (List.mem_filter.mp hx).2
    simp [padInd,Nat.not_le.mpr hx]
  · refine congrArg List.prod (List.map_congr_left fun x hx ↦ ?_)
    have hx:I.rows j≤x.val:=of_decide_eq_true (List.mem_filter.mp hx).2
    simp only [Function.comp_apply,padDiff,fingerprint_one_sub_add,padInd,hx,ite_true,
      one_mul]
    ring
private theorem prod_leaf_of_mem_sideSources {s:Side} {src:Source I}
    (hs:src∈sideSources I s) (α:Fin 4→E) (β:E) (q:Column I.μ) :
    ∏ y,src.leaf α β q y=((src.busTuples q).map fun t ↦ β - fingerprint α t).prod *
      ((src.padTuples q).map (fingerprint α)).prod:=by
  cases src with
  | boundary b => exact prod_leaf_boundary α β q b
  | flush j f => exact prod_leaf_flush α β q j f
  | count j c => simp [sideSources] at hs
theorem prod_sideLeaves_eq {k:Fin 3} {s:Side} (hk:sources I k=sideSources I s)
    (α:Fin 4→E) (β:E) (q:Column I.μ) (hfit:(blocks I k).total≤2 ^ I.μBus) :
    ∏ x:Fin (2 ^ I.μBus),(sideLeaves I k α β q)[x] =
      sideProduct α β (I.tuples q s) * padProduct α (sidePadTuples I q s):=by
  rw [prod_sideLeaves k α β q hfit,hk,sideProduct,
    ← Multiset.coe_eq_coe.mpr (sideTuples_perm q s),
    Multiset.map_coe,Multiset.prod_coe,sideTuples,prod_flatMap,padProduct,sidePadTuples,
    Multiset.map_coe,Multiset.prod_coe,prod_flatMap,← List.prod_map_mul]
  exact congrArg List.prod (List.map_congr_left fun src hs ↦
    prod_leaf_of_mem_sideSources hs α β q)
theorem prod_pushLeaves (α:Fin 4→E) (β:E) (q:Column I.μ) :
    ∏ x:Fin (2 ^ I.μBus),(pushLeaves I α β q)[x] =
      sideProduct α β (I.tuples q .push) * padProduct α (sidePadTuples I q .push) :=
  prod_sideLeaves_eq rfl α β q (push_fits I)
theorem prod_pullLeaves (h:Conditions I) (α:Fin 4→E) (β:E) (q:Column I.μ) :
    ∏ x:Fin (2 ^ I.μBus),(pullLeaves I α β q)[x] =
      sideProduct α β (I.tuples q .pull) * padProduct α (sidePadTuples I q .pull) :=
  prod_sideLeaves_eq rfl α β q (h.fits 1)
theorem padTuple_ne_zero (h:Conditions I) {q:Column I.μ} {s:Side} {u:Vector K 16}
    (hu:u∈sidePadTuples I q s) : ∃ i:Fin 16,u[i]≠0:=by
  obtain ⟨src,-,hu⟩:=List.mem_flatMap.mp hu
  cases src with
  | flush j f =>
    obtain ⟨x,-,rfl⟩:=List.mem_map.mp hu
    refine ⟨0,?_⟩
    simp only [padDiff,Fin.getElem_fin,Vector.getElem_ofFn,flushTuple,padTuple,
      Vector.getElem_map]
    rw [show MvPolynomial.eval (I.row q j x) ((flushPolys j f)[(0:Fin 16).val]'(0:Fin 16).isLt) =
      MvPolynomial.eval (I.padRow j) ((flushPolys j f)[(0:Fin 16).val]'(0:Fin 16).isLt) from
        h.separator j f _ _]
    simp
  | boundary b => cases hu
  | count j c => cases hu
theorem length_side {k:Fin 3} {s:Side} (hk:sources I k=sideSources I s)
    (q:Column I.μ) :
    (sidePadTuples I q s).length + (I.tuples q s).length=leafCount I k:=by
  rw [← (sideTuples_perm q s).length_eq,sidePadTuples,sideTuples,List.length_flatMap,
    List.length_flatMap,← List.sum_map_add,leafCount,hk]
  refine congrArg List.sum (List.map_congr_left fun src hs ↦ ?_)
  cases src with
  | boundary b =>
    simp only [Source.padTuples,Source.busTuples,List.length_map,List.length_nil,zero_add,
      List.length_finRange]
    rfl
  | flush j f =>
    simp only [Source.padTuples,Source.busTuples,List.length_map]
    rw [add_comm]
    exact length_rows j
  | count j c => simp [sideSources] at hs
theorem countsNonzero_of_prod (h:Conditions I) (α:Fin 4→E) (β:E) (q:Column I.μ)
    (hnz : ∏ x:Fin (2 ^ I.μBus),(sideLeaves I 2 α β q)[x]≠0):I.CountsNonzero q:=by
  rw [prod_sideLeaves 2 α β q (h.fits 2)] at hnz
  intro j c hc x hx h0
  refine hnz (List.prod_eq_zero (List.mem_map.mpr ⟨.count j c,?_,
    Finset.prod_eq_zero (i:=x) (Finset.mem_univ _) ?_⟩))
  · change _∈countSources I
    simp only [countSources,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
    exact ⟨j,c,hc,rfl⟩
  · change ofK ((I.column q ⟨j,c⟩).values.get x) + padInd j x * (1 - ofK (I.padRow j c))=0
    have hi:padInd j x=0:=by simp [padInd,Nat.not_le.mpr hx]
    rw [h0,hi,zero_mul,add_zero]
    exact _root_.map_zero (algebraMap K E)
variable (I)
def constraintRiders (q:Column I.μ):List (Σ τ:Fin (I.μBus + 1),CMlPolynomialEval E τ) :=
  (List.finRange I.ntab).flatMap fun j ↦
    if hj:I.τ j≤I.μBus then
      (I.constraints j).map fun C ↦ ⟨⟨I.τ j,Nat.lt_succ_of_le hj⟩,I.virtualTable q j C⟩
    else []
def linesRider (input:I.Stmt) (q:Column I.μ):Σ τ:Fin (I.μBus + 1),CMlPolynomialEval E τ :=
  ⟨⟨0,Nat.succ_pos _⟩,#v[if I.PublicLinesHold input q∧I.aux q then 0 else 1]⟩
abbrev Data:Type:=I.Stmt × ((Fin 4→E) × E)
def leaves (x:Data I) (o : ∀ i,TheOracle I i):Fin 3→CMlPolynomialEval E I.μBus :=
  fun k ↦ sideLeaves I k x.2.1 x.2.2 (theStack o)
def riders (x:Data I) (o : ∀ i,TheOracle I i) :
    List (Σ τ:Fin (I.μBus + 1),CMlPolynomialEval E τ) :=
  constraintRiders I (theStack o) ++ [linesRider I x.1 (theStack o)]
variable {I}
private theorem virtualTable_zero_iff (q:Column I.μ) (j:Fin I.ntab)
    (C:MvPolynomial (Fin (I.width j)) K) :
    (∀ x:Fin (2 ^ I.τ j),(I.virtualTable q j C)[x]=0) ↔ ∀ x,MvPolynomial.eval (I.row q j x) C=0:=by
  refine forall_congr' fun x ↦ ?_
  simp only [M3Instance.virtualTable,Fin.getElem_fin,Vector.getElem_ofFn]
  exact map_eq_zero_iff (algebraMap K E) (algebraMap K E).injective
private theorem linesRider_zero_iff (input:I.Stmt) (q:Column I.μ) :
    (∀ i:Fin (2 ^ ((linesRider I input q).1:ℕ)),(linesRider I input q).2[i]=0) ↔
      I.PublicLinesHold input q∧I.aux q:=by
  by_cases hl:I.PublicLinesHold input q∧I.aux q
  · refine iff_of_true (fun i ↦ ?_) hl
    obtain ⟨i,hi⟩:=i
    have hi0:i=0:=by simpa [linesRider] using hi
    subst hi0
    simp only [linesRider,hl]
    rfl
  · refine iff_of_false (fun h0 ↦ ?_) hl
    have:=h0 ⟨0,Nat.two_pow_pos _⟩
    simp only [linesRider,hl,ite_false] at this
    exact one_ne_zero this
private theorem evalMle_linesRider (input:I.Stmt) (q:Column I.μ) (ζ:Vector E I.μBus) :
    evalMle (linesRider I input q).2 (Gkr.lowPoint ζ (linesRider I input q).1) =
      if I.PublicLinesHold input q∧I.aux q then 0 else 1 :=
  rfl
theorem ridersZero_iff (h:Conditions I) (x:Data I) (o : ∀ i,TheOracle I i) :
    Gkr.RidersZero I.μBus (riders I) x o ↔
      I.ConstraintsVanish (theStack o)∧I.PublicLinesHold x.1 (theStack o) ∧
        I.aux (theStack o):=by
  simp only [Gkr.RidersZero,riders,List.mem_append,List.mem_singleton,or_imp,forall_and,
    forall_eq]
  rw [linesRider_zero_iff]
  refine and_congr ⟨fun hz j C hC ↦ ?_,fun hc r hr ↦ ?_⟩ Iff.rfl
  · have hj:I.τ j≤I.μBus:=h.constrained j (List.ne_nil_of_mem hC)
    refine (virtualTable_zero_iff _ j C).mp fun y ↦
      hz ⟨⟨I.τ j,Nat.lt_succ_of_le hj⟩,I.virtualTable (theStack o) j C⟩ ?_ y
    simp only [constraintRiders,List.mem_flatMap,List.mem_finRange,true_and]
    exact ⟨j,by rw [dite_eq_left hj]; exact List.mem_map_of_mem hC⟩
  · simp only [constraintRiders,List.mem_flatMap,List.mem_finRange,true_and] at hr
    obtain ⟨j,hr⟩:=hr
    split at hr
    · obtain ⟨C,hC,rfl⟩:=List.mem_map.mp hr
      exact (virtualTable_zero_iff _ j C).mpr (hc j C hC)
    · cases hr
theorem riders_vanish_iff (x:Data I) (o : ∀ i,TheOracle I i) (ζ:Vector E I.μBus) :
    (∀ r∈riders I x o,evalMle r.2 (Gkr.lowPoint ζ r.1)=0) ↔
      (∀ j (hj:I.τ j≤I.μBus),∀ C∈I.constraints j,
        evalMle (I.virtualTable (theStack o) j C) (Gkr.lowPoint ζ ⟨I.τ j,Nat.lt_succ_of_le hj⟩) =
          0)∧I.PublicLinesHold x.1 (theStack o)∧I.aux (theStack o):=by
  simp only [riders,List.mem_append,List.mem_singleton,or_imp,forall_and,forall_eq]
  rw [evalMle_linesRider]
  refine and_congr ⟨fun h j hj C hC ↦
    h ⟨⟨I.τ j,Nat.lt_succ_of_le hj⟩,I.virtualTable (theStack o) j C⟩ ?_,fun h r hr ↦ ?_⟩ ?_
  · simp only [constraintRiders,List.mem_flatMap,List.mem_finRange,true_and]
    exact ⟨j,by rw [dite_eq_left hj]; exact List.mem_map_of_mem hC⟩
  · simp only [constraintRiders,List.mem_flatMap,List.mem_finRange,true_and] at hr
    obtain ⟨j,hr⟩:=hr
    split at hr
    · obtain ⟨C,hC,rfl⟩:=List.mem_map.mp hr
      exact h j ‹_› C hC
    · cases hr
  · by_cases hl:I.PublicLinesHold x.1 (theStack o)∧I.aux (theStack o)
    · simp [hl]
    · simp [hl]
variable (I)
variable {I}
def valueOf (vals:Vector E I.busClaims) (c:I.ColumnId):E :=
  match I.boundaryColumns.finIdxOf? c with
  | some i => vals[i]
  | none => 0
def coordValue (vals:Vector E I.busClaims) {κ:ℕ}:Coord I.toShape κ→Vector E κ→E
  | .const c,_ => ofK c
  | .known col,z => eval₂Mle col.values (algebraMap K E) z
  | .committed c _,_ => valueOf vals c
def Source.publicValue (α:Fin 4→E) (β:E) (vals:Vector E I.busClaims) :
    (src:Source I)→Vector E src.κ→E
  | .boundary b,z =>
    let w:=fingerprintWeights α
    β - ∑ i:Fin 16,w[i.val] * coordValue vals b.coords[i] z
  | .flush j f,z => (Source.flush j f).padTerm α β z
  | .count j c,z => (Source.count j c).padTerm α β z
noncomputable def oneRow (j:Fin I.ntab):I.RowPoly j :=
  ⟨1,by rw [MvPolynomial.totalDegree_one]; omega⟩
def flushForm (j:Fin I.ntab) (f:Fin (I.flushes j).length) (w:E) (α:Fin 4→E) (β:E) :
    I.Form j :=
  let tw:=fingerprintWeights α
  (w * β,oneRow j) :: (List.finRange 16).map fun i ↦ (-(w * tw[i.val]),
    ⟨(flushPolys j f)[i],by
      simpa [flushPolys,Vector.get_eq_getElem] using
        I.flushes_degree j _ (List.getElem_mem f.isLt) i⟩)
def countForm (hd:1≤I.d) (j:Fin I.ntab) (c:Fin (I.width j)) (w:E):I.Form j :=
  [(w,⟨MvPolynomial.X c,by
    rw [MvPolynomial.totalDegree_X]
    exact hd⟩)]
def Source.form (hd:1≤I.d) (w:E) (α:Fin 4→E) (β:E) (j:Fin I.ntab) :
    Source I→I.Form j
  | .boundary _ => []
  | .flush j' f => if h:j'=j then h ▸ flushForm j' f w α β else []
  | .count j' c => if h:j'=j then h ▸ countForm hd j' c w else []
abbrev weight (h:Conditions I) (k:Fin 3) (b:Fin (blocks I k).n) (ζ:Vector E I.μBus) :
    E :=
  (blocks I k).selectorWeight (h.fits k) b ζ
abbrev lowAt (h:Conditions I) (k:Fin 3) (b:Fin (blocks I k).n) (ζ:Vector E I.μBus) :
    Vector E (src I k b).κ :=
  (blocks I k).lowPoint (h.fits k) b ζ
def forms (h:Conditions I) (k:Fin 3) (α:Fin 4→E) (β:E) (ζ:Vector E I.μBus)
    (j:I.SumcheckTables):I.Form j.1 :=
  (List.finRange (blocks I k).n).flatMap fun b ↦
    (src I k b).form h.one_le_d (weight h k b ζ) α β j.1
def total (h:Conditions I) (k:Fin 3) (α:Fin 4→E) (β:E) (ζ:Vector E I.μBus) (v:E)
    (vals:Vector E I.busClaims):E :=
  v - ((∑ b,weight h k b ζ * (src I k b).publicValue α β vals (lowAt h k b ζ)) +
    (1 + ∑ b,weight h k b ζ))
def point (h:Conditions I) (ζ:Vector E I.μBus):Vector E I.τmax :=
  Gkr.lowPoint ζ ⟨I.τmax,Nat.lt_succ_of_le h.τmax_le⟩
def columnPoint (h:Conditions I) (ζ:Vector E I.μBus) (i:Fin I.busClaims) :
    Vector E (I.κ I.boundaryColumns[i]) :=
  Gkr.lowPoint ζ ⟨_,Nat.lt_succ_of_le (h.κ_le_of_boundaryColumn (List.getElem_mem i.isLt))⟩
def busOut (h:Conditions I) (ℓ:Gkr.LayerStmt (Data I) E 3 I.μBus)
    (vals:Vector E I.busClaims):BusOut I where
  point:=point h ℓ.2.1
  forms k j:=forms h k ℓ.1.2.1 ℓ.1.2.2 ℓ.2.1 j
  totals k:=total h k ℓ.1.2.1 ℓ.1.2.2 ℓ.2.1 (ℓ.2.2 k) vals
  columns:=Vector.ofFn fun i ↦ ⟨I.boundaryColumns[i],columnPoint h ℓ.2.1 i,vals[i]⟩
variable (I)
def rootsHonest (p:(Data I × ∀ i,TheOracle I i) × Unit):E × E :=
  (∏ x:Fin (2 ^ I.μBus),(leaves I p.1.1 p.1.2 0)[x],
    ∏ x:Fin (2 ^ I.μBus),(leaves I p.1.1 p.1.2 2)[x])
end Bus
open Bus in
theorem leaf_decomposition {I:M3Instance} (h:Conditions I) (k:Fin 3) (α:Fin 4→E)
    (β:E) (q:Column I.μ) (ζ:Vector E I.μBus) :
    evalMle (sideLeaves I k α β q) ζ =
      (∑ b,(blocks I k).selectorWeight (h.fits k) b ζ *
        (src I k b).leafEval α β q ((blocks I k).lowPoint (h.fits k) b ζ)) +
      (1 + ∑ b,(blocks I k).selectorWeight (h.fits k) b ζ):=by
  rw [sideLeaves,Blocks.stack_eval_ambient_one _ _ (h.fits k)]
  refine congrArg (· + _) (Finset.sum_congr rfl fun b _ ↦ ?_)
  exact congrArg _ (Source.evalMle_leaf α β q (src I k b) _)
namespace Bus
variable {I:M3Instance}
private theorem lowAt_eq (h:Conditions I) (k:Fin 3) (b:Fin (blocks I k).n)
    (ζ:Vector E I.μBus) :
    lowAt h k b ζ=Gkr.lowPoint ζ
      ⟨(src I k b).κ,Nat.lt_succ_of_le ((blocks I k).size_le (h.fits k) b)⟩:=by
  apply Vector.ext
  intro i hi
  simp only [lowAt,Blocks.lowPoint,lowVec,Gkr.lowPoint,Vector.getElem_cast,
    Vector.getElem_ofFn]
  erw [Vector.getElem_ofFn]
theorem lowPoint_point (h:Conditions I) (ζ:Vector E I.μBus) (j:I.SumcheckTables) :
    I.lowPoint (point h ζ) j =
      Gkr.lowPoint ζ ⟨I.τ j.1,Nat.lt_succ_of_le ((I.τ_le_τmax j).trans h.τmax_le)⟩:=by
  apply Vector.ext
  intro i hi
  simp only [M3Instance.lowPoint,point,Gkr.lowPoint,Vector.getElem_cast,Vector.getElem_take,
    Vector.getElem_ofFn]
private theorem eval_column_congr (q:Column I.μ) {c c':I.ColumnId} (e:c=c')
    (z:Vector E (I.κ c)) :
    eval₂Mle (I.column q c).values (algebraMap K E) z =
      eval₂Mle (I.column q c').values (algebraMap K E) (Vector.cast (congrArg I.κ e) z):=by
  subst e
  rfl
private theorem coordValue_eq (h:Conditions I) (q:Column I.μ) (ζ:Vector E I.μBus)
    (vals:Vector E I.busClaims)
    (hvals : ∀ i:Fin I.busClaims,vals[i] =
      eval₂Mle (I.column q I.boundaryColumns[i]).values (algebraMap K E) (columnPoint h ζ i))
    {κ:ℕ} (hκ:κ < I.μBus + 1) (co:Coord I.toShape κ)
    (hco : ∀ c,co.committed? = some c→c∈I.boundaryColumns) :
    coordValue vals co (Gkr.lowPoint ζ ⟨κ,hκ⟩)=coordEval q co (Gkr.lowPoint ζ ⟨κ,hκ⟩):=by
  cases co with
  | const c => rfl
  | known col => rfl
  | committed c hc =>
    have hmem:=hco c rfl
    obtain ⟨i,hi⟩ : ∃ i,I.boundaryColumns.finIdxOf? c=some i:=by
      cases hf:I.boundaryColumns.finIdxOf? c with
      | none => exact absurd hmem (List.finIdxOf?_eq_none_iff.mp hf)
      | some i => exact ⟨i,rfl⟩
    have hci:I.boundaryColumns[i]=c:=(List.finIdxOf?_eq_some_iff.mp hi).1
    simp only [coordValue,valueOf,hi,coordEval]
    rw [hvals i,columnPoint,eval_column_congr q hci]
    congr 1
    apply Vector.ext
    intro n hn
    simp only [Vector.getElem_cast,Gkr.lowPoint]
    simp only [Vector.getElem_ofFn]
private theorem mem_boundary_of_mem {k:Fin 3} {b:BoundaryBlock I.toShape}
    (hs:Source.boundary b∈sources I k) :
    b∈I.boundary∧(b.side = .push∨b.side = .pull):=by
  fin_cases k <;>
    simp only [sources,Nat.succ_eq_add_one,Nat.reduceAdd,sideSources,Fin.getElem_fin,countSources,
      Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq,Source.boundary.injEq,
      exists_eq_right,List.mem_flatMap,List.mem_finRange,true_and,reduceCtorEq,and_false,exists_false,
      or_false] at hs ⊢ <;> tauto
private theorem mem_boundaryColumns_of_mem {k:Fin 3} {b:BoundaryBlock I.toShape}
    (hs:Source.boundary b∈sources I k) (i:Fin 16) (c:I.ColumnId)
    (hc:(b.coords[i]).committed? = some c):c∈I.boundaryColumns:=by
  obtain ⟨hb,hside⟩:=mem_boundary_of_mem hs
  simp only [M3Instance.boundaryColumns,List.mem_eraseDups,List.mem_flatMap,List.mem_cons,
    List.not_mem_nil,or_false,List.mem_filter,decide_eq_true_eq,List.mem_filterMap]
  exact ⟨b.side,by tauto,b,⟨hb,rfl⟩,b.coords[i],
    Vector.mem_toList_iff.mpr (Vector.getElem_mem _),hc⟩
private theorem mem_counts_of_mem {k:Fin 3} {j:Fin I.ntab} {c:Fin (I.width j)}
    (hs:Source.count j c∈sources I k):c∈I.counts j:=by
  fin_cases k <;>
    simp only [sources,Nat.succ_eq_add_one,Nat.reduceAdd,sideSources,Fin.getElem_fin,countSources,
      Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq,reduceCtorEq,and_false,
      exists_false,List.mem_flatMap,List.mem_finRange,true_and,or_self,Source.count.injEq] at hs
  obtain ⟨j',c',hc',rfl,he⟩:=hs
  cases he
  exact hc'
private theorem sum_map_flatMap {M α β:Type} [AddCommMonoid M] (l:List α) (f:α→List β)
    (g:β→M):((l.flatMap f).map g).sum=(l.map fun a ↦ ((f a).map g).sum).sum:=by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
private theorem eval_flatMap {j:Fin I.ntab} {n:ℕ} (g:Fin n→I.Form j) (q:Column I.μ)
    (z:Vector E (I.τ j)) :
    M3Instance.Form.eval I ((List.finRange n).flatMap g) q z =
      ∑ b,M3Instance.Form.eval I (g b) q z:=by
  rw [M3Instance.Form.eval,sum_map_flatMap,Fin.sum_univ_def]
  rfl
private theorem eval_flushForm (q:Column I.μ) (j:Fin I.ntab) (f:Fin (I.flushes j).length)
    (w:E) (α:Fin 4→E) (β:E) (z:Vector E (I.τ j)) :
    M3Instance.Form.eval I (flushForm j f w α β) q z=w * (β - ∑ i:Fin 16,
      (fingerprintWeights α)[i.val] * evalMle (I.virtualTable q j (flushPolys j f)[i]) z):=by
  have hone:evalMle (I.virtualTable q j 1) z=1:=by
    have h1:I.virtualTable q j 1=Vector.replicate _ 1:=Vector.ext fun x hx ↦ by
      simp only [M3Instance.virtualTable,Vector.getElem_ofFn,Vector.getElem_replicate]
      rw [map_one]
      exact _root_.map_one (algebraMap K E)
    rw [h1,evalMle_replicate]
  simp only [M3Instance.Form.eval,flushForm,List.map_cons,List.sum_cons,List.map_map,
    Function.comp_def,oneRow,hone]
  rw [← Fin.sum_univ_def,mul_one,mul_sub,Finset.mul_sum,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  exact congrArg (w * β + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
private theorem eval_countForm (hd:1≤I.d) (q:Column I.μ) (j:Fin I.ntab)
    (c:Fin (I.width j)) (w:E) (z:Vector E (I.τ j)) :
    M3Instance.Form.eval I (countForm hd j c w) q z =
      w * eval₂Mle (I.column q ⟨j,c⟩).values (algebraMap K E) z:=by
  simp only [M3Instance.Form.eval,countForm,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero]
  congr 1
  refine congrArg (evalMle · z) (Vector.ext fun x hx ↦ ?_)
  have hX:MvPolynomial.eval (I.row q j ⟨x,hx⟩) (MvPolynomial.X c:MvPolynomial (Fin (I.width j)) K) =
      I.row q j ⟨x,hx⟩ c:=MvPolynomial.eval_X _
  rw [M3Instance.virtualTable,Vector.getElem_ofFn,hX,CMlPolynomialEval.map,Vector.getElem_map]
  show ofK ((I.column q ⟨j,c⟩).values.get ⟨x,hx⟩)=ofK ((I.column q ⟨j,c⟩).values[x])
  rw [Vector.get_eq_getElem]
private theorem source_split (h:Conditions I) (k:Fin 3) (α:Fin 4→E) (β:E)
    (q:Column I.μ) (ζ:Vector E I.μBus) (vals:Vector E I.busClaims)
    (hvals : ∀ i:Fin I.busClaims,vals[i] =
      eval₂Mle (I.column q I.boundaryColumns[i]).values (algebraMap K E) (columnPoint h ζ i))
    (src:Source I) (hs:src∈sources I k) (hκ:src.κ < I.μBus + 1) (w:E) :
    w * src.leafEval α β q (Gkr.lowPoint ζ ⟨src.κ,hκ⟩) =
      w * src.publicValue α β vals (Gkr.lowPoint ζ ⟨src.κ,hκ⟩) +
        ∑ j:I.SumcheckTables,M3Instance.Form.eval I (src.form h.one_le_d w α β j.1) q
          (I.lowPoint (point h ζ) j):=by
  cases src with
  | boundary b =>
    simp only [Source.form,M3Instance.Form.eval,List.map_nil,List.sum_nil,
      Finset.sum_const_zero,add_zero,Source.leafEval,Source.publicValue]
    exact congrArg (fun t ↦ w * (β - t)) (Finset.sum_congr rfl fun i _ ↦
      congrArg ((fingerprintWeights α)[i.val]'i.isLt * ·)
        (coordValue_eq h q ζ vals hvals hκ _ (mem_boundaryColumns_of_mem hs i)).symm)
  | flush j f =>
    have hst:I.SumcheckTable j :=
      Or.inr (Or.inl (List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) f.isLt)))
    rw [Finset.sum_eq_single ⟨j,hst⟩]
    · rw [show (Source.flush j f).form h.one_le_d w α β j=flushForm j f w α β from
        dite_eq_left rfl,
        lowPoint_point,eval_flushForm]
      exact (mul_add _ _ _).trans (add_comm _ _)
    · intro j' _ hj'
      have hne:j≠j'.1:=fun he ↦ hj' (Subtype.ext he.symm)
      simp [Source.form,hne,M3Instance.Form.eval]
    · simp
  | count j c =>
    have hst:I.SumcheckTable j :=
      Or.inr (Or.inr (List.ne_nil_of_mem (mem_counts_of_mem hs)))
    rw [Finset.sum_eq_single ⟨j,hst⟩]
    · rw [show (Source.count j c).form h.one_le_d w α β j=countForm h.one_le_d j c w from
        dite_eq_left rfl,lowPoint_point,eval_countForm]
      exact (mul_add _ _ _).trans (add_comm _ _)
    · intro j' _ hj'
      have hne:j≠j'.1:=fun he ↦ hj' (Subtype.ext he.symm)
      simp [Source.form,hne,M3Instance.Form.eval]
    · simp
private theorem src_mem (k:Fin 3) (b:Fin (blocks I k).n):src I k b∈sources I k :=
  (List.mergeSort_perm _ _).mem_iff.mp (List.getElem_mem _)
theorem sum_forms_eq_total_iff (h:Conditions I) (k:Fin 3) (α:Fin 4→E) (β:E)
    (q:Column I.μ) (ζ:Vector E I.μBus) (v:E) (vals:Vector E I.busClaims)
    (hvals : ∀ i:Fin I.busClaims,vals[i] =
      eval₂Mle (I.column q I.boundaryColumns[i]).values (algebraMap K E) (columnPoint h ζ i)) :
    (∑ j,M3Instance.Form.eval I (forms h k α β ζ j) q (I.lowPoint (point h ζ) j) =
        total h k α β ζ v vals) ↔
      evalMle (sideLeaves I k α β q) ζ=v:=by
  have hsplit : ∑ b,weight h k b ζ * (src I k b).leafEval α β q (lowAt h k b ζ) =
      ∑ b,weight h k b ζ * (src I k b).publicValue α β vals (lowAt h k b ζ) +
        ∑ j,M3Instance.Form.eval I (forms h k α β ζ j) q (I.lowPoint (point h ζ) j):=by
    simp only [forms,eval_flatMap]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [lowAt_eq]
    exact source_split h k α β q ζ vals hvals (src I k b) (src_mem k b) _ _
  rw [leaf_decomposition h k α β q ζ,total,eq_sub_iff_add_eq]
  change _ ↔ ∑ b,weight h k b ζ * (src I k b).leafEval α β q (lowAt h k b ζ) +
    (1 + ∑ b,weight h k b ζ)=v
  rw [hsplit]
  constructor <;> intro H <;> rw [← H] <;> ring
variable (I)
def afterChallenge:Set ((Data I × ∀ i,TheOracle I i) × Unit) :=
  {p | (∏ x:Fin (2 ^ I.μBus),(leaves I p.1.1 p.1.2 0)[x]) =
      ∏ x:Fin (2 ^ I.μBus),(leaves I p.1.1 p.1.2 1)[x] ∧
    (∏ x:Fin (2 ^ I.μBus),(leaves I p.1.1 p.1.2 2)[x])≠0 ∧
    I.ConstraintsVanish (theStack p.1.2) ∧
    I.PublicLinesHold p.1.1.1 (theStack p.1.2)∧I.aux (theStack p.1.2)}
variable {I}
end Bus
end
end LeanVM.Protocol
end

-- LvmM3Fid.lean
section
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/BusSecurity.lean` (formal rev 40f877dc) as `LvmBusSecurity` for lvm (WP-2).
/-
  LeanVM.Protocol.BusSecurity
  Round-by-round knowledge soundness of the bus phase at the slot's error: the fingerprint
  challenges at `4·2^{μ_bus}/|E|`, the grand-product argument at its own errors, the roots and
  the boundary values at none.
-/
/-! lvm (WP-2): cut, as ArkLib's typed front: `challengeSecurity`, `rootsSecurity`,
`valuesSecurity`, `busSecurity` (`Typed.Security` halves). Kept, and made public where the source
had them private: what they are built from, the challenge count `card_afterChallenge_le` (with
`challenge_error_eq`, its fraction `4·2^{μ_bus}/|E|`), and the reflections `roots_reflect`,
`values_reflect` of the two checked messages. The bus phase's doom (`LvmFrontBusPhase`) uses these
directly. -/
/-!
# Knowledge soundness of the bus phase
`busSecurity I h` is the security half of `busPhase I h` at the slot's errors `busErrors I`, from
`Seam.commit` to `Seam.bus`. The stack is the oracle and every witness is trivial, so it is
round-by-round soundness: a stack outside `M3Holds` reaches `Seam.bus` only through a bad
challenge. It is composed from the four steps' halves, at the same intermediate relations as
`busComplete`, so every challenge keeps the error the slot assigns it:
* **The challenges `(α, β)`** (`challengeSecurity`), at `4·2^{μ_bus}/|E|` (Theorem 5.1 and
  Proposition `prop:pad`, `doc/leanvm/body/08-end-to-end-protocol.tex` at leanVM `3a37fb6e1`).
  The state after them is `afterChallenge`: the push and pull products agree at `(α, β)`, the
  count product is nonzero, every constraint vanishes, and the public lines and the Keccak
  predicate hold. It asks the products to agree, not the multisets, since a collision of the
  products could be charged to no later challenge. A stack outside `M3Holds` whose executed count
  cells are nonzero and that meets the clauses no challenge touches is unbalanced: its executed
  rows' two multisets differ. Each side's product is then its executed tuples' product times its
  padding leaves, the fingerprints of nonzero tuples whatever the padding rows hold, so the two
  sides of at most `2^{μ_bus}` leaves collide at no more than `4·2^{μ_bus}·|E|⁴` of the `|E|⁵`
  challenges (`card_paddedSideProduct_collision_le`). A zero executed count cell makes the count
  product zero at every challenge (`countsNonzero_of_prod`).
* **The roots** (`rootsSecurity`), at no error: a root that passes the check `R_c ≠ 0` and is
  the product of its leaves makes the count product nonzero, and one root for push and pull makes
  their products agree. This is where the check is load-bearing: a zero count is otherwise
  balanced on the bus (§6.2, `06-bus-interactions.tex:78`; the deployed verifier's check is
  `crates/verifier/src/bus.rs:117-119`).
* **The grand-product argument** (`gkrSecurity`), at `Typed.gkrErrors` from the unit `1/|E|`. Its riders
  carry the constraints and the public lines with the Keccak predicate, so its state function
  carries the zerocheck: a constraint that does not vanish on the cube has a nonzero extension
  restricted to the coordinates of `ζ` drawn so far, which a coordinate makes zero at one value at
  most, inside the argument's own bound.
* **The boundary values** (`valuesSecurity`), at no error: the claims of `Seam.bus` force the
  values sent to be the boundary columns' extensions, and then the forms sum to the totals
  exactly when the leaf claims hold (`sum_forms_eq_total_iff`); the zerocheck clause gives the
  riders' vanishing.
Every part takes no real number and no `Fintype` instance as an argument, and the compositions
are inlined, so the security computes, its extractor included. The count of bad challenges is a
number the compiled security holds, so `|E|` is written `2^192` there (`card_E`): `Nat.card E` does
not compute.
Written from the specification and the protocol's relations; nothing is transcribed.
-/
namespace LeanVM.Protocol
open LeanVM.Parameters CompPoly CMlPolynomialEval
open scoped NNReal
section
namespace Bus
variable {I:M3Instance}
theorem natCard_E:Nat.card E=2 ^ 192:=by
  rw [Nat.card_eq_fintype_card,card_E]
theorem card_afterChallenge_le (h:Conditions I) (s:I.Stmt) (o : ∀ i,TheOracle I i)
    (hs : ¬ M3Holds I s (theStack o)) :
    Nat.card {ab:(Fin 4→E) × E // (((s,ab),o),())∈afterChallenge I} ≤
      4 * 2 ^ I.μBus * (2 ^ 192) ^ 4:=by
  rw [← natCard_E]
  by_cases hrest:I.CountsNonzero (theStack o)∧I.ConstraintsVanish (theStack o) ∧
      I.PublicLinesHold s (theStack o)∧I.aux (theStack o)
  · have hb : ¬ I.Balanced (theStack o):=fun hb ↦
      hs ⟨hrest.2.1,hb,hrest.1,hrest.2.2.1,hrest.2.2.2⟩
    have hne:(I.tuples (theStack o) .push:Multiset (Vector K 16)) ≠
        (I.tuples (theStack o) .pull:Multiset (Vector K 16)) :=
      fun he ↦ hb (Multiset.coe_eq_coe.mp he)
    have hP:(sidePadTuples I (theStack o) .push:Multiset (Vector K 16)).card +
        (I.tuples (theStack o) .push:Multiset (Vector K 16)).card≤2 ^ I.μBus:=by
      rw [Multiset.coe_card,Multiset.coe_card,length_side (k:=0) rfl,← blocks_total]
      exact push_fits I
    have hQ:(sidePadTuples I (theStack o) .pull:Multiset (Vector K 16)).card +
        (I.tuples (theStack o) .pull:Multiset (Vector K 16)).card≤2 ^ I.μBus:=by
      rw [Multiset.coe_card,Multiset.coe_card,length_side (k:=1) rfl]
      exact h.pull_fits
    refine (Finite.card_le_of_embedding (Subtype.impEmbedding _ _ fun ab hab ↦ ?_)).trans
      (card_paddedSideProduct_collision_le hne (fun u hu ↦ padTuple_ne_zero h hu)
        (fun u hu ↦ padTuple_ne_zero h hu) hP hQ)
    have hprod:=hab.1
    change ∏ x:Fin (2 ^ I.μBus),(pushLeaves I ab.1 ab.2 (theStack o))[x]'x.isLt =
      ∏ x:Fin (2 ^ I.μBus),(pullLeaves I ab.1 ab.2 (theStack o))[x]'x.isLt at hprod
    rw [prod_pushLeaves,prod_pullLeaves h] at hprod
    exact hprod
  · have:IsEmpty {ab:(Fin 4→E) × E // (((s,ab),o),())∈afterChallenge I} :=
      ⟨fun ab ↦ hrest ⟨countsNonzero_of_prod h _ _ _ ab.2.2.1,ab.2.2.2⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
theorem challenge_error_eq :
    ((4 * 2 ^ I.μBus * (2 ^ 192) ^ 4:ℕ):ℝ≥0) / (Nat.card ((Fin 4→E) × E):ℝ≥0) =
      overE (4 * 2 ^ I.μBus):=by
  rw [← natCard_E]
  have hE:(Nat.card E:ℝ≥0)≠0:=by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_ne_zero
  rw [overE,← Nat.card_eq_fintype_card,Nat.card_prod,Nat.card_fun,Nat.card_fin]
  push_cast
  rw [mul_comm ((Nat.card E:ℝ≥0) ^ 4) (Nat.card E:ℝ≥0),
    mul_div_mul_right _ _ (pow_ne_zero 4 hE)]
theorem roots_reflect (h:Conditions I) (x:Data I) (o : ∀ i,TheOracle I i) (w:Unit)
    (r:E × E) (hc:decide (r.2≠0)=true)
    (hout:(((x,![r.1,r.1,r.2]),o),w)∈Gkr.relIn 3 I.μBus (leaves I) (riders I)) :
    ((x,o),w)∈afterChallenge I:=by
  cases w
  obtain ⟨hz,hroots⟩:=hout
  obtain ⟨hcons,hl,ha⟩:=(ridersZero_iff h x o).mp hz
  have h0:r.1 = ∏ i:Fin (2 ^ I.μBus),(leaves I x o 0)[i]'i.isLt:=hroots 0
  have h1:r.1 = ∏ i:Fin (2 ^ I.μBus),(leaves I x o 1)[i]'i.isLt:=hroots 1
  have h2:r.2 = ∏ i:Fin (2 ^ I.μBus),(leaves I x o 2)[i]'i.isLt:=hroots 2
  have hnz:r.2≠0:=of_decide_eq_true hc
  rw [h2] at hnz
  exact ⟨h0.symm.trans h1,hnz,hcons,hl,ha⟩
theorem values_reflect (h:Conditions I) (ℓ:Gkr.LayerStmt (Data I) E 3 I.μBus)
    (o : ∀ i,TheOracle I i) (w:Unit) (vals:Vector E I.busClaims)
    (_:(fun (_:Gkr.LayerStmt (Data I) E 3 I.μBus) (_:Vector E I.busClaims) ↦ true) ℓ vals
      = true)
    (hout:(((ℓ.1.1,busOut h ℓ vals),o),w)∈Seam.bus I) :
    ((ℓ,o),w)∈Gkr.relOut 3 I.μBus (leaves I) (riders I):=by
  cases w
  obtain ⟨hzero,hforms,hclaims,hl,ha⟩:=hout
  have hvals : ∀ i:Fin I.busClaims,vals[i]=eval₂Mle
      (I.column (theStack o) (I.boundaryColumns[i]'i.isLt)).values (algebraMap K E)
      (columnPoint h ℓ.2.1 i):=fun i ↦
    (hclaims ⟨I.boundaryColumns[i]'i.isLt,columnPoint h ℓ.2.1 i,vals[i]⟩
      (by simp only [busOut,Vector.toList_ofFn,List.mem_ofFn]; exact ⟨i,rfl⟩)).symm
  refine ⟨fun k ↦ (sum_forms_eq_total_iff h k _ _ _ _ _ _ hvals).mp (hforms k),
    (riders_vanish_iff ℓ.1 o ℓ.2.1).mpr ⟨fun j hj C hC ↦ ?_,hl,ha⟩⟩
  have:=hzero ⟨j,Or.inl (List.ne_nil_of_mem hC)⟩ C hC
  rwa [show (busOut h ℓ vals).point=point h ℓ.2.1 from rfl,lowPoint_point] at this
end Bus
end
end LeanVM.Protocol
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToCompPoly/IndividualDegree.lean` (formal rev 40f877dc) as `LvmCpIndividualDegree` for lvm (WP-2).
/-
  LeanVM.Protocol.ToCompPoly.IndividualDegree
  Functions of a point that are polynomials of bounded degree in each coordinate separately, and
  the operations that keep the bounds. Candidate for CompPoly.
-/
/-!
# Degree in each coordinate
`DegreeLEAt f k e`: fixing every coordinate of the point but coordinate `k`, `f` is a polynomial
of degree at most `e` in coordinate `k`. `IndividualDegreeLE f d`: that, at the bound `d`, for every
coordinate. It is what a sumcheck needs of its summand: the round polynomial, a sum of such
restrictions, then has degree at most `d`.
The bound in one coordinate is computed by the usual rules: constants have degree `0` (`const`), a
coordinate has degree `1` in itself (`coord_self`) and `0` in the others (`coord_ne`), so does any
function that ignores the coordinate (`of_set_eq`), the extension of a table has degree `1`
(`evalMle`), the bound adds under products (`mul`, `pow`, `prod`) and takes the larger of two
under sums and differences (`add`, `sub`, `sum`), and a polynomial of total degree `d` applied to
functions of degree at most `1` has degree at most `d` (`mvPolynomial_eval`), also with its
coefficients mapped into the ring (`mvPolynomial_eval₂`; lvm cuts leanVM's `cmvPolynomial_eval₂`
for CompPoly's `CMvPolynomial`, outside lvm's imports: use `mvPolynomial_eval₂` on Mathlib's
`MvPolynomial`). A product of factors in different coordinates, such as an equality polynomial in
some coordinates times a product of others, is bounded coordinate by coordinate; the weight of a
point off the cube, one affine factor per coordinate, has degree `1` in each (`prodWeight`). Over
an arbitrary commutative ring; nothing here transcribes a source.
-/
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval Polynomial
section
variable {R:Type*} [CommRing R] {n:ℕ}
def DegreeLEAt (f:Vector R n→R) (k e:ℕ):Prop :=
  ∀ (z:Vector R n) (hk:k < n),∃ p:R[X],p.natDegree≤e ∧ ∀ x,f (z.set k x hk)=p.eval x
def IndividualDegreeLE (f:Vector R n→R) (d:ℕ):Prop := ∀ k,DegreeLEAt f k d
namespace DegreeLEAt
variable {f g:Vector R n→R} {k d e:ℕ}
theorem mono (hf:DegreeLEAt f k d) (h:d≤e):DegreeLEAt f k e:=fun z hk ↦
  let ⟨p,hp,hev⟩:=hf z hk
  ⟨p,hp.trans h,hev⟩
theorem const (c:R):DegreeLEAt (fun _:Vector R n ↦ c) k 0:=fun _ _ ↦
  ⟨C c,by simp,fun _ ↦ by simp⟩
theorem of_set_eq (h : ∀ (z:Vector R n) (hk:k < n) (x:R),f (z.set k x hk)=f z) :
    DegreeLEAt f k 0:=fun z hk ↦
  ⟨C (f z),by simp,fun x ↦ by rw [h z hk x,eval_C]⟩
theorem coord_self (hk:k < n):DegreeLEAt (fun z:Vector R n ↦ z[k]) k 1:=fun _ _ ↦
  ⟨X,natDegree_X_le,fun x ↦ by simp⟩
theorem coord_ne {i:ℕ} (hi:i < n) (hik:i≠k) :
    DegreeLEAt (fun z:Vector R n ↦ z[i]) k 0 :=
  of_set_eq fun _ hk _ ↦ Vector.getElem_set_ne hk hi hik.symm
theorem add (hf:DegreeLEAt f k d) (hg:DegreeLEAt g k d) :
    DegreeLEAt (fun z ↦ f z + g z) k d:=fun z hk ↦
  let ⟨p,hp,hpe⟩:=hf z hk
  let ⟨q,hq,hqe⟩:=hg z hk
  ⟨p + q,(natDegree_add_le _ _).trans (max_le hp hq),fun x ↦ by simp [hpe,hqe]⟩
theorem sub (hf:DegreeLEAt f k d) (hg:DegreeLEAt g k d) :
    DegreeLEAt (fun z ↦ f z - g z) k d:=fun z hk ↦
  let ⟨p,hp,hpe⟩:=hf z hk
  let ⟨q,hq,hqe⟩:=hg z hk
  ⟨p - q,(natDegree_sub_le _ _).trans (max_le hp hq),fun x ↦ by simp [hpe,hqe]⟩
theorem mul (hf:DegreeLEAt f k d) (hg:DegreeLEAt g k e) :
    DegreeLEAt (fun z ↦ f z * g z) k (d + e):=fun z hk ↦
  let ⟨p,hp,hpe⟩:=hf z hk
  let ⟨q,hq,hqe⟩:=hg z hk
  ⟨p * q,natDegree_mul_le.trans (add_le_add hp hq),fun x ↦ by simp [hpe,hqe]⟩
theorem sum {ι:Type*} (s:Finset ι) {f:ι→Vector R n→R}
    (hf : ∀ i∈s,DegreeLEAt (f i) k d):DegreeLEAt (fun z ↦ ∑ i∈s,f i z) k d:=by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ((const (0:R)).mono (Nat.zero_le d) :
      DegreeLEAt (fun _:Vector R n ↦ (0:R)) k d)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
theorem prod {ι:Type*} (s:Finset ι) {f:ι→Vector R n→R} {d:ι→ℕ}
    (hf : ∀ i∈s,DegreeLEAt (f i) k (d i)) :
    DegreeLEAt (fun z ↦ ∏ i∈s,f i z) k (∑ i∈s,d i):=by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (1:R):DegreeLEAt (fun _:Vector R n ↦ (1:R)) k 0)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha,Finset.sum_insert ha]
    exact mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
theorem pow (hf:DegreeLEAt f k d) (m:ℕ):DegreeLEAt (fun z ↦ f z ^ m) k (m * d):=by
  simpa using prod (Finset.univ:Finset (Fin m)) (f:=fun _ ↦ f) (d:=fun _ ↦ d)
    fun _ _ ↦ hf
theorem evalMle (t:CMlPolynomialEval R n) :
    DegreeLEAt (fun z ↦ CMlPolynomialEval.evalMle t z) k 1:=fun z hk ↦
  ⟨C (CMlPolynomialEval.evalMle t (z.set k 0 hk)) +
      X * C (CMlPolynomialEval.evalMle t (z.set k 1 hk) -
        CMlPolynomialEval.evalMle t (z.set k 0 hk)),
    (natDegree_add_le _ _).trans (max_le (by simp)
      (natDegree_mul_le.trans (by simpa using natDegree_X_le))),
    fun x ↦ by
      show CMlPolynomialEval.evalMle t (z.set k x hk)=_
      rw [evalMle_set t z hk x]
      simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
      ring⟩
theorem mvPolynomial_eval {σ:Type*} (p:MvPolynomial σ R) (hp:p.totalDegree≤d)
    {f:σ→Vector R n→R} (hf : ∀ i,DegreeLEAt (f i) k 1) :
    DegreeLEAt (fun z ↦ MvPolynomial.eval (fun i ↦ f i z) p) k d:=by
  classical
  have key : ∀ m∈p.support,DegreeLEAt
      (fun z ↦ p.coeff m * ∏ i∈m.support,f i z ^ m i) k d:=by
    intro m hm
    have hdeg : ∑ i∈m.support,m i * 1≤d:=by
      simpa [Finsupp.sum] using (MvPolynomial.le_totalDegree hm).trans hp
    exact ((const _).mul (prod m.support fun i _ ↦ (hf i).pow (m i))).mono (by simpa using hdeg)
  simpa [MvPolynomial.eval_eq] using sum p.support key
theorem mvPolynomial_eval₂ {S σ:Type*} [CommRing S] (φ:S →+* R) (p:MvPolynomial σ S)
    (hp:p.totalDegree≤d) {f:σ→Vector R n→R} (hf : ∀ i,DegreeLEAt (f i) k 1) :
    DegreeLEAt (fun z ↦ MvPolynomial.eval₂ φ (fun i ↦ f i z) p) k d:=by
  have hmap:(MvPolynomial.map φ p).totalDegree≤p.totalDegree :=
    Finset.sup_mono (MvPolynomial.support_map_subset φ p)
  intro z hk
  obtain ⟨q,hq,hqe⟩:=mvPolynomial_eval (MvPolynomial.map φ p) (hmap.trans hp) hf z hk
  exact ⟨q,hq,fun x ↦ by
    show MvPolynomial.eval₂ φ _ p=_
    rw [MvPolynomial.eval₂_eq_eval_map,← hqe]⟩
theorem prodWeight (w:Fin n→R × R):DegreeLEAt (LeanVM.Protocol.prodWeight w) k 1:=by
  intro z hk
  have hfac : ∀ a:Fin n,DegreeLEAt (fun z:Vector R n ↦ (1 - z[a]) * (w a).1 + z[a] * (w a).2)
      k (if a.val=k then 1 else 0):=fun a ↦ by
    split_ifs with h
    · subst h
      exact ((((const 1).mono (Nat.zero_le 1)).sub (coord_self a.isLt)).mul (const _)).add
        ((coord_self a.isLt).mul (const _)) |>.mono (by simp)
    · exact (((const 1).sub (coord_ne a.isLt h)).mul (const _)).add
        ((coord_ne a.isLt h).mul (const _)) |>.mono (by simp)
  have hsum : ∑ a:Fin n,(if a.val=k then 1 else 0)=1:=by
    rw [Finset.sum_eq_single ⟨k,hk⟩
      (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hb)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  exact (hsum ▸ prod Finset.univ fun a _ ↦ hfac a) z hk
end DegreeLEAt
end
end LeanVM.Protocol
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/BusPhase.lean` (formal rev 40f877dc) as `LvmFrontBusPhase` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.BusPhase
  The verifier program's bus phase (`verify_bus_balance`) specified on the oracle protocol's
  relations: the fingerprint challenges, the roots, the grand-product walk and the boundary
  values, from the commitment's doom to doom on the bus seam.
-/
/-!
# The bus phase on doom
`verifyBusBalance layout` (`crates/verifier/src/bus.rs:106-213`) is the oracle protocol's `busPhase`
(`LeanVM.Protocol.Bus`) on the wire. This module specifies its parts on the protocol's
relations, in the calculus of verifier programs:
* `alwaysSpec`: a sub-program from a fact that already decides its postcondition (the count root
  `0`, which the later `require` rejects);
* `gkrSpec`: `verify_gkr_grand_products` (`bus.rs:14-51`), from doom on the relation after
  the fingerprint challenges (`Bus.afterChallenge`) to "the count root is `0`, or doom on the
  argument's output relation": the roots' message is the protocol's (`Bus.rootsSecurity`), the
  roots are the layer-`0` statement (`Gkr.relIn_iff_layerRel_zero`), and the walk, each step
  drawing its own combiner, is `gkrLayersSpec`.
-/
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open CompPoly CMlPolynomialEval
open scoped NNReal ENNReal
section
variable {εmax:ℝ≥0∞}
noncomputable def alwaysSpec {α:Type} {p:VerifierProgram α} {Pre:List Ev→Prop}
    {Post:α→List Ev→Prop} {T:ℝ≥0∞} (hpost : ∀ a h,Post a h) (hT:min 1 T≤εmax) :
    Spec p Pre Post εmax (min 1 T) T where
  D _ _:=True
  V _ _:=min 1 T
  le_one _ _:=min_le_left _ _
  start_D _ _:=trivial
  start_V _ _:=le_rfl
  read:=by intros; trivial
  grind:=by intros; trivial
  commit:=by intros; trivial
  sample:=by
    intros
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp),one_mul]
  query:=by intros; exact le_rfl
  moveEnd:=by intro _ _ _ _ _ _ hD; exact absurd trivial hD
  retEnd:=by intro _ _ _ _ _ hD; exact absurd trivial hD
  retDoom:=by intros; exact le_rfl
  post:=by intros; exact hpost _ _
  bound:=by
    intros
    exact le_trans (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (by norm_num))) hT
noncomputable def alwaysSpec0 {α:Type} {p:VerifierProgram α} {Pre:List Ev→Prop}
    {Post:α→List Ev→Prop} (hpost : ∀ a h,Post a h):Spec p Pre Post εmax 0 0 :=
  (alwaysSpec (T:=0) hpost (by simp)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl
theorem sum_fin_succ_fun (n:ℕ) (F:(Fin (n + 1)→E)→ℝ≥0∞) :
    ∑ w,F w = ∑ x:E,∑ v:Fin n→E,F (Fin.cons x v):=by
  rw [← (Fin.consEquiv fun _ ↦ E).sum_comp,Fintype.sum_prod_type]
  rfl
theorem retExp_sampleN_bind_le {β:Type} (g:β→List Ev→ℝ≥0∞) (h₀:List Ev) :
    ∀ (n:ℕ) (k:List E→VerifierProgram β) (B:List E→ℝ≥0∞),
      (∀ xs l,VerifierProgram.retExp g h₀ l (k xs)≤B xs) → ∀ l,
      VerifierProgram.retExp g h₀ l ((VerifierProgram.sampleChallenges n).bind k) ≤
        ((Fintype.card E:ℝ≥0∞) ^ n)⁻¹ * ∑ v:Fin n→E,B (List.ofFn v)
  | 0,k,B,hk,l => by
    simpa [VerifierProgram.sampleChallenges] using hk [] l
  | n + 1,k,B,hk,l => by
    show (Fintype.card E:ℝ≥0∞)⁻¹ * ∑ x:E,VerifierProgram.retExp g h₀ (l ++ [Ev.sample x])
        (((VerifierProgram.sampleChallenges n).bind fun xs ↦ VerifierProgram.ret (x ::
            xs)).bind k)≤_
    have ih : ∀ x:E,VerifierProgram.retExp g h₀ (l ++ [Ev.sample x])
        (((VerifierProgram.sampleChallenges n).bind fun xs ↦ VerifierProgram.ret (x ::
            xs)).bind k) ≤
        ((Fintype.card E:ℝ≥0∞) ^ n)⁻¹ * ∑ v:Fin n→E,B (x :: List.ofFn v):=fun x ↦ by
      rw [VerifierProgram.bind_assoc]
      exact retExp_sampleN_bind_le g h₀ n (fun xs ↦ k (x :: xs)) (fun xs ↦ B (x :: xs))
        (fun xs l ↦ hk _ l) _
    calc (Fintype.card E:ℝ≥0∞)⁻¹ * ∑ x:E,VerifierProgram.retExp g h₀ (l ++ [Ev.sample x])
          (((VerifierProgram.sampleChallenges n).bind fun xs ↦ VerifierProgram.ret (x ::
              xs)).bind k)
        ≤ (Fintype.card E:ℝ≥0∞)⁻¹ * ∑ x:E,
          ((Fintype.card E:ℝ≥0∞) ^ n)⁻¹ * ∑ v:Fin n→E,B (x :: List.ofFn v):=by
          gcongr with x
          exact ih x
      _=((Fintype.card E:ℝ≥0∞) ^ (n + 1))⁻¹ * ∑ v:Fin (n + 1)→E,B (List.ofFn v):=by
          rw [sum_fin_succ_fun,← Finset.mul_sum,← mul_assoc,pow_succ,ENNReal.mul_inv
            (by simp) (by simp),mul_comm ((Fintype.card E:ℝ≥0∞)⁻¹)]
          congr 2
          funext x
          congr 1
          funext v
          rw [List.ofFn_succ]
          rfl
inductive SampleOnly {α:Type}:VerifierProgram α→Prop
  | ret (a:α):SampleOnly (.ret a)
  | fail:SampleOnly .fail
  | sample {k:E→VerifierProgram α}:(∀ c,SampleOnly (k c))→SampleOnly (.sample k)
theorem SampleOnly.after {α:Type} {p:VerifierProgram α} (hp:SampleOnly p) :
    ∀ {l:List Ev} {q:VerifierProgram α},p.after l=some q→SampleOnly q:=by
  induction hp with
  | ret a =>
    intro l q h
    cases l with
    | nil => simp [VerifierProgram.after] at h; subst h; exact .ret a
    | cons e l => cases e <;> simp [VerifierProgram.after] at h
  | fail =>
    intro l q h
    cases l with
    | nil => simp [VerifierProgram.after] at h; subst h; exact .fail
    | cons e l => cases e <;> simp [VerifierProgram.after] at h
  | sample _ ih =>
    intro l q h
    cases l with
    | nil => simp [VerifierProgram.after] at h; subst h; exact .sample ‹_›
    | cons e l =>
      cases e <;> simp [VerifierProgram.after] at h
      exact ih _ h
theorem SampleOnly.not_isMove {α:Type} {q:VerifierProgram α} (hq:SampleOnly q) : ¬
    q.IsMove:=by
  cases hq <;> simp [VerifierProgram.IsMove]
def abProg:VerifierProgram (List E × E) :=
  (VerifierProgram.sampleChallenges 4).bind fun as ↦ VerifierProgram.sampleChallenge.bind fun b ↦
      VerifierProgram.ret (as,b)
def toAlpha (as:List E):Fin 4→E:=fun i ↦ as.getD i 0
theorem sampleOnly_abProg:SampleOnly abProg :=
  .sample fun _ ↦ .sample fun _ ↦ .sample fun _ ↦ .sample fun _ ↦ .sample fun _ ↦ .ret _
theorem toAlpha_ofFn (v:Fin 4→E):toAlpha (List.ofFn v)=v:=by
  funext i
  fin_cases i <;> rfl
open Classical in
theorem card_exists_le_of {α β:Type} [Fintype α] {C:Set β} (hfin:C.Finite) {L₀:ℕ}
    (hcard:C.ncard≤L₀) (P:β→α→Prop) {e:ℝ≥0∞}
    (h : ∀ q∈C,(Fintype.card α:ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun c ↦ P q c).card:ℝ≥0∞)≤e) :
    (Fintype.card α:ℝ≥0∞)⁻¹ *
        ((Finset.univ.filter fun c ↦ ∃ q∈C,P q c).card:ℝ≥0∞)≤L₀ * e:=by
  let s:=hfin.toFinset
  have hsub:(Finset.univ.filter fun c ↦ ∃ q∈C,P q c) ⊆
      s.biUnion fun q ↦ Finset.univ.filter fun c ↦ P q c:=by
    intro c hc
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hc
    obtain ⟨q,hq,hp⟩:=hc
    exact Finset.mem_biUnion.mpr ⟨q,hfin.mem_toFinset.mpr hq,by simpa using hp⟩
  calc (Fintype.card α:ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun c ↦ ∃ q∈C,P q c).card:ℝ≥0∞)
      ≤ (Fintype.card α:ℝ≥0∞)⁻¹ *
          ∑ q∈s,((Finset.univ.filter fun c ↦ P q c).card:ℝ≥0∞):=by
        gcongr
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ q∈s,(Fintype.card α:ℝ≥0∞)⁻¹ *
          ((Finset.univ.filter fun c ↦ P q c).card:ℝ≥0∞):=Finset.mul_sum _ _ _
    _ ≤ ∑ _q∈s,e:=Finset.sum_le_sum fun q hq ↦ h q (hfin.mem_toFinset.mp hq)
    _=s.card * e:=by rw [Finset.sum_const,nsmul_eq_mul]
    _≤L₀ * e:=by
        gcongr
        rw [← Set.ncard_eq_toFinset_card C hfin]
        exact_mod_cast hcard
section Challenges
variable (I:M3Instance) (cands:Word→Set (∀ i,TheOracle I i)) (input:I.Stmt)
noncomputable def abError (L₀:ℕ):ℝ≥0∞ := L₀ * (overE (4 * 2 ^ I.μBus):ℝ≥0∞)
open Classical in
theorem ab_card_le (hI:Bus.Conditions I) (o : ∀ i,TheOracle I i)
    (ho:((input,o),())∉Seam.commit I) :
    (Fintype.card ((Fin 4→E) × E):ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun ab ↦
      (((input,ab),o),())∈Bus.afterChallenge I).card:ℝ≥0∞) ≤
        (overE (4 * 2 ^ I.μBus):ℝ≥0∞):=by
  have hc:=Bus.card_afterChallenge_le hI input o ho
  rw [natCard_subtype_eq_card_filter] at hc
  have hT:(Nat.card ((Fin 4→E) × E):ℝ≥0)≠0:=by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_ne_zero
  rw [← Bus.challenge_error_eq,ENNReal.coe_div hT,ENNReal.coe_natCast,ENNReal.coe_natCast,
    Nat.card_eq_fintype_card,div_eq_mul_inv,mul_comm]
  gcongr
variable {εmax:ℝ≥0∞}
open Classical in
noncomputable def abSpec (hI:Bus.Conditions I) {L₀:ℕ} (hfin : ∀ W,(cands W).Finite)
    (hcard : ∀ W,(cands W).ncard≤L₀) (hlt:abError I L₀ < 1) {T:ℝ≥0∞} :
    Spec abProg (HDoom cands (Seam.commit I) input)
      (fun ab h ↦ HDoom cands (Bus.afterChallenge I) (input,(toAlpha ab.1,ab.2)) h) εmax
      (abError I L₀ + T) T :=
  Spec.ofNoMove (fun _ ha ↦ (sampleOnly_abProg.after ha).not_isMove) hlt fun h₀ hp ↦ by
    obtain ⟨W,hW,hR⟩:=hp
    let bad:(Fin 4→E) × E→Prop:=fun ab ↦
      ∃ o∈cands W,(((input,ab),o),())∈Bus.afterChallenge I
    unfold VerifierProgram.escRet abProg
    refine le_trans (retExp_sampleN_bind_le _ h₀ 4 _
      (fun as ↦ (Fintype.card E:ℝ≥0∞)⁻¹ * ∑ b:E,if bad (toAlpha as,b) then 1 else 0)
      (fun as l ↦ ?_) []) ?_
    · show (Fintype.card E:ℝ≥0∞)⁻¹ * ∑ b:E,(if HDoom cands (Bus.afterChallenge I)
          (input,(toAlpha as,b)) (h₀ ++ (l ++ [Ev.sample b])) then 0 else 1)≤_
      gcongr with b
      by_cases h1:HDoom cands (Bus.afterChallenge I) (input,(toAlpha as,b))
          (h₀ ++ (l ++ [Ev.sample b]))
      · simp [h1]
      · have h2:bad (toAlpha as,b):=by
          by_contra h2
          exact h1 ⟨W,firstWord_append hW _,fun o ho hin ↦ h2 ⟨o,ho,hin⟩⟩
        simp [h1,h2]
    · simp only [toAlpha_ofFn]
      have hcardT:(Fintype.card ((Fin 4→E) × E):ℝ≥0∞) =
          (Fintype.card E:ℝ≥0∞) ^ 4 * Fintype.card E:=by
        rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
        push_cast
        ring
      calc ((Fintype.card E:ℝ≥0∞) ^ 4)⁻¹ * ∑ v:Fin 4→E,(Fintype.card E:ℝ≥0∞)⁻¹ *
            ∑ b:E,(if bad (v,b) then 1 else 0)
          = (Fintype.card ((Fin 4→E) × E):ℝ≥0∞)⁻¹ *
              ((Finset.univ.filter fun ab ↦ bad ab).card:ℝ≥0∞):=by
            rw [← Finset.mul_sum,← mul_assoc,← ENNReal.mul_inv (by simp) (by simp),← hcardT,
              ← Fintype.sum_prod_type',Finset.sum_boole]
        _≤L₀ * (overE (4 * 2 ^ I.μBus):ℝ≥0∞) :=
            card_exists_le_of (hfin W) (hcard W)
              (fun o ab ↦ (((input,ab),o),())∈Bus.afterChallenge I)
              fun o ho ↦ ab_card_le I input hI o (hR o ho)
end Challenges
section Gkr
variable (I:M3Instance) (cands:Word→Set (∀ i,TheOracle I i))
  (data:Bus.Data I)
theorem roots_keep (hI:Bus.Conditions I) {C:Set (∀ i,TheOracle I i)}
    (hpre:RelDoom C (Bus.afterChallenge I) data) (shared count:E) (hc:count≠0) :
    RelDoom C (Gkr.relIn 3 I.μBus (Bus.leaves I) (Bus.riders I)) (data,![shared,shared,count]) :=
  say_keep (fun o hout ↦ Bus.roots_reflect hI data o () (shared,count) (by simpa using hc) hout)
    hpre
theorem rootStmt_eq (shared count:E) :
    Gkr.rootStmt 3 (data,![shared,shared,count]) =
      layerStmtOf data 0 ⟨[shared,shared,count],[]⟩:=by
  refine Prod.ext rfl (Prod.ext (Vector.ext fun i hi ↦ absurd hi (by (clear * - i hi; omega))) ?_)
  funext t
  fin_cases t <;> rfl
def GkrPost (r:E × List E × List E) (h:List Ev):Prop :=
  r.1=0∨(r.2.1.length=I.μBus∧r.2.2.length=3 ∧
    HDoom cands (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I))
      (layerStmtOf data I.μBus ⟨r.2.2,r.2.1⟩) h)
variable {εmax:ℝ≥0∞}
open Classical in
noncomputable def gkrSpec (hI:Bus.Conditions I) {L₀:ℕ} (hfin : ∀ W,(cands W).Finite)
    (hcard : ∀ W,(cands W).ncard≤L₀) (hμ:I.μBus≠0) (he:roundError L₀ 4≤εmax)
    (hT:interpLead L₀ 2 (lambdaError L₀)≤εmax) (hlam:lambdaError L₀ + 0≤εmax) :
    Spec (verifyGkrGrandProducts I.μBus) (HDoom cands (Bus.afterChallenge I) data)
      (GkrPost I cands data) εmax 0 0 :=
  (Spec.readE (Post:=fun _ h ↦ HDoom cands (Bus.afterChallenge I) data h)
    (fun _ _ hp ↦ hp.append _) zero_le).bind' fun shared ↦
  (Spec.readE (Post:=fun count h ↦ count=0∨HDoom cands
      (Gkr.relIn 3 I.μBus (Bus.leaves I) (Bus.riders I)) (data,![shared,shared,count]) h)
    (fun _ count hp ↦ by
      by_cases hz:count=0
      · exact .inl hz
      · obtain ⟨W,hW,hR⟩:=hp
        exact .inr ⟨W,firstWord_append hW _,roots_keep I data hI hR shared count hz⟩)
    hlam).bind' fun count ↦
  if hz:count=0 then
    ((alwaysSpec0 (Post:=fun _ _ ↦ True) (fun _ _ ↦ trivial)).bind' fun (s:GkrState) ↦
      (Spec.ret (Post:=GkrPost I cands data) (count,s.point,s.values)).mono
        (fun _ _ ↦ .inl hz) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun _ _ ↦ trivial) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else
    ((gkrLayersSpec (Bus.leaves I) (Bus.riders I) cands data hfin hcard he hT I.μBus 0 (by simp)
      ⟨[shared,shared,count],[]⟩).bind' fun s ↦
    (Spec.ret (Post:=GkrPost I cands data) (count,s.point,s.values)).mono
      (fun _ hp ↦ by
        unfold LayersPre at hp
        simp only [↓reduceIte] at hp
        exact .inr hp) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun h₀ hp ↦ by
        obtain ⟨W,hW,hR⟩:=hp.resolve_left hz
        unfold LayersPre
        simp only [hμ,↓reduceIte]
        refine ⟨rfl,rfl,W,hW,fun o ho hin ↦ hR o ho
          ((Gkr.relIn_iff_layerRel_zero 3 I.μBus (Bus.leaves I) (Bus.riders I) _ o).mpr ?_)⟩
        rw [rootStmt_eq I data shared count]
        exact hin) (fun _ _ h ↦ h) le_rfl (by simp [nextError,hμ]) le_rfl
end Gkr
section Phase
def refBusResult (tables:List Verifier.Table) (layout:Verifier.Layout) (alphas:List E) (beta:E)
    (point treeValues memory:List E) (memoryFinal bytecodeFinal:E):BusResult :=
  let frameworkLogRows:=[0,layout.logMemory,layout.logBytecode]
  let pushLayout:=busLayout frameworkLogRows layout.push
  let pullLayout:=busLayout frameworkLogRows layout.pull
  let countLayout:=busLayout [] layout.count
  let weights:=eqKernel alphas
  let memoryLow:=point.take layout.logMemory
  let bytecodeLow:=point.take layout.logBytecode
  let claims:List Verifier.ColumnClaim :=
    (List.zipWith (fun column value ↦ ⟨column,memoryLow,value⟩) [memory0,memory1,memory2]
      memory) ++
    [⟨memoryFinalCounters,memoryLow,memoryFinal⟩,⟨bytecodeFinalCounters,bytecodeLow,
      bytecodeFinal⟩]
  let fp:=fingerprints weights memory memoryLow bytecodeLow
    (multilinearEval (layout.bytecode.map ofK) (bytecodeLow ++ alphas))
  let pcFinal:=Verifier.gpow (2 ^ layout.logBytecode - 1)
  let forms0:List (List Form):=tables.map fun _ ↦ [{},{},{}]
  let (forms1,total0):=accumulateSide tables forms0 0 layout.push pushLayout (fp (Verifier.gpow 0) 1 1)
    weights beta point (treeValues.getD 0 0)
  let (forms2,total1):=accumulateSide tables forms1 1 layout.pull pullLayout
    (fp pcFinal memoryFinal bytecodeFinal) weights beta point (treeValues.getD 1 0)
  let (forms3,total2):=accumulateSide tables forms2 2 layout.count countLayout [] [1] 0 point
    (treeValues.getD 2 0)
  ⟨claims,point,forms3,[total0,total1,total2]⟩
structure BusWit where
  alphas:List E
  beta:E
  point:List E
  values:List E
  memory:List E
  mf:E
  bf:E
def BusWit.result (tables:List Verifier.Table) (layout:Verifier.Layout) (w:BusWit) :
    BusResult :=
  refBusResult tables layout w.alphas w.beta w.point w.values w.memory w.mf w.bf
variable (I:M3Instance) (hI:Bus.Conditions I) (cands:Word→Set (∀ i,TheOracle I i))
  (input:I.Stmt) (tables:List Verifier.Table) (layout:Verifier.Layout)
theorem values_keep {C:Set (∀ i,TheOracle I i)}
    {ℓ:Gkr.LayerStmt (Bus.Data I) E 3 I.μBus}
    (hpre:RelDoom C (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I)) ℓ)
    (vals:Vector E I.busClaims):RelDoom C (Seam.bus I) (ℓ.1.1,Bus.busOut hI ℓ vals) :=
  say_keep (fun o hout ↦ Bus.values_reflect hI ℓ o () vals rfl hout) hpre
def BusWit.layer (w:BusWit):Gkr.LayerStmt (Bus.Data I) E 3 I.μBus :=
  layerStmtOf (input,(toAlpha w.alphas,w.beta)) I.μBus ⟨w.values,w.point⟩
def BusWit.vals (w:BusWit):Vector E I.busClaims:=vecOf I.busClaims (w.memory ++ [w.mf,w.bf])
variable {εmax:ℝ≥0∞}
end Phase
end
end LeanVM.Protocol.EndToEnd.Front
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToArkLib/Sumcheck.lean` (formal rev 40f877dc) as `LvmSumcheck` for lvm (WP-2).
/-
  LeanVM.Protocol.ToArkLib.Sumcheck
  The sumcheck of a virtual polynomial (a formula in the values of tables the verifier does not
  evaluate) over a weighted cube, binding the highest variable first, with the tables' values at
  the final point as its last message: the plain variant (unit weights) and the normalized one
  (the weights of an equality polynomial). Definition, perfect completeness, round-by-round
  knowledge soundness, and the decoding of a round message sent without one coefficient.
  Candidate for ArkLib.
-/
/-! lvm (WP-2): the ArkLib-typed components (`rounds`, `final`, `slot`, `weighted`, `plain`,
`normalized`, `transport`) and their typed completeness and security (`roundsComplete`,
`finalComplete`, `weightedComplete`, `finalSecurity`, `roundsSecurity`, `weightedSecurity`,
`finalSecurityInv`, `roundsSecurityInv`), built on `ToArkLib.Typed.*` outside lvm's imports, are
cut. Kept: the virtual polynomial, the claims, the family and its honesty and consistency, the
relations, the final check with its completeness (`final_honest`) and reflection
(`final_reflect`, `final_reflect_inv`), and the wire decoding. Added: `family_sound`, the
soundness fact the cut `roundsSecurity` fed to the round's count. The honest round polynomial is
Mathlib's `Lagrange.interpolate` (leanVM: CompPoly's `CLagrange.interpolate`, outside lvm's
imports), so `roundPoly` is noncomputable. -/
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval
open scoped Polynomial
section
namespace Sumcheck
section Def
variable {F:Type} [Field F] {X:Type} {ι:Type} {O:ι→Type} {W:Type} {n m:ℕ}
structure Virtual (F X:Type) {ι:Type} (O:ι→Type) (W:Type) (n m:ℕ) [Field F] where
  tables:SumcheckRound.Ctx X O W→Fin m→CMlPolynomialEval F n
  formula:X→Vector F n→Vector F m→F
namespace Virtual
variable (V:Virtual F X O W n m)
def values (ctx:SumcheckRound.Ctx X O W) (z:Vector F n):Vector F m :=
  Vector.ofFn fun i ↦ evalMle (V.tables ctx i) z
def summand (ctx:SumcheckRound.Ctx X O W) (z:Vector F n):F :=
  V.formula ctx.1.1 z (V.values ctx z)
end Virtual
abbrev CoordWeights (F X:Type) (n:ℕ):Type:=X→Fin n→F × F
def unitWeights:CoordWeights F X n:=fun _ _ ↦ (1,1)
def weightedSum (V:Virtual F X O W n m) (wt:CoordWeights F X n)
    (ctx:SumcheckRound.Ctx X O W):F :=
  weightedCubeSum (wt ctx.1.1) (V.summand ctx)
def point {j:ℕ} (hj:j≤n) (c:Vector F j) (x:Vector F (n - j)):Vector F n :=
  Vector.ofFn fun k ↦ if h:k.val < n - j then x[k.val] else c[n - 1 - k.val]'(by omega)
def claim (V:Virtual F X O W n m) (wt:CoordWeights F X n) (ctx:SumcheckRound.Ctx X O W)
    (j:ℕ) (c:Vector F j):F :=
  if hj:j≤n then
    weightedCubeSum (fun a:Fin (n - j) ↦ wt ctx.1.1 ⟨a,by omega⟩)
      fun x ↦ V.summand ctx (point hj c x)
  else 0
def domain (wt:CoordWeights F X n):SumcheckRound.Weights F X:=fun x j ↦
  if h:j < n then
    [(0,(wt x ⟨n - 1 - j,by omega⟩).1),(1,(wt x ⟨n - 1 - j,by omega⟩).2)]
  else []
noncomputable def roundPoly (V:Virtual F X O W n m) (wt:CoordWeights F X n) {d:ℕ}
    (nodes:Fin (d + 1)→F):SumcheckRound.Polys F X O W d:=fun ctx j c ↦
  if j < n then
    SumcheckRound.ofPolynomial d (Lagrange.interpolate Finset.univ nodes
      fun i ↦ claim V wt ctx (j + 1) (c.push (nodes i)))
  else SumcheckRound.ofPolynomial d 0
noncomputable def family (V:Virtual F X O W n m) (wt:CoordWeights F X n) {d:ℕ}
    (nodes:Fin (d + 1)→F) (side:SumcheckRound.Ctx X O W→Prop) :
    SumcheckRound.Family F X O W d where
  claim:=claim V wt
  poly:=roundPoly V wt nodes
  weight:=domain wt
  inv:=fun ctx _ _ ↦ side ctx
noncomputable def familyInv (V:Virtual F X O W n m) (wt:CoordWeights F X n) {d:ℕ}
    (nodes:Fin (d + 1)→F) (inv:SumcheckRound.Ctx X O W→(j:ℕ)→Vector F j→Prop) :
    SumcheckRound.Family F X O W d where
  claim:=claim V wt
  poly:=roundPoly V wt nodes
  weight:=domain wt
  inv:=inv
abbrev Out (X F:Type) (n m:ℕ):Type:=X × (Vector F n × Vector F m)
def relIn (V:Virtual F X O W n m) (wt:CoordWeights F X n)
    (side:SumcheckRound.Ctx X O W→Prop):Set ((SumcheckRound.Stmt X F 0 × ∀ i,O i) × W) :=
  {p | p.1.1.2.2=weightedSum V wt (SumcheckRound.ctxOf p)∧side (SumcheckRound.ctxOf p)}
def relOut (V:Virtual F X O W n m) (side:SumcheckRound.Ctx X O W→Prop) :
    Set ((Out X F n m × ∀ i,O i) × W) :=
  {p | V.values ((p.1.1.1,p.1.2),p.2) p.1.1.2.1=p.1.1.2.2∧side ((p.1.1.1,p.1.2),p.2)}
variable [DecidableEq F]
def finalCheck (V:Virtual F X O W n m) (s:SumcheckRound.Stmt X F n) (v:Vector F m):Bool :=
  decide (V.formula s.1 s.2.1.reverse v=s.2.2)
end Def
section Complete
variable {F:Type} [Field F] {X:Type} {ι:Type} {O:ι→Type} {W:Type} {n m:ℕ}
  (V:Virtual F X O W n m) (wt:CoordWeights F X n)
omit [Field F] in
private theorem point_push {j:ℕ} (hj:j < n) (c:Vector F j) (x:F)
    (v:Vector F (n - (j + 1))) :
    point (Nat.succ_le_of_lt hj) (c.push x) v =
      point hj.le c (Vector.cast (by omega) (v.push x)):=by
  apply Vector.ext
  intro k hk
  simp only [point,Vector.getElem_ofFn,Vector.getElem_cast,Vector.getElem_push]
  by_cases h1:k < n - (j + 1)
  · simp [h1,show k < n - j by (clear * - k n j hj h1; omega)]
  · by_cases h2:k < n - j
    · have hk':k=n - (j + 1):=by (clear * - k n j hj h1 h2; omega)
      subst hk'
      have e1 : ¬ n - 1 - (n - (j + 1)) < j:=by (clear * - n j hj hk h2; omega)
      simp [e1,h2]
    · simp [h1,h2,show n - 1 - k < j by (clear * - n k j hj hk h2; omega)]
omit [Field F] in
private theorem point_push_set {j:ℕ} (hj:j < n) (c:Vector F j) (x y:F)
    (v:Vector F (n - (j + 1))) :
    point (Nat.succ_le_of_lt hj) (c.push x) v =
      (point (Nat.succ_le_of_lt hj) (c.push y) v).set (n - 1 - j) x (by omega):=by
  apply Vector.ext
  intro k hk
  simp only [point,Vector.getElem_ofFn,Vector.getElem_set,Vector.getElem_push]
  by_cases h:n - 1 - j=k
  · simp [h.symm,show ¬ n - 1 - j < n - (j + 1) by (clear * - n j hj k; omega),show n - 1 - (n - 1 - j)=j by (clear * - n j hj k hk h; omega)]
  · simp only [h,ite_false]
    by_cases h1:k < n - (j + 1)
    · simp [h1]
    · simp [h1,show n - 1 - k < j by (clear * - n k j hj hk h h1; omega)]
omit [Field F] in
private theorem point_self (c:Vector F n) (v:Vector F (n - n)) :
    point le_rfl c v=c.reverse:=by
  apply Vector.ext
  intro k hk
  simp [point,Vector.getElem_reverse]
omit [Field F] in
private theorem point_zero (v:Vector F (n - 0)) :
    point (Nat.zero_le n) (#v[]:Vector F 0) v=Vector.cast (Nat.sub_zero n) v:=by
  apply Vector.ext
  intro k hk
  simp [point]
theorem claim_zero (ctx:SumcheckRound.Ctx X O W) :
    claim V wt ctx 0 #v[]=weightedSum V wt ctx:=by
  rw [claim,dite_eq_left (Nat.zero_le n),weightedSum,
    weightedCubeSum_cast (Nat.sub_zero n)]
  congr 1
  funext v
  rw [point_zero]
  congr 1
theorem claim_self (ctx:SumcheckRound.Ctx X O W) (c:Vector F n) :
    claim V wt ctx n c=V.summand ctx c.reverse:=by
  rw [claim,dite_eq_left le_rfl,weightedCubeSum_cast (Nat.sub_self n),weightedCubeSum_zero,
    point_self]
private theorem claim_split {j:ℕ} (hj:j < n) (ctx:SumcheckRound.Ctx X O W) (c:Vector F j) :
    claim V wt ctx j c =
      (wt ctx.1.1 ⟨n - 1 - j,by omega⟩).1 * claim V wt ctx (j + 1) (c.push 0) +
        (wt ctx.1.1 ⟨n - 1 - j,by omega⟩).2 * claim V wt ctx (j + 1) (c.push 1):=by
  rw [claim,dite_eq_left hj.le,claim,dite_eq_left (Nat.succ_le_of_lt hj),claim,
    dite_eq_left (Nat.succ_le_of_lt hj),
    weightedCubeSum_cast (show n - j=n - (j + 1) + 1 by (clear * - n j hj; omega)),weightedCubeSum_succ]
  have hw:(⟨(Fin.cast (show n - (j + 1) + 1=n - j by (clear * - n j hj; omega)) (Fin.last (n - (j + 1)))).val,
      by (clear * - n j hj; omega)⟩:Fin n)=⟨n - 1 - j,by (clear * - n j hj; omega)⟩:=Fin.ext (by simp; (clear * - n j hj; omega))
  simp only [hw]
  refine congrArg₂ (· + ·) (congrArg (_ * ·) ?_) (congrArg (_ * ·) ?_) <;>
    refine congrArg₂ (fun w g ↦ weightedCubeSum w g) rfl (funext fun v ↦ ?_) <;>
    rw [point_push hj]
private theorem exists_claim_poly {d:ℕ} (hV : ∀ ctx,IndividualDegreeLE (V.summand ctx) d) {j:ℕ}
    (hj:j < n) (ctx:SumcheckRound.Ctx X O W) (c:Vector F j) :
    ∃ P:F[X],P.natDegree≤d ∧ ∀ x,claim V wt ctx (j + 1) (c.push x)=P.eval x:=by
  have hle:j + 1≤n:=hj
  choose p hp hpe using fun v:Fin (2 ^ (n - (j + 1))) ↦
    hV ctx (n - 1 - j) (point hle (c.push 0) (boolVec v)) (by (clear * - n j hj; omega))
  refine ⟨∑ v,Polynomial.C (cubeWeight (fun a:Fin (n - (j + 1)) ↦ wt ctx.1.1 ⟨a,by (clear * - hj; omega)⟩) v) *
    p v,?_,fun x ↦ ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun v _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (hp v)
  · rw [claim,dite_eq_left hle,weightedCubeSum,Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [point_push_set hj c x 0,hpe,Polynomial.eval_C_mul]
variable {d:ℕ} (nodes:Fin (d + 1)→F)
private theorem evaluate_roundPoly (hV : ∀ ctx,IndividualDegreeLE (V.summand ctx) d)
    (hnodes:Function.Injective nodes) {j:ℕ} (hj:j < n) (ctx:SumcheckRound.Ctx X O W)
    (c:Vector F j) (x:F) :
    SumcheckRound.evaluate d (roundPoly V wt nodes ctx j c) x =
      claim V wt ctx (j + 1) (c.push x):=by
  obtain ⟨P,hP,hPe⟩:=exists_claim_poly V wt hV hj ctx c
  have hint:(Lagrange.interpolate Finset.univ nodes
      fun i ↦ claim V wt ctx (j + 1) (c.push (nodes i)))=P:=by
    refine (Lagrange.eq_interpolate_of_eval_eq _ hnodes.injOn ?_ fun i _ ↦ (hPe _).symm).symm
    rw [Finset.card_univ,Fintype.card_fin]
    exact (Polynomial.degree_le_of_natDegree_le hP).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
  simp only [roundPoly,hj,↓reduceIte]
  rw [SumcheckRound.evaluate_ofPolynomial,hint,hPe]
  rw [hint]
  exact Polynomial.degree_le_of_natDegree_le hP
private theorem weightedSum_roundPoly (hV : ∀ ctx,IndividualDegreeLE (V.summand ctx) d)
    (hnodes:Function.Injective nodes) {j:ℕ} (hj:j < n) (ctx:SumcheckRound.Ctx X O W)
    (c:Vector F j) :
    SumcheckRound.weightedSum d (domain wt ctx.1.1 j) (roundPoly V wt nodes ctx j c) =
      claim V wt ctx j c:=by
  simp only [domain,dite_eq_left hj,SumcheckRound.weightedSum,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]
  rw [evaluate_roundPoly V wt nodes hV hnodes hj,evaluate_roundPoly V wt nodes hV hnodes hj,
    claim_split V wt hj]
variable (side:SumcheckRound.Ctx X O W→Prop)
theorem family_honest (hV : ∀ ctx,IndividualDegreeLE (V.summand ctx) d)
    (hnodes:Function.Injective nodes):(family V wt nodes side).Honest n where
  check:=fun ctx _ c hj ↦ weightedSum_roundPoly V wt nodes hV hnodes hj ctx c
  next:=fun ctx _ c x hj ↦ evaluate_roundPoly V wt nodes hV hnodes hj ctx c x
  inv_push:=fun _ _ _ _ _ h ↦ h
theorem familyInv_consistent (hV : ∀ ctx,IndividualDegreeLE (V.summand ctx) d)
    (hnodes:Function.Injective nodes)
    (inv:SumcheckRound.Ctx X O W→(j:ℕ)→Vector F j→Prop) :
    (familyInv V wt nodes inv).Consistent n where
  check:=fun ctx _ c hj ↦ weightedSum_roundPoly V wt nodes hV hnodes hj ctx c
  next:=fun ctx _ c x hj ↦ evaluate_roundPoly V wt nodes hV hnodes hj ctx c x
theorem rel_zero_inv (inv:SumcheckRound.Ctx X O W→(j:ℕ)→Vector F j→Prop) :
    SumcheckRound.rel (familyInv V wt nodes inv) 0=relIn V wt (fun ctx ↦ inv ctx 0 #v[]):=by
  ext p
  have hc:p.1.1.2.1 = #v[]:=Vector.ext fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  simp only [SumcheckRound.rel,familyInv,relIn,Set.mem_ofPred_eq,hc]
  rw [claim_zero,and_comm]
theorem mem_rel_self_inv (inv:SumcheckRound.Ctx X O W→(j:ℕ)→Vector F j→Prop)
    (p:(SumcheckRound.Stmt X F n × ∀ i,O i) × W) :
    p∈SumcheckRound.rel (familyInv V wt nodes inv) n ↔
      inv (SumcheckRound.ctxOf p) n p.1.1.2.1 ∧
        p.1.1.2.2=V.summand (SumcheckRound.ctxOf p) p.1.1.2.1.reverse:=by
  simp only [SumcheckRound.rel,familyInv,Set.mem_ofPred_eq]
  rw [claim_self]
variable [DecidableEq F]
end Complete
section Security
variable {F:Type} [Field F] [DecidableEq F]
  {X:Type} {ι:Type} {O:ι→Type} {W:Type}
  {n m:ℕ} (V:Virtual F X O W n m) (wt:CoordWeights F X n) {d:ℕ}
  (nodes:Fin (d + 1)→F) (side:SumcheckRound.Ctx X O W→Prop)
variable (inv:SumcheckRound.Ctx X O W→(j:ℕ)→Vector F j→Prop)
theorem final_reflect_inv {T:Type} (out:SumcheckRound.Stmt X F n→Vector F m→T)
    {relOut':Set ((T × ∀ i,O i) × W)}
    (h : ∀ s o w v,((out s v,o),w)∈relOut' →
      V.values ((s.1,o),w) s.2.1.reverse=v∧inv ((s.1,o),w) n s.2.1)
    (s:SumcheckRound.Stmt X F n) (o : ∀ i,O i) (w:W) (v:Vector F m)
    (hc:finalCheck V s v=true) (hout:((out s v,o),w)∈relOut') :
    ((s,o),w)∈SumcheckRound.rel (familyInv V wt nodes inv) n:=by
  obtain ⟨hv,hinv⟩:=h s o w v hout
  rw [mem_rel_self_inv V wt nodes inv]
  rw [finalCheck,decide_eq_true_eq] at hc
  refine ⟨hinv,?_⟩
  rw [← hc]
  exact congrArg (V.formula s.1 s.2.1.reverse) hv.symm
end Security
section Wire
variable {F:Type} [Field F] {d:ℕ}
variable {X:Type} {ι:Type} {O:ι→Type}
end Wire
end Sumcheck
end
end LeanVM.Protocol
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/TableSumcheck.lean` (formal rev 40f877dc) as `LvmTableSumcheck` for lvm (WP-2).
/-
  LeanVM.Protocol.TableSumcheck
  The table sumcheck phase: the batching challenge `ξ`, one plain sumcheck over the rows of the
  sumcheck tables, and the values of their columns at the final point. Definition, perfect
  completeness and round-by-round knowledge soundness.
-/
/-! lvm (WP-2): cut, as ArkLib's typed front (`ToArkLib.Typed.*`): `batchStep`, `tableSumcheck`,
`tableSumcheckComplete`, `xiSecurity`, `finalValuesSecurity`, `roundsSecurity`,
`tableSumcheckSecurity` (and the `Spine.Slots` they are typed at). Kept: every definition and
fact they are built from. Added: the counts the cut securities stood for, `card_xi_le` (the
batching challenge, `B + 2`) and `card_round_badChallenge_le` (each round, `3`). Row polynomials are
Mathlib `MvPolynomial`s (see `LvmSpineInstance`). -/
/-!
# The table sumcheck phase
Specification §5.5 (`doc/leanvm/body/05-arithmetization.tex:125-150` at leanVM
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`), over an abstract instance `I`.
The bus phase ends at a point `ζ` and leaves two kinds of claim on the rows of the *sumcheck
tables* (those with a constraint, a flush or a count column): every constraint `C_{t,i}` of table
`t` has extension zero at `ζ_{<τ_t}`, and for each side `s` of the bus the forms `B^s_t` of the
tables sum to the side's total at `ζ` (`Seam.bus`). Each is a sum over one table's rows weighted
by `eq(ζ_{<τ_t}, ·)` of a polynomial of degree at most `d` in the table's columns, and one
sumcheck proves them all:
1. the verifier draws `ξ` and batches the claims by its powers (`batchStep`, `Typed.batch`):
   constraint `i` of table `t` gets `ξ^{o_t + i}`, with the constraints numbered table by table
   (`constraintPos`), and side `s` gets `ξ^{B + s}`, the three powers shared by the tables, so the
   target `Σ_s ξ^{B+s} · total_s` is derived by the verifier and never sent;
2. a plain sumcheck of degree three on `τ_max` variables, highest first, of the virtual polynomial
   `tableSummand`: its tables are the sumcheck tables' columns, each read on `τ_max` variables as
   the same in every slice of the coordinates its table does not have (`table`), and its formula
   is §5.5's `F`, `Σ_t eq(ζ_{<τ_t}, X_{<τ_t}) · ∏_{k ≥ τ_t} X_k · (Σ_i ξ^{o_t+i} C_{t,i} +
   Σ_s ξ^{B+s} B^s_t)` at the tables' values (`formula`), the factor of table `t` the
   multilinear weight of its coordinates (`tableWeights`), `eq` below `τ_t` and the padding
   `X_k` above, so that table `t` joins at round `τ_max − τ_t`;
3. the prover sends one value per column of each sumcheck table, table by table (`columnPos`);
   the verifier checks the formula at the final point against the running claim, and hands on
   the bus phase's column claims followed by one claim per column at the final point's low
   coordinates (`tableOut`).
The sum of the summand over the cube is the batch of the true values, each constraint's extension
at `ζ` and each side's forms summed (`sum_tableSummand`), so it is the target exactly when the bus
seam's two claims hold (`tableSummand_target`). In characteristic two the factor
`(1 − r)(1 − ζ) + rζ` of `eq` is the deployed `1 + ζ + r`.
Perfect completeness (`tableSumcheckComplete`), from `Seam.bus` to `Seam.table`, needs the
degree bound `d ≤ 2`: the slot's rounds are cubic, and the summand has degree `d + 1` in each
variable (`tableSummand_degree`). The bus phase's column claims, the public lines and the Keccak
predicate ride through the sumcheck as its side condition (`side`), and the Keccak predicate holds
along every point (`M3Instance.auxAt_of_aux`), so at the final one.
Round-by-round knowledge soundness (`tableSumcheckSecurity`), between the same seams and under the
same bound, is at the slot's error: `(B + 2)/|E|` on `ξ`, since a false claim among the `B + 3`
batched survives only at a root of a nonzero polynomial of degree at most `B + 2` in `ξ`, the
true values being fixed before it (`trueValues`); `3/|E|` on each round's challenge; nothing on
the final values, which the table seam determines (`finalClaims_holds_iff`). The Keccak predicate
is not checked by any challenge of its own: the table seam asks it at the final point
(`M3Instance.auxAt`), and the rounds carry it as an invariant along the challenges
(`inv`, `M3Instance.auxStage`), the zero test of `Spine/KeccakZero.lean` with the high coordinates
bound first, as the rounds draw them. A round that restores a broken invariant does so at one
challenge at most (`inv_sound`), within the round's own `3/|E|`: a candidate alive after the round
had a true claim and a true invariant before it, or a challenge among the round polynomial's three
agreements with the honest one or the zero test's one root.
Written from the specification; the order of the powers, the shared side powers, the weights and
the order of the final values are checked against `crates/leanvm_core/src/cpu/mod.rs:388-406`,
`crates/verifier/src/lib.rs:231-249` and `crates/verifier/src/bus.rs:211-260` at the pin.
-/
namespace LeanVM.Protocol
open LeanVM.Parameters CompPoly CMlPolynomialEval
open scoped NNReal
noncomputable section
namespace TableSumcheck
variable (I:M3Instance)
def onSumcheck (f:Fin I.ntab→ℕ) (j:Fin I.ntab):ℕ:=if I.SumcheckTable j then f j else 0
theorem sum_onSumcheck (f:Fin I.ntab→ℕ) :
    ∑ j,onSumcheck I f j = ∑ j:I.SumcheckTables,f j.1:=by
  simp only [onSumcheck]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun j ↦ by simp) f
variable {I} in
theorem sumcheckTable_of_lt {f:Fin I.ntab→ℕ} {j:Fin I.ntab} {i:ℕ}
    (hi:i < onSumcheck I f j):I.SumcheckTable j:=by
  by_contra h
  simp [onSumcheck,h] at hi
def sigmaOnSumcheck (f:Fin I.ntab→ℕ) :
    (Σ j:I.SumcheckTables,Fin (f j.1)) ≃ Σ j:Fin I.ntab,Fin (onSumcheck I f j) where
  toFun p:=⟨p.1.1,Fin.cast (by simp [onSumcheck,p.1.2]) p.2⟩
  invFun p:=⟨⟨p.1,sumcheckTable_of_lt p.2.isLt⟩,
    Fin.cast (by simp [onSumcheck,sumcheckTable_of_lt p.2.isLt]) p.2⟩
  left_inv _:=rfl
  right_inv _:=rfl
def position (f:Fin I.ntab→ℕ) :
    (Σ j:I.SumcheckTables,Fin (f j.1)) ≃ Fin (∑ j:I.SumcheckTables,f j.1) :=
  (sigmaOnSumcheck I f).trans (finSigmaFinEquiv.trans (finCongr (sum_onSumcheck I f)))
theorem position_val (f:Fin I.ntab→ℕ) (p:Σ j:I.SumcheckTables,Fin (f j.1)) :
    (position I f p:ℕ) =
      ∑ j:Fin p.1.1.val,onSumcheck I f (Fin.castLE p.1.1.isLt.le j) + p.2:=by
  simp [position,sigmaOnSumcheck]
abbrev constraintPos :
    (Σ t:I.SumcheckTables,Fin (I.constraints t.1).length) ≃ Fin I.B :=
  position I fun j ↦ (I.constraints j).length
abbrev columnPos:(Σ t:I.SumcheckTables,Fin (I.width t.1)) ≃ Fin I.tableColumns :=
  position I I.width
abbrev Data:Type:=(I.Stmt × BusOut I) × E
def table (q:Column I.μ) (k:Fin I.tableColumns):CMlPolynomialEval E I.τmax :=
  repeatHigh (CMlPolynomialEval.map (algebraMap K E)
    (I.column q ⟨((columnPos I).symm k).1.1,((columnPos I).symm k).2⟩).values)
    (I.τ_le_τmax ((columnPos I).symm k).1)
def tableValues (v:Vector E I.tableColumns) (t:I.SumcheckTables):Fin (I.width t.1)→E :=
  fun i ↦ v[columnPos I ⟨t,i⟩]
variable {I} in
noncomputable def evalRow {j:Fin I.ntab} (P:MvPolynomial (Fin (I.width j)) K)
    (e:Fin (I.width j)→E):E :=
  MvPolynomial.eval₂ (algebraMap K E) e P
variable {I} in
def formAt {j:Fin I.ntab} (f:I.Form j) (e:Fin (I.width j)→E):E :=
  (f.map fun p ↦ p.1 * evalRow p.2.1 e).sum
def rowValue (x:Data I) (t:I.SumcheckTables) (e:Fin (I.width t.1)→E):E :=
  (∑ i:Fin (I.constraints t.1).length,
    x.2 ^ (constraintPos I ⟨t,i⟩:ℕ) * evalRow (I.constraints t.1)[i] e) +
  ∑ s:Fin 3,x.2 ^ (I.B + s.val) * formAt (x.1.2.forms s t) e
def tableWeights (ζ:Vector E I.τmax) (t:I.SumcheckTables):Fin I.τmax→E × E :=
  fun b ↦ if b.val < I.τ t.1 then (1 - ζ[b],ζ[b]) else (0,1)
def formula (x:Data I) (z:Vector E I.τmax) (v:Vector E I.tableColumns):E :=
  ∑ t:I.SumcheckTables,
    prodWeight (tableWeights I x.1.2.point t) z * rowValue I x t (tableValues I v t)
def tableSummand:Sumcheck.Virtual E (Data I) (TheOracle I) Unit I.τmax I.tableColumns where
  tables:=fun ctx ↦ table I (theStack ctx.1.2)
  formula:=formula I
def claimed (s:I.Stmt × BusOut I):Fin (I.B + 3)→E:=Fin.append (fun _ ↦ 0) s.2.totals
def start (s:I.Stmt × BusOut I) (ξ c:E):SumcheckRound.Stmt (Data I) E 0 :=
  ((s,ξ),(#v[],c))
def nodes:Fin 4→E := ![0,1,y,y + 1]
def finalClaim (r:Vector E I.τmax) (v:Vector E I.tableColumns) (k:Fin I.tableColumns) :
    ColumnClaim I :=
  ⟨⟨((columnPos I).symm k).1.1,((columnPos I).symm k).2⟩,I.lowPoint r ((columnPos I).symm k).1,
    v[k]⟩
def finalClaims (r:Vector E I.τmax) (v:Vector E I.tableColumns) :
    Vector (ColumnClaim I) I.tableColumns :=
  Vector.ofFn (finalClaim I r v)
def tableOut (s:SumcheckRound.Stmt (Data I) E I.τmax) (v:Vector E I.tableColumns) :
    I.Stmt × TableOut I :=
  (s.1.1.1,⟨s.1.1.2.columns ++ finalClaims I s.2.1.reverse v,s.2.1.reverse⟩)
private theorem evalMle_table (q:Column I.μ) (k:Fin I.tableColumns) (z:Vector E I.τmax) :
    evalMle (table I q k) z =
      eval₂Mle (I.column q ⟨((columnPos I).symm k).1.1,((columnPos I).symm k).2⟩).values
        (algebraMap K E) (I.lowPoint z ((columnPos I).symm k).1) :=
  evalMle_repeatHigh _ _ z
private theorem tableValues_values (ctx:SumcheckRound.Ctx (Data I) (TheOracle I) Unit)
    (z:Vector E I.τmax) (t:I.SumcheckTables) (i:Fin (I.width t.1)) :
    tableValues I ((tableSummand I).values ctx z) t i =
      eval₂Mle (I.column (theStack ctx.1.2) ⟨t.1,i⟩).values (algebraMap K E) (I.lowPoint z t):=by
  simp only [tableValues,Sumcheck.Virtual.values,Fin.getElem_fin,Vector.getElem_ofFn,
    tableSummand]
  rw [evalMle_table,Equiv.symm_apply_apply]
def constraintValue (s:I.Stmt × BusOut I) (q:Column I.μ)
    (p:Σ t:I.SumcheckTables,Fin (I.constraints t.1).length):E :=
  evalMle (I.virtualTable q p.1.1 (I.constraints p.1.1)[p.2]) (I.lowPoint s.2.point p.1)
def formTotal (s:I.Stmt × BusOut I) (q:Column I.μ) (side:Fin 3):E :=
  ∑ t,M3Instance.Form.eval I (s.2.forms side t) q (I.lowPoint s.2.point t)
def trueValues (s:I.Stmt × BusOut I) (q:Column I.μ):Fin (I.B + 3)→E :=
  Fin.append (fun k ↦ constraintValue I s q ((constraintPos I).symm k)) (formTotal I s q)
variable {I} in
theorem evalRow_ofK {j:Fin I.ntab} (P:MvPolynomial (Fin (I.width j)) K)
    (r:Fin (I.width j)→K) :
    evalRow P (fun i ↦ ofK (r i))=ofK (MvPolynomial.eval r P):=by
  rw [evalRow,MvPolynomial.eval,MvPolynomial.coe_eval₂Hom]
  show _=algebraMap K E (MvPolynomial.eval₂ (RingHom.id K) r P)
  rw [MvPolynomial.eval₂_comp_left,RingHom.comp_id]
  rfl
private theorem evalMle_virtualTable (q:Column I.μ) (j:Fin I.ntab)
    (P:MvPolynomial (Fin (I.width j)) K) (z:Vector E (I.τ j)) :
    evalMle (I.virtualTable q j P) z =
      ∑ x,(lagrangeBasis z)[x] * ofK (MvPolynomial.eval (I.row q j x) P):=by
  rw [evalMle_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [M3Instance.virtualTable,mul_comm]
private theorem sum_formAt (q:Column I.μ) (j:Fin I.ntab) (f:I.Form j) (z:Vector E (I.τ j)) :
    ∑ x,(lagrangeBasis z)[x] * formAt f (fun i ↦ ofK (I.row q j x i)) =
      M3Instance.Form.eval I f q z:=by
  induction f with
  | nil => simp [formAt,M3Instance.Form.eval]
  | cons p f ih =>
    simp only [formAt,M3Instance.Form.eval,List.map_cons,List.sum_cons] at ih ⊢
    rw [← ih,evalMle_virtualTable,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [evalRow_ofK]
    ring
private theorem weightedCubeSum_table (x:Data I) (o : ∀ i,TheOracle I i) (t:I.SumcheckTables) :
    weightedCubeSum (fun _ ↦ ((1:E),(1:E))) (fun z ↦
        prodWeight (tableWeights I x.1.2.point t) z *
          rowValue I x t (tableValues I ((tableSummand I).values ((x,o),()) z) t)) =
      (∑ i,x.2 ^ (constraintPos I ⟨t,i⟩:ℕ) * constraintValue I x.1 (theStack o) ⟨t,i⟩) +
        ∑ s:Fin 3,x.2 ^ (I.B + s.val) *
          M3Instance.Form.eval I (x.1.2.forms s t) (theStack o) (I.lowPoint x.1.2.point t):=by
  rw [weightedCubeSum_one_prodWeight]
  have hv:(fun z ↦ rowValue I x t (tableValues I ((tableSummand I).values ((x,o),()) z) t)) =
      fun z ↦ (fun y ↦ rowValue I x t fun i ↦
        eval₂Mle (I.column (theStack o) ⟨t.1,i⟩).values (algebraMap K E) y)
          (lowCoords (I.τ_le_τmax t) z):=by
    funext z
    congr 1
    funext i
    exact tableValues_values I _ z t i
  rw [hv,weightedCubeSum_lowCoords (I.τ_le_τmax t) _
    (fun b hb ↦ by simp [tableWeights,not_lt.mpr hb]) (fun y ↦ rowValue I x t fun i ↦
      eval₂Mle (I.column (theStack o) ⟨t.1,i⟩).values (algebraMap K E) y)]
  have hw:(fun a:Fin (I.τ t.1) ↦ tableWeights I x.1.2.point t (Fin.castLE (I.τ_le_τmax t) a)) =
      fun a:Fin (I.τ t.1) ↦
        (1 - (I.lowPoint x.1.2.point t)[a]'a.isLt,(I.lowPoint x.1.2.point t)[a]'a.isLt):=by
    funext a
    have h:(I.lowPoint x.1.2.point t)[a]'a.isLt=x.1.2.point[a.val]'(a.isLt.trans_le (I.τ_le_τmax t)) :=
      getElem_lowCoords (I.τ_le_τmax t) _ a.isLt
    simp only [tableWeights,Fin.val_castLE,a.isLt,ite_true,Fin.getElem_fin,h]
  rw [hw,weightedCubeSum_eq]
  have hrow : ∀ (y:Fin (2 ^ I.τ t.1)) (i:Fin (I.width t.1)),
      eval₂Mle (I.column (theStack o) ⟨t.1,i⟩).values (algebraMap K E) (boolVec y) =
        ofK (I.row (theStack o) t.1 y i):=fun y i ↦ by
    rw [eval₂Mle,evalMle_boolVec]
    simp [CMlPolynomialEval.map,M3Instance.row,Vector.get_eq_getElem]
  simp only [hrow,rowValue,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [constraintValue,evalMle_virtualTable,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [evalRow_ofK]
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← sum_formAt I (theStack o) t.1,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
private theorem powerBatch_append (A:Fin I.B→E) (S:Fin 3→E) (ξ:E) :
    powerBatch (Fin.append A S) ξ =
      (∑ k,A k * ξ ^ (k:ℕ)) + ∑ s:Fin 3,S s * ξ ^ (I.B + s.val):=by
  simp [powerBatch,Fin.sum_univ_add]
theorem sum_tableSummand (x:Data I) (o : ∀ i,TheOracle I i) :
    Sumcheck.weightedSum (tableSummand I) Sumcheck.unitWeights ((x,o),()) =
      powerBatch (trueValues I x.1 (theStack o)) x.2:=by
  have h:Sumcheck.weightedSum (tableSummand I) Sumcheck.unitWeights ((x,o),()) =
      weightedCubeSum (fun _ ↦ ((1:E),(1:E))) fun z ↦ ∑ t:I.SumcheckTables,
        prodWeight (tableWeights I x.1.2.point t) z *
          rowValue I x t (tableValues I ((tableSummand I).values ((x,o),()) z) t):=rfl
  rw [h,weightedCubeSum_finsetSum]
  simp only [weightedCubeSum_table]
  rw [trueValues,powerBatch_append,Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← (constraintPos I).sum_comp,Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Equiv.symm_apply_apply,mul_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [formTotal,Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm]
theorem trueValues_eq_claimed_iff (s:I.Stmt × BusOut I) (q:Column I.μ) :
    trueValues I s q=claimed I s ↔
      (∀ j:I.SumcheckTables,∀ C∈I.constraints j.1,
        evalMle (I.virtualTable q j.1 C) (I.lowPoint s.2.point j)=0) ∧
      ∀ side,∑ j:I.SumcheckTables,
        M3Instance.Form.eval I (s.2.forms side j) q (I.lowPoint s.2.point j)=s.2.totals side:=by
  constructor
  · intro h
    refine ⟨fun j C hC ↦ ?_,fun side ↦ ?_⟩
    · obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hC
      have:=congrFun h (Fin.castAdd 3 (constraintPos I ⟨j,⟨i,hi⟩⟩))
      simp only [trueValues,claimed,Fin.append_left] at this
      rw [Equiv.symm_apply_apply] at this
      exact this
    · have:=congrFun h (Fin.natAdd I.B side)
      simpa [trueValues,claimed,formTotal] using this
  · rintro ⟨hc,hf⟩
    funext k
    cases k using Fin.addCases with
    | left k =>
      simp only [trueValues,claimed,Fin.append_left,constraintValue]
      exact hc _ _ (List.getElem_mem _)
    | right side =>
      simp only [trueValues,claimed,Fin.append_right]
      exact hf side
private theorem degreeLEAt_formAt (hd:I.d≤2) {j:Fin I.ntab} (f:I.Form j) {k:ℕ}
    {e:Fin (I.width j)→Vector E I.τmax→E} (he : ∀ i,DegreeLEAt (e i) k 1) :
    DegreeLEAt (fun z ↦ formAt f fun i ↦ e i z) k 2:=by
  induction f with
  | nil => simpa [formAt] using (DegreeLEAt.const (0:E)).mono (Nat.zero_le 2)
  | cons p f ih =>
    simp only [formAt,List.map_cons,List.sum_cons] at ih ⊢
    exact (((DegreeLEAt.const p.1).mul
      (DegreeLEAt.mvPolynomial_eval₂ (algebraMap K E) p.2.1 (p.2.2.trans hd) he)).mono
        (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega))).add ih
theorem tableSummand_degree (hd:I.d≤2) (ctx:SumcheckRound.Ctx (Data I) (TheOracle I) Unit) :
    IndividualDegreeLE ((tableSummand I).summand ctx) 3:=by
  intro k
  have hval : ∀ (t:I.SumcheckTables) (i:Fin (I.width t.1)),
      DegreeLEAt (fun z ↦ tableValues I ((tableSummand I).values ctx z) t i) k 1:=fun t i ↦ by
    have e:(fun z ↦ tableValues I ((tableSummand I).values ctx z) t i) =
        fun z ↦ evalMle ((tableSummand I).tables ctx (columnPos I ⟨t,i⟩)) z:=by
      funext z
      simp [tableValues,Sumcheck.Virtual.values]
    rw [e]
    exact DegreeLEAt.evalMle _
  have hrow : ∀ t:I.SumcheckTables,DegreeLEAt
      (fun z ↦ rowValue I ctx.1.1 t (tableValues I ((tableSummand I).values ctx z) t)) k 2 :=
    fun t ↦ (DegreeLEAt.sum _ fun i _ ↦ ((DegreeLEAt.const _).mul
      (DegreeLEAt.mvPolynomial_eval₂ (algebraMap K E) _
        ((I.constraints_degree t.1 _ (List.getElem_mem _)).trans hd) (hval t))).mono
          (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega))).add
      (DegreeLEAt.sum _ fun s _ ↦ ((DegreeLEAt.const _).mul
        (degreeLEAt_formAt I hd _ (hval t))).mono (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)))
  show DegreeLEAt (fun z ↦ ∑ t:I.SumcheckTables,
    prodWeight (tableWeights I ctx.1.1.1.2.point t) z *
      rowValue I ctx.1.1 t (tableValues I ((tableSummand I).values ctx z) t)) k (1 + 2)
  exact DegreeLEAt.sum _ fun t _ ↦ (DegreeLEAt.prodWeight _).mul (hrow t)
theorem nodes_injective:Function.Injective nodes:=by
  have y0:y≠0:=fun h ↦ by
    have h3:=y_pow_three
    rw [h] at h3
    simp at h3
  have y1:y≠1:=fun h ↦ by
    have h3:=y_pow_three
    rw [h] at h3
    simp at h3
  have y10:y + 1≠0:=fun h ↦ by
    have h3:=y_pow_three
    rw [h] at h3
    exact y0 (pow_eq_zero_iff (by norm_num) |>.mp h3)
  have y11:y + 1≠1:=fun h ↦ y0 (add_eq_right.mp h)
  have y1y:y + 1≠y:=fun h ↦ one_ne_zero (add_eq_left.mp h)
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [nodes,y0.symm,y1.symm,y10.symm,y11.symm,y1y.symm]
def sideRest (ctx:SumcheckRound.Ctx (Data I) (TheOracle I) Unit):Prop :=
  (∀ c∈ctx.1.1.1.2.columns.toList,c.Holds (theStack ctx.1.2)) ∧
    I.PublicLinesHold ctx.1.1.1.1 (theStack ctx.1.2)
def side (ctx:SumcheckRound.Ctx (Data I) (TheOracle I) Unit):Prop :=
  (∀ c∈ctx.1.1.1.2.columns.toList,c.Holds (theStack ctx.1.2)) ∧
    I.PublicLinesHold ctx.1.1.1.1 (theStack ctx.1.2)∧I.aux (theStack ctx.1.2)
def inv (ctx:SumcheckRound.Ctx (Data I) (TheOracle I) Unit) (j:ℕ) (c:Vector E j):Prop :=
  sideRest I ctx∧I.auxStage c.toList (theStack ctx.1.2)
theorem inv_zero (ctx:SumcheckRound.Ctx (Data I) (TheOracle I) Unit) :
    inv I ctx 0 #v[]↔side I ctx:=by
  simp only [inv,sideRest,side,Vector.toList_mk,M3Instance.auxStage_nil,and_assoc]
theorem inv_sound (ctx:SumcheckRound.Ctx (Data I) (TheOracle I) Unit) (j:ℕ) (c:Vector E j)
    (hj:j < I.τmax) (hne : ¬ inv I ctx j c) :
    Nat.card {x // inv I ctx (j + 1) (c.push x)}≤3:=by
  by_cases hr:sideRest I ctx
  · have ha : ¬ I.auxStage c.toList (theStack ctx.1.2):=fun ha ↦ hne ⟨hr,ha⟩
    refine le_trans ?_ ((I.card_auxStage_push_le (theStack ctx.1.2)
      (by simpa using hj) ha).trans (by norm_num))
    refine Nat.card_le_card_of_injective (fun x ↦ ⟨x.1,?_⟩) ?_
    · have h2:=x.2.2
      rwa [Vector.toList_push] at h2
    · intro _ _ h
      have hval:=congrArg Subtype.val h
      exact Subtype.ext hval
  · have:IsEmpty {x // inv I ctx (j + 1) (c.push x)}:=⟨fun x ↦ hr x.2.1⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
theorem finalClaims_holds_iff (ctx:SumcheckRound.Ctx (Data I) (TheOracle I) Unit)
    (r:Vector E I.τmax) (v:Vector E I.tableColumns) :
    (∀ c∈(finalClaims I r v).toList,c.Holds (theStack ctx.1.2)) ↔
      (tableSummand I).values ctx r=v:=by
  have hk : ∀ k:Fin I.tableColumns,((finalClaims I r v)[k]'k.isLt).Holds (theStack ctx.1.2) ↔
      ((tableSummand I).values ctx r)[k]'k.isLt=v[k]'k.isLt:=fun k ↦ by
    simp only [finalClaims,Fin.getElem_fin,Vector.getElem_ofFn,Sumcheck.Virtual.values,
      tableSummand]
    rw [evalMle_table]
    rfl
  constructor
  · intro h
    apply Vector.ext
    intro k hk'
    exact (hk ⟨k,hk'⟩).mp (h _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem hk')))
  · rintro hv c hc
    obtain ⟨k,hk',rfl⟩:=Vector.getElem_of_mem (Vector.mem_toList_iff.mp hc)
    exact (hk ⟨k,hk'⟩).mpr (by rw [hv])
theorem xi_batch (s:I.Stmt × BusOut I) (o : ∀ i,TheOracle I i) :
    ∃ a:Fin (I.B + 3)→E,∀ w ρ,((s,o),w)∉Seam.bus I →
      ((start I s ρ (powerBatch (claimed I s) ρ),o),w) ∈
        Sumcheck.relIn (tableSummand I) Sumcheck.unitWeights (side I) →
        a≠claimed I s∧powerBatch (claimed I s) ρ=powerBatch a ρ :=
  ⟨trueValues I s (theStack o),fun w ρ hin hout ↦ by
    cases w
    obtain ⟨hsum,hside⟩:=hout
    have hsum:powerBatch (claimed I s) ρ=powerBatch (trueValues I s (theStack o)) ρ :=
      hsum.trans (sum_tableSummand I (s,ρ) o)
    refine ⟨fun heq ↦ hin ?_,hsum⟩
    obtain ⟨hzero,htotals⟩:=(trueValues_eq_claimed_iff I s (theStack o)).mp heq
    exact ⟨hzero,htotals,hside⟩⟩
theorem finalValues_reflect (s:SumcheckRound.Stmt (Data I) E I.τmax) (o : ∀ i,TheOracle I i)
    (w:Unit) (v:Vector E I.tableColumns) (h:((tableOut I s v,o),w)∈Seam.table I) :
    (tableSummand I).values ((s.1,o),w) s.2.1.reverse=v∧inv I ((s.1,o),w) I.τmax s.2.1:=by
  cases w
  obtain ⟨hcols,hlines,haux⟩:=h
  simp only [tableOut,Vector.toList_append,List.mem_append] at hcols
  refine ⟨(finalClaims_holds_iff I ((s.1,o),()) _ v).mp fun c hc ↦ hcols c (Or.inr hc),
    ⟨fun c hc ↦ hcols c (Or.inl hc),hlines⟩,?_⟩
  rw [I.auxStage_full _ (by simp)]
  simpa [tableOut,Vector.toList_reverse] using haux
theorem relIn_inv :
    Sumcheck.relIn (tableSummand I) Sumcheck.unitWeights (fun ctx ↦ inv I ctx 0 #v[]) =
      Sumcheck.relIn (tableSummand I) Sumcheck.unitWeights (side I):=by
  congr 1
  funext ctx
  exact propext (inv_zero I ctx)
open Classical in
theorem card_xi_le (s:I.Stmt × BusOut I) (o : ∀ i,TheOracle I i)
    (hin:((s,o),())∉Seam.bus I) :
    (Finset.univ.filter fun ρ ↦ ((start I s ρ (powerBatch (claimed I s) ρ),o),()) ∈
      Sumcheck.relIn (tableSummand I) Sumcheck.unitWeights (side I)).card≤I.B + 2:=by
  obtain ⟨a,ha⟩:=xi_batch I s o
  by_cases hex : ∃ ρ,((start I s ρ (powerBatch (claimed I s) ρ),o),()) ∈
      Sumcheck.relIn (tableSummand I) Sumcheck.unitWeights (side I)
  · obtain ⟨ρ₀,hρ₀⟩:=hex
    have hne : ∃ k,claimed I s k≠a k:=by
      by_contra h
      push Not at h
      exact (ha () ρ₀ hin hρ₀).1 (funext fun k ↦ (h k).symm)
    refine (Finset.card_le_card fun ρ hρ ↦ ?_).trans
      ((card_false_batch_le (claimed I s) a hne).trans (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - I; omega))))
    rw [Finset.mem_filter] at hρ ⊢
    exact ⟨Finset.mem_univ _,(ha () ρ hin hρ.2).2⟩
  · push Not at hex
    refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    exact fun ρ _ ↦ hex ρ
end TableSumcheck
end
end LeanVM.Protocol
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/TableArk.lean` (formal rev 40f877dc) as `LvmFrontTableArk` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.TableArk
  The table sumcheck's components, read off as statements about their relations: the batching
  challenge's escape from the bus seam, the rounds' family, and the final values' hand-over to
  the table seam.
-/
/-!
# The table sumcheck's relations
The table sumcheck phase's security on the typed framework (`tableSumcheckSecurity`,
`LeanVM.Protocol.TableSumcheck`) appends three securities, the first and the last of them public
(`xiSecurity`, `finalValuesSecurity`). This module reads them as doom transitions:
* `xi_escape`: the batching challenge `ξ` escapes doom on the bus seam with probability at most
  `L₀ · (B + 2) / |E|`;
* `tableFamily_sound`: the rounds' family (`Sumcheck.familyInv` of `tableSummand`, with the
  invariant `TableSumcheck.inv`: the side condition, the Keccak predicate along the challenges)
  is sound, a challenge restoring a broken invariant at one value at most;
* `finalValues_keep`: values that pass the final check carry doom on the rounds' last stage to doom
  on the table seam at `tableOut`.
-/
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.TableSumcheck
open CompPoly CMlPolynomialEval
open scoped NNReal ENNReal
section
variable (I:M3Instance)
noncomputable def xiError (L₀:ℕ):ℝ≥0∞ :=
  L₀ * ((((I.B + 3 - 1:ℕ):ℝ≥0) / (Nat.card E:ℝ≥0):ℝ≥0):ℝ≥0∞)
open Classical in
theorem xi_escape {L₀:ℕ} {C:Set (∀ i,TheOracle I i)} (hfin:C.Finite)
    (hcard:C.ncard≤L₀) (s:I.Stmt × BusOut I) (hpre:RelDoom C (Seam.bus I) s) :
    (Fintype.card E:ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun ξ ↦ ¬ RelDoom C
      (Sumcheck.relIn (tableSummand I) Sumcheck.unitWeights (side I))
      (start I s ξ (powerBatch (claimed I s) ξ))).card:ℝ≥0∞)≤xiError I L₀ :=
  draw_escape_le (f:=fun ξ ↦ start I s ξ (powerBatch (claimed I s) ξ)) hfin hcard
    (fun o ho ↦ by
      have h:=card_xi_le I s o ho
      have hc:(Finset.univ.filter fun ξ ↦ ((start I s ξ (powerBatch (claimed I s) ξ),o),()) ∈
          Sumcheck.relIn (tableSummand I) Sumcheck.unitWeights (side I)).card≤I.B + 3 - 1:=by
        convert h using 1; (clear * - I L₀ C s o; omega)
      refine @inv_card_mul_card_le_of_natCard_le _ (fun _ ↦ Classical.propDecidable _) _ ?_
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      exact hc) hpre
noncomputable abbrev tableFamily:SumcheckRound.Family E (Data I) (TheOracle I) Unit 3 :=
  Sumcheck.familyInv (tableSummand I) Sumcheck.unitWeights nodes (inv I)
theorem tableFamily_consistent (hd:I.d≤2):(tableFamily I).Consistent I.τmax :=
  Sumcheck.familyInv_consistent (tableSummand I) Sumcheck.unitWeights nodes
    (tableSummand_degree I hd) nodes_injective (inv I)
theorem tableFamily_sound:(tableFamily I).Sound I.τmax :=
  fun ctx j c hj h ↦ inv_sound I ctx j c hj h
theorem tableFamily_rel_zero :
    SumcheckRound.rel (tableFamily I) 0 =
      Sumcheck.relIn (tableSummand I) Sumcheck.unitWeights (side I) :=
  (Sumcheck.rel_zero_inv (tableSummand I) Sumcheck.unitWeights nodes (inv I)).trans (relIn_inv I)
theorem finalValues_keep {C:Set (∀ i,TheOracle I i)}
    {s:SumcheckRound.Stmt (Data I) E I.τmax}
    (hpre:RelDoom C (SumcheckRound.rel (tableFamily I) I.τmax) s) (v:Vector E I.tableColumns)
    (hc:Sumcheck.finalCheck (tableSummand I) s v=true) :
    RelDoom C (Seam.table I) (tableOut I s v) :=
  say_keep (fun o hout ↦ by
    exact Sumcheck.final_reflect_inv (tableSummand I) Sumcheck.unitWeights nodes (inv I)
      (tableOut I) (fun s o w v h ↦ finalValues_reflect I s o w v h) s o () v hc hout) hpre
end
end LeanVM.Protocol.EndToEnd.Front
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/TableTerms.lean` (formal rev 40f877dc) as `LvmFrontTableTerms` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.TableTerms
  The final loop of the verifier program's table sumcheck (`table_sumcheck`'s per-table reads) as
  reads followed by a pure computation, specified on any property the reads keep.
-/
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open scoped ENNReal
section
def refTableTerms (tables:List Table) (constraintPowers formPowers point:List E) :
    List (Table × ℕ × List Form × E)→List (List E)→ℕ→E→List Verifier.ColumnClaim →
      E × List Verifier.ColumnClaim
  | [],_,_,final,claims => (final,claims)
  | _ :: _,[],_,final,claims => (final,claims)
  | (table,height,forms,weight) :: rest,evaluations :: evs,cursor,final,claims =>
    let summand:=dot ((constraintPowers.drop cursor).take table.nConstraints)
      (table.constraints evaluations)
    let final:=final +
      weight * (summand + dot formPowers (forms.map (·.evaluate (evaluations.getD · 0))))
    let claims:=claims ++ evaluations.zipIdx.map fun (value,column) ↦
      ⟨(globalColumnBases tables).getD table.opcode 0 + column,point.take height,value⟩
    refTableTerms tables constraintPowers formPowers point rest evs (cursor + table.nConstraints) final
      claims
def rowsLead:List (Table × ℕ × List Form × E)→ℝ≥0∞ → ℝ≥0∞
  | [],T => T
  | _ :: _,_ => 0
theorem rowsLead_le (rows:List (Table × ℕ × List Form × E)) (T:ℝ≥0∞):rowsLead rows T≤T:=by
  cases rows <;> simp [rowsLead]
def ReadShape (rows:List (Table × ℕ × List Form × E)) (evs:List (List E)):Prop :=
  List.Forall₂ (fun r ev ↦ ev.length=r.1.width) rows evs
variable {εmax:ℝ≥0∞}
noncomputable def tableTermsSpec (tables:List Table) {T:ℝ≥0∞} (hT:T≤εmax)
    (P:List Ev→Prop)
    (hP : ∀ h x,P h→P (h ++ [Ev.read x])) (cps fps point:List E) :
    (rows:List (Table × ℕ × List Form × E))→(∀ r∈rows,0 < r.1.width) →
      (cursor:ℕ)→(final:E)→(claims:List Verifier.ColumnClaim) →
      Spec (tableTermsClaims tables cps fps point rows cursor final claims) P
        (fun r h ↦ ∃ evs,ReadShape rows evs ∧
          r=refTableTerms tables cps fps point rows evs cursor final claims∧P h) εmax
        (rowsLead rows T) T
  | [],_,cursor,final,claims =>
    (Spec.ret (Post:=fun r h ↦ ∃ evs,ReadShape [] evs ∧
      r=refTableTerms tables cps fps point [] evs cursor final claims∧P h) (final,claims)).mono
      (fun _ hp ↦ ⟨[],List.Forall₂.nil,rfl,hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | (table,height,forms,weight) :: rest,hw,cursor,final,claims =>
    have hw0:0 < table.width:=hw _ List.mem_cons_self
    Spec.congr (show (do
        let evaluations ← VerifierProgram.readScalars (table.width - 1 + 1)
        tableTermsClaims tables cps fps point rest (cursor + table.nConstraints)
          (final + weight * (dot ((cps.drop cursor).take table.nConstraints)
            (table.constraints evaluations) +
            dot fps (forms.map (·.evaluate (evaluations.getD · 0)))))
          (claims ++ evaluations.zipIdx.map fun (value,column) ↦
            ⟨(globalColumnBases tables).getD table.opcode 0 + column,point.take height,value⟩)) =
        tableTermsClaims tables cps fps point ((table,height,forms,weight) :: rest) cursor final claims by
      rw [Nat.sub_add_cancel hw0]
      rfl)
      ((readNSuccSpec P hP (le_trans (rowsLead_le rest T) hT) (table.width - 1)).bind'
        fun evaluations ↦
        (tableTermsSpec tables hT (fun h ↦ evaluations.length=table.width - 1 + 1∧P h)
          (fun _ _ hp ↦ ⟨hp.1,hP _ _ hp.2⟩) cps fps point rest
          (fun r hr ↦ hw r (List.mem_cons_of_mem _ hr)) _ _ _).mono (fun _ hp ↦ hp)
          (fun r h ⟨evs,hs,hr,hl,hp⟩ ↦ ⟨evaluations :: evs,
            List.Forall₂.cons (by dsimp only; rw [hl]; omega) hs,hr,hp⟩) le_rfl le_rfl le_rfl)
end
end LeanVM.Protocol.EndToEnd.Front
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/TablePhase.lean` (formal rev 40f877dc) as `LvmFrontTablePhase` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.TablePhase
  The verifier program's table sumcheck specified on the oracle protocol's relations: from the bus
  seam at what the bus phase read to the table seam at the protocol's output, given the algebraic
  identities between the program's computations and the protocol's verdicts.
-/
/-!
# The table sumcheck on doom
`tablePhase layout bus` (`crates/verifier/src/lib.rs:242-266` and `bus.rs:218-259`) is the oracle
protocol's `tableSumcheck` (`LeanVM.Protocol.TableSumcheck`) on the wire: the batching challenge
`ξ`, the plain sumcheck of four coefficients per round (one left out on the wire), the evaluations
of every table's columns, and the final check. Its doom is stated on the protocol's relations at the
protocol's statement `(input, busOut …)` of what the bus phase read (`BusWit`):
* `ξ`: from the bus seam to the sumcheck's input relation, charged `L₀ · (B + 2) / |E|`
  (`xi_escape`);
* the rounds: `wireSumcheckSpec` on the protocol's family, each charged `L₀ · 3 / |E|`;
* the evaluations and the check: the protocol's last message and its check (`finalValues_keep`),
  to the table seam at `tableOut`.
The program computes the target, the final check's value and the claims its own way. The four
identities that make them the protocol's are `TableFid` (the number of rounds is `τ_max`; the
target is the protocol's batched claim; the final check's value is the protocol's formula; every
claim of the protocol's output is among the program's, through a column numbering `colOf`); they
are statements about the instance and the layout only, discharged for leanISA separately.
-/
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.TableSumcheck
open CompPoly CMlPolynomialEval
open scoped NNReal ENNReal
section
variable (tables:List Table)
def nCons:ℕ:=(tables.map Table.nConstraints).sum
def cpsOf (ξ:E):List E:=(powers ξ (nCons tables + 3)).take (nCons tables)
def fpsOf (ξ:E):List E:=(powers ξ (nCons tables + 3)).drop (nCons tables)
def rowsOf (layout:Verifier.Layout) (bus:BusResult) (point:List E) :
    List (Table × ℕ × List Form × E) :=
  List.zip tables (List.zip layout.tableLogHeights
    (List.zip bus.forms (Verifier.tableWeights layout.tableLogHeights bus.point point)))
theorem rowsOf_width_pos (htw : ∀ t∈tables,0 < t.width) (layout:Verifier.Layout)
    (bus:BusResult) (point:List E) :
    ∀ r∈rowsOf tables layout bus point,0 < r.1.width:=fun _ hr ↦
  htw _ (List.of_mem_zip hr).1
variable (I:M3Instance) (hI:Bus.Conditions I) (cands:Word→Set (∀ i,TheOracle I i))
  (input:I.Stmt) (layout:Verifier.Layout)
noncomputable def busStmt (w:BusWit):I.Stmt × BusOut I:=(input,Bus.busOut hI (w.layer I input) (w.vals I))
noncomputable def tableStmt (w:BusWit) (ξ:E) (ch:List E) (claim:E) :
    SumcheckRound.Stmt (Data I) E I.τmax :=
  ((busStmt I hI input w,ξ),(vecOf I.τmax ch,claim))
structure TableFid (colOf:I.ColumnId→ℕ) (w:BusWit):Prop where
  rounds:layout.tableLogHeights.foldl max 0=I.τmax
  target : ∀ ξ,dot (fpsOf tables ξ) (w.result tables layout).totals =
    powerBatch (claimed I (busStmt I hI input w)) ξ
  formula : ∀ ξ (ch:List E) (evs:List (List E)),ch.length=I.τmax →
    ReadShape (rowsOf tables layout (w.result tables layout) ch.reverse) evs →
    (refTableTerms tables (cpsOf tables ξ) (fpsOf tables ξ) ch.reverse (rowsOf tables layout (w.result tables layout) ch.reverse) evs
      0 0 []).1=formula I (busStmt I hI input w,ξ) (vecOf I.τmax ch).reverse
        (vecOf I.tableColumns evs.flatten)
  claims : ∀ ξ (ch:List E) (claim:E) (evs:List (List E)),ch.length=I.τmax →
    ReadShape (rowsOf tables layout (w.result tables layout) ch.reverse) evs →
    ∀ c∈(tableOut I (tableStmt I hI input w ξ ch claim)
      (vecOf I.tableColumns evs.flatten)).2.columns.toList,
      (⟨colOf c.col,c.point.toList,c.value⟩:Verifier.ColumnClaim) ∈
        (w.result tables layout).claims ++ (refTableTerms tables (cpsOf tables ξ) (fpsOf tables ξ) ch.reverse
          (rowsOf tables layout (w.result tables layout) ch.reverse) evs 0 0 []).2
def TablePost (colOf:I.ColumnId→ℕ) (claims:List Verifier.ColumnClaim) (h:List Ev):Prop :=
  ∃ (W:Word) (tout:I.Stmt × TableOut I),firstWord h=some W ∧
    RelDoom (cands W) (Seam.table I) tout∧tout.1=input ∧
    (∀ c∈tout.2.columns.toList,(⟨colOf c.col,c.point.toList,c.value⟩:Verifier.ColumnClaim) ∈
      claims) ∧
    ∃ (st:SumcheckRound.Stmt (Data I) E I.τmax) (v:Vector E I.tableColumns),
      tout=tableOut I st v
variable {εmax:ℝ≥0∞}
def TableSumcheckPost (w:BusWit) (ξ:E) (claims':List Verifier.ColumnClaim) (h:List Ev) :
    Prop :=
  ∃ ch claim evs,ReadShape (rowsOf tables layout (w.result tables layout) ch.reverse) evs ∧
    ch.length=I.τmax ∧
    claims'=(refTableTerms tables (cpsOf tables ξ) (fpsOf tables ξ) ch.reverse
      (rowsOf tables layout (w.result tables layout) ch.reverse) evs 0 0 []).2 ∧
    HDoom cands (Seam.table I) (tableOut I (tableStmt I hI input w ξ ch claim)
      (vecOf I.tableColumns evs.flatten)) h
noncomputable def tableSumcheckSpec (colOf:I.ColumnId→ℕ) (w:BusWit)
    (fid:TableFid tables I hI input layout colOf w) (htw : ∀ t∈tables,0 < t.width)
    (hd:I.d≤2) {L₀:ℕ}
    (hfin : ∀ W,(cands W).Finite) (hcard : ∀ W,(cands W).ncard≤L₀) {T:ℝ≥0∞}
    (he:roundError L₀ 3 + T≤εmax) (hT:T≤εmax) (ξ:E) :
    Spec (Verifier.tableSumcheckClaims tables layout.tableLogHeights (w.result tables layout).forms (cpsOf tables ξ)
        (fpsOf tables ξ) (w.result tables layout).point (dot (fpsOf tables ξ) (w.result tables layout).totals))
      (HDoom cands (SumcheckRound.rel (tableFamily I) 0)
        ((busStmt I hI input w,ξ),(#v[],dot (fpsOf tables ξ) (w.result tables layout).totals)))
      (TableSumcheckPost tables I hI cands input layout w ξ) εmax
      (sumcheckLead (List.replicate (layout.tableLogHeights.foldl max 0) none) T) T :=
  let s:=busStmt I hI input w
  let bus:=w.result tables layout
  let n:=layout.tableLogHeights.foldl max 0
  (wireSumcheckSpec (T:=T) (tableFamily I) cands (tableFamily_consistent I hd)
    (tableFamily_sound I) hfin hcard (by norm_num) he (s,ξ) (List.replicate n none) 0 #v[]
    (dot (fpsOf tables ξ) bus.totals) (by simp [n,fid.rounds]) (fun k hk ↦ by
      have hk':k < I.τmax:=by simpa [n,fid.rounds] using hk
      simp [tableFamily,Sumcheck.familyInv,Sumcheck.domain,Sumcheck.unitWeights,wireDomain,
        hk'])).bind' fun ⟨ch,claim⟩ ↦
    let P:=SumcheckPost (tableFamily I) cands (s,ξ) I.τmax #v[] (ch,claim)
    let rows:=rowsOf tables layout bus ch.reverse
    ((tableTermsSpec tables hT P (fun _ _ hp ↦ ⟨hp.1,hp.2.append _⟩) (cpsOf tables ξ) (fpsOf tables ξ) ch.reverse
      rows (rowsOf_width_pos tables htw layout bus _) 0 0 []).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) le_rfl
      (rowsLead_le _ _) le_rfl).bind' fun ⟨final,claims⟩ ↦
    (Spec.require (c:=final=claim) (Post:=fun _ h ↦ ∃ evs,ReadShape rows evs ∧
        ch.length=I.τmax ∧
        claims=(refTableTerms tables (cpsOf tables ξ) (fpsOf tables ξ) ch.reverse rows evs 0 0 []).2 ∧
        HDoom cands (Seam.table I) (tableOut I (tableStmt I hI input w ξ ch claim)
          (vecOf I.tableColumns evs.flatten)) h)
      (fun _ hp hc ↦ by
        obtain ⟨evs,hs,heq,hlen,W,hW,hR⟩:=hp
        have hl:ch.length=I.τmax:=by simpa using hlen
        have hfst:=congrArg Prod.fst heq
        have hsnd:=congrArg Prod.snd heq
        simp only at hfst hsnd
        refine ⟨evs,hs,hl,hsnd,W,hW,finalValues_keep I hR _ ?_⟩
        rw [Sumcheck.finalCheck,decide_eq_true_eq]
        show formula I (s,ξ) (vecOf I.τmax ch).reverse (vecOf I.tableColumns evs.flatten)=claim
        rw [← fid.formula ξ ch evs hl hs,← hfst,hc])).bind' fun _ ↦
    (Spec.ret (Post:=TableSumcheckPost tables I hI cands input layout w ξ) claims).mono
      (fun _ ⟨evs,hs,hl,hc,hD⟩ ↦ ⟨ch,claim,evs,hs,hl,hc,hD⟩) (fun _ _ h ↦ h) le_rfl
      le_rfl le_rfl
end
end LeanVM.Protocol.EndToEnd.Front
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/BusTable.lean` (formal rev 40f877dc) as `LvmFrontBusTable` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.BusTable
  The bus phase followed by the table sumcheck, specified from the commitment's doom to the table
  seam on the wire, and the commitment's doom as the bus phase's.
-/
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open scoped NNReal ENNReal
section
variable (I:M3Instance) (hI:Bus.Conditions I) (cands:Word→Set (∀ i,TheOracle I i))
  (input:I.Stmt) (tables:List Table) (layout:Verifier.Layout) {εmax:ℝ≥0∞}
def BusWit.Shaped (w:BusWit):Prop :=
  w.point.length=I.μBus∧w.values.length=3∧w.memory.length=3
instance (w:BusWit):Decidable (w.Shaped I):=inferInstanceAs (Decidable (_∧_))
end
end LeanVM.Protocol.EndToEnd.Front
end
section
-- adapted from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/BusPhase.lean` (WP-2's port
-- `LvmFrontBusPhase`, formal rev 40f877dc): `busTailSpec`/`busThenSpec` for an instance with no boundary
-- block (no framework fingerprint, no boundary value read); and from `.../Front/TablePhase.lean`
-- (`LvmFrontTablePhase`): `TableFid`, `tableSumcheckSpec`, `tablePhaseSpec`, generalised from leanISA's
-- `BusWit` result to any bus result and statement (`TableFidG`, `tableSumcheckSpecG`, `tablePhaseSpecG`);
-- new for lvm (WP-9): `Bus.Conditions` of the lvm instance, `lvmBusTableSpec`.
/-!
# The bus phase of the lvm instance
**Side conditions** (`inst_conditions`): the lvm instance satisfies leanVM's `Bus.Conditions`
when every constrained table reads or seeds (so it has a push flush, of its own height): each
table pushes and pulls the same number of flushes (a read's push and pull, a seed and its
finalize), so the pull side has the push side's leaves, and the count side (one block per read)
has at most that many.
**The phase on the wire** (`lvmBusProg`): leanVM's `verify_bus_balance` without its framework
blocks: the fingerprint challenges `(α, β)` (`abProg`), the grand-product GKR at the push side's
depth `μ_bus` (`verifyGkrGrandProducts`), the count root nonzero. The instance has no boundary
block, so the bus phase reads no boundary value (`busClaims = 0`): the leaf decomposition is pure.
**`lvmBusSpec`**: from the commitment's doom (`Seam.commit`, no candidate satisfies `M3Holds`) to
doom on the bus seam at the protocol's output on what was read (`Bus.busOut`), with leanVM's
errors: `abError L₀ = L₀·4·2^{μ_bus}/|E|` for `(α, β)`, `roundError L₀ 4` per GKR round,
`lambdaError L₀` per combiner.
-/
namespace Lvm.M3
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front CompPoly CMlPolynomialEval
open scoped NNReal ENNReal
section Conditions
variable (L:Lay) (tabs:List Tab) (hτ : ∀ t∈tabs,t.τ≤L.μ)
theorem flushes_push_length (t:Tab) :
    (t.flushes.filter fun f ↦ decide (f.1=Side.push)).length=t.reads.length + t.seeds.length:=by
  simp [Tab.flushes,List.filter_append,List.filter_map,Function.comp_def]
theorem flushes_pull_length (t:Tab) :
    (t.flushes.filter fun f ↦ decide (f.1=Side.pull)).length=t.reads.length + t.seeds.length:=by
  simp [Tab.flushes,List.filter_append,List.filter_map,Function.comp_def]
theorem counts_length_le (t:Tab):t.counts.length≤t.reads.length + t.seeds.length:=by
  unfold Tab.counts
  exact (List.length_filterMap_le _ _).trans (Nat.le_add_right _ _)
theorem sum_flatMap' {α:Type} (l:List α) (f:α→List ℕ) :
    (l.flatMap f).sum=(l.map fun a ↦ (f a).sum).sum:=by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.sum_append,ih,List.map_cons,List.sum_cons]
theorem two_pow_comp {I:M3Instance} :
    (fun src:Bus.Source I ↦ 2 ^ src.κ)=(fun n ↦ 2 ^ n) ∘ Bus.Source.κ:=rfl
theorem leafCount_side (k:Fin 3) (s:Side) (hk:Bus.sources (inst L tabs hτ) k=Bus.sideSources (inst L tabs hτ) s) :
    Bus.leafCount (inst L tabs hτ) k=((List.finRange tabs.length).map fun j ↦
      (((inst L tabs hτ).flushes j).filter fun f ↦ decide (f.1=s)).length * 2 ^ (tabs.get j).τ).sum:=by
  have h:=Bus.sideSources_map_κ (inst L tabs hτ) s
  have hb:(inst L tabs hτ).boundary=[]:=rfl
  rw [hb] at h
  simp only [List.filter_nil,List.map_nil,List.nil_append] at h
  rw [Bus.leafCount,hk,two_pow_comp,← List.map_map,h,List.map_flatMap,sum_flatMap']
  simp only [List.map_replicate,List.sum_replicate,smul_eq_mul]
theorem leafCount_push_eq :
    Bus.leafCount (inst L tabs hτ) 0=((List.finRange tabs.length).map fun j ↦
      ((tabs.get j).reads.length + (tabs.get j).seeds.length) * 2 ^ (tabs.get j).τ).sum:=by
  rw [leafCount_side L tabs hτ 0 .push rfl]
  exact congrArg List.sum (List.map_congr_left fun j _ ↦ by rw [← flushes_push_length])
theorem leafCount_pull_eq :
    Bus.leafCount (inst L tabs hτ) 1=Bus.leafCount (inst L tabs hτ) 0:=by
  rw [leafCount_side L tabs hτ 1 .pull rfl,leafCount_push_eq]
  exact congrArg List.sum (List.map_congr_left fun j _ ↦ by rw [← flushes_pull_length])
theorem leafCount_count_le :
    Bus.leafCount (inst L tabs hτ) 2≤Bus.leafCount (inst L tabs hτ) 0:=by
  have h:=Bus.countSources_map_κ (inst L tabs hτ)
  rw [leafCount_push_eq,Bus.leafCount]
  change ((Bus.countSources (inst L tabs hτ)).map _).sum≤_
  rw [two_pow_comp,← List.map_map,h,List.map_flatMap,sum_flatMap']
  simp only [List.map_replicate,List.sum_replicate,smul_eq_mul]
  exact List.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (counts_length_le _)
theorem leafCount_push_le :
    Bus.leafCount (inst L tabs hτ) 0≤2 ^ (inst L tabs hτ).μBus:=by
  rw [← Bus.blocks_total]; exact Bus.push_fits _
/-- **The lvm instance meets leanVM's bus side conditions** when every constrained table reads or
seeds. -/
theorem inst_conditions (hcon : ∀ t∈tabs,t.cons≠[]→t.reads≠[]∨t.seeds≠[]) :
    Bus.Conditions (inst L tabs hτ) where
  one_le_d:=by show 1≤2; norm_num
  constrained j hj:=by
    have hc:(tabs.get j).cons≠[]:=by
      intro h; apply hj; show List.map _ (tabs.get j).cons=[]; rw [h]; rfl
    have hpos:1≤(tabs.get j).reads.length + (tabs.get j).seeds.length:=by
      rcases hcon _ (List.get_mem _ _) hc with h | h
      · have:=List.length_pos_of_ne_nil h; (clear * - tabs j L hτ this; omega)
      · have:=List.length_pos_of_ne_nil h; (clear * - tabs j L hτ this; omega)
    have h1:2 ^ (tabs.get j).τ≤Bus.leafCount (inst L tabs hτ) 0:=by
      rw [leafCount_push_eq]
      refine le_trans ?_ (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_finRange j)))
      exact Nat.le_mul_of_pos_left _ hpos
    have h2:=h1.trans (leafCount_push_le L tabs hτ)
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp h2
  pull_fits:=(leafCount_pull_eq L tabs hτ).trans_le (leafCount_push_le L tabs hτ)
  count_fits:=(leafCount_count_le L tabs hτ).trans (leafCount_push_le L tabs hτ)
  separator j f r r':=by
    have key : ∀ e∈(tabs.get j).flushes,∃ c:K,e.2[0]=MvPolynomial.C c:=by
      intro e he
      simp only [Tab.flushes,List.mem_append,List.mem_map] at he
      rcases he with (((⟨x,-,rfl⟩ | ⟨x,-,rfl⟩) | ⟨x,-,rfl⟩) | ⟨x,-,rfl⟩) <;>
        exact ⟨FK.toBF64 x.1.sep,by simp [Tab.readVec,Tab.bumpVec,Tab.seedVec,Tab.finVec,Key.vec]⟩
    obtain ⟨c,hc⟩:=key ((tabs.get j).flushes[f.1]'f.isLt) (List.getElem_mem _)
    simp only [Bus.flushPolys,Fin.getElem_fin]
    rw [hc]
    simp
theorem busClaims_zero:(inst L tabs hτ).busClaims=0:=by
  simp [M3Instance.busClaims,M3Instance.boundaryColumns,inst]
end Conditions
structure LBus where
  alphas:List E
  beta:E
  point:List E
  values:List E
/-- **The lvm bus phase**: `(α, β)`, the grand product at depth `μ`, the count root nonzero, then one
prover scalar that must be zero. The instance has no boundary value to read; this scalar stands
where leanVM reads them, so that the grand product's last challenges and the table sumcheck's `ξ`
are separated by a prover move as in leanVM (the lead calculus of `gkrSpec` ends at allowance `0`).
Cost: one `E` scalar. -/
def lvmBusProg (μ:ℕ):VerifierProgram LBus :=
  abProg.bind fun ab ↦ (verifyGkrGrandProducts μ).bind fun r ↦
    (VerifierProgram.require (r.1≠0)).bind fun _ ↦ VerifierProgram.readScalar.bind fun z ↦
      (VerifierProgram.require (z=0)).bind fun _ ↦ VerifierProgram.ret ⟨ab.1,ab.2,r.2.1,r.2.2⟩
section Bus
variable (I:M3Instance) (hI:Bus.Conditions I) (cands:Word→Set (∀ i,TheOracle I i))
  (input:I.Stmt)
noncomputable def lbusStmt (b:LBus) (vals:Vector E I.busClaims):I.Stmt × BusOut I :=
  (input,Bus.busOut hI (layerStmtOf (input,(toAlpha b.alphas,b.beta)) I.μBus ⟨b.values,b.point⟩)
    vals)
def LBusAt (vals:Vector E I.busClaims) (b:LBus) (h:List Ev):Prop :=
  b.point.length=I.μBus∧b.values.length=3∧HDoom cands (Seam.bus I) (lbusStmt I hI input b vals) h
variable {εmax:ℝ≥0∞}
end Bus
/-! ## The table phase over any bus result (leanVM `TablePhase`, generalised) -/
section Table
open LeanVM.Protocol.TableSumcheck
variable (tables:List Verifier.Table) (I:M3Instance) (hI:Bus.Conditions I)
  (cands:Word→Set (∀ i,TheOracle I i)) (layout:Verifier.Layout)
noncomputable def tableStmtG (s:I.Stmt × BusOut I) (ξ:E) (ch:List E) (claim:E) :
    SumcheckRound.Stmt (Data I) E I.τmax :=
  ((s,ξ),(vecOf I.τmax ch,claim))
/-- **The program's computations are the protocol's** (leanVM `TableFid`, at any bus result `bus`
and protocol statement `s`). -/
structure TableFidG (colOf:I.ColumnId→ℕ) (s:I.Stmt × BusOut I) (bus:BusResult):Prop where
  rounds:layout.tableLogHeights.foldl max 0=I.τmax
  target : ∀ ξ,dot (fpsOf tables ξ) bus.totals=powerBatch (claimed I s) ξ
  formula : ∀ ξ (ch:List E) (evs:List (List E)),ch.length=I.τmax →
    ReadShape (rowsOf tables layout bus ch.reverse) evs →
    (refTableTerms tables (cpsOf tables ξ) (fpsOf tables ξ) ch.reverse (rowsOf tables layout bus ch.reverse)
      evs 0 0 []).1=formula I (s,ξ) (vecOf I.τmax ch).reverse (vecOf I.tableColumns evs.flatten)
  claims : ∀ ξ (ch:List E) (claim:E) (evs:List (List E)),ch.length=I.τmax →
    ReadShape (rowsOf tables layout bus ch.reverse) evs →
    ∀ c∈(tableOut I (tableStmtG I s ξ ch claim) (vecOf I.tableColumns evs.flatten)).2.columns.toList,
      (⟨colOf c.col,c.point.toList,c.value⟩:Verifier.ColumnClaim) ∈
        bus.claims ++ (refTableTerms tables (cpsOf tables ξ) (fpsOf tables ξ) ch.reverse
          (rowsOf tables layout bus ch.reverse) evs 0 0 []).2
variable {εmax:ℝ≥0∞}
/-- What the rounds and final values give (leanVM `TableSumcheckPost`, generalised). -/
def TableSumcheckPostG (s:I.Stmt × BusOut I) (bus:BusResult) (ξ:E)
    (claims':List Verifier.ColumnClaim) (h:List Ev):Prop :=
  ∃ ch claim evs,ReadShape (rowsOf tables layout bus ch.reverse) evs∧ch.length=I.τmax ∧
    claims'=(refTableTerms tables (cpsOf tables ξ) (fpsOf tables ξ) ch.reverse
      (rowsOf tables layout bus ch.reverse) evs 0 0 []).2 ∧
    HDoom cands (Seam.table I) (tableOut I (tableStmtG I s ξ ch claim)
      (vecOf I.tableColumns evs.flatten)) h
/-- **The table sumcheck's rounds and final values** (leanVM `tableSumcheckSpec`, generalised). -/
noncomputable def tableSumcheckSpecG (colOf:I.ColumnId→ℕ) (s:I.Stmt × BusOut I)
    (bus:BusResult) (fid:TableFidG tables I layout colOf s bus)
    (htw : ∀ t∈tables,0 < t.width) (hd:I.d≤2) {L₀:ℕ}
    (hfin : ∀ W,(cands W).Finite) (hcard : ∀ W,(cands W).ncard≤L₀) {T:ℝ≥0∞}
    (he:roundError L₀ 3 + T≤εmax) (hT:T≤εmax) (ξ:E) :
    Spec (Verifier.tableSumcheckClaims tables layout.tableLogHeights bus.forms (cpsOf tables ξ)
        (fpsOf tables ξ) bus.point (dot (fpsOf tables ξ) bus.totals))
      (HDoom cands (SumcheckRound.rel (tableFamily I) 0)
        ((s,ξ),(#v[],dot (fpsOf tables ξ) bus.totals)))
      (TableSumcheckPostG tables I cands layout s bus ξ) εmax
      (sumcheckLead (List.replicate (layout.tableLogHeights.foldl max 0) none) T) T :=
  let n:=layout.tableLogHeights.foldl max 0
  (wireSumcheckSpec (T:=T) (tableFamily I) cands (tableFamily_consistent I hd)
    (tableFamily_sound I) hfin hcard (by norm_num) he (s,ξ) (List.replicate n none) 0 #v[]
    (dot (fpsOf tables ξ) bus.totals) (by simp [n,fid.rounds]) (fun k hk ↦ by
      have hk':k < I.τmax:=by simpa [n,fid.rounds] using hk
      simp [tableFamily,Sumcheck.familyInv,Sumcheck.domain,Sumcheck.unitWeights,wireDomain,
        hk'])).bind' fun ⟨ch,claim⟩ ↦
    let P:=SumcheckPost (tableFamily I) cands (s,ξ) I.τmax #v[] (ch,claim)
    let rows:=rowsOf tables layout bus ch.reverse
    ((tableTermsSpec tables hT P (fun _ _ hp ↦ ⟨hp.1,hp.2.append _⟩) (cpsOf tables ξ) (fpsOf tables ξ)
      ch.reverse rows (rowsOf_width_pos tables htw layout bus _) 0 0 []).mono (fun _ hp ↦ hp)
      (fun _ _ hp ↦ hp) le_rfl (rowsLead_le _ _) le_rfl).bind' fun ⟨final,claims⟩ ↦
    (Spec.require (c:=final=claim) (Post:=fun _ h ↦ ∃ evs,ReadShape rows evs ∧
        ch.length=I.τmax ∧
        claims=(refTableTerms tables (cpsOf tables ξ) (fpsOf tables ξ) ch.reverse rows evs 0 0 []).2 ∧
        HDoom cands (Seam.table I) (tableOut I (tableStmtG I s ξ ch claim)
          (vecOf I.tableColumns evs.flatten)) h)
      (fun _ hp hc ↦ by
        obtain ⟨evs,hs,heq,hlen,W,hW,hR⟩:=hp
        have hl:ch.length=I.τmax:=by simpa using hlen
        have hfst:=congrArg Prod.fst heq
        have hsnd:=congrArg Prod.snd heq
        simp only at hfst hsnd
        refine ⟨evs,hs,hl,hsnd,W,hW,finalValues_keep I hR _ ?_⟩
        rw [Sumcheck.finalCheck,decide_eq_true_eq]
        show formula I (s,ξ) (vecOf I.τmax ch).reverse (vecOf I.tableColumns evs.flatten)=claim
        rw [← fid.formula ξ ch evs hl hs,← hfst,hc])).bind' fun _ ↦
    (Spec.ret (Post:=TableSumcheckPostG tables I cands layout s bus ξ) claims).mono
      (fun _ ⟨evs,hs,hl,hc,hD⟩ ↦ ⟨ch,claim,evs,hs,hl,hc,hD⟩) (fun _ _ h ↦ h) le_rfl
      le_rfl le_rfl
open Classical in
/-- **The table sumcheck** (leanVM `tablePhaseSpec`, generalised): from doom on the bus seam at `s`
to the table seam on the wire. `ξ` is charged `L₀ · (B + 2) / |E|`, each round `L₀ · 3 / |E|`. -/
noncomputable def tablePhaseSpecG (colOf:I.ColumnId→ℕ) (s:I.Stmt × BusOut I) (bus:BusResult)
    (fid:TableFidG tables I layout colOf s bus) (htw : ∀ t∈tables,0 < t.width)
    (hd:I.d≤2) {L₀:ℕ}
    (hfin : ∀ W,(cands W).Finite) (hcard : ∀ W,(cands W).ncard≤L₀) {T:ℝ≥0∞}
    (he:roundError L₀ 3 + T≤εmax) (hT:T≤εmax) :
    Spec (tablePhaseClaims tables layout bus) (HDoom cands (Seam.bus I) s)
      (TablePost I cands s.1 colOf) εmax
      (xiError I L₀ + sumcheckLead (List.replicate (layout.tableLogHeights.foldl max 0) none) T)
      T :=
  (Spec.sampleE (xiError I L₀) (Post:=fun ξ h ↦ HDoom cands
      (SumcheckRound.rel (tableFamily I) 0)
      ((s,ξ),(#v[],dot (fpsOf tables ξ) bus.totals)) h)
    (fun h₀ hp ↦ by
      obtain ⟨W,hW,hR⟩:=hp
      refine le_trans ?_ (xi_escape I (hfin W) (hcard W) s hR)
      gcongr with ξ _
      intro hD
      refine ⟨W,firstWord_append hW _,?_⟩
      rw [fid.target ξ,tableFamily_rel_zero]
      exact hD)).bind' fun ξ ↦
  (tableSumcheckSpecG tables I cands layout colOf s bus fid htw hd hfin hcard he hT ξ).bind'
    fun tableClaims ↦
  (Spec.ret (Post:=TablePost I cands s.1 colOf) (bus.claims ++ tableClaims)).mono
    (fun _ hp ↦ by
      obtain ⟨ch,claim,evs,hs,hl,rfl,W,hW,hR⟩:=hp
      exact ⟨W,_,hW,hR,rfl,fid.claims ξ ch claim evs hl hs,_,_,rfl⟩) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl
end Table
section Compose
variable (tables:List Verifier.Table) (I:M3Instance) (hI:Bus.Conditions I)
  (cands:Word→Set (∀ i,TheOracle I i)) (input:I.Stmt) (layout:Verifier.Layout)
  {εmax:ℝ≥0∞}
def lvmBusTableProg (μ:ℕ) (busRes:LBus→BusResult):VerifierProgram (List Verifier.ColumnClaim) :=
  (lvmBusProg μ).bind fun b ↦ tablePhaseClaims tables layout (busRes b)
end Compose
section Errors
end Errors
end Lvm.M3
end
/-!
# The lvm table phase's program objects
leanVM's `busTableSpec` (`LvmM3Phase.lvmBusTableSpec`) is stated for a list of verifier tables,
a layout and a bus result computed from what the bus phase read. For the lvm instance
`inst L tabs hτ` they are:
* `vTables tabs`: table `j` has opcode `j`, the table's width in columns, and its constraints
  evaluated at the row's values (`CPoly.evalV`); `vLayout tabs`: only the log-heights;
* `busFinalV tabs` (`busResV` on an `LBus`): the leaf decomposition, as the executable
  `busFinalR` computes it (the same lists in the same order, over `E`): each side's blocks in the
  protocol's order (`sideBlocksV`), stacked largest first (`stackBlocksV`), weighted by
  `eq_above` of their placement (`blockWeightV`), bucketed by table (each table's blocks in
  reverse order, as the executable fold prepends them); the totals `v + 1 + Σ_b w_b`;
* `colOfL tabs`: the protocol's column `⟨j, i⟩` is global column `6 + Σ_{j' < j} w_{j'} + i`, the
  number the table phase's claims carry (`globalColumnBases`);
* `tableCheckVB tabs claims`: every claim on a fixed column has its closed form's value
  (`fixedEvalV`, the executable evaluator through `FE.toExt3`).
`AllSc tabs`: every table reads or seeds (every lvm table does: LoopIR pieces, input arrays,
`BITS`), so every table is a sumcheck table and the executable decision's filter is the identity.
-/
namespace Lvm.M3
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
def kE (c:FK):E:=ofK (FK.toBF64 c)
def CPoly.evalV (v:ℕ→E) (P:CPoly):E :=
  (P.map fun m ↦ kE m.1 * (m.2.map v).foldl (· * ·) 1).foldl (· + ·) 0
def AllSc (tabs:List Tab):Prop := ∀ t∈tabs,t.reads≠[]∨t.seeds≠[]
def vTable (j:ℕ) (t:Tab):Table where
  opcode:=j
  columns:=List.replicate t.w ""
  flushes:={}
  constraints ev:=t.cons.map (CPoly.evalV fun i ↦ ev.getD i 0)
  padding:=[]
def vTables (tabs:List Tab):List Table:=tabs.zipIdx.map fun (t,j) ↦ vTable j t
@[simp] theorem length_vTables (tabs:List Tab):(vTables tabs).length=tabs.length:=by
  simp [vTables]
def vLayout (tabs:List Tab):Layout where
  logMemory:=0
  logBytecode:=0
  bytecode:=[]
  push:=[]
  pull:=[]
  count:=[]
  placements:=[]
  stackLog:=0
  tableLogHeights:=tabs.map (·.τ)
noncomputable def colOfL (L:Lay) (tabs:List Tab) (hτ : ∀ t∈tabs,t.τ≤L.μ) :
    (inst L tabs hτ).ColumnId→ℕ :=
  fun c ↦ (globalColumnBases (vTables tabs)).getD c.1.val 0 + c.2.val
noncomputable def vals0 (L:Lay) (tabs:List Tab) (hτ : ∀ t∈tabs,t.τ≤L.μ) :
    Vector E (inst L tabs hτ).busClaims :=
  Vector.cast (busClaims_zero L tabs hτ).symm #v[]
def cpolyFormV (w:E) (P:CPoly):Form:=⟨P.map fun m ↦ (m.2,w * kE m.1)⟩
def formSumV (fs:List Form):Form:=⟨fs.flatMap (·.terms)⟩
def leafFormV (eqα:List E) (β:E) (k:Key) (cnt:CPoly):Form :=
  formSumV ([Form.const (β + eqα.getD 0 0 * kE k.sep),cpolyFormV (eqα.getD 1 0) k.addr,
    cpolyFormV (eqα.getD 2 0) cnt] ++ k.val.zipIdx.map fun (P,l) ↦ cpolyFormV (eqα.getD (3 + l) 0) P)
structure VBlock where
  tab:ℕ
  κ:ℕ
  form:Form
def sideBlocksV (tabs:List Tab) (eqα:List E) (β:E):List (List VBlock) :=
  let ts:=tabs.zipIdx
  [ts.flatMap fun (t,j) ↦
      t.reads.map (fun r ↦ ⟨j,t.τ,leafFormV eqα β r.1 [(FK.x,[r.2])]⟩) ++
        t.seeds.map (fun s ↦ ⟨j,t.τ,leafFormV eqα β s.1 (CPoly.const 1)⟩),
   ts.flatMap fun (t,j) ↦
      t.reads.map (fun r ↦ ⟨j,t.τ,leafFormV eqα β r.1 (CPoly.var r.2)⟩) ++
        t.seeds.map (fun s ↦ ⟨j,t.τ,leafFormV eqα β s.1 (CPoly.var s.2)⟩),
   ts.flatMap fun (t,j) ↦ t.counts.map fun c ↦ ⟨j,t.τ,Form.col c.val⟩]
def stackBlocksV (bs:List VBlock):List (VBlock × ℕ) :=
  let sorted:=bs.mergeSort fun a b ↦ decide (b.κ≤a.κ)
  (sorted.foldl (fun (acc:List (VBlock × ℕ) × ℕ) b ↦ (acc.1 ++ [(b,acc.2)],acc.2 + 2 ^ b.κ))
    ([],0)).1
def blockWeightV (ζ:List E) (κ off:ℕ):E:=({ variableCount:=κ,index:=off }:Placement).eqAbove ζ
def sidesV (tabs:List Tab) (alphas:List E) (β:E) (ζ:List E):List (List (VBlock × E)) :=
  (sideBlocksV tabs (eqKernel alphas) β).map fun bs ↦
    (stackBlocksV bs).map fun (b,off) ↦ (b,blockWeightV ζ b.κ off)
def bucketV (s:List (VBlock × E)) (j:ℕ):List (List ℕ × E) :=
  ((s.filter fun bw ↦ bw.1.tab == j).reverse).flatMap fun bw ↦
    bw.1.form.terms.map fun t ↦ (t.1,bw.2 * t.2)
def busFinalV (tabs:List Tab) (alphas:List E) (β:E) (ζ values:List E):BusResult :=
  let sides:=sidesV tabs alphas β ζ
  ⟨[],ζ,(List.range tabs.length).map (fun j ↦ sides.map fun s ↦ (⟨bucketV s j⟩:Form)),
    (List.range 3).map fun k ↦ values.getD k 0 + 1 + sumE ((sides.getD k []).map (·.2))⟩
def busResV (tabs:List Tab) (b:LBus):BusResult:=busFinalV tabs b.alphas b.beta b.point b.values
def colLoc (tabs:List Tab) (n:ℕ):Option (ℕ × ℕ) :=
  ((List.range tabs.length).find? fun j ↦
      decide ((globalColumnBases (vTables tabs)).getD j 0≤n ∧
        n < (globalColumnBases (vTables tabs)).getD j 0 + ((tabs[j]?.map (·.w)).getD 0))).map
    fun j ↦ (j,n - (globalColumnBases (vTables tabs)).getD j 0)
def fixedEvalV (tabs:List Tab) (n:ℕ):Option (List E→E) :=
  (colLoc tabs n).bind fun ji ↦
    match tabs[ji.1]?.bind fun t ↦ t.cols[ji.2]? with
    | some (.fix _ ev) => some fun pt ↦ FE.toExt3 (ev (pt.map FE.ofExt3))
    | _ => none
def tableCheckVB (tabs:List Tab) (claims:List ColumnClaim):Bool :=
  claims.all fun c ↦ match fixedEvalV tabs c.column with
    | some ev => decide (c.value=ev c.point)
    | none => true
def FixOk (tabs:List Tab):Prop :=
  ∀ t∈tabs,∀ f ev,ColSrc.fix f ev∈t.cols → ∀ r:List FE,r.length=t.τ →
    ev r=Loop.mle r fun x ↦ FE.ofK (f x)
end Lvm.M3
end
