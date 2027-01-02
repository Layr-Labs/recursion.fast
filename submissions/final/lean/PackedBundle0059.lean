import LvmCpAmbientStacking
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Pi
import LvmKeccakRmfeLit
import PackedBundle0041
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.ENNReal.Operations
import RecursionFast.Library.Security
import RecursionFast.Contract.Relation
import PackedBundle0043
section ScopeLvmCpPowerBatching
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval
section
variable {R : Type*} [CommRing R] {J μ : ℕ}
def powerBatch (a : Fin J → R) (ρ : R) : R := ∑ j : Fin J, a j * ρ ^ j.val
noncomputable def batchDifference (a v : Fin J → R) : Polynomial R :=
  ∑ j : Fin J, Polynomial.monomial j.val (a j - v j)
theorem coeff_batchDifference (a v : Fin J → R) (j : Fin J) :
    (batchDifference a v).coeff j.val = a j - v j := by
  classical
  simp only [batchDifference, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
theorem batchDifference_ne_zero (a v : Fin J → R) (h : ∃ j, a j ≠ v j) :
    batchDifference a v ≠ 0 := by
  obtain ⟨j, hj⟩ := h
  intro hp
  have hc := coeff_batchDifference a v j
  rw [hp, Polynomial.coeff_zero] at hc
  exact hj (sub_eq_zero.mp hc.symm)
theorem eval_batchDifference (a v : Fin J → R) (ρ : R) :
    (batchDifference a v).eval ρ = powerBatch a ρ - powerBatch v ρ := by
  simp [batchDifference, powerBatch, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Finset.sum_sub_distrib]
theorem natDegree_batchDifference_le (a v : Fin J → R) :
    (batchDifference a v).natDegree ≤ J - 1 := by
  unfold batchDifference
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  exact (Polynomial.natDegree_monomial_le (a j - v j)).trans (by have := j.isLt; omega)
section FiniteField
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem card_false_batch_le (a v : Fin J → F) (h : ∃ j, a j ≠ v j) :
    (Finset.univ.filter fun ρ ↦ powerBatch a ρ = powerBatch v ρ).card ≤ J - 1 := by
  have hp := batchDifference_ne_zero a v h
  calc
    _ ≤ (batchDifference a v).roots.toFinset.card := by
      apply Finset.card_le_card
      intro ρ hρ
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact (eval_batchDifference a v ρ).trans
        (sub_eq_zero.mpr (Finset.mem_filter.mp hρ).2)
    _ ≤ (batchDifference a v).roots.card := Multiset.toFinset_card_le _
    _ ≤ (batchDifference a v).natDegree := Polynomial.card_roots' _
    _ ≤ J - 1 := natDegree_batchDifference_le a v
end FiniteField
end
end LeanVM.Protocol
end ScopeLvmCpPowerBatching
section ScopeLvmWhirCounting
namespace LeanVM.Protocol.Whir
open Finset
section
section Field
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem card_powerBatch_eq_zero_le {J : ℕ} (d : Fin J → F) (h : ∃ t, d t ≠ 0) :
    (univ.filter fun l : F ↦ ∑ t : Fin J, d t * l ^ t.val = 0).card ≤ J - 1 := by
  have := card_false_batch_le d 0 (by simpa using h)
  simpa [powerBatch] using this
theorem card_polyEval_eq_le {d : ℕ} (c c' : Fin (d + 1) → F) (hne : c ≠ c') :
    (univ.filter fun x : F ↦ ∑ i : Fin (d + 1), c i * x ^ i.val =
        ∑ i : Fin (d + 1), c' i * x ^ i.val).card ≤ d := by
  have h : ∃ i, c i ≠ c' i := by
    by_contra hall
    exact hne (funext fun i ↦ not_not.mp fun hi ↦ hall ⟨i, hi⟩)
  have hb := card_false_batch_le c c' h
  simp only [powerBatch, Nat.add_sub_cancel] at hb
  refine le_of_eq_of_le ?_ hb
  congr 1
end Field
end
end LeanVM.Protocol.Whir
end ScopeLvmWhirCounting
section ScopeLvmDslProg
namespace LeanVM.Protocol.Compile
open LeanVM.Parameters
section
namespace VerifierProgram
variable {α β γ : Type}
@[simp] theorem pure_eq (a : α) : (pure a : VerifierProgram α) = ret a := rfl
@[simp] theorem bind_eq (p : VerifierProgram α) (f : α → VerifierProgram β) : p >>= f = p.bind
    f := rfl
@[simp] theorem ret_bind (a : α) (f : α → VerifierProgram β) : (ret a).bind f = f a := rfl
theorem bind_ret (p : VerifierProgram α) : p.bind ret = p := by
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [bind, ih]
  | sample k ih => simp only [bind, ih]
  | grind b k ih => simp only [bind, ih]
  | commit h w k ih => simp only [bind, ih]
  | query i ps k ih => simp only [bind, ih]
theorem bind_assoc (p : VerifierProgram α) (f : α → VerifierProgram β) (g : β → VerifierProgram γ) :
    (p.bind f).bind g = p.bind fun a ↦ (f a).bind g := by
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [bind, ih]
  | sample k ih => simp only [bind, ih]
  | grind b k ih => simp only [bind, ih]
  | commit h w k ih => simp only [bind, ih]
  | query i ps k ih => simp only [bind, ih]
instance : LawfulMonad VerifierProgram := LawfulMonad.mk'
  (id_map := fun p ↦ bind_ret p)
  (pure_bind := fun _ _ ↦ rfl)
  (bind_assoc := fun p f g ↦ bind_assoc p f g)
end VerifierProgram
def WellShaped (width : ℕ) (word : Word) : Prop := ∀ p, (word p).length = width
inductive Ev where
  | read (x : E)
  | sample (c : E)
  | grind (bits : ℕ)
  | commit (height width : ℕ) (word : Word)
  | query (rows : List (List K))
def commits : List Ev → List (ℕ × ℕ × Word)
  | [] => []
  | Ev.commit h w word :: es => (h, w, word) :: commits es
  | _ :: es => commits es
def answer (h : List Ev) (i : ℕ) (positions : List ℕ) : Option (List (List K)) :=
  (commits h)[i]?.map fun c ↦ positions.map fun p ↦ c.2.2 (p % 2 ^ c.1)
namespace VerifierProgram
variable {α : Type}
def after : VerifierProgram α → List Ev → Option (VerifierProgram α)
  | p, [] => some p
  | read k, Ev.read x :: es => (k x).after es
  | sample k, Ev.sample c :: es => (k c).after es
  | grind b k, Ev.grind b' :: es => if b = b' then k.after es else none
  | commit h w k, Ev.commit h' w' _ :: es => if h = h' ∧ w = w' then k.after es else none
  | query _ _ k, Ev.query rows :: es => (k rows).after es
  | _, _ :: _ => none
inductive Reachable (P : VerifierProgram α) : List Ev → Prop where
  | nil : Reachable P []
  | read {h k} (x : E) : Reachable P h → P.after h = some (read k) →
      Reachable P (h ++ [Ev.read x])
  | sample {h k} (c : E) : Reachable P h → P.after h = some (sample k) →
      Reachable P (h ++ [Ev.sample c])
  | grind {h b k} : Reachable P h → P.after h = some (grind b k) →
      Reachable P (h ++ [Ev.grind b])
  | commit {h ht w k} (word : Word) : Reachable P h → P.after h = some (commit ht w k) →
      WellShaped w word → Reachable P (h ++ [Ev.commit ht w word])
  | query {h i ps k rows} : Reachable P h → P.after h = some (query i ps k) →
      answer h i ps = some rows → Reachable P (h ++ [Ev.query rows])
end VerifierProgram
def Boundary : List Ev → Prop
  | [] => True
  | h => match h.getLast? with
    | some (Ev.read _) => True
    | some (Ev.grind _) => True
    | some (Ev.commit _ _ _) => True
    | _ => False
def grindBits (h : List Ev) : ℕ :=
  match h.getLast? with
  | some (Ev.grind b) => b
  | _ => 0
noncomputable def esc (D : List Ev → Prop) : List Ev → VerifierProgram Bool → ENNReal
  | h, VerifierProgram.sample k
      => (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, esc D (h ++ [Ev.sample c]) (k c)
  | h, VerifierProgram.query i ps k => match answer h i ps with
    | some rows => esc D (h ++ [Ev.query rows]) (k rows)
    | none => 0
  | _, VerifierProgram.fail => 0
  | _, VerifierProgram.ret false => 0
  | h, _ => by classical exact if D h then 0 else 1
end
end LeanVM.Protocol.Compile
end ScopeLvmDslProg
section ScopeLvmCompile
section
end
namespace Lvm.FS
open LeanVM.Parameters RecursionFast
open LeanVM.Protocol.Compile hiding Proof
open scoped NNReal
open Multiproof.TruncatedMerkle
abbrev Bytes : Type := List UInt8
def qb (q : ByteArray) : Bytes := q.data.toList
def toQ (b : Bytes) : ByteArray := ⟨b.toArray⟩
@[simp] theorem qb_toQ (b : Bytes) : qb (toQ b) = b := by simp [qb, toQ]
@[simp] theorem size_toQ (b : Bytes) : (toQ b).size = b.length := by
  simp [toQ, ByteArray.size]
def dg (b : Bytes) : Digest := Vector.ofFn fun i => b.getD i 0
def win (q : ByteArray) (k : ℕ) : Digest := dg ((qb q).drop k)
def rowOf (dec : Bytes → K) (w : ℕ) (b : Bytes) : List K :=
  (List.range w).map fun i => dec ((b.drop (8 * i)).take 8)
def padRowOf (dec : Bytes → K) (wd oc : ℕ) (b : Bytes) : List K :=
  List.replicate (wd - min oc wd) 0 ++ rowOf dec (min oc wd) b
theorem padRowOf_full (dec : Bytes → K) {wd oc : ℕ} (h : wd ≤ oc) (b : Bytes) :
    padRowOf dec wd oc b = rowOf dec wd b := by
  rw [padRowOf, Nat.min_eq_right h, Nat.sub_self, List.replicate_zero, List.nil_append]
structure CapI where
  ht : ℕ
  wd : ℕ
  lv : ℕ
  cap : List Digest
structure Scheme where
  Stmt : Type
  P : Stmt → VerifierProgram Bool
  enc : Stmt → Bytes
  enc_inj : Function.Injective enc
  hdr : Proof → Option (Stmt × Bytes)
  ok : Digest → Stmt → Bool
  capOf : ℕ → ℕ → ℕ
  q0 : Bytes
  q0_short : q0.length < 32
  decE : Bytes → E
  decK : Bytes → K
  chal : Digest → E
  chal_sum : ∀ f : E → ℝ≥0, ∑ a : Digest, f (chal a) = 2 ^ 64 * ∑ c : E, f c
  occ : ℕ → ℕ → ℕ := fun _ w => w
  rw : ℕ → ℕ := fun _ => 24
  rw_pos : ∀ n, 0 < rw n := by intro _; decide
  rwX : Stmt → Option (ℕ → ℕ) := fun _ => none
namespace Scheme
variable (S : Scheme)
def rwAt (x : S.Stmt) : ℕ → ℕ :=
  match S.rwX x with
  | none => S.rw
  | some r => fun n => max 1 (r n)
theorem rwAt_pos (x : S.Stmt) (n : ℕ) : 0 < S.rwAt x n := by
  unfold rwAt
  cases S.rwX x with
  | none => exact S.rw_pos n
  | some r => exact Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
def atS (x : S.Stmt) : Scheme := { S with rw := S.rwAt x, rw_pos := S.rwAt_pos x }
theorem atS_eq (h : S.rwX = fun _ => none) (x : S.Stmt) : S.atS x = S := by
  cases S with
  | mk Stmt P enc enc_inj hdr ok capOf q0 q0_short decE decK chal chal_sum occ rw rw_pos rwX =>
    simp only at h; subst h; rfl
section AtS
variable (x : S.Stmt)
end AtS
end Scheme
namespace OProgFacts
variable {α β : Type}
end OProgFacts
namespace Scheme
variable (S : Scheme)
end Scheme
end Lvm.FS
end ScopeLvmCompile
