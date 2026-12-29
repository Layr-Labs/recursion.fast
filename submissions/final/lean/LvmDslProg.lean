import LvmDsl
import LvmProtoField
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.ENNReal.Operations
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Compile/Prog.lean` (formal rev 40f877dc) as `LvmDslProg` for lvm (WP-2).
/-
  LeanVM.Protocol.Compile.Prog
  The interactive-oracle reading of the verifier language of `Statement.LeanVmVerifier`: histories
  of prover messages, challenges and committed words, and the round-by-round certificate whose
  escape probabilities the random-oracle theorem sums.
-/




namespace LeanVM.Protocol.Compile
open LeanVM.Parameters
section
namespace VerifierProgram
variable {α β γ:Type}
@[simp] theorem pure_eq (a:α):(pure a:VerifierProgram α)=ret a:=rfl
@[simp] theorem bind_eq (p:VerifierProgram α) (f:α→VerifierProgram β):p >>= f=p.bind
    f:=rfl
@[simp] theorem ret_bind (a:α) (f:α→VerifierProgram β):(ret a).bind f=f a:=rfl
theorem bind_ret (p:VerifierProgram α):p.bind ret=p:=by
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [bind,ih]
  | sample k ih => simp only [bind,ih]
  | grind b k ih => simp only [bind,ih]
  | commit h w k ih => simp only [bind,ih]
  | query i ps k ih => simp only [bind,ih]
theorem bind_assoc (p:VerifierProgram α) (f:α→VerifierProgram β) (g:β→VerifierProgram γ) :
    (p.bind f).bind g=p.bind fun a ↦ (f a).bind g:=by
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [bind,ih]
  | sample k ih => simp only [bind,ih]
  | grind b k ih => simp only [bind,ih]
  | commit h w k ih => simp only [bind,ih]
  | query i ps k ih => simp only [bind,ih]
instance:LawfulMonad VerifierProgram:=LawfulMonad.mk'
  (id_map:=fun p ↦ bind_ret p)
  (pure_bind:=fun _ _ ↦ rfl)
  (bind_assoc:=fun p f g ↦ bind_assoc p f g)
end VerifierProgram
-- lvm (WP-2): leanVM's `Fintype Digest` and `Fintype KeccakState` instances (random-oracle side,
-- they need `Fintype UInt64`, absent at the contract's pins) are not ported.
def WellShaped (width:ℕ) (word:Word):Prop := ∀ p,(word p).length=width
inductive Ev where
  | read (x:E)
  | sample (c:E)
  | grind (bits:ℕ)
  | commit (height width:ℕ) (word:Word)
  | query (rows:List (List K))
def commits:List Ev→List (ℕ × ℕ × Word)
  | [] => []
  | Ev.commit h w word :: es => (h,w,word) :: commits es
  | _ :: es => commits es
def answer (h:List Ev) (i:ℕ) (positions:List ℕ):Option (List (List K)) :=
  (commits h)[i]?.map fun c ↦ positions.map fun p ↦ c.2.2 (p % 2 ^ c.1)
namespace VerifierProgram
variable {α:Type}
def after:VerifierProgram α→List Ev→Option (VerifierProgram α)
  | p,[] => some p
  | read k,Ev.read x :: es => (k x).after es
  | sample k,Ev.sample c :: es => (k c).after es
  | grind b k,Ev.grind b' :: es => if b=b' then k.after es else none
  | commit h w k,Ev.commit h' w' _ :: es => if h=h'∧w=w' then k.after es else none
  | query _ _ k,Ev.query rows :: es => (k rows).after es
  | _,_ :: _ => none
inductive Reachable (P:VerifierProgram α):List Ev→Prop where
  | nil:Reachable P []
  | read {h k} (x:E):Reachable P h→P.after h=some (read k) →
      Reachable P (h ++ [Ev.read x])
  | sample {h k} (c:E):Reachable P h→P.after h=some (sample k) →
      Reachable P (h ++ [Ev.sample c])
  | grind {h b k}:Reachable P h→P.after h=some (grind b k) →
      Reachable P (h ++ [Ev.grind b])
  | commit {h ht w k} (word:Word):Reachable P h→P.after h=some (commit ht w k) →
      WellShaped w word→Reachable P (h ++ [Ev.commit ht w word])
  | query {h i ps k rows}:Reachable P h→P.after h=some (query i ps k) →
      answer h i ps=some rows→Reachable P (h ++ [Ev.query rows])
end VerifierProgram
def Boundary:List Ev→Prop
  | [] => True
  | h => match h.getLast? with
    | some (Ev.read _) => True
    | some (Ev.grind _) => True
    | some (Ev.commit _ _ _) => True
    | _ => False
def grindBits (h:List Ev):ℕ :=
  match h.getLast? with
  | some (Ev.grind b) => b
  | _ => 0
noncomputable def esc (D:List Ev→Prop):List Ev→VerifierProgram Bool→ENNReal
  | h,VerifierProgram.sample k
      => (Fintype.card E:ENNReal)⁻¹ * ∑ c:E,esc D (h ++ [Ev.sample c]) (k c)
  | h,VerifierProgram.query i ps k => match answer h i ps with
    | some rows => esc D (h ++ [Ev.query rows]) (k rows)
    | none => 0
  | _,VerifierProgram.fail => 0
  | _,VerifierProgram.ret false => 0
  | h,_ => by classical exact if D h then 0 else 1
structure Cert (P:VerifierProgram Bool) where
  D:List Ev→Prop
  ε:List Ev→ENNReal
  read : ∀ {h k} (x:E),P.Reachable h→P.after h=some (.read k)→D h →
    D (h ++ [Ev.read x])
  grind : ∀ {h b k},P.Reachable h→P.after h=some (.grind b k)→D h →
    D (h ++ [Ev.grind b])
  commit : ∀ {h ht w k} (word:Word),P.Reachable h→P.after h=some (.commit ht w k) →
    WellShaped w word→D h→D (h ++ [Ev.commit ht w word])
  group : ∀ {h p},P.Reachable h→Boundary h→P.after h=some p →
    (∃ k,p = .sample k)∨(∃ i ps k,p = .query i ps k)→D h→esc D h p≤ε h
  final : ∀ {h},P.Reachable h→P.after h=some (.ret true) → ¬ D h
end
end LeanVM.Protocol.Compile
