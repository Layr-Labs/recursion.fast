import PackedBundle0037
import PackedBundle0063Part2
import LvmFieldCorrect
import LvmFrontBusSpec
import LvmSelfEval
import LvmBits
section
section ScopeLvmM3LoopTab
namespace Lvm.M3
open Lvm.Loop
def ofPoly2 (idx : Var → Nat) (P : Poly2) : CPoly := P.map fun m ↦ (m.coef, m.vars.map idx)
def D2 (P : Poly2) : Prop := ∀ m ∈ P, m.vars.length ≤ 2
theorem d2_ofPoly2 {idx : Var → Nat} {P : Poly2} (h : D2 P) : (ofPoly2 idx P).Deg2 := by
  intro m hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  simpa using h m' hm'
theorem d2_append {P R : Poly2} (hP : D2 P) (hR : D2 R) : D2 (P ++ R) := fun m hm ↦ by
  rcases List.mem_append.mp hm with h | h
  · exact hP m h
  · exact hR m h
theorem d2_var (u : Var) : D2 (Poly2.var u) := fun m hm ↦ by
  simp [Poly2.var] at hm; subst hm; simp
theorem d2_prodPoly (u w : Nat → Var) (la lb l : Nat) : D2 (prodPoly u w la lb l) := fun m hm ↦ by
  simp only [prodPoly, List.mem_map] at hm
  obtain ⟨_, -, rfl⟩ := hm; simp
theorem d2_limbPoly (u : Nat → Var) (n l : Nat) : D2 (limbPoly u n l) := by
  unfold limbPoly; split
  · exact d2_var _
  · intro m hm; simp at hm
theorem d2_limbFix (c : FCol) (u : Nat → Var) (n l : Nat) : D2 (limbFix c u n l) := by
  unfold limbFix; split
  · intro m hm; simp at hm; subst hm; simp
  · intro m hm; simp at hm
theorem constraints_d2 (σ : Loop.Shape) : ∀ C ∈ σ.constraints, D2 C := by
  intro C hC
  unfold Loop.Shape.constraints at hC
  split at hC <;> simp only [List.mem_map, List.mem_range, List.mem_singleton] at hC <;>
    (try obtain ⟨l, -, rfl⟩ := hC) <;> (try subst hC)
  · exact d2_append (d2_append (d2_var _) (d2_prodPoly _ _ _ _ _)) (d2_limbPoly _ _ _)
  · refine d2_append (d2_append (d2_append (d2_var _) (d2_limbPoly _ _ _)) (d2_limbFix _ _ _ _)) ?_
    split
    · exact d2_var _
    · intro m hm; simp at hm
  · exact d2_prodPoly _ _ _ _ _
  · exact d2_append (d2_var _) (d2_var _)
  · exact d2_append (d2_append (d2_var _) (d2_limbFix _ _ _ _)) (d2_limbPoly _ _ _)
  all_goals simp [D2, Poly2.var]
def eqKernel' (point : List FE) : List FE :=
  point.foldl (fun out r ↦ out.map (· * (1 - r)) ++ out.map (· * r)) [1]
def eqSel (s : Nat) (z : List FE) : FE :=
  (z.zipIdx.map fun (r, i) ↦ if (s >>> i) % 2 = 1 then r else 1 - r).foldl (· * ·) 1
def shapeVars (σ : Loop.Shape) : List Var := σ.committed ++ σ.fcols.map Var.fix
def vidx (σ : Loop.Shape) (u : Var) : Nat := (shapeVars σ).idxOf u
def keyOf (σ : Loop.Shape) (f : Flush) : Key := ⟨f.sep, ofPoly2 (vidx σ) f.addr, f.val.map (ofPoly2 (vidx σ))⟩
def cntOf (σ : Loop.Shape) (f : Flush) : Nat :=
  match f.cnt with
  | [⟨_, [u]⟩] => vidx σ u
  | _ => 0
theorem d2_val (σ : Loop.Shape) (o : Nat) : ∀ P ∈ σ.argVals o, D2 P := by
  intro P hP; simp only [Loop.Shape.argVals, List.mem_map] at hP
  obtain ⟨_, -, rfl⟩ := hP; exact d2_var _
theorem d2_resVals (σ : Loop.Shape) : ∀ P ∈ σ.resVals, D2 P := by
  intro P hP; simp only [Loop.Shape.resVals, List.mem_map] at hP
  obtain ⟨_, -, rfl⟩ := hP; exact d2_var _
theorem keyOf_read_deg (σ : Loop.Shape) : ∀ f ∈ σ.readFlushes, (keyOf σ f).Deg2 := by
  intro f hf
  simp only [Loop.Shape.readFlushes, List.mem_append, List.mem_map, List.mem_range] at hf
  rcases hf with ⟨o, -, rfl⟩ | hf
  · refine ⟨d2_ofPoly2 (d2_var _), fun P hP ↦ ?_⟩
    obtain ⟨P', hP', rfl⟩ := List.mem_map.mp hP
    exact d2_ofPoly2 (d2_val σ o P' hP')
  · split at hf
    · simp only [List.mem_singleton] at hf; subst hf
      refine ⟨d2_ofPoly2 (d2_var _), fun P hP ↦ ?_⟩
      obtain ⟨P', hP', rfl⟩ := List.mem_map.mp hP
      exact d2_ofPoly2 (d2_resVals σ P' hP')
    · simp at hf
def shapeTab (σ : Loop.Shape) (τ : Nat) (fx : FCol → Nat → FK) (fe : FCol → List FE → FE)
    (pl : Var → Bool × Nat) : Tab where
  τ := τ
  cols := (shapeVars σ).map fun u ↦ match u with
    | .fix c => .fix (fx c) (fe c)
    | u => .com (pl u).1 (pl u).2
  cons := σ.constraints.map (ofPoly2 (vidx σ))
  reads := σ.readFlushes.map fun f ↦ (keyOf σ f, cntOf σ f)
  seeds := if σ.writes then [(keyOf σ σ.seedFlush, vidx σ .fin)] else []
  deg := by
    refine ⟨fun C hC ↦ ?_, fun r hr ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨C', hC', rfl⟩ := List.mem_map.mp hC
      exact d2_ofPoly2 (constraints_d2 _ C' hC')
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
      exact keyOf_read_deg _ f hf
    · split at hs
      · simp only [List.mem_singleton] at hs; subst hs
        refine ⟨d2_ofPoly2 (d2_var _), fun P hP ↦ ?_⟩
        obtain ⟨P', hP', rfl⟩ := List.mem_map.mp hP
        exact d2_ofPoly2 (d2_resVals _ P' hP')
      · simp at hs
structure Grp where
  σ : Loop.Shape
  τ : Nat
  mem : List (Nat × Nat)
  deriving Inhabited
def Grp.Holds (Q : Program) (m : Nat × Nat) (y : Nat) : Bool :=
  m.2 ≤ y && y < m.2 + 2 ^ Q.height (Q.pieces.getD m.1 default)
def Grp.at (Q : Program) (g : Grp) (y : Nat) : Option (Nat × Nat) :=
  (g.mem.find? fun m ↦ Grp.Holds Q m y).map fun m ↦ (m.1, y - m.2)
def grpFix (Q : Program) (g : Grp) (c : FCol) (y : Nat) : FK :=
  match g.at Q y with
  | some (n, x) => Q.fval (Q.pieces.getD n default) c x
  | none => 0
def fixFEval (Q : Program) (p : Piece) (r : List FE) : FE :=
  let dims := (Q.blk p.blk).dims
  let dc := dims.getD 0 0
  let dx := dims.getD 1 0
  let rc := r.take dc
  let rx := (r.drop dc).take dx
  let ec := eqKernel' rc
  ((Q.glueCols.zipIdx).map fun ((gp, gc), c) ↦
    let h := Q.height gp
    ec.getD c 0 * Q.pieceEval gp gc (rx.take h ++ List.replicate (h - rx.length) 0) *
      ((rx.drop h).map (1 - ·)).foldl (· * ·) 1).foldl (· + ·) 0
def pieceFixEval (Q : Program) (p : Piece) (c : FCol) (r : List FE) : FE :=
  match c with
  | .F => fixFEval Q p r
  | c => Q.pieceEval p c r
def grpEval (Q : Program) (g : Grp) (c : FCol) (r : List FE) : FE :=
  (g.mem.map fun (n, off) ↦
    let p := Q.pieces.getD n default
    let h := Q.height p
    eqSel (off >>> h) (r.drop h) * pieceFixEval Q p c (r.take h)).foldl (· + ·) 0
def grpTab (Q : Program) (pl : Var → Bool × Nat) (g : Grp) : Tab :=
  shapeTab g.σ g.τ (grpFix Q g) (grpEval Q g) pl
structure InArr where
  ty : Loop.Ty
  τ : Nat
  base : Nat
  stride : Nat
  val : List (Bool × Nat)
  fin : Bool × Nat
  pub : Option ((Nat → FK) × (List FE → FE)) := none
  deriving Inhabited
def InArr.vcols (a : InArr) : List ColSrc :=
  match a.pub with
  | some fe => a.val.map fun _ ↦ ColSrc.fix fe.1 fe.2
  | none => a.val.map fun pl ↦ ColSrc.com pl.1 pl.2
def InArr.tab (a : InArr) : Tab where
  τ := a.τ
  cols := a.vcols ++
    [.com a.fin.1 a.fin.2, .fix (fun x ↦ FK.x ^ (a.base + a.stride * x))
      (fun r ↦ FE.ofK (FK.x ^ a.base) * powEval r (FK.x ^ a.stride))]
  cons := []
  reads := []
  seeds := [(⟨sep a.ty, CPoly.var (a.val.length + 1), (List.range a.val.length).map CPoly.var⟩,
    a.val.length)]
  deg := by
    refine ⟨fun C hC ↦ by simp at hC, fun r hr ↦ by simp at hr, fun s hs ↦ ?_⟩
    simp only [List.mem_singleton] at hs; subst hs
    have hv : ∀ i, CPoly.Deg2 (CPoly.var i) := fun i m hm ↦ by
      simp [CPoly.var] at hm; subst hm; simp
    refine ⟨hv _, fun P hP ↦ ?_⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hP; exact hv _
def lvmTabs (Q : Program) (pl : Nat → Var → Bool × Nat) (groups : List Grp) (arrs : List InArr)
    (aux : List Tab) : List Tab :=
  (List.range groups.length).map (fun i ↦ grpTab Q (pl i) (groups.getD i default)) ++
    arrs.map InArr.tab ++ aux
end Lvm.M3
end ScopeLvmM3LoopTab
section ScopeLvmLoopMleFast
namespace Lvm.M3
open Lvm.Loop
theorem toArray_getD {α : Type} (l : List α) (i : Nat) (d : α) : l.toArray.getD i d = l.getD i d := by
  simp [Array.getD, List.getD_eq_getElem?_getD]
  split <;> simp_all
structure BC where
  B : Block
  tpl : Array Row
  sK : Nat
  sE : Nat
  tK : Nat
  tE : Nat
  rK : Array Nat
  rE : Array Nat
namespace BC
variable (c : BC)
end BC
structure PC where
  Q : Program
  bcs : Array BC
  pcs : Array (Piece × Array Nat)
  glue : List (Piece × FCol)
namespace PC
variable (C : PC)
end PC
def mleF : List FE → (Nat → FE) → FE
  | [], f => f 0
  | r :: rs, f =>
    let a := mleF rs (fun x => f (2 * x))
    a + r * (mleF rs (fun x => f (2 * x + 1)) - a)
def pubEval (vals : List FK) (r : List FE) : FE :=
  let a := vals.toArray
  mleF r fun x => FE.ofK (a.getD x 0)
end Lvm.M3
end ScopeLvmLoopMleFast
end
section
section ScopeLvmM3FidFixC
namespace Lvm.M3
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.TableSumcheck CompPoly CMlPolynomialEval
open scoped ENNReal
variable (L : Lay) (tabs : List Tab) (hτ : ∀ t ∈ tabs, t.τ ≤ L.μ)
section Post
variable (I : M3Instance) (cands : Word → Set (∀ i, TheOracle I i)) (input : I.Stmt)
def TablePostC (colOf : I.ColumnId → ℕ) (claims : List Verifier.ColumnClaim) (h : List Ev) : Prop :=
  ∃ (W : Word) (tout : I.Stmt × TableOut I), firstWord h = some W ∧
    (∀ o ∈ cands W, ¬ ((∀ c ∈ tout.2.columns.toList, I.derived c.col = none → c.Holds (theStack o)) ∧
      I.PublicLinesHold tout.1 (theStack o) ∧ I.auxAt tout.2.point.toList (theStack o))) ∧
    tout.1 = input ∧
    (∀ c ∈ tout.2.columns.toList, (⟨colOf c.col, c.point.toList, c.value⟩ : Verifier.ColumnClaim) ∈
      claims) ∧
    ∃ (st : SumcheckRound.Stmt (Data I) E I.τmax) (v : Vector E I.tableColumns),
      tout = tableOut I st v
end Post
end Lvm.M3
end ScopeLvmM3FidFixC
section ScopeLvmBitsTab
section
namespace Lvm.M3
open LeanVM.Parameters LeanVM.Protocol CompPoly
open Lvm.Loop
section Aux
variable (Q : Program) (pl : ℕ → Var → Bool × ℕ) (groups : List Grp) (arrs : List InArr)
  (aux : List Tab) (L : Lay) (hτ : ∀ t ∈ lvmTabs Q pl groups arrs aux, t.τ ≤ L.μ)
end Aux
end Lvm.M3
end
set_option autoImplicit false
namespace Lvm.BitsTab
open LeanVM.Parameters LeanVM.Protocol Lvm Lvm.Bits Lvm.M3 Lvm.Loop
structure BSpec where
  τ : Nat
  n : Nat
  outs : List BOut
  rd : Bool
  wc : Nat → Nat
  oc : Nat → Nat → Nat
  pl : Nat → Bool × Nat
  sh : Nat
  hsh : ∀ j < sh, ∀ x < n, oc j x = oc 0 x + j
namespace BSpec
variable (S : BSpec)
def out (j : Nat) : BOut := S.outs.getD j (.bit 0)
end BSpec
section Sound
variable (Q : Program) (pl : ℕ → Var → Bool × ℕ) (groups : List Grp) (arrs : List InArr)
  (aux : List Tab) (L : Lay) (hτ : ∀ t ∈ lvmTabs Q pl groups arrs aux, t.τ ≤ L.μ)
end Sound
end Lvm.BitsTab
end ScopeLvmBitsTab
end
