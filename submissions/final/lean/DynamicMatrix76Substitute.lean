import DynamicMatrix76Columns
import DynamicMatrix76Offsets
import DynamicMatrix76Alias
import DynamicMatrix76Shape
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
open Child76.Refine Child76.Refine.PublicSlot
namespace Column
def supported (ly : Lay) (f : Nat → Nat) : Mark → Bool
  | .fixed e => (keyAt ly e.y).isNone ||
      (decide (e.o < 4 ∧ e.x < 1048576) && (e.c == 1 || e.c == ⟨0,1⟩ || e.c == 0))
  | .real _ _ y _ | .imag _ _ y _ => (keyAt ly y).isNone
  | .route _ _ y _ j => j.choices.all fun d =>
      (keyAt ly (y+d)).isNone && f (y+d) == f y+d
def limb (e : EntT) (p : Nat × Coeff) : Mark :=
  let o : Fin 4 := ⟨e.o%4,by omega⟩
  let x : Fin 1048576 := ⟨e.x%1048576,by omega⟩
  if e.c = 1 then .real o x p.1 p.2
  else if e.c = 0 then .fixed {e with y := p.1}
  else .imag o x p.1 p.2
def substitute (ly : Lay) (f : Nat → Nat) : Mark → List Mark
  | .fixed e =>
    match keyAt ly e.y with
    | none => [.fixed {e with y := f e.y}]
    | some k => (updates ly f k).map (limb e)
  | .real o x y j => [.real o x (f y) j]
  | .imag o x y j => [.imag o x (f y) j]
  | .route o x y c j => [.route o x (f y) c j]
theorem limb_ok (e : EntT) (p : Nat × Coeff) (a b : Array Nat)
    (bounds : e.o < 4 ∧ e.x < 1048576) (c : e.c = 1 ∨ e.c = ⟨0,1⟩ ∨ e.c = 0) :
    (limb e p).eval a b = {e with y := p.1,c := Symbolic.scale e.c (p.2.read a b)} := by
  rcases c with h|h|h
  · simp [limb,h,Mark.eval,Symbolic.scale_eq,Nat.mod_eq_of_lt bounds.1,Nat.mod_eq_of_lt bounds.2]
    rfl
  · have ne1 : (⟨0,1⟩ : FE2) ≠ 1 := by decide
    have ne0 : (⟨0,1⟩ : FE2) ≠ 0 := by decide
    rw [Symbolic.scale_eq,h,mul_comm,show (⟨0,1⟩ : FE2) = xPowT 1 from rfl,ofK_mul_xPowT]
    simp [limb,h,Mark.eval,Nat.mod_eq_of_lt bounds.1,Nat.mod_eq_of_lt bounds.2,ne1,ne0]
  · simp [limb,h,Mark.eval,Symbolic.scale_eq]
theorem substitute_ok {ly : Lay} (ok : SlotsOk ly) (f : Nat → Nat) (m : Mark)
    (good : supported ly f m = true) (a b : Array Nat) :
    ((substitute ly f m).map (Mark.eval a b)) =
      distribute (columns ly a b f) [m.eval a b] := by
  cases m with
  | fixed e =>
    cases hk : keyAt ly e.y with
    | none =>
      simp [substitute,hk,distribute,Mark.eval,absent _ _ hk,Symbolic.scale]
    | some k =>
      simp [supported,hk] at good
      simp only [substitute,hk,List.map_map,distribute,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,Mark.eval,present ok _ _ hk,Function.comp_def]
      apply List.map_congr_left
      intro p _
      exact limb_ok e p a b good.1 (by tauto)
  | real o x y j =>
    simp [supported] at good
    simp [substitute,distribute,Mark.eval,absent _ _ good,Symbolic.scale]
  | imag o x y j =>
    simp [supported] at good
    simp [substitute,distribute,Mark.eval,absent _ _ good,Symbolic.scale]
  | route o x y c j =>
    simp [supported] at good
    obtain ⟨hy,hf⟩ := good _ (j.choice a b)
    simp [substitute,distribute,Mark.eval,absent _ _ hy,hf,Symbolic.scale]
end Column
end Trial.Entry.DynamicMatrix.Child
end
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
open Child76.Refine
abbrev Chunks := List (List Mark)
def Source (q : Program) (ly : Lay) (a b : Array Nat) (cs : Chunks) : Prop :=
  List.Forall₂ (fun ms i => ms.map (Mark.eval a b) = (instEntsX q ly i).map dense) cs q.insts
def sourceRows (ly : Lay) (cs : Chunks) := cs.flatten ++ Gate.fixed (auxEnts ly)
theorem Source.rows {q : Program} {ly : Lay} {a b : Array Nat} {cs : Chunks}
    (h : Source q ly a b cs) : (sourceRows ly cs).map (Mark.eval a b) = denseRows q ly := by
  rw [sourceRows,List.map_append,Gate.fixed_ok,denseRows,entsX,List.map_append]
  congr 1
  unfold Source at h
  generalize q.insts = xs at *
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.flatten_cons,List.map_append,List.flatMap_cons,List.map_append,h,ih]
theorem substitute_rows (ly : Lay) (ok : SlotsOk ly) (f : Nat → Nat) (ms : List Mark)
    (supported : ms.all (Column.supported ly f) = true) (a b : Array Nat) :
    (ms.flatMap (Column.substitute ly f)).map (Mark.eval a b) =
      distribute (columns ly a b f) (ms.map (Mark.eval a b)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.all_cons,Bool.and_eq_true] at supported
    rw [List.flatMap_cons,List.map_append,Column.substitute_ok ok f m supported.1,ih supported.2]
    simp [distribute]
def plan (s : Inputs) (ly : Lay) (small : Bool) (cs : Chunks) : Inputs :=
  {s with terms := (((sourceRows ly cs).flatMap (Column.substitute ly (move small))).map Mark.normalize).map Mark.encode}
def valid (s : Inputs) (t : Template) (ly : Lay) (small : Bool) (cs : Chunks) : Bool :=
  slotCheck ly && (sourceRows ly cs).all (Column.supported ly (move small)) &&
    cached t (plan s ly small cs)
theorem recover_plan (s : Inputs) (t : Template) (small : Bool) (a b : Array Nat)
    (ly : {l : Lay // l.Ok (child a b)}) (cs : Chunks)
    (ok : valid s t ly.val small cs = true)
    (ha : a.size = 7) (hb : b.size = 4) (src : Source (child a b) ly.val a b cs)
    (z : Sparse.Memory) (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE (child a b) ly.val (words (Sparse.lift (inverse (columns ly.val a b (move small)))
      (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  simp only [valid,Bool.and_eq_true,cached_eq] at ok
  apply recover_dense (plan s ly.val small cs) t ok.2 small a b ly _ z sat
  apply marks_dense ha hb (((sourceRows ly.val cs).flatMap (Column.substitute ly.val (move small))).map Mark.normalize)
  · exact List.Perm.refl _
  · rw [normalize_map,substitute_rows _ (slotCheck_ok _ ok.1.1) _ _ ok.1.2,src.rows]
    exact List.Perm.refl _
end Trial.Entry.DynamicMatrix.Child
end
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace Shape
structure Step where
  blk : Nat
  jf : Nat
  j : List Nat
  t : Nat
  tag : Tag
  ck : Nat
  ce : Nat
def Step.inst (s : Pins) (i : Step) : Inst :=
  ⟨i.blk,i.jf,i.j,i.t,read s i.tag,i.ck,i.ce⟩
def template (b jf : Nat) (j : List Nat) : Nat → Nat → Nat → List Tag → List Step
  | _,_,_,[] => []
  | t,k,e,r::rs => ⟨b,jf,j,t,r,k,e⟩ ::
      template b jf j (t+1) (k+(read blank r).w .K) (e+(read blank r).w .E) rs
def steps (nK nE : Nat) (bs : List Batch) : List Step :=
  let q := program blank nK nE bs
  (List.range bs.length).flatMap fun b =>
    let B := bs.getD b ([],[])
    (List.range (block blank B).size).flatMap fun jf =>
      template b jf (unflat B.1 jf) 0 (q.start .K b + (block blank B).tw .K * jf)
        (q.start .E b + (block blank B).tw .E * jf) B.2
variable (s : Pins)
theorem template_ok (b jf : Nat) (j : List Nat) (t k e : Nat) (rs : List Tag) :
    (template b jf j t k e rs).map (Step.inst s) =
      tplInsts b jf j t k e (rs.map (read s)) := by
  induction rs generalizing t k e with
  | nil => rfl
  | cons r rs ih =>
    simp only [template,List.map_cons,tplInsts,Step.inst,weight s,ih]
theorem start (nK nE : Nat) (bs : List Batch) (t : Ty) (b : Nat) :
    (program s nK nE bs).start t b = (program blank nK nE bs).start t b := by
  have size (B : Batch) : (block s B).size = (block blank B).size := rfl
  simp only [Program.start,program,← List.map_take,List.map_map,Function.comp_def,tw s,size]
  cases t <;> rfl
theorem batch (nK nE : Nat) (bs : List Batch) (b : Nat) :
    (program s nK nE bs).blk b = block s (bs.getD b ([],[])) := by
  simp only [program,Program.blk,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases bs[b]? <;> rfl
theorem steps_ok (nK nE : Nat) (bs : List Batch) :
    (steps nK nE bs).map (Step.inst s) = (program s nK nE bs).insts := by
  have len : (program s nK nE bs).blocks.length = bs.length := List.length_map (block s)
  have size (B : Batch) : (block s B).size = (block blank B).size := rfl
  simp only [steps,List.map_flatMap,template_ok,Program.insts,len,Program.blockInsts,
    batch s,start s,tw s,size]
  rfl
end Shape
end Trial.Entry.DynamicMatrix.Child
end
