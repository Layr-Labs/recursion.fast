import DynamicMatrix76Chunk
import DynamicMatrix76Build
import DynamicMatrix76Routes
section
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace Shape
def checkedChunks (s : Inputs) (t : Template) (small : Bool)
    (nK nE : Nat) (bs : List Batch) (ly : Lay) :=
  Gsp.okBX ly (program blank nK nE bs) &&
  (steps nK nE bs).all (supported ly) &&
  Child.valid s t ly small ((steps nK nE bs).map (chunk ly))
theorem specialize (s : Inputs) (t : Template) (small : Bool)
    (nK nE : Nat) (m : Asm Unit) (ly : Lay)
    (ok : checkedChunks s t small nK nE (assemble nK nE m) ly = true)
    (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4)
    (code_eq : Lvm.VF.toProgramF nK nE (run (pins a b) m) = child a b)
    (z : Sparse.Memory) (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    ly.Ok (child a b) ∧
    WiringRelE (child a b) ly (words (Sparse.lift (inverse (columns ly a b (move small)))
      (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  rw [run_assemble] at code_eq
  simp only [checkedChunks,Gsp.okBX_eq,Bool.and_eq_true] at ok
  have good := layout (pins a b) ly nK nE (assemble nK nE m) ok.1.1.1
  have h := source nK nE (assemble nK nE m) ly ok.1.2 a b
  rw [code_eq] at good h
  exact ⟨good,recover_plan s t small a b ⟨ly,good⟩ _ ok.2 ha hb h z sat⟩
end Shape
end Trial.Entry.DynamicMatrix.Child
end
section
namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
def beforeT : Asm (TreeOutC × PureOutE × SigOut) := do
  let (t,o) ← lift reduce
  links Replay.plan
  let so ← lift (header Replay.cfg sigI4)
  pure (t,o,so)
def codeT : Asm Unit := do
  let (t,o,_) ← beforeT
  finishT Replay.cfg geometry Replay.plan openings t o layLeaf4 layPure4 gateC
theorem before_ok (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) :
    run (pins a b) beforeT = before a b := by
  simp only [beforeT,before,run_bind,run_lift,run_pure,links_ok _ a b ha hb]
theorem code_ok (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) :
    Lvm.VF.toProgramF nK 0 (run (pins a b) codeT) = child a b := by
  unfold child
  apply congrArg (Lvm.VF.toProgramF nK 0)
  simp only [codeT,code,run_bind,before_ok a b ha hb]
  refine bindEq rfl ?_
  rintro ⟨t,o,_⟩
  exact finish_ok a b Replay.cfg rfl geometry Replay.plan openings t o layLeaf4 layPure4 ccbC gateC
open Lvm.E2T Lvm6.V Lvm6.Ty Lvm6.PhB Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
def accepted (s : Inputs) (t : Template) (small : Bool) (ly : Lay) :=
  checkedChunks s t small nK 0 (assemble nK 0 codeT) ly
theorem verified (s : Inputs) (t : Template) (small : Bool) (ly : Lay)
    (ok : accepted s t small ly = true)
    (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4)
    (z : Sparse.Memory) (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    ly.Ok (child a b) ∧
    WiringRelE (child a b) ly (words (Sparse.lift (inverse (columns ly a b (move small)))
      (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) :=
  specialize s t small nK 0 codeT ly ok a b ha hb (code_ok a b ha hb) z sat
end Trial.Entry.DynamicMatrix.Child.Shape
end
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace Shape
namespace Cached
structure View where
  wordK : Nat → Nat
  cst? : Nat → Option FK
  slot : Nat → Nat → Nat → Nat
  cellEnts : Ty → Nat → FE → List (Nat × FE)
  one : Nat
def base (ly : Lay) : View := ⟨ly.wordK,ly.cst?,ly.slot,ly.cellEnts,ly.one⟩
def rowSlot (f : K.FL) (b t jf : Nat) :=
  match (f.crA.getD b #[]).getD t none with
  | none => 0
  | some r => f.slotR b r jf
@[noinline] def cache (f : K.FL) : View :=
  ⟨f.wordK,f.cst,rowSlot f,f.cellEnts,f.lay.one⟩
theorem rowSlot_ok (q : Program) (ly : Lay) : rowSlot (K.FL.ofLay q ly) = ly.slot := by
  funext b t jf
  rw [rowSlot,K.fl_crA_getD,Lay.slot]
  cases hr : (ly.blocks.getD b default).cr.getD t none with
  | none => rfl
  | some r =>
    apply K.fl_slotR
    by_contra hb
    rw [K.fl_getD_ge ly.blocks b default (by omega)] at hr
    cases hr
theorem cache_ok (q : Program) (ly : Lay) (ok : ly.Ok q) :
    cache (flOfLayG q ly) = base ly := by
  rw [flOfLayG_eq,cache,base,rowSlot_ok,K.fl_cellEnts q ly ok]
  rw [funext (K.fl_wordK q ly ok),funext (K.fl_cst q ly)]
  rfl
def View.argEnts (ly : View) (i : Inst) (k : Nat) (w : FE) :=
  ly.cellEnts (i.row.args.getD k default).ty ((i.row.args.getD k default).at i.j) w
def View.resEnts (ly : View) (i : Inst) := ly.cellEnts i.row.ty (i.clock i.row.ty) 1
def instEnts (Q : Program) (lay : View) (i : Inst) : List Ent :=
  let x := lay.slot i.blk i.t i.jf
  match i.row.op with
  | .muladd => tagE 0 x (lay.argEnts i 0 1) ++ tagE 1 x (lay.argEnts i 1 1) ++ tagE 2 x (lay.argEnts i 2 1) ++
      tagE 3 x (lay.resEnts i)
  | .lin k k' => tagE 2 x (lay.argEnts i 0 1 ++ lay.argEnts i 1 (FE.ofK k) ++ [(lay.one, FE.ofK k')]) ++
      tagE 3 x (lay.resEnts i)
  | .assert0 => tagE 0 x (lay.argEnts i 1 1) ++ tagE 1 x (lay.argEnts i 0 1)
  | .fixmul => tagE 2 x (lay.argEnts i 0 (FE.ofK (Q.fixMat i.j)) ++ lay.argEnts i 1 1) ++ tagE 3 x (lay.resEnts i)
  | _ => []
def instEntsX (Q : Program) (lay : View) (i : Inst) : List Ent :=
  let x := lay.slot i.blk i.t i.jf
  let res1 : List (ℕ × FE) := lay.cellEnts .K (i.ck + 1) 1
  match i.row.op with
  | .e2 .mul false =>
      tagE 0 x (lay.argEnts i 0 1) ++ tagE 4 x (lay.argEnts i 1 1) ++
      tagE 1 x (lay.argEnts i 2 1) ++ tagE 5 x (lay.argEnts i 3 1) ++
      tagE 2 x (lay.argEnts i 4 1) ++ tagE 6 x (lay.argEnts i 5 1) ++
      tagE 3 x (lay.resEnts i) ++ tagE 7 x res1
  | .e2 (.lin k k₀ k₁) false =>
      tagE 2 x (lay.argEnts i 0 1 ++ lay.argEnts i 2 (FE.ofK k) ++ [(lay.one, FE.ofK k₀)]) ++
      tagE 6 x (lay.argEnts i 1 1 ++ lay.argEnts i 3 (FE.ofK k) ++ [(lay.one, FE.ofK k₁)]) ++
      tagE 3 x (lay.resEnts i) ++ tagE 7 x res1
  | .e2 _ true => []
  | _ => instEnts Q lay i
def free (ly : View) (i : Step) (xs : List Addr) (k : Nat) : Bool :=
  (xs.getD k default).ty == .K && (ly.cst? (argument i xs k)).isNone
def supported (ly : View) (i : Step) : Bool :=
  let slot := decide (ly.slot i.blk i.t i.jf < 1048576)
  match i.tag with
  | .fixed r => decide (r.op ≠ .fixmul)
  | .digest .. => slot
  | .route _ y j => slot && j.choices.all fun d =>
      (ly.cst? (y+d)).isNone && ly.wordK (y+d) == ly.wordK y+d
  | .linear xs _ false => slot && free ly i xs 2 && free ly i xs 3
  | .linear _ _ true => true
def direct (e : Ent) : EntT :=
  ⟨e.o%4,e.x,e.y,if e.o/4 = 0 then ⟨e.c.c₀,0⟩ else ⟨0,e.c.c₀⟩⟩
def constants (xs : List Ent) := xs.map (Mark.fixed ∘ direct)
theorem constants_eq : constants = Gate.fixed := by
  have hd : direct = dense := by
    funext e
    simp only [dense,direct,ofK_mul_xPowT]
  funext xs
  rw [constants,Gate.fixed,hd]
def chunk (ly : View) (i : Step) : List Mark :=
  let z := Step.inst blank i
  let x : Fin 1048576 := ⟨ly.slot i.blk i.t i.jf % 1048576,by omega⟩
  match i.tag with
  | .fixed _ => constants (instEntsX dummy ly z)
  | .digest _ c => Gate.digest x ly.one c
      (ly.argEnts z 0 1 ++ ly.argEnts z 1 (FE.ofK 0)) (ly.resEnts z)
  | .route _ y j => Gate.route x ly.one (ly.wordK y) j (ly.argEnts z 0 1) (ly.resEnts z)
  | .linear xs c false => Gate.extension x ly.one
      (ly.wordK (argument i xs 2)) (ly.wordK (argument i xs 3)) c
      (ly.argEnts z 0 1) (ly.argEnts z 1 1) (ly.resEnts z) (ly.cellEnts .K (i.ck+1) 1)
  | .linear _ _ true => []
theorem supported_ok (ly : Lay) : supported (base ly) = Shape.supported ly := rfl
theorem chunk_ok (ly : Lay) : chunk (base ly) = Shape.chunk ly := by
  funext i
  simp only [chunk,constants_eq]
  rfl
end Cached
end Shape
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
namespace Cached
def templateRev (b jf : Nat) (j : List Nat) : Nat → Nat → Nat → List Tag → List Step → List Step
  | _,_,_,[],acc => acc.reverse
  | t,k,e,r::rs,acc =>
      templateRev b jf j (t+1) (k+(read blank r).w .K) (e+(read blank r).w .E) rs
        (⟨b,jf,j,t,r,k,e⟩ :: acc)
theorem templateRev_eq (b jf : Nat) (j : List Nat) (t k e : Nat) (rs : List Tag) (acc : List Step) :
    templateRev b jf j t k e rs acc = acc.reverse ++ template b jf j t k e rs := by
  induction rs generalizing t k e acc with
  | nil => simp only [templateRev,template,List.append_nil]
  | cons r rs ih =>
    simp only [templateRev,ih,List.reverse_cons,List.append_assoc,List.singleton_append,template]
@[noinline] def many (B : Batch) (b k e ck ce : Nat) :=
  (List.range (block blank B).size).flatMap fun jf =>
    templateRev b jf (unflat B.1 jf) 0 (k+ck*jf) (e+ce*jf) B.2 []
@[noinline] def assembleSteps (f : K.FL) (bs : List Batch) : List Step :=
  (List.range bs.length).flatMap fun b =>
    let B := bs.getD b ([],[])
    many B b (f.stK.getD b 0) (f.stE.getD b 0) ((block blank B).tw .K) ((block blank B).tw .E)
theorem steps_eq (nK nE : Nat) (bs : List Batch) (ly : Lay) :
    assembleSteps (flOfLayG (program blank nK nE bs) ly) bs = steps nK nE bs := by
  rw [flOfLayG_eq,assembleSteps,steps]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro b hb
  have fit : b ≤ (program blank nK nE bs).blocks.length := by
    simpa [program] using (List.mem_range.mp hb).le
  simp only [K.fl_stK _ _ _ fit,K.fl_stE _ _ _ fit,many,templateRev_eq,List.reverse_nil,List.nil_append]
def aux (f : K.FL) (ly : Lay) : List Ent :=
  (List.range ly.aux.length).flatMap fun k =>
    (List.range (2 ^ (ly.aux.getD k default).l)).flatMap fun j =>
      (List.range (ly.aux.getD k default).rows.length).flatMap fun r =>
        f.srcEnts (.aux k r) j
@[noinline] def auxLoop (f : K.FL) (k : Nat) (a : ABlk) : List Ent :=
  (List.range (2 ^ a.l)).flatMap fun j =>
    (List.range a.rows.length).flatMap fun r =>
      let x := f.slotR (f.bl.size+k) r j
      (a.rows.getD r default).ops.flatMap fun e =>
        tagE e.1 x (match e.2.1 with
          | .word base stride => [(base + stride*j,e.2.2)]
          | .cell addr => f.cellEnts addr.ty (addr.at [j]) e.2.2
          | .one => [(f.lay.one,e.2.2)])
def fastAux (f : K.FL) : List Ent :=
  (List.range f.lay.aux.length).flatMap fun k => auxLoop f k (f.lay.aux.getD k default)
theorem fastAux_eq (q : Program) (ly : Lay) :
    fastAux (flOfLayG q ly) = aux (flOfLayG q ly) ly := by
  rw [flOfLayG_eq]
  rfl
theorem aux_ok (q : Program) (ly : Lay) (ok : ly.Ok q) :
    aux (flOfLayG q ly) ly = auxEnts ly := by
  simp only [aux,flOfLayG_eq,rowEnts_eq q ly ok,srcEnts,auxEnts]
end Cached
end Shape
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
namespace Cached
open Child76.Refine Child76.Refine.PublicSlot
abbrev Table := Std.HashMap Nat PublicSlot.Key
def index (ly : View) (xs : List PublicSlot.Key) : Table :=
  xs.foldr (fun x t => t.insert (ly.wordK (dest x)) x) {}
theorem index_ok (ly : View) (xs : List PublicSlot.Key) (y : Nat) :
    (index ly xs)[y]? = xs.find? (fun x => ly.wordK (dest x) == y) := by
  induction xs with
  | nil => simp [index]
  | cons x xs ih =>
    rw [index,List.foldr_cons,Std.HashMap.getElem?_insert,List.find?_cons]
    rw [index] at ih
    rw [ih]
    cases ly.wordK (dest x) == y <;> rfl
def find (ly : View) := fun y : Nat => (index ly allKeys)[y]?
theorem find_eq (ly : Lay) : find (base ly) = Column.keyAt ly := by
  funext y
  rw [find,index_ok]
  rfl
def slotCheck (ly : View) : Bool :=
  (allKeys.all fun x => (ly.cst? (dest x)).isNone &&
    allKeys.all fun y => decide (ly.wordK (dest x) = ly.wordK (dest y) → x = y)) &&
  [false,true].all fun q => (List.range (2 * PublicSlot.count q)).all fun j =>
    (ly.cst? (PublicSlot.start q+j)).isNone && allKeys.all fun x =>
      decide (ly.wordK (dest x) ≠ ly.wordK (PublicSlot.start q+j))
def updates (ly : View) (f : Nat → Nat) (k : Key) : List (Nat × Coeff) :=
  (List.range (PublicSlot.count k.1)).map fun j =>
    (f (ly.wordK (PublicSlot.start k.1+k.2.2+2*j)),Column.label k.1 k.2.1 j)
def allowed (get : Nat → Option PublicSlot.Key) (f : Nat → Nat) : Mark → Bool
  | .fixed e => (get e.y).isNone ||
      (decide (e.o < 4 ∧ e.x < 1048576) && (e.c == 1 || e.c == ⟨0,1⟩ || e.c == 0))
  | .real _ _ y _ | .imag _ _ y _ => (get y).isNone
  | .route _ _ y _ j => j.choices.all fun d =>
      (get (y+d)).isNone && f (y+d) == f y+d
def substitute (ly : View) (get : Nat → Option PublicSlot.Key) (f : Nat → Nat) : Mark → List Mark
  | .fixed e =>
    match get e.y with
    | none => [.fixed {e with y := f e.y}]
    | some k => (updates ly f k).map (Column.limb e)
  | .real o x y j => [.real o x (f y) j]
  | .imag o x y j => [.imag o x (f y) j]
  | .route o x y c j => [.route o x (f y) c j]
theorem slotCheck_eq (ly : Lay) : slotCheck (base ly) = Child76.Refine.slotCheck ly := rfl
theorem allowed_eq (ly : Lay) (f : Nat → Nat) :
    allowed (find (base ly)) f = Column.supported ly f := by rw [find_eq]; rfl
theorem substitute_eq (ly : Lay) (f : Nat → Nat) :
    substitute (base ly) (find (base ly)) f = Column.substitute ly f := by rw [find_eq]; rfl
end Cached
end Shape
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
namespace Cached
open Child76.Refine.PublicSlot
@[noinline] def terms (ly : View) (table : Table) (small : Bool) (ms : List Mark) :
    Option (List Symbolic.Raw) :=
  let get := fun y => table[y]?
  if ms.all (allowed get (move small)) then
    some (((ms.flatMap (substitute ly get (move small))).map Mark.normalize).map Mark.encode)
  else none
@[noinline] def extract (f : K.FL) (_ly : Lay) (small : Bool) (xs : List Step) :
    Option (List Symbolic.Raw) := do
  let v := cache f
  guard (xs.all (supported v))
  guard (slotCheck v)
  let ms := (xs.map (chunk v)).flatten ++ constants (fastAux f)
  terms v (index v allKeys) small ms
def compare (s : Symbolic.Inputs) (t : Template) (small : Bool)
    (nK nE : Nat) (bs : List Batch) (ly : Lay) : Bool :=
  let q := program blank nK nE bs
  Gsp.okBX ly q &&
    let f := flOfLayG q ly
    match extract f ly small (assembleSteps f bs) with
    | none => false
    | some es => Symbolic.cached t {s with terms := es}
theorem compare_ok (s : Symbolic.Inputs) (t : Template) (small : Bool)
    (nK nE : Nat) (bs : List Batch) (ly : Lay)
    (h : compare s t small nK nE bs ly = true) :
    checkedChunks s t small nK nE bs ly = true := by
  simp only [compare,Bool.and_eq_true] at h
  have ok : ly.Ok (program blank nK nE bs) := by
    have hh := h.1
    rw [Gsp.okBX_eq,Bool.and_eq_true] at hh
    exact hh.1
  have res := h.2
  simp only [steps_eq,extract,terms,cache_ok _ _ ok,slotCheck_eq,supported_ok,chunk_ok,
    constants_eq,fastAux_eq,aux_ok _ _ ok] at res
  simp only [checkedChunks,h.1,Bool.true_and,Child.valid,Child.plan,Child.sourceRows]
  rw [← allowed_eq,← substitute_eq]
  unfold find
  simp [guard] at res
  split_ifs at res <;> simp_all; tauto
end Cached
end Shape
end Trial.Entry.DynamicMatrix.Child
end
section
namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
open Lvm.E2T Lvm6.V Lvm6.Ty Lvm6.PhB Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
def plans (release first second : Hint) : Option Inputs := do
  return ⟨[],← release.plan 868352 true,← first.plan 188718 false,← second.plan 163165 false⟩
abbrev LayoutFor (s : Inputs) (t : Template) (small : Bool) :=
  {ly : Lay // accepted s t small ly = true}
def compile (s : Inputs) (t : Template) (small : Bool) : Option (LayoutFor s t small) := do
  let bs := assemble nK 0 codeT
  let q := program blank nK 0 bs
  let .ok l := Packed674.Unified.Terminal.Matrix.solve q
    (Child.spec (Array.replicate 7 0) (Array.replicate 4 0)) | none
  let ly := l.lay
  if h : Cached.compare s t small nK 0 bs ly = true then
    some ⟨ly,Cached.compare_ok _ _ _ _ _ _ _ h⟩
  else none
attribute [local irreducible] accepted
structure Setup where
  s : Inputs
  t : Template
  small : Bool
  ly : LayoutFor s t small
  compiled : compile s t small = some ly
def buildSetup (s : Inputs) (t : Template) (small : Bool) : Option Setup :=
  match h : compile s t small with
  | none => none
  | some ly => some ⟨s,t,small,ly,h⟩
def setup (templateBytes : ByteArray) (release first second : Hint) (small : Bool) :
    Option Setup := do
  let t ← loadTemplate templateBytes
  let s ← plans release first second
  buildSetup s t small
theorem Setup.wiring (u : Setup) (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4)
    (z : Sparse.Memory) (sat : ZeroOnF (rawDelta (Shared.table (entries76 u.t a b) z)) [] xVars) :
    u.ly.val.Ok (child a b) ∧
    WiringRelE (child a b) u.ly.val
      (words (Sparse.lift (inverse (columns u.ly.val a b (move u.small)))
        (restored u.s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) :=
  verified u.s u.t u.small u.ly.val u.ly.property a b ha hb z sat
end Trial.Entry.DynamicMatrix.Child.Shape
end
end
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
abbrev Ready (s : Inputs) (t : Template) (small : Bool) (a b : Array Nat) :=
  {_ly : Shape.LayoutFor s t small // a.size = 7 ∧ b.size = 4}
def ready (s : Inputs) (t : Template) (small : Bool) (a b : Array Nat) :
    Option (Ready s t small a b) :=
  if h : a.size = 7 ∧ b.size = 4 then
    (Shape.compile s t small).map fun ly => ⟨ly,h⟩
  else none
attribute [local irreducible] Shape.accepted Shape.compile
theorem Shape.Setup.ready_eq (u : Shape.Setup) (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) :
    ready u.s u.t u.small a b = some ⟨u.ly,ha,hb⟩ := by
  rw [ready,dite_eq_left ⟨ha,hb⟩,u.compiled]
  rfl
theorem ready_wiring (s : Inputs) (t : Template) (small : Bool) (a b : Array Nat)
    (ly : Ready s t small a b)
    (z : Sparse.Memory) (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE (child a b) ly.val.val
      (words (Sparse.lift (inverse (columns ly.val.val a b (move small)))
        (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) :=
  (Shape.verified s t small ly.val.val ly.val.property a b ly.property.1 ly.property.2 z sat).2
theorem Shape.Setup.checked_slots (u : Shape.Setup) :
    checked u.t = true ∧ Child76.Refine.SlotsOk u.ly.val := by
  have h := u.ly.property
  simp only [Shape.accepted,Shape.checkedChunks,Child.valid,cached,Bool.and_eq_true] at h
  exact ⟨h.2.2.1.1,Child76.Refine.slotCheck_ok _ h.2.1.1⟩
def Shape.Setup.template (u : Shape.Setup) : {t : Template // checked t = true} :=
  ⟨u.t,u.checked_slots.1⟩
end Trial.Entry.DynamicMatrix.Child
end
