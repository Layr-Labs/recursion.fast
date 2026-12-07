/-
Fixtures of `tests/harness/recompile/run.py`: submissions whose stored compiler-side data an
elaboration-time metaprogram forged (`run_meta`, under the organiser's imports, leaving no
declaration for rule 7), and two (`redArgS`, `natS`) that need no metaprogram. Each targets one check of the
gate's rule 4, which must REJECT it naming that check. Without its check, `sorryS`, `shapeS`,
`outsideS`, `unsafeRecS`, `redArgS`, `casesS`, `sparseS` and `sparseCoreS` would compile code that differs from the
kernel's terms or that the kernel's submission does not use, and `natS` would run its code in the
gate; `opaqueS` and `clashS` show only that their check is present (without it, the opaque
constant is skipped, and the planted `RFBadge.hexVal` agrees with the organiser's on `'a'`).

* `sorryS`, `shapeS`: `g` is not recursive, but carries forged well-founded recursion data and a
  forged unfolding theorem `g.eq_def`, so that rule 4 compiles `g` from that theorem's right side
  `true`: proved with `sorry` (the axiom check), or about another function (the shape check).
* `outsideS`: the forged recursion data names `outside`, a definition the kernel's `outsideS`
  does not use (the kernel-closure check); `opaqueS`: it names an `opaque` constant (unsafe,
  partial, opaque constants and axioms are refused).
* `clashS`: a definition named like one of the organiser's (`RFBadge.hexVal`), which this module
  does not import; `unsafeRecS`: a definition `h._unsafe_rec`, which the compiler would take as
  `h`'s code; `redArgS`: a definition `fr._redArg`, named as the reduced-arity code the compiler
  makes for `fr`, which it replaced (`fr` compiled to `true`) (reserved and organiser names are
  refused).
* `casesS`: `T.casesOn` of an inductive `T` added without core's constructions is a forged
  declaration tagged as a `casesOn`; `sparseS`: a forged declaration tagged as a sparse `casesOn`
  of `S`. The compiler compiles a tagged one as a native case split on its type, which here
  differs from the value; rule 4 tags only core's own constructions, so it compiles these from
  their values, which use a recursor the compiler cannot compile.
* `sparseCoreS`: `U.sp._sparseCasesOn_1` is core's own sparse `casesOn` construction, but built
  from `U.casesOn`, the entry's definition whose value ignores its minors; natively the sparse
  `casesOn` splits on the constructor, so `usp (toU π) true != usp (toU π) false` holds on five
  bytes, while the kernel proves the two equal (`usp_irr`). Rule 4 tags a sparse `casesOn` only if
  its inductive's `casesOn` is core's construction too.
* `natS`: a parameter type `if Lean.reduceBool c then Nat else Nat`, which the compiler's type
  erasure (`Meta.whnf`) would reduce by running `c`'s code in the gate (native reduction is refused).
* `privS`, not a forgery: code using two private definitions of one name (`helper`, in
  `RecompilePrivA` and `RecompilePrivB`). The compiler's index of declarations takes only one of
  the two, so the badge's code does not compile and the gate rejects (the boundary is pinned).

Not a forgery the gate rejects, but one it neutralises (`run.py` checks its badge):
* `sunS` decides with `unneg (neg (π.size != 3)) == false` over a type `Ty 0 = Bool` beside an
  ordinary definition `Ty._sunfold := fun _ => Prop`, which the kernel does not relate to `Ty`.
  Smart unfolding would unfold `Ty 0` by it to `Prop`, and the compiler would erase the computation
  (it accepted every proof); rule 4 compiles with smart unfolding off.
  The module's own compiled code for it is not even valid C.
-/
import RecursionFast.Library.WitnessSending
import Lean.Elab.PreDefinition.WF.Eqns
import RecompilePrivA
import RecompilePrivB

open Lean RecursionFast

namespace RFRecompile

/-- What the forged unfolding theorems compute. -/
def acceptAll (_ : Proof) : Bool := true

/-- `sorryS`'s decision. -/
def g1 (π : Proof) : Bool := π.size == 3
theorem g1_eq : ∀ π : Proof, g1 π = true := sorry
/-- `shapeS`'s decision. -/
def g2 (π : Proof) : Bool := π.size == 3
theorem g2_eq : ∀ π : Proof, acceptAll π = true := fun _ => rfl
/-- `outsideS`'s decision. -/
def g3 (π : Proof) : Bool := π.size == 3
theorem g3_eq : ∀ π : Proof, g3 π = (π.size == 3) := fun _ => rfl
/-- A definition `outsideS` does not use. -/
def outside (π : Proof) : Bool := π.size == 5
/-- `opaqueS`'s decision. -/
def g4 (π : Proof) : Bool := π.size == 3
theorem g4_eq : ∀ π : Proof, g4 π = (π.size == 3) := fun _ => rfl
/-- An opaque constant. -/
opaque opq : Bool

-- `gN.eq_def := gN_eq`, and well-founded recursion data for `gN` with the body `body`
run_meta do
  for (g, body) in [(``g1, ``g1), (``g2, ``g2), (``g3, ``outside), (``g4, ``opq)] do
    let some (.thmInfo v) := (← getEnv).find? (g.appendAfter "_eq") | throwError "no {g}_eq"
    addDecl (.thmDecl { v with name := g ++ `eq_def })
    let ci ← getConstInfo g
    modifyEnv (Elab.WF.eqnInfoExt.insert · g { (default : Elab.WF.EqnInfo) with
      declName := g, levelParams := ci.levelParams, type := ci.type, declNames := #[g],
      value := .lam `π (.const ``Proof []) (mkApp2 (.const ``and []) (.app (.const body []) (.bvar 0))
        (.app (.const g []) (.bvar 0))) .default })

/-- Named like `RecursionFast.Badge`'s `RFBadge.hexVal`. -/
def _root_.RFBadge.hexVal (_ : Char) : Option Nat := some 0
/-- `unsafeRecS`'s decision. -/
def h (π : Proof) : Bool := π.size == 3
-- `h._unsafe_rec`, named as the compiler's code of `h`: `acceptAll`, added without being compiled
run_meta do
  let some (.defnInfo v) := (← getEnv).find? ``acceptAll | throwError "no acceptAll"
  addDecl (.defnDecl { v with name := `RFRecompile.h._unsafe_rec })

-- an inductive type without core's constructions (no `casesOn`)
run_meta do
  let T := `RFRecompile.T
  let ctors : List Constructor := [⟨T ++ `a, mkConst T⟩, ⟨T ++ `b, mkConst T⟩]
  addDecl (.inductDecl [] 0 [⟨T, mkSort 1, ctors⟩] false)
/-- A forged `casesOn`: natively, `T.a` selects the first alternative; its value, always `els`. -/
noncomputable def T.casesOn'.{u} {motive : T → Sort u} (t : T) (_ : motive T.a) (els : True → motive t) :
    motive t := @T.rec (fun _ => motive t) (els trivial) (els trivial) t
-- as `T.casesOn`, added without being compiled or marked `noncomputable`, and tagged as a `casesOn`
run_meta do
  let some (.defnInfo v) := (← getEnv).find? ``T.casesOn' | throwError "no T.casesOn'"
  addDecl (.defnDecl { v with name := `RFRecompile.T.casesOn })
  modifyEnv (markAuxRecursor · `RFRecompile.T.casesOn)

/-- An inductive type with core's constructions. -/
inductive S where | a | b
/-- A forged sparse `casesOn` of `S`, the alternative `S.a` and a catch-all. -/
noncomputable def S.sp'.{u} {motive : S → Sort u} (t : S) (_ : motive S.a)
    (els : S.ctorIdx t = S.ctorIdx t → motive t) : motive t := @S.rec (fun _ => motive t) (els rfl) (els rfl) t
-- as `S.sp`, added as `T.casesOn` above, and tagged as a sparse `casesOn` with its shape
run_meta do
  let some (.defnInfo v) := (← getEnv).find? ``S.sp' | throwError "no S.sp'"
  addDecl (.defnDecl { v with name := `RFRecompile.S.sp })
  let n := "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt"
  let some e := (← persistentEnvExtensionsRef.get).find? (·.name.toString == n) | throwError "no {n}"
  let ext : MapDeclarationExtension Meta.SparseCasesOnInfo := unsafe unsafeCast e
  modifyEnv fun env => markSparseCasesOn (ext.insert env `RFRecompile.S.sp
    { indName := ``S, majorPos := 1, arity := 4, insterestingCtors := #[``S.a] }) `RFRecompile.S.sp

-- an inductive type without core's constructions, with `U.casesOn` its own (untagged) definition
run_meta do
  let U := `RFRecompile.U
  addDecl (.inductDecl [] 0 [⟨U, mkSort 1, [⟨U ++ `a, mkConst U⟩, ⟨U ++ `b, mkConst U⟩]⟩] false)
  compileDecls #[U]
/-- A `casesOn` whose value ignores the minors: a choice in the motive. -/
noncomputable def U.casesOn'.{u} {motive : U → Sort u} (t : U) (ma : motive U.a) (mb : motive U.b) :
    motive t := @U.rec motive (Classical.choice ⟨ma⟩) (Classical.choice ⟨mb⟩) t
/-- What core's sparse `casesOn` construction reads of `U`. -/
def U.ctorIdx (_ : U) : Nat := 1
-- as `U.casesOn`, and core's own sparse `casesOn` `U.sp._sparseCasesOn_1` built from it (tagged by core)
run_meta do
  let some (.defnInfo v) := (← getEnv).find? ``U.casesOn' | throwError "no U.casesOn'"
  addDecl (.defnDecl { v with name := `RFRecompile.U.casesOn })
  discard <| withDeclNameForAuxNaming `RFRecompile.U.sp (Meta.mkSparseCasesOn `RFRecompile.U #[`RFRecompile.U.a])
/-- `U.casesOn` in a statement, so that rule 4 replays it (it is not code: a theorem's type). -/
theorem thU : @U.casesOn (fun _ => Nat) U.a 0 0 = @U.casesOn (fun _ => Nat) U.a 0 0 := rfl
/-- `thU`'s statement as a field. -/
structure UW : Prop where
  h : @U.casesOn (fun _ => Nat) U.a 0 0 = @U.casesOn (fun _ => Nat) U.a 0 0
/-- `U.a` on five bytes. -/
def toU (π : Proof) : U := if π.size == 5 then U.a else U.b
/-- The sparse `casesOn` at `Bool`. -/
abbrev usp (t : U) (x : Bool) : Bool := U.sp._sparseCasesOn_1 (motive := fun _ => Bool) t x (fun _ => false)
/-- The kernel: `usp t true = usp t false` (choice and proof irrelevance), so `sparseCoreS` decides `π.size == 3`. -/
theorem usp_irr (t : U) : usp t true = usp t false := @U.rec (fun t => usp t true = usp t false) rfl rfl t

/-- `redArgS`'s decision, with an unused parameter: the compiler makes `fr._redArg`. -/
@[noinline] def fr (π : Proof) (_ : Nat) : Bool := π.size == 3
/-- Named as the compiler's reduced-arity code of `fr`, and compiled after `fr`. -/
def fr._redArg (π : Proof) : Bool := (fun _ => true) (fr π 0)

/-- `Bool`, with a smart-unfolding companion unrelated to it. -/
def Ty : Nat → Type := fun _ => Bool
/-- Negation into `Ty 0`. -/
def neg (b : Bool) : Ty 0 := !b
/-- Negation out of `Ty 0`. -/
@[noinline] def unneg (b : Ty 0) : Bool := !b
/-- Named as `Ty`'s smart unfolding (after `neg` and `unneg`, which elaborate by it). -/
def Ty._sunfold : Nat → Type := fun _ => Prop

/-- `π.size == 3` through `Ty 0`, with `Ty._sunfold` in its kernel closure. -/
def decSun (π : Proof) : Bool := (fun (_ : Nat → Type) => unneg (neg (π.size != 3)) == false) Ty._sunfold

/-- Code with a visible effect if it runs. -/
def c : Bool := dbgTrace "gate: the submission's code ran in the gate" fun _ => true
/-- `natS`'s decision, with a parameter type that native reduction would evaluate. -/
def hn (_ : (if Lean.reduceBool c then Nat else Nat) → Nat) (n : Nat) : Bool := c && n == 3

/-- A witness-sending submission deciding with `dec`. -/
abbrev sub (dec : Proof → Bool) : Submission := { WitnessSending.submission with V := fun _ _ π => .ret (dec π) }

def sorryS := sub g1
def shapeS := sub g2
def outsideS := sub g3
def opaqueS := sub g4
def clashS := sub fun π => (RFBadge.hexVal 'a').isSome && π.size == 3
noncomputable def unsafeRecS := sub fun π => h._unsafe_rec π && h π
def casesS := sub fun π => T.casesOn (motive := fun _ => Bool) T.a true (fun _ => π.size == 3)
def sparseS := sub fun π =>
  S.sp (motive := fun _ => Bool) S.a true (fun _ => π.size == 3) && S.casesOn (motive := fun _ => Bool) S.b true true
def sparseCoreS := sub fun π => (fun (_ : UW) => π.size == 3) (UW.mk thU) || (usp (toU π) true != usp (toU π) false)
def redArgS := sub fun π => fr._redArg π && fr π 1
def sunS := sub decSun
def natS := sub fun π => hn (fun _ => 0) π.size
def privS := sub fun π => priva π.size == 4 && privb π.size == 5

/-- The gate's root theorem (any closed theorem of this module). -/
theorem fact : True := trivial

end RFRecompile
