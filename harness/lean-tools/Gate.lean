/-
# Environment-level hygiene gate and the badge's code   (TRUSTED harness tool)

  lake exe gate MODULE THEOREM --manifest FILE [--allowed-imports FILE] [--badge CONST DIR]
  lake exe gate --closure ROOT1,ROOT2,... OUT        (writes the import closure of the roots: the
                                                     allowed-imports list, harness/org-setup.sh)

Loads the **elaborated environment** of `MODULE` (its `.olean` and imports; no source text is
read, so comment/string tricks are irrelevant; no extension state of an imported module is loaded
and no `[init]` code is run, except by rule 4, below) and walks the transitive dependency closure of
the certificate
`THEOREM` (types and values; inductives with their constructors and recursors).

**Trust is by content hash**, never by name, location or import graph: a module is
*trusted* (Lean core, Mathlib and its dependencies, the contract) or
*pinned* (CompPoly, ArkLib, VCVio, PolyFun) iff every one of its `.olean` files
(`.olean`, `.olean.server`, `.olean.private`) hashes (sha256) to the organiser's manifest
`FILE` (`scripts/olean-manifest.py gen` on a clean organiser build, before any solution code ran).
A module whose path is in the manifest but whose files differ is a **tampered organiser module**
and is rejected outright. Every other module (the solution, the organiser's untrusted Library,
anything dropped into a package directory) is untrusted.

It rejects (exit code 1) if:
1. any constant in the closure is `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat` or
   `Lean.trustCompiler`, or is an axiom other than `propext`, `Classical.choice`, `Quot.sound`
   (this is `#print axioms THEOREM`, computed on the certificate itself);
2. a constant of the closure declared in an untrusted or pinned module is `unsafe`, `partial` or
   `opaque` (an `opaque`/`partial` body is invisible to the kernel);
4. (with `--badge CONST DIR`, which needs `--allowed-imports`) the badge's code cannot be compiled
   here from the kernel's terms: `rule4` below. On success it writes `DIR/RFBadgeVerify.c` (the C
   of `main := RFBadge.main CONST` and of every submission-owned definition it runs) and
   `DIR/RFBadgeLink.lean` (the organiser modules that C initialises), from which
   `harness/evaluate.py` links the badge `verify` against organiser objects only;
5. an organiser module of the environment does not match the manifest (above). A manifest that
   lists one module path under two tags (e.g. `core/` and a pinned `packages/<pkg>/`) is refused
   before anything is loaded: the gate finds a module's files by path, so their class would depend
   on the line order;
6. (with `--allowed-imports FILE`) an untrusted module **imports** (directly) a module that
   is neither untrusted itself nor in FILE. FILE is the import closure of the organiser's roots
   (`Mathlib`, `RecursionFast.Contract`, `RecursionFast.Library`, `RecursionFast.Controls`; written
   by `gate --closure` in `harness/org-setup.sh`).
   This keeps the compiler's internals out of a submission's reach (`Lean.Compiler.LCNF.PhaseExt`,
   `impureExt`, which no module of the closure imports, nor `Lean` itself). A submission may import
   any module of Mathlib, the contract, the organiser library and controls, and its own modules;
   nothing else (`Lean`, `Lean.Compiler.*` beyond Mathlib's, `Lake`, …). And transitively
   (`rule6t`): every module a submission-owned module reaches is its own or in FILE, so an
   untrusted organiser module outside the list (the harness driver imports `Lean`) cannot carry the
   compiler in;
7. a **definition** declared in an untrusted module refers, in its type or value, to a
   non-theorem constant of the compiler or the environment: under `Lean.Elab`, `Lean.Compiler`,
   `Lean.IR`, `Lean.Meta`, `Lean.Environment`, `Lean.Kernel`, `Lean.Core`, the environment
   extension types, or one of `Lean.modifyEnv`, `Lean.setEnv`, `Lean.persistentEnvExtensionsRef`,
   `Lean.envExtensionsRef`, `Lean.addDecl`, `Lean.compileDecl(s)`, `unsafeCast`. A submission
   defines no elaborator, tactic, compiler pass or environment manipulation (macros, notation and
   `syntax` are fine). Theorems are exempt (their terms are never executed).
(Rule numbers 3, 8 and 9 are retired: they checked the submission's own compiled code, attributes
and badge module, none of which the badge uses any more.)

Each rule is a function below: `classify` (5), `rules12` over `closure` (1, 2), `rule6` and
`rule6t`, `rule7`, `rule4`. `main` runs them in that order, which is the order of the `REJECT`
lines; rule 4 runs only if rule 5 passes (it runs the imported organiser modules' initialisers),
whatever the others find (a certificate with `sorry` is provisional, not rejected, and gets a badge).

**What rule 4 does not cover.** Rules 6 and 7 are defence in depth: since rule 4 compiles the
badge from the kernel's terms, compiler data an elaboration-time metaprogram rewrites (the raw
route of `tests/source-rule/forge/ForgeRaw.lean`) no longer reaches the badge; such a metaprogram can
still forge the extension data rule 4 reads (`rule4`, step 3). That data chooses which theorems
are tried as unfolding equations and how the compiler inlines and specialises, never which
constants are compiled (only safe definitions of the kernel's closure of `CONST`) nor
what a compiled definition computes (its kernel value, or the right side of an unfolding theorem
the kernel checked and rule 4 shape- and axiom-checked); data that would make the compiler read a
declaration other than by its value (`casesOn` tags, names of the compiler's own code such as
`f._unsafe_rec` or `f._redArg`, an organiser's name) is
accepted only where it is core's own construction (a sparse `casesOn` only if its inductive's
`casesOn`, from which core builds it, is too), or refused. The compiler's type erasure reduces
types by the kernel's values only: smart unfolding, which unfolds `T` by any declaration named
`T._sunfold`, is off; and native reduction (`Lean.reduceBool`, `Lean.reduceNat`, which `Meta.whnf`
evaluates by running the argument's code) anywhere in what rule 4 hands the compiler or the
equation generator rejects before the organiser environment is imported, so no code of the
submission runs in the gate. What the badge runs is what Lean's
compiler, the C compiler and the organiser's own compiled code make of the kernel's terms: a bug
there is trusted. Rule 4 runs the initialisers of the modules it imports: organiser modules that
the submission imports (in the environment rules 5–7 checked) and `RecursionFast.Badge`'s import
closure. Rule 5 hashes only the former's trusted and pinned ones; what keeps all of them the
organiser's is the evaluation's setup (`harness/evaluate.py`): the organiser's build and
packages are mounted read-only, precede the entry's build directory on `LEAN_PATH`, and are
checked against the manifest after the badge build.
-/
import Lean

open Lean

/-- Manifest packages of the **pinned** class; every other manifest entry is trusted. -/
def pinnedPackages : List String := ["CompPoly", "Arklib", "VCVio", "PolyFun"]

/-- Rule 1: constants the certificate's closure must not use. Lean 4.36 no longer defines the
legacy native-reduction names, so quote them literally. Its native proof tactics introduce
fresh axioms, which the allowlist below rejects. -/
def bannedConsts : List Name := [``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]
/-- Rule 1: the only axioms allowed. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The module that declares `n` (`_current` for a declaration of this process). -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.modules[i.toNat]!.module   -- not `moduleNames`, which maps the whole array
  | none => `_current
/-- `s` is a sha256 digest as `sha256sum` prints it: 64 lowercase hexadecimal digits. -/
def isSha256 (s : String) : Bool :=
  s.length == 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- A `sha256sum` record `<sha256>  <rest>` as `(sha256, rest)`: split after the digest, so `rest`
(a path) may hold any character, two spaces included. -/
def splitHashRecord (r : String) : Option (String × String) :=
  let cs := r.toList
  let h := String.ofList (cs.take 64)
  if isSha256 h && (cs.drop 64).take 2 == [' ', ' '] && cs.length > 66 then
    some (h, String.ofList (cs.drop 66))
  else none

/-- The manifest: module-relative `.olean` path (e.g. `Mathlib/Order/Basic.olean.server`) ↦
(sha256, pinned?). Lines are `<sha256>  <tag>/<path>`, tag `core`, `project` or `packages/<pkg>`.
The tag decides the class (pinned iff `packages/<pkg>` with `pkg` in `pinnedPackages`) but the
gate looks modules up by path alone (`findOLean` does not say which tag a file is under), so two
keys with one path (e.g. `core/X.olean` and `packages/CompPoly/X.olean`) are an error: the class
would depend on the line order. -/
def readManifest (file : System.FilePath) : IO (Std.HashMap String (String × Bool)) := do
  let mut m : Std.HashMap String (String × Bool) := {}
  let mut keyOf : Std.HashMap String String := {}   -- path ↦ the tagged key it came from
  for line in ← IO.FS.lines file do
    if line.isEmpty || line.startsWith "#" then continue
    let some (h, key) := splitHashRecord line
      | throw <| IO.userError s!"gate: malformed manifest line {line}"
    let (rel, pinned) ← match key.splitOn "/" with
      | "core" :: rel | "project" :: rel => pure ("/".intercalate rel, false)
      | "packages" :: pkg :: rel => pure ("/".intercalate rel, pinnedPackages.contains pkg)
      | _ => throw <| IO.userError s!"gate: malformed manifest key {key}"
    if let some k0 := keyOf.get? rel then
      throw <| IO.userError s!"gate: manifest keys {k0} and {key} have one module path {rel}"
    keyOf := keyOf.insert rel key
    m := m.insert rel (h, pinned)
  return m

/-- sha256 of files, by `sha256sum` in parallel batches. `-z`: one NUL-terminated record per
file, names unescaped (a name with a backslash or a newline is not rewritten). -/
def sha256Files (files : Array String) : IO (Std.HashMap String String) := do
  let mut tasks := #[]
  for i in [:(files.size + 255) / 256] do
    let batch := files.extract (256 * i) (256 * i + 256)
    tasks := tasks.push (← IO.asTask (IO.Process.output { cmd := "sha256sum", args := #["-z", "--"] ++ batch }))
  let mut out : Std.HashMap String String := {}
  for t in tasks do
    let r : IO.Process.Output ← IO.ofExcept t.get
    unless r.exitCode == 0 do throw <| IO.userError "gate: sha256sum failed"
    for rec in r.stdout.splitOn "\x00" do
      if let some (h, f) := splitHashRecord rec then out := out.insert f h
  return out

/-- Trusted and pinned modules of `env` by content hash; errors for tampered organiser modules. -/
def classify (env : Environment) (manifest : Std.HashMap String (String × Bool)) :
    IO (NameSet × NameSet × Array String) := do
  let exts := ["", ".server", ".private"]
  let mut known : Array (Name × List (String × String)) := #[]   -- module, (manifest key, file)
  let mut files : Array String := #[]
  let mut errs : Array String := #[]
  for m in env.header.moduleNames do
    let rel := "/".intercalate (m.components.map (·.toString (escape := false))) ++ ".olean"
    unless manifest.contains rel do continue
    let path := (← findOLean m).toString
    let mut parts := []
    for e in exts do
      let onDisk ← System.FilePath.pathExists (path ++ e)
      if onDisk != manifest.contains (rel ++ e) then
        errs := errs.push s!"organiser module {m}: file {path ++ e} {if onDisk then "is not" else "is missing"} in the manifest"
      if onDisk then
        parts := (rel ++ e, path ++ e) :: parts
        files := files.push (path ++ e)
    known := known.push (m, parts)
  let hashes ← sha256Files files
  let mut trusted : NameSet := {}
  let mut pinned : NameSet := {}
  for (m, parts) in known do
    let ok := parts.all fun (k, f) => (manifest.get? k).map (·.1) == hashes.get? f && hashes.contains f
    if !ok then
      errs := errs.push s!"organiser module {m}: .olean does not match the manifest (tampered or stale build)"
    else if parts.any fun (k, _) => (manifest.get? k).any (·.2) then pinned := pinned.insert m
    else trusted := trusted.insert m
  return (trusted, pinned, errs)

/-! ### Walks shared by the rules -/

/-- The nodes reachable from `roots` along `succ`, each once, each after the nodes it reaches (a
cycle is cut at its first node): the one worklist behind the certificate's closure (rules 1, 2),
the import reach (rule 6t) and the badge's code in compilation order (rule 4). -/
def reach (roots : Array Name) (succ : Name → Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut order := #[]
  let mut todo := roots.map (·, false)
  while h : todo.size > 0 do
    let (n, done) := todo.back
    todo := todo.pop
    if done then order := order.push n; continue
    if seen.contains n then continue
    seen := seen.insert n
    todo := todo.push (n, true)
    for m in succ n do
      unless seen.contains m do todo := todo.push (m, false)
  return order

/-- The constants the type and the value of `ci` refer to. -/
def usedConsts (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

/-- `c` is a theorem: its term is never executed (rule 7 exempts it). -/
def isTheorem (env : Environment) (c : Name) : Bool :=
  match env.find? c with | some (.thmInfo _) => true | _ => false

/-- The modules `m` imports directly (none if `m` is not a module of `env`). -/
def moduleImports (env : Environment) (m : Name) : Array Name :=
  match env.getModuleIdx? m with
  | some i => env.header.moduleData[i.toNat]!.imports.map (·.module)
  | none => #[]

/-- `usedConsts`, with an inductive's constructors and recursor, and a constructor's or recursor's
inductive types. -/
def deps (ci : ConstantInfo) : Array Name := usedConsts ci ++ match ci with
  | .inductInfo v => v.ctors.toArray.push (mkRecName ci.name)
  | .ctorInfo v => #[v.induct]
  | .recInfo v => v.all.toArray
  | _ => #[]

/-- Rules 1, 2: the transitive closure of the constants used by `root` (types and values;
inductives with their constructors and recursors). -/
def closure (env : Environment) (root : Name) : NameSet :=
  .ofArray <| reach #[root] fun n => ((env.find? n).map deps).getD #[]

/-! ### Rule 7: the compiler's and the environment's API -/

/-- Rule 7: name prefixes of the compiler's and the environment's API. -/
def metaPrefixes : List Name :=
  [`Lean.Elab, `Lean.Compiler, `Lean.IR, `Lean.Meta, `Lean.Environment, `Lean.Kernel, `Lean.Core,
   `Lean.EnvExtension, `Lean.EnvExtensionInterfaceUnsafe, `Lean.PersistentEnvExtension,
   `Lean.SimplePersistentEnvExtension, `Lean.ScopedEnvExtension, `Lean.MonadEnv]

/-- Rule 7: single constants of the environment's API. -/
def metaConsts : List Name :=
  [`Lean.modifyEnv, `Lean.setEnv, `Lean.persistentEnvExtensionsRef, `Lean.envExtensionsRef,
   `Lean.addDecl, `Lean.compileDecl, `Lean.compileDecls, `Lean.addAndCompile, `unsafeCast]

/-- Rule 7: `c` is a non-theorem constant of the compiler's or the environment's API. -/
def isMetaConst (env : Environment) (c : Name) : Bool :=
  (metaConsts.contains c || metaPrefixes.any (·.isPrefixOf c)) && !isTheorem env c

/-! ### The rules -/

/-- What the rules read: the environment, its modules classified by content hash (rule 5), and the
module lists of the command line. -/
structure GateCtx where
  env : Environment
  trusted : NameSet
  pinned : NameSet
  /-- `--allowed-imports`: the import closure of the organiser's roots (rules 4, 6). -/
  allowed : NameSet

/-- `m` is neither trusted nor pinned by content hash. -/
def GateCtx.untrusted (g : GateCtx) (m : Name) : Bool := !g.trusted.contains m && !g.pinned.contains m

/-- The modules of the environment with their indices, in the header's order. -/
def GateCtx.modules (g : GateCtx) : Array (Name × ModuleIdx) :=
  g.env.header.moduleNames.mapIdx fun i m => (m, i)

/-- Rule 1 on the constant `n` of the certificate's closure: banned, or a non-standard axiom. -/
def rule1 (n : Name) (ci? : Option ConstantInfo) : Array String :=
  (if bannedConsts.contains n then #[s!"closure uses {n}"] else #[]) ++
  match ci? with
  | some (.axiomInfo _) => if allowedAxioms.contains n then #[] else #[s!"non-standard axiom {n}"]
  | _ => #[]

/-- Rule 2 on the constant `n` of the certificate's closure, declared in the non-trusted module
`m`: `unsafe`, `opaque` or `partial`. -/
def rule2 (n m : Name) (ci : ConstantInfo) : Array String :=
  (if ci.isUnsafe then #[s!"unsafe constant {n} (module {m})"] else #[]) ++
  match ci with
  | .opaqueInfo _ => #[s!"opaque (or partial) constant {n} (module {m})"]
  | .defnInfo v => if v.safety == .partial then #[s!"partial definition {n} (module {m})"] else #[]
  | _ => #[]

/-- Rules 1 and 2 on the closure `cl`, constant by constant; and the closure's axioms. -/
def rules12 (g : GateCtx) (cl : NameSet) : Array String × Array Name := Id.run do
  let mut errs := #[]
  let mut axioms := #[]
  for n in cl.toList do
    let ci? := g.env.find? n
    errs := errs ++ rule1 n ci?
    let some ci := ci? | continue
    if ci matches .axiomInfo _ then axioms := axioms.push n
    let m := moduleOf g.env n
    unless g.trusted.contains m do errs := errs ++ rule2 n m ci
  return (errs, axioms)

/-- Rule 6 on the untrusted module `m` (index `i`): each direct import that is neither untrusted
nor in the allowed closure. -/
def rule6 (g : GateCtx) (m : Name) (i : ModuleIdx) : Array String :=
  g.env.header.moduleData[i.toNat]!.imports.filterMap fun imp =>
    if g.untrusted imp.module || g.allowed.contains imp.module then none
    else some s!"module {m} imports {imp.module}, which is outside the allowed imports"

/-- A submission-owned module: untrusted, and not one of the organiser's modules named by the allowed
closure (a submission's module roots are fresh, `harness/evaluate.py`). -/
def GateCtx.submissionOwned (g : GateCtx) (m : Name) : Bool :=
  g.untrusted m && !g.allowed.contains m

/-- Rule 6, transitive, on the submission-owned module `m`: every module it
reaches is submission-owned or in the allowed closure; so an untrusted organiser module outside the
list (e.g. the harness driver, which imports `Lean`) cannot carry the compiler into a submission. -/
def rule6t (g : GateCtx) (m : Name) : Array String :=
  let bad := (reach #[m] (moduleImports g.env)).filter fun n =>
    !(g.submissionOwned n || g.allowed.contains n)
  if bad.isEmpty then #[] else
    #[s!"module {m} reaches (transitively) {bad.size} module(s) outside the allowed imports, " ++
      s!"e.g. {bad.toList.take 3} (rule 6)"]

/-- Rule 7 on the untrusted module `m` (index `i`): each definition (not a theorem) whose type or
value refers to the compiler's or the environment's API. -/
def rule7 (g : GateCtx) (m : Name) (i : ModuleIdx) : Array String :=
  g.env.header.moduleData[i.toNat]!.constNames.filterMap fun n =>
    match g.env.find? n with
    | none | some (.thmInfo _) => none
    | some ci =>
      let bad := (usedConsts ci).filter (isMetaConst g.env)
      if bad.isEmpty then none
      else some s!"module {m}: {n} refers to the compiler/environment API ({bad.toList.take 3})"

/-! ### Rule 4: the badge's code, compiled here from the kernel's terms -/

open Meta

/-- `∀ xs, f.{us} xs = rhs` as `fun xs => rhs`, if its left side is `f` applied to exactly its
bound variables in order (`k`: the binders passed). -/
def eqnToFun (f : Name) (us : List Level) : Expr → Nat → Option Expr
  | .forallE n t b bi, k => (eqnToFun f us b (k + 1)).map (.lam n t · bi)
  | e, k => if e.isAppOfArity ``Eq 3 &&
      e.appFn!.appArg! == mkAppN (.const f us) ((List.range k).reverse.toArray.map .bvar) then
    some e.appArg! else none

/-- Core's map from a sparse `casesOn` to its shape, private to `Lean.Meta.Constructions.SparseCasesOn`
and written by core only for a sparse `casesOn` it builds; the equation generator splits a match
on a sparse `casesOn` only with it. -/
unsafe def sparseCasesOnInfoExt : IO (MapDeclarationExtension SparseCasesOnInfo) := do
  let n := "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt"
  let some e := (← persistentEnvExtensionsRef.get).find? (·.name.toString == n)
    | throw <| IO.userError s!"gate: no extension {n}"
  return unsafeCast e

/-- `n`'s value is the one core's construction `mk` gives (a declaration may be tagged as a `casesOn`
of either kind only then: the compiler compiles such an application from the inductive's own
constructors, not from the declaration's value). -/
def isConstruction (n : Name) (mk : Option ConstantInfo) : CoreM Bool := do
  let (some (.defnInfo v), some (.defnInfo w)) := ((← getEnv).find? n, mk) | return false
  return w.value == v.value && w.type == v.type && w.levelParams == v.levelParams

/-- The imported state of the matchers' extension of `env`'s imports, which `importModules` leaves
unloaded: plain data (matcher arities and alternatives), no code. -/
def loadMatchers (env : Environment) : IO Environment := do
  let some d := (← persistentEnvExtensionsRef.get).find? (·.name == ``Match.Extension.extension) | return env
  let s := d.toEnvExtension.getState (asyncMode := .sync) env
  -- This environment is only a local snapshot for matcher lookup, not used to elaborate or compile.
  return d.toEnvExtension.setState (asyncMode := .local) (log := .unlogged) env
    { s with state := ← d.addImportedFn s.importedEntries { env, opts := {} } }

/-- Rule 4: the badge's `main := RFBadge.main sub`, compiled in this process from the kernel's terms
and nothing else of the submission, written as C to `out/RFBadgeVerify.c` with the organiser modules
it initialises (`out/RFBadgeLink.lean`). `harness/evaluate.py` links it against organiser objects
only: no code the submission's build compiled, and no module initialiser of a submission-owned
module, runs in the badge.

1. The code: the submission-owned definitions `sub` reaches through definitions' values (a recursive
   one's through the body it was elaborated from, stored as extension data), callees first; each
   must be in the kernel's closure of `sub`.
2. A fresh environment: the organiser modules the submission-owned ones import, with the glue
   `RecursionFast.Badge` (imported as `lean` imports them: organiser code only), and every
   submission-owned constant the code reaches, added through the kernel (`addDecl`); a theorem
   that `sub` reaches through types and values (one the comparator replayed with `sub`) as an
   axiom of its statement, every other one with its proof.
3. What the compiler and the equation generator read of those constants, from the submission's
   oleans: a `casesOn` or sparse `casesOn` tag only on a declaration whose value is core's
   construction, a sparse one only of an inductive whose `casesOn` is tagged (the compiler
   compiles those from the inductive, not from the value); matcher shapes (the compiler inlines a
   matcher by its own value whatever the shape), the inline and specialize attributes (they steer
   the compiler, not what a total function computes), reducibility and auxiliary-recursor tags
   (they choose what is unfolded, by its kernel value: reducibility also in the compiler's type
   erasure, which changes a representation, not a value), and, for the equation generator, the
   code's recursion data (bodies, unfolding info) and sparse `casesOn` shapes. Any constant that this
   environment already has, or named as the compiler's code of another (`f._unsafe_rec`, `f._redArg`, ...), and any
   unsafe, partial or opaque one or axiom, rejects; so does native reduction (`Lean.reduceBool`,
   `Lean.ofReduceBool` and their `Nat` forms) in any of these constants or bodies.
4. Compilation, in order: a definition by its kernel value; a recursive one (structural or well-founded
   recursion, whose kernel value is a recursor or `WellFounded.fix` term the compiler cannot run as
   a loop) by the right side of its unfolding theorem `∀ xs, f xs = rhs` (`f.eq_def`), proved here
   by Lean's equation generator or replayed through the kernel, using no axiom but the standard ones
   and the statements of step 2, as the auxiliary `f._unsafe_rec := fun xs => rhs` from which the
   compiler builds `f` (a call of `f` in `rhs` becomes a recursive call). Mutual recursion is not
   supported (it fails to compile). Then `main`. Any failure rejects; a panic is not a failure (Lean
   prints it and continues with a default value), and is not made one: replaying two private
   declarations of one name from two submission modules panics, and one of them is then unknown to
   the compiler, which is harmless for a proof (both current entries) and rejects code needing it.
   Smart unfolding is off throughout (the equation generator turns it off itself). -/
unsafe def rule4 (g : GateCtx) (sub : Name) (out : System.FilePath) : IO (Array String) := do
  let e1 := g.env
  let matchers ← loadMatchers e1
  let owned (n : Name) := (e1.getModuleIdxFor? n).isSome && g.submissionOwned (moduleOf e1 n)
  let recBody (n : Name) : Option Expr := (Elab.Structural.eqnInfoExt.find? e1 n).map (·.value) <|>
    (Elab.WF.eqnInfoExt.find? e1 n).map (·.value)
  let isDefn (n : Name) := owned n && e1.find? n matches some (.defnInfo _)
  let code := (reach #[sub] fun n => match e1.find? n with
    | some (.defnInfo v) => if owned n then ((recBody n).getD v.value).getUsedConstants.filter isDefn else #[]
    | _ => #[]).filter isDefn
  -- what a submission-owned constant reaches in the submission: a theorem's proof only unless `cut`
  let succ (cut : Name → Bool) (n : Name) : Array Name := if !owned n then #[] else
    match e1.find? n with
    | some ci => (if ci.isTheorem && cut n then ci.type.getUsedConstants else deps ci).filter owned
    | none => #[]
  let stated := NameSet.ofArray <| (reach #[sub] (succ fun _ => true)).filter (isTheorem e1)
  -- the recursive bodies, the well-founded unfolding theorems and the `brecOn` equations
  let extra := code.flatMap fun n => match recBody n, e1.find? n with
    | some b, some (.defnInfo v) => b.getUsedConstants ++ v.value.getUsedConstants.map (· ++ `eq) ++
        if (Elab.WF.eqnInfoExt.find? e1 n).isSome then #[n ++ `eq_def] else #[]
    | _, _ => #[]
  let replay := reach (code ++ extra.filter (fun c => owned c && e1.contains c)) (succ stated.contains)
  unless e1.contains sub do return #[s!"--badge {sub}: not found"]
  let cl := closure e1 sub   -- the bodies above are extension data: compile nothing the kernel's `sub` does not use
  if let some n := code.find? (!cl.contains ·) then return #[s!"{n}: compiled for {sub} but not in its kernel closure"]
  -- Keep excluding the legacy names for native reduction, which earlier `Meta.whnf` could execute.
  if let some c := (extra ++ replay.flatMap fun n => ((e1.find? n).map usedConsts).getD #[]).find?
      ([`Lean.reduceBool, `Lean.reduceNat, `Lean.ofReduceBool, `Lean.ofReduceNat].contains ·) then
    return #[s!"{c}: native reduction in the badge's code"]
  let mut roots := if owned sub then #[`RecursionFast.Badge] else #[`RecursionFast.Badge, moduleOf e1 sub]
  for m in e1.header.moduleNames.filter g.submissionOwned do
    for imp in moduleImports e1 m do
      unless g.submissionOwned imp || roots.contains imp do roots := roots.push imp
  enableInitializersExecution
  let e2 ← importModules (roots.map ({ module := · })) {} (trustLevel := 0) (loadExts := true)
  -- smart unfolding would unfold `T` by a declaration named `T._sunfold`, which the kernel does not relate to `T`
  let opts : Options := ({} : Options) |>.set `Elab.async false |>.set `maxHeartbeats 0 |>.set `smartUnfolding false
  let sx ← sparseCasesOnInfoExt
  let act : MetaM (Array String) := do
    let named (n : Name) (x : MetaM Unit) : MetaM Unit := try x catch e => throwError "{n}: {e.toMessageData}"
    -- a name of both would bind the submission's code to the organiser's constant; a name the compiler gives the code
    -- it makes after a declaration without checking that it is free (`f._unsafe_rec`, `f._redArg`, `f._boxed`,
    -- `f._closed_0`, `f._lam_0`, `f._elam_0`, `T.mk._impl`, `f._at_.g.spec_0`) would replace that code
    for n in replay do
      if e2.contains n || n.components.any fun c => ["_unsafe_rec", "_redArg", "_boxed", "_closed", "_lam", "_elam",
          "_impl", "_at_"].any ((c.toString (escape := false)).startsWith ·) then throwError "{n}: a reserved or organiser name"
      if (e1.find? n).any fun ci => ci.isUnsafe || ci.isPartial || ci matches .opaqueInfo _ | .axiomInfo _ then
        throwError "{n}: unsafe, partial, opaque or an axiom"
    for n in replay do
      if (← getEnv).contains n then continue
      match e1.find? n with
      | some (.defnInfo v) => addDecl (.defnDecl v)
      | some (.thmInfo v) =>
        if stated.contains n then addDecl (.axiomDecl { v with isUnsafe := false }) else addDecl (.thmDecl v)
      | some (.inductInfo v) =>
        let types ← v.all.mapM fun t => do
          let some (.inductInfo tv) := e1.find? t | throwError "{t} is not an inductive type"
          let ctors ← tv.ctors.mapM fun c => do
            let some cc := e1.find? c | throwError "no constructor {c}"
            pure ({ name := c, type := cc.type } : Constructor)
          pure ({ name := t, type := tv.type, ctors } : InductiveType)
        addDecl (.inductDecl v.levelParams v.numParams types v.isUnsafe)
      | _ => pure ()       -- constructors and recursors: the kernel made them with their type
    for n in replay do
      unless (← getEnv).contains n do continue
      if let some info := getMatcherInfoCore? matchers n then Match.addMatcherInfo n info
      if code.contains n then   -- recursion data of the code only: what the native-reduction check covers
        if let some info := Elab.Structural.eqnInfoExt.find? e1 n then modifyEnv (Elab.Structural.eqnInfoExt.insert · n info)
        if let some info := Elab.WF.eqnInfoExt.find? e1 n then modifyEnv (Elab.WF.eqnInfoExt.insert · n info)
        if (recBody n).isSome then markAsRecursive n
      let st := getReducibilityStatusCore e1 n
      if st != .semireducible then setReducibilityStatus n st
      if isAuxRecursor e1 n && !isCasesOnRecursor e1 n then modifyEnv (markAuxRecursor · n)
      if let some k := Compiler.getInlineAttribute? e1 n then setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) n k))
      if let some a := Compiler.getSpecializationArgs? e1 n then setEnv (← ofExcept (Compiler.specializeAttr.setParam (← getEnv) n a))
      if let (some (.inductInfo _), .ok (.defnDecl d)) := (e1.find? n, mkCasesOnImp (← getEnv).toKernelEnv n) then
        if (← isConstruction (mkCasesOnName n) (some (.defnInfo d))) then modifyEnv (markAuxRecursor · (mkCasesOnName n))
    for n in replay do
      if e1.find? n matches some (.inductInfo _) then named n (compileDecls #[n])
    let sparse := replay.filterMap fun n => (getSparseCasesOnInfoCore e1 n).map (n, ·)
    for (n, info) in sparse do
      if (← getEnv).contains n then modifyEnv (sx.insert · n info)
    for n in replay do
      if (← getEnv).contains n then enableRealizationsForConst n   -- the equation generator's environment
    -- core builds a sparse `casesOn` from the inductive's `casesOn`, which must be core's too (tagged above)
    for (n, info) in sparse.filter (isCasesOnRecursor (← getEnv) ∘ mkCasesOnName ∘ (·.2.indName)) do
      let fresh ← withDeclNameForAuxNaming n <| mkSparseCasesOn info.indName info.insterestingCtors
      if (← isConstruction n ((← getEnv).find? fresh)) then modifyEnv (markSparseCasesOn · n)
    for n in code do
      named n do
        if (recBody n).isSome then
          let v ← getConstInfo n
          let some eq ← getUnfoldEqnFor? n (nonRec := false) | throwError "no unfolding theorem"
          let axs ← collectAxioms eq
          unless axs.all fun a => allowedAxioms.contains a || stated.contains a do throwError "{eq} uses {axs}"
          let some rhs := eqnToFun n (v.levelParams.map mkLevelParam) (← getConstInfo eq).type 0
            | throwError "{eq} is not `∀ xs, {n} xs = rhs`"
          addDecl (.defnDecl { name := Compiler.mkUnsafeRecName n, levelParams := v.levelParams, type := v.type,
                                value := rhs, hints := .opaque, safety := .safe })
        compileDecls #[n]
    let main := mkApp (mkConst `RFBadge.main) (mkConst sub)
    addDecl (.defnDecl { name := `main, levelParams := [], type := ← inferType main, value := main, hints := .opaque,
                          safety := .safe })
    compileDecls #[`main]
    IO.FS.writeFile (out / "RFBadgeVerify.c") (← Compiler.LCNF.emitC `RFBadgeVerify)
    IO.FS.writeFile (out / "RFBadgeLink.lean") (String.join (roots.toList.map (s!"import {·}\n")))
    IO.println s!"gate: rule 4: compiled {code.size} definitions and main from {replay.size} constants"
    return #[]
  let ctx : Core.Context := { fileName := "<gate>", fileMap := default, options := opts, maxHeartbeats := 0 }
  try return (← (act.run' {} {}).toIO ctx { env := e2.setMainModule `RFBadgeVerify }).1
  catch e => return #[s!"the badge's code does not compile here from the kernel's terms: {e}"]

/-! ### Command line -/

/-- The command line, after `MODULE THEOREM`: the options by name. -/
structure GateArgs where
  manifest : String := ""
  allowed : String := ""
  /-- `--badge CONST DIR` (rule 4). -/
  badge : Option (String × String) := none

/-- `MODULE THEOREM` and the options; `none` on a malformed command line, without `--manifest`, or
with `--badge` but no `--allowed-imports`. -/
def parseArgs : List String → Option (String × String × GateArgs)
  | m :: t :: rest =>
    let rec go (a : GateArgs) : List String → Option GateArgs
      | [] => some a
      | "--manifest" :: f :: r => go { a with manifest := f } r
      | "--allowed-imports" :: f :: r => go { a with allowed := f } r
      | "--badge" :: c :: d :: r => go { a with badge := some (c, d) } r
      | _ => none
    (go {} rest).bind fun a =>
      if a.manifest.isEmpty || (a.badge.isSome && a.allowed.isEmpty) then none else some (m, t, a)
  | _ => none

/-- Module names, one per line. -/
def readNames (file : String) : IO NameSet := do
  if file.isEmpty then return {}
  return (← IO.FS.lines file).foldl (init := {}) fun s l => if l.isEmpty then s else s.insert l.toName

/-- The import closure of `roots`, one module per line (`gate --closure`). -/
def writeClosure (roots : String) (out : String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules ((roots.splitOn ",").toArray.map fun r => { module := r.toName }) {}
    (trustLevel := 0)
  let ms := env.header.moduleNames.map (·.toString) |>.qsort (· < ·)
  IO.FS.writeFile out (String.join (ms.toList.map (· ++ "\n")))
  IO.println s!"gate: wrote the import closure of {roots} ({ms.size} modules) to {out}"
  return 0

/-- The rules in the order of their `REJECT` lines: 5, 1–2, 6, 7, 4 (if 5 passes). `unsafe`:
rule 4 runs the organiser modules' initialisers (`rule4`). -/
unsafe def main (args : List String) : IO UInt32 := do
  if let ["--closure", roots, out] := args then return ← writeClosure roots out
  let some (modName, thm, ga) := parseArgs args
    | throw <| IO.userError ("usage: gate MODULE THEOREM --manifest FILE [--allowed-imports FILE] " ++
        "[--badge CONST DIR (needs --allowed-imports)]  |  gate --closure ROOT1,ROOT2,... OUT")
  let allowed ← readNames ga.allowed
  initSearchPath (← findSysroot)
  let manifest ← readManifest ga.manifest
  let env ← importModules #[{ module := modName.toName }] {} (trustLevel := 0)
  let thmName := thm.toName
  unless env.contains thmName do
    IO.eprintln s!"gate: {thm} not found in {modName}"; return 1
  let (trusted, pinned, hashErrs) ← classify env manifest
  let g : GateCtx := { env, trusted, pinned, allowed }
  let cl := closure env thmName
  let (errs12, axioms) := rules12 g cl
  let mut errs := hashErrs ++ errs12
  let mods := g.modules
  if !ga.allowed.isEmpty then
    for (m, i) in mods do
      if g.untrusted m then errs := errs ++ rule6 g m i
    for (m, _) in mods do
      if g.submissionOwned m then errs := errs ++ rule6t g m
  for (m, i) in mods do
    if g.untrusted m then errs := errs ++ rule7 g m i
  if let (some (c, d), true) := (ga.badge, hashErrs.isEmpty) then errs := errs ++ (← rule4 g c.toName d)
  IO.println s!"gate: {env.header.moduleNames.size} modules, {trusted.size} trusted and {pinned.size} pinned by hash"
  IO.println s!"gate: {thm}: closure of {cl.size} constants, axioms {axioms.qsort (·.lt ·) |>.toList}"
  if errs.isEmpty then
    IO.println "gate: PASS"; return 0
  for e in errs do IO.println s!"gate: REJECT {e}"
  return 1
