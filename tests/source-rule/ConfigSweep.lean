/-
`ConfigSweep`: the tactic configurations of the allowed import closure that are evaluated as code
(a test tool, like `harness/lean-tools/TokenSweep.lean`; not part of the badge path or the gate).

  LEAN_PATH=… lean --run tests/source-rule/ConfigSweep.lean LIST...   # LIST: `.lake/rf/allowlist.txt`

Imports every module named in the LIST files and finds every application, in the value of any
constant, of an evaluator: `Lean.Meta.evalExprCore` (which compiles and runs a term; `evalExpr'`,
`evalExpr` and `Term.evalTerm` call it), and, to a fixpoint, every constant that passes one of its own
parameters to an evaluator as the type to evaluate at (`Lean.Elab.ConfigEval.evalMetaEval`,
Aesop's `elabConfigUnsafe`; the legacy `declare_config_elab_legacy` expands to a closed type). For each type a
term is evaluated at, it prints one line:

  code TYPE SITE             the evaluated term is itself code (a function or monadic type, or an
                             inductive type other than a structure that holds code)
  field TYPE FIELD SITE      a field of the evaluated structure TYPE holds code: a function or
                             monadic type, or, recursively, an inductive type (or argument) that does
  data TYPE SITE             nothing in it holds code
  open SITE                  the type depends on a local of SITE: review by hand

`tests/source-rule/sweep.py --configs` then requires every `field` name to be refused by
`scripts/source-rule.py` as a configuration item (`(FIELD := …)`), as `config` is. A configuration
whose fields are data only is evaluated by reduction or by compiled code that cannot act (pure
code cannot reach the environment or the file system without the words the source rule refuses);
a field that holds code is run by the tactic in its own monad (`MetaM`, `TacticM`), with the
environment in reach.
-/
import Lean
open Lean Meta

/-- The evaluator every other one calls (`evalExpr'`, `evalExpr`, `Term.evalTerm`): constant ↦ the
position of its type argument. -/
def seeds : List (Name × Nat) := [(``Lean.Meta.evalExprCore, 0)]

/-- The evaluator applications in `e` (under `n` leading parameters, `d` binders deeper): each
type argument as `.inl` (closed) or `.inr j` (the leading parameter `j`), or `none` (open). -/
partial def sites (evs : NameMap Nat) (n : Nat) (e : Expr) (d : Nat := 0) :
    Array (Option (Expr ⊕ Nat)) :=
  match e with
  | .app .. =>
    let args := e.getAppArgs
    let here := match e.getAppFn with
      | .const c _ => match evs.find? c with
        | some i => if h : i < args.size then
            let a := args[i]
            if !a.hasLooseBVars then #[some (.inl a)]
            else match a with
              | .bvar k => if k ≥ d && k - d < n then #[some (.inr (n - 1 - (k - d)))] else #[none]
              | _ => #[none]
          else #[]
        | none => #[]
      | _ => #[]
    args.foldl (fun acc a => acc ++ sites evs n a d) (here ++ sites evs n e.getAppFn d)
  | .lam _ t b _ | .forallE _ t b _ => sites evs n t d ++ sites evs n b (d + 1)
  | .letE _ t v b _ => sites evs n t d ++ sites evs n v d ++ sites evs n b (d + 1)
  | .mdata _ b | .proj _ _ b => sites evs n b d
  | _ => #[]

/-- Whether a value of type `t` can hold code (`seen`: the inductive types already entered). -/
partial def holdsCode (seen : NameSet) (t : Expr) : MetaM Bool := do
  let t ← whnf t
  if t.isForall then return true
  let .const c _ := t.getAppFn | return false
  if seen.contains c then return false
  let seen := seen.insert c
  for a in t.getAppArgs do
    if ← isType a then
      if ← holdsCode seen a then return true
  let .inductInfo ii ← getConstInfo c | return false
  for k in ii.ctors do
    let ty ← instantiateForall ((← getConstInfo k).instantiateTypeLevelParams t.getAppFn.constLevels!)
      (t.getAppArgs.extract 0 ii.numParams)
    let hit ← forallTelescopeReducing ty fun xs _ => xs.anyM fun x => do
      let xt ← inferType x
      if (← isProp xt) || (← isType x) then return false
      holdsCode seen xt
    if hit then return true
  return false

/-- The leading parameters of a value: their number and the body under them. -/
def strip : Expr → Nat → Nat × Expr
  | .lam _ _ b _, k => strip b (k + 1)
  | e, k => (k, e)

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mut mods : Array Import := #[]
  for f in args do
    for l in ← IO.FS.lines f do
      unless l.isEmpty do mods := mods.push { module := l.toName }
  let env ← importModules mods {} (loadExts := true)
  let consts := env.constants.fold (fun acc n ci => match ci.value? with
    | some v => acc.push (n, v) | none => acc) #[]
  -- the evaluators, to a fixpoint; then the evaluated types with their sites
  let mut evs : NameMap Nat := seeds.foldl (fun m (c, i) => m.insert c i) {}
  let mut found : Array (Name × Option (Expr ⊕ Nat)) := #[]
  let mut grew := true
  while grew do
    grew := false
    found := #[]
    for (n, v) in consts do
      unless v.find? (fun e => e.isConst && evs.contains e.constName!) |>.isSome do continue
      let (k, body) := strip v 0
      for s in sites evs k body do
        match s with
        | some (.inr j) => unless evs.contains n do evs := evs.insert n j; grew := true
        | _ => found := found.push (n, s)
  let ctx : Core.Context := { fileName := "<config-sweep>", fileMap := default, maxHeartbeats := 0 }
  let act : MetaM (Array String) := do
    let mut out : Array String := #[]
    for (site, s) in found do
      match s with
      | some (.inl t) =>
        let t' ← whnf t
        if t'.isForall then out := out.push s!"code {t} {site}"; continue
        let .const c _ := t'.getAppFn | out := out.push s!"data {t} {site}"; continue
        unless isStructure (← getEnv) c do
          out := out.push s!"{if ← holdsCode {} t then "code" else "data"} {t} {site}"; continue
        let mut any := false
        for f in getStructureFieldsFlattened (← getEnv) c do
          let ty ← withLocalDeclD `s t' fun x => do inferType (← mkProjection x f)
          if !(← isProp ty) && (← holdsCode {} ty) then
            out := out.push s!"field {c} {f} {site}"; any := true
        unless any do out := out.push s!"data {t} {site}"
      | _ => out := out.push s!"open {site}"
    return out
  let (lines, _) ← act.run'.toIO ctx { env }
  let lines := lines.toList.eraseDups.toArray.qsort (· < ·)
  for l in lines do IO.println l
  IO.eprintln s!"ConfigSweep: {mods.size} modules, {evs.size} evaluators, {found.size} sites, {lines.size} lines"
  return 0
