import LvmM3Tab
import LvmDecideV0
import LvmLoopMleFast
-- new for lvm (WP-9; frozen into WP-11a's interface by INT-2): the executable verifier's M3 decision from
-- the lvm tables (`LvmM3Tab`). The leaf decomposition transcribes the protocol's `Bus.busOut` (WP-2's
-- port of leanVM `Protocol/Bus.lean`: sources, stable largest-first stacking, selector weights,
-- `flushForm`, `countForm`, `total`) for an instance with no boundary block and no padding row.



/-!
# The executable M3 decision of the lvm instance
**Bus** (`busFinalR`). From `α`, `β`, the grand product's point `ζ` and its three values, side by
side (push, pull, count): the side's blocks in the protocol's order (each table's read pushes then
seed pushes; read pulls then finalize pulls; count columns), stably sorted largest first and stacked
at aligned offsets in `2^μ`; block `b`'s selector weight `w_b = eq(sel_b, ζ_{≥κ_b})`; on its table,
a flush block adds `w_b·(β + Σ_i eq(α, i)·coord_i)` to the side's form (characteristic two), a count
block `w_b·X_c`; the side's total is `v + 1 + Σ_b w_b` (no boundary block, no padding row). The bus
phase ends with one scalar that must be zero (`LvmM3Phase.lvmBusProg`): `leafdecReads = 1`.
**Tables** (`nativeTable`). Every column of a sumcheck table is an evaluation the prover sends,
committed and fixed alike (leanVM's derived columns); the constraints are the table's `CPoly`s at the
evaluations. **Claims** (`tableClaimsR`): each committed column's value at the table's point, on its
commitment. **Fixed columns** (A23, BLUEPRINT §12): `fixColsR` lists every fixed column but `PUB`'s
value column (`PUB` = sumcheck table `Params.pubTab`, its column 0); their sent evaluations
(`fixSentR`) are batched into the accumulator and their closed forms (`fixValsR`) are evaluated once,
at the folded point (`PhiC`, `LvmDecide`); `PUB`'s value column is checked against the header lanes
(`pubCheckR`). INT-2's per-column check `tableCheckR` stays defined (WP-9b's lemmas use it) but `V`
no longer runs it.
**`V_S`** (INT-2). `M3.real p tabs` is WP-11a's interface (`LvmDecideM3`) filled with these and the
layout and links of `M3.ofParts`; `V_S` is `VS p (M3.real p tabs)` (`LvmVerifierS.VSL`), `tabs` being
`fun pub => LvmM3LoopTab.lvmTabs Q pl groups (arrsOf pub) aux` of the final program (`fitsR` on its
shapes, which do not depend on `pub`). **`fitsR p tabs`** is the size
condition the record must meet for the tables (`Params.busDepth`, `leafdecReads = 1`, `tableRounds`,
`tableEvals`; the values are frozen in `LvmParams` from WP-9's size model).
-/
set_option autoImplicit false
namespace Lvm.M3
open Lvm DM
def cpolyForm (w:FE) (P:CPoly):Form:=⟨P.map fun m => (m.2,w * FE.ofK m.1)⟩
def formSum (fs:List Form):Form:=⟨fs.flatMap (·.terms)⟩
def leafForm (eqα:List FE) (β:FE) (k:Key) (cnt:CPoly):Form :=
  formSum ([Form.const (β + eqα.getD 0 0 * FE.ofK k.sep),cpolyForm (eqα.getD 1 0) k.addr,
    cpolyForm (eqα.getD 2 0) cnt] ++ k.val.zipIdx.map fun (P,l) => cpolyForm (eqα.getD (3 + l) 0) P)
structure NBlock where
  tab:Nat
  κ:Nat
  form:Form
def sideBlocks (tabs:List Tab) (eqα:List FE) (β:FE):List (List NBlock) :=
  let ts:=tabs.zipIdx
  [ts.flatMap fun (t,j) =>
      t.reads.map (fun r => ⟨j,t.τ,leafForm eqα β r.1 [(FK.x,[r.2])]⟩) ++
        t.seeds.map (fun s => ⟨j,t.τ,leafForm eqα β s.1 (CPoly.const 1)⟩),
   ts.flatMap fun (t,j) =>
      t.reads.map (fun r => ⟨j,t.τ,leafForm eqα β r.1 (CPoly.var r.2)⟩) ++
        t.seeds.map (fun s => ⟨j,t.τ,leafForm eqα β s.1 (CPoly.var s.2)⟩),
   ts.flatMap fun (t,j) => t.counts.map fun c => ⟨j,t.τ,Form.col c.val⟩]
def stackBlocks (bs:List NBlock):List (NBlock × Nat) :=
  let sorted:=bs.mergeSort fun a b => decide (b.κ≤a.κ)
  (sorted.foldl (fun (acc:List (NBlock × Nat) × Nat) b => (acc.1 ++ [(b,acc.2)],acc.2 + 2 ^ b.κ))
    ([],0)).1
def blockWeight (ζ:List FE) (κ off:Nat):FE :=
  eqEval (selectorPoint (off >>> κ) (ζ.length - κ)) (ζ.drop κ)
def busFinalR (tabs:List Tab) (i:BusIn):BusOut :=
  let eqα:=eqKernel i.alphas
  let sides:=(sideBlocks tabs eqα i.beta).map fun bs =>
    (stackBlocks bs).map fun (b,off) => (b,blockWeight i.point b.κ off)
  let bucket (s:List (NBlock × FE)):Array (List (List Nat × FE)) :=
    s.foldl (fun acc (b,w) => acc.modify b.tab fun ts =>
      b.form.terms.map (fun t => (t.1,w * t.2)) ++ ts) (Array.replicate tabs.length [])
  let bs:=sides.map bucket
  let forms:=(List.range tabs.length).map fun j => bs.map fun a => (⟨a.getD j []⟩:Form)
  let totals:=(List.range 3).map fun k =>
    i.values.getD k 0 + 1 + sumE ((sides.getD k []).map (·.2))
  ⟨i.values.length == 3 && i.leafdec == [0],[],forms,totals⟩
def nativeTable (t:Tab):TableSpec :=
  ⟨t.τ,t.w,t.cons.length,fun _ evals => t.cons.map (CPoly.evalE (fun i => evals.getD i 0))⟩
def tableClaimsR (tabs:List Tab) (evs:List (List FE × List FE)):List (Com × BlockClaim) :=
  (tabs.zip evs).flatMap fun (t,(pt,ev)) =>
    t.cols.zipIdx.filterMap fun (c,i) => match c with
      | .com rec off => some (if rec then .crec else .main,BlockClaim.point ⟨t.τ,off⟩ pt (ev.getD i 0))
      | .fix _ _ => none
def tableCheckR (tabs:List Tab) (evs:List (List FE × List FE)):Bool :=
  (tabs.zip evs).all fun (t,(pt,ev)) =>
    t.cols.zipIdx.all fun (c,i) => match c with
      | .com _ _ => true
      | .fix _ e => ev.getD i 0 == e pt
structure FixCol where
  tab:Nat
  τ:Nat
  col:Nat
  ev:List FE→FE
def fixColsR (tabs:List Tab) (pubTab:Nat):List FixCol :=
  tabs.zipIdx.flatMap fun (t,j) =>
    t.cols.zipIdx.filterMap fun (c,i) => match c with
      | .com _ _ => none
      | .fix _ e => if j == pubTab && i == 0 then none else some ⟨j,t.τ,i,e⟩
def fixValsR (tabs:List Tab) (pubTab:Nat) (p:List FE):List FE :=
  (fixColsR tabs pubTab).map fun c => c.ev (p.take c.τ)
def fixSentR (tabs:List Tab) (pubTab:Nat) (evs:List (List FE × List FE)):List FE :=
  (fixColsR tabs pubTab).map fun c => (evs.getD c.tab default).2.getD c.col 0
def pubCheckRW (lanes:Pub→List FK) (pubTab:Nat) (pub:Pub) (evs:List (List FE × List FE)):Bool :=
  let e:=evs.getD pubTab default
  e.2.getD 0 0 == pubEval (lanes pub) e.1
def pubCheckR (pubTab:Nat) (pub:Pub) (evs:List (List FE × List FE)):Bool :=
  pubCheckRW Pub.hdrLanes pubTab pub evs
def sumcheckTabs (tabs:List Tab):List Tab :=
  tabs.filter fun t => !t.cons.isEmpty || !t.reads.isEmpty || !t.seeds.isEmpty
def realW (lanes:Pub→List FK) (p:Params) (tabs:Pub→List Tab):M3 :=
  M3.ofParts p (fun i => busFinalR (sumcheckTabs (tabs i.pub)) i)
    (fun pub => (sumcheckTabs (tabs pub)).map nativeTable)
    (fun pub => tableClaimsR (sumcheckTabs (tabs pub)))
    (fun pub => fixValsR (sumcheckTabs (tabs pub)) p.pubTab)
    (fun pub => fixSentR (sumcheckTabs (tabs pub)) p.pubTab)
    (fun pub => pubCheckRW lanes p.pubTab pub)
def real (p:Params) (tabs:Pub→List Tab):M3:=realW Pub.hdrLanes p tabs
def FixStatic (p:Params) (tabs:Pub→List Tab):Prop :=
  ∀ pub pub',((fixColsR (sumcheckTabs (tabs pub)) p.pubTab).map fun c => (c.tab,c.τ,c.col)) =
      (fixColsR (sumcheckTabs (tabs pub')) p.pubTab).map (fun c => (c.tab,c.τ,c.col)) ∧
    fixValsR (sumcheckTabs (tabs pub)) p.pubTab=fixValsR (sumcheckTabs (tabs pub')) p.pubTab
@[simp] theorem length_fixValsR (tabs:List Tab) (pubTab:Nat) (p:List FE) :
    (fixValsR tabs pubTab p).length=(fixColsR tabs pubTab).length:=by simp [fixValsR]
@[simp] theorem length_fixSentR (tabs:List Tab) (pubTab:Nat) (evs:List (List FE × List FE)) :
    (fixSentR tabs pubTab evs).length=(fixColsR tabs pubTab).length:=by simp [fixSentR]
def col0Fix (t:Tab):Bool:=match t.cols.head? with
  | some (.fix _ _) => true
  | _ => false
def pushLeavesR (tabs:List Tab):Nat :=
  ((sumcheckTabs tabs).map fun t => (t.reads.length + t.seeds.length) * 2 ^ t.τ).sum
def colsFitB (p:Params) (tabs:List Tab):Bool :=
  decide (p.nuRec≤p.nuMain) && tabs.all fun t => t.cols.all fun c => match c with
    | .com rec off => off % 2 ^ t.τ == 0 && decide (off + 2 ^ t.τ≤2 ^ (if rec then p.nuRec else p.nuMain))
    | .fix _ _ => true
def colsHiB (tabs:List Tab):Bool :=
  tabs.all fun t => t.cols.all fun c => match c with
    | .com rec off => rec || (decide (2 ^ 22≤off) && decide (t.τ≤22))
    | .fix _ _ => true
def fitsR (p:Params) (tabs:List Tab):Bool :=
  let st:=sumcheckTabs tabs
  p.leafdecReads == 1 && p.busDepth == log2Ceil (pushLeavesR tabs) && decide (1≤p.busDepth) &&
    decide (p.busDepth≤22) && p.tableRounds == (st.map (·.τ)).foldl max 0 &&
    p.tableEvals == (st.map (·.w)).sum && tabs.all (fun t => decide (t.τ≤p.nuMain + 1)) &&
    tabs.all (fun t => t.cons.isEmpty || !t.reads.isEmpty || !t.seeds.isEmpty) && colsFitB p tabs &&
    decide (p.tableRounds≤accVars) && decide ((fixColsR st p.pubTab).length≤2 ^ p.accLog) &&
    decide (p.pubTab < st.length) && decide (pubLanes≤2 ^ ((st.map (·.τ)).getD p.pubTab 0)) &&
    (st.map col0Fix).getD p.pubTab false
end Lvm.M3
