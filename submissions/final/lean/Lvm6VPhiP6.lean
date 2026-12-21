-- New for lvm6 (ST-4, STARTUP2 P4): the embedded class table. Goes into lean/ next to the generated
-- `Lvm6DataPhi*.lean` (`python3 -I docs/lvm6/wp/ST4/phb.py <exporter .cls> <lean dir>`). Untrusted: `phiChk` checks it.
import Lvm6VPhiLoad
import Lvm6DataPhi

namespace Lvm6.V

/-! ## l44: strided runs that share an automaton are one run

Two strided runs with the same `p`, `n` and stride `R` drive the same carry automaton (`runAuto2B` reads only
`m[p, p + n)`, `b[0, n)` and `R`), and the automaton is linear in its states. The exporter emits one run per loop
copy, so the deployed table has 114 runs on 43 automata. `mergeStr` rewrites the decoded table before anything reads
it: every run is put on the widest row window (`hb = 20 - p - n`, `xr = 0`, rows absolute, the same slots `xh r`),
and runs with equal `(p, n, R)` are joined (templates appended, atoms re-indexed, groups merged by their word).
The joined run has the union of the entries, so `Φ_Q` is unchanged.

Nothing here is trusted and nothing is proved about it: the table stays a hint, and the start-up check
(`phiChkG`, through `guard6`) compares the entries of whatever table this definition yields with the circuit's,
exactly as before. A wrong merge makes the guard fail and the verifier reject everything. -/

/-- A run on the widest row window: the same template slots `xh r`, its rows absolute. -/
def SRunF.wide (F : SRunF) : SRunF :=
  if F.p + F.n ≤ 20 then
    let xo := 2 ^ F.hb * F.xr
    ⟨F.p, F.n, F.R, 20 - (F.p + F.n), 0, F.tpl.map fun t => (t.1, t.2.1, t.2.2 + xo), F.grp⟩
  else F

/-- A group put into a list sorted by word; an equal word takes its atoms. -/
def insGrp (g : ℕ × Array (ℕ × ℕ)) : List (ℕ × Array (ℕ × ℕ)) → List (ℕ × Array (ℕ × ℕ))
  | [] => [g]
  | h :: t => if g.1 < h.1 then g :: h :: t else if g.1 = h.1 then (h.1, h.2 ++ g.2) :: t else h :: insGrp g t

/-- `B` joined to `A` (same `p`, `n`, `R`, `hb`, `xr`): templates appended, `B`'s atoms re-indexed. -/
def SRunF.join (A B : SRunF) : SRunF :=
  let k := A.tpl.size
  ⟨A.p, A.n, A.R, A.hb, A.xr, A.tpl ++ B.tpl,
    (B.grp.foldl (fun l g => insGrp (g.1, g.2.map fun ek => (ek.1 + k, ek.2)) l) A.grp.toList).toArray⟩

/-- A run added to the joined runs (the first with its automaton and window takes it). -/
def addRun (F : SRunF) : List SRunF → List SRunF
  | [] => [F]
  | G :: t =>
    if G.p = F.p ∧ G.n = F.n ∧ G.R = F.R ∧ G.hb = F.hb ∧ G.xr = F.xr then G.join F :: t else G :: addRun F t

/-- **The strided runs, one per automaton.** -/
def mergeStr (s : Array SRunF) : Array SRunF := (s.foldl (fun l F => addRun F.wide l) []).toArray

/-! ## l44: affine kinds on the same instance window are one kind

An affine kind's value pays a fixed part per kind and point: the closed forms `AK.D` (one per word stride), their
products with the four matrix weights, `AK.SF` and the stride constants. Its rows only add to a sum. Kinds with the
same slot window and instance count `(a, L, n)` differ in their rows and in which word strides they use, so their
rows can sit in one kind whose stride list is the union: 130 kinds become 47, with the same entries. `AK.okB` is a
condition per row and entry, with the entry's own stride, so it is kept. As for the runs, the start-up check decides.
-/

/-- The place of the stride `e` in `ds` (its size if it is not there, where `AK.e` reads `0`). -/
def dsPos (ds : Array ℕ) (e : ℕ) : ℕ := ds.toList.idxOf e

/-- `B` joined to `A` (same `a`, `L`, `n`): the strides' union, `B`'s rows appended with their strides re-indexed. -/
def AK.join (A B : AK) : AK :=
  let ds := B.ds.foldl (fun d e => if d.contains e then d else d.push e) A.ds
  ⟨A.a, A.L, A.n, ds, A.rows ++ B.rows.map fun r =>
    (r.1, r.2.map fun t => if t.fx then t else { t with ek := dsPos ds (B.ds.getD t.ek 0) })⟩

/-- A kind added to the joined kinds (the first on its instance window takes it). -/
def addKind (k : AK) : List AK → List AK
  | [] => [k]
  | g :: t => if g.a = k.a ∧ g.L = k.L ∧ g.n = k.n then g.join k :: t else g :: addKind k t

/-- Every non-fixed entry names one of the kind's strides. -/
def AK.plain (k : AK) : Bool := k.rows.toList.all fun r => r.2.toList.all fun t => t.fx || decide (t.ek < k.ds.size)

/-- **The affine kinds, one per instance window.** A kind with a stride index past its list is kept apart. -/
def mergeAk (s : Array AK) : Array AK :=
  ((s.toList.filter AK.plain).foldl (fun l k => addKind k l) [] ++ s.toList.filter fun k => !k.plain).toArray

/-- A table with its strided runs and its affine kinds joined. -/
def PT.joined (P : PT) : PT := { P with str := mergeStr P.str, ak := mergeAk P.ak }

/-- **The embedded class table `P6`** (decoded once, at first use; l44: its strided runs joined). -/
def phiP6 : PT := (PT.ofHex Lvm6.Data.phiHex).joined

end Lvm6.V
