-- New for M-c3w (C7 stage 2, deployed verifier, item 1): the tail advice at stage 2, with the points of the tail's
-- weight read in stage-2 order.
import TailAdvice
import Lvm6RideAdv2

/-!
# The tail advice at stage 2

The nine tail rounds and their weight `Φ` are today's (`TailAdvice`): only where the weight's points stand in the
transcript changes, since at stage 2 the sponge's and typed phase's rounds ride on the tree's. `readCtx2` reads them
from three sources:

* `z` and `ρ` from the transcript's start, as today (`skip 2, grp 21, skip 1, skip 4, grp 16`: the commitment and the
  tree head are unchanged);
* the rest of the stack claim's points from one run of the fast tree program with the riders (`fTreeProgR`, the
  header's fast driver), after `fCommit6B`:
  - the tree's ring point `ringPt1 = (e₀…e₃, q₀…q₁₂, e₄…e₇, 0)` is the tree end's `pt` (`fTreeEnd6`): `e` its `ϱ`,
    `q` its `pt` from 4 on, 13 long;
  - the sponge's ring point `ringPt2 = (pk₀…pk₁₁, es, 0, 1)` is the sponge end's `pt ++ bits(2, 2)` (`spSF`'s first
    claim): `pk` its first 12 entries, `es` the rest;
  - `r`, `rm = ϱm`, `kchal`, `kshift = lpt`, `ry` are the riders' final state's (what `spSF` and `tyStackF` take);
* behind the tree program's transcript: the ring phase's 33 draws (`B G13 D32`: skip the cap and the nonce), then the
  two middle levels and the final level as today (`readMid`, `readFin`), which must end the transcript.

Untrusted advice, as today's: nothing is proved about it, a wrong answer makes the decision reject.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP.Tail2

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RecursionFast Lvm Lvm.E2V Lvm6.KPack Lvm6.V

/-- `z` and `ρ` from the transcript's start (today's `readPts` prefix). -/
def readHead : VF (List FE2 × List FE2) :=
  VF.bind (TailAdvice.skip 2) fun _ => VF.bind (TailAdvice.grp 21) fun z => VF.bind (TailAdvice.skip 1) fun _ =>
  VF.bind (TailAdvice.skip 4) fun _ => VF.bind (TailAdvice.grp 16) fun rho => VF.pure (z, rho)

/-- Behind the tree program: the ring phase's draws, the two middle levels, the final level. -/
def readBack : VF (List FE2 × TailAdvice.Lv × TailAdvice.Lv × (List FE2 × List FE2)) :=
  VF.bind (TailAdvice.skip 2) fun _ => VF.bind (TailAdvice.draws 33) fun ring =>
  VF.bind (TailAdvice.readMid 0 16 5 20 18 4 12 75 6 17) fun l0 =>
  VF.bind (TailAdvice.readMid 1 12 4 18 17 4 6 46 7 16) fun l1 =>
  VF.bind TailAdvice.readFin fun fin => VF.pure (ring, l0, l1, fin)

/-- The tree program with the riders after the commitment (`fRideProg`'s first part). -/
def treeRun (DF : DriverF RStF) : VF (TreeOutF × RStF) :=
  VF.bind (fCommit6B P17) fun _ => fTreeProgRK Ride.kdH DF Ride.PH (P17.logN + 1)

/-- The weight's inputs from the points' three sources. -/
def ctxOf (z rho : List FE2) (tro : TreeOutF) (st : RStF)
    (b : List FE2 × TailAdvice.Lv × TailAdvice.Lv × (List FE2 × List FE2)) : TailAdvice.Ctx :=
  ⟨⟨z, rho, (tro.en.pt.drop 4).take 13, tro.en.ϱ, st.r, st.en.pt.take 12, st.ϱm, st.en.pt.drop 12, st.kchal, st.lpt,
    st.ry, b.1⟩, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2⟩

/-- **The transcript (oldest first) in front of the tail, read in stage-2 order.** -/
def readCtx2 (DF : DriverF RStF) (view : ByteArray) (tr : List NV) : Option TailAdvice.Ctx :=
  match readHead view tr, treeRun DF view tr with
  | some ((z, rho), _), some ((tro, st), rest) =>
    match readBack view rest with
    | some (b, []) => some (ctxOf z rho tro st b)
    | _ => none
  | _, _ => none

/-! ## M-c9b: the tree's points at fixed transcript positions (no replay of the tree program)

The stage-2 schedule is fixed, so every point `readCtx2` takes from the tree program's run is one draw at a fixed
index of the transcript (oldest first). The indices were printed by the trace tool (`m9trace --pos`, M-c9b) from
`readCtx2`'s values on outputs of c6a, c8a and c8b (each value matches exactly one draw); the tree program's
transcript ends at index `4464`. M-s7 (S4): re-read the same way (`src/M-s7-tools/probe/M7Probe.lean`, `posReport`) on
the S4 outputs s6a/s2 and s6b/s16 (identical positions, each value one draw); the tree program ends at `4508`. A wrong index only makes the advice wrong, and an honest proof then fails. -/

/-- The draw at index `i` of the transcript (oldest first). -/
def drawAt (a : Array NV) (i : Nat) : Option FE2 :=
  match a[i]? with
  | some (.draw d) => some (fe2OfAns d)
  | _ => none

/-- `n` indices from `s` with step `d`. -/
def apos (s d n : Nat) : List Nat := (List.range n).map fun i => s + d * i

/-- The draws at the indices `is`. -/
def drawsAt (a : Array NV) (is : List Nat) : Option (List FE2) := is.mapM (drawAt a)

/-- M-f2: the fixed indices of `readCtx2F`, one table per schedule. -/
structure CtxIx where
  /-- Where the tree program's transcript ends. -/
  treeEnd : Nat
  q : List Nat
  e : List Nat
  r : List Nat
  pk : List Nat
  rm : List Nat
  es : List Nat
  kchal : List Nat
  kshift : List Nat
  ry : List Nat

/-- S4's indices (`stage2A`, every layer of today's kind, placement `P2`; read by M-s7 on S4 outputs). -/
def ixS4 : CtxIx :=
  ⟨4508, apos 4299 4 13, apos 4415 4 8, apos 126 2 12, apos 2404 5 5 ++ apos 2434 5 2 ++ apos 2559 5 5,
    apos 328 5 8, apos 2772 5 3 ++ [2845] ++ apos 2965 5 4, apos 184 2 17,
    apos 2965 5 4 ++ apos 3049 5 7 ++ [3197], apos 2559 5 11 ++ apos 2730 5 7 ++ apos 2772 5 3⟩

/-- M-f2: the H(0) schedule's indices (`stage2H = stage2AK kdH PH`), derived from the schedule (not yet re-read on
outputs of the H(0) prover): `q` the last layer's first 13 equality challenges, `e` the input end's eight, `pk` the
first 12 host challenges bound to `spL5`, `es` those of `spEnd`, `kshift` of `link`, `ry` of `wire`, `rm` of `spOut`
(the same rule gives `ixS4` from `stage2A`, entry for entry; `src/M-f2-tools/checks/PosMap.lean`). -/
def ixH0 : CtxIx :=
  ⟨4231, apos 3910 4 13, apos 4138 4 8, apos 126 2 12, apos 3490 5 7 ++ apos 3640 5 2 ++ apos 3657 5 3,
    apos 328 5 8, apos 3971 5 5 ++ apos 4054 4 3, apos 184 2 17,
    apos 498 5 6 ++ apos 527 4 3 ++ apos 655 5 3, apos 3657 5 7 ++ apos 3807 5 9 ++ apos 3971 5 5⟩

/-- Where the tree program's transcript ends (the deployed table's). -/
def treeEndIx : Nat := ixH0.treeEnd

/-- **`readCtx2` without the tree program** at the indices `ix`. -/
def readCtx2FI (ix : CtxIx) (view : ByteArray) (tr : List NV) : Option TailAdvice.Ctx := do
  let a := tr.toArray
  let ((z, rho), _) ← readHead view tr
  let (b, rest) ← readBack view (tr.drop ix.treeEnd)
  if !rest.isEmpty then failure
  let q ← drawsAt a ix.q
  let e ← drawsAt a ix.e
  let r ← drawsAt a ix.r
  let pk ← drawsAt a ix.pk
  let rm ← drawsAt a ix.rm
  let es ← drawsAt a ix.es
  let kchal ← drawsAt a ix.kchal
  let kshift ← drawsAt a ix.kshift
  let ry ← drawsAt a ix.ry
  pure ⟨⟨z, rho, q, e, r, pk, rm, es, kchal, kshift, ry, b.1⟩, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2⟩

/-- **`readCtx2` without the tree program**: the tree's points read at their fixed indices (the deployed table;
`ixH0` at the H(0) switch). -/
def readCtx2F (view : ByteArray) (tr : List NV) : Option TailAdvice.Ctx := readCtx2FI ixH0 view tr

/-- **The stage-2 tail advice**: `TailAdvice.advise` with the context read by `readCtx2F` at round 0 (M-c9b; before:
`readCtx2 DF`, a replay of the tree program; `DF` is now unused). -/
def advise (DF : DriverF RStF) (st : TailAdvice.St) (view : ByteArray) (acc : List NV) :
    TailAdvice.St × ByteArray :=
  let next : Option (Array FE2 × Array FE2) :=
    if st.round = 0 then
      match readCtx2F view acc.reverse with
      | some c => some (TailAdvice.phiTab c, (c.s.take 512).toArray)
      | none => none
    else
      match acc with
      | .draw a :: _ => some (TailAdvice.foldTab st.T (fe2OfAns a), TailAdvice.foldTab st.M (fe2OfAns a))
      | _ => none
  match next with
  | some (T, M) =>
    if 2 ≤ T.size ∧ T.size = M.size then
      let cc := TailAdvice.roundOf T M
      (⟨st.round + 1, T, M⟩, TailAdvice.bytes16 cc.1 ++ TailAdvice.bytes16 cc.2)
    else (⟨st.round + 1, #[], #[]⟩, ByteArray.empty)
  | none => (⟨st.round + 1, #[], #[]⟩, ByteArray.empty)

/-- The tail advice of the deployed verifier, with the advice's driver of the header's typed instance (M-c9: `drvFA`). -/
def adviseOf (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2) :
    TailAdvice.St → ByteArray → List NV → TailAdvice.St × ByteArray :=
  advise (drvFA Ti pw ev acc)

end Lvm6.K.RideP.Tail2
