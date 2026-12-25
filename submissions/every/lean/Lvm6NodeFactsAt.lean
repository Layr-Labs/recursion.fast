-- New for every H(0) (Δ6 R-B, statements only): the node statements generic in the slots in which the H(0) node
-- differs from the leader's: `NodeFacts6`'s template `NodeFactsAt`, the decision `DecAtWith`, the coherence of the
-- guard's slots `SlotsCoh`, the compiled scheme over a schedule (`schemeOfAt`, `Refines6At`, `QueriesAt`,
-- `Open6At`) and link 7's opening key (`WhirKeyAt`). Instances: `Lvm6NodeFactsAtH`, `Lvm6ControlsRBH`. Additive.
-- RB-r1: the openings of a schedule `opensAt`, the `BITS` class template
-- `bitsSpecsAt` (moved from `Lvm6ControlsGuardH`), `SlotsCoh`'s `opens` and `specs` ties, the program tie `ProgTie`.
-- R-B2: the generic node theorem's statement `Stmt.nodeFactsG` and its two
-- per-instance hypotheses `PlanFacts` (the child plan's static facts) and `LeafCopy` (the program's `σ_leaf` copy).
import Lvm6NodeCells
import Lvm6VGuardAt
import Lvm6VTwF
import Lvm6NodeReaders
import Lvm6NodeDeploy
import Lvm6NodeStaticG

/-!
# The generic R-B node statements (Δ6 R-B)

The leader's node statements name leader objects; the H(0) node differs in the child's plan, openings, schedule,
the node program and `Q_sig`'s pointer, the decision and its reads, and the child's traces (DESIGN-D6 §0, §1 G).

* **`PowRowsHoldAt powL`**, **`KSAliasAt row`**: `PowRowsHold` over the PoW answers `powL`; `KSAlias` with the
  digest at sponge row `row` (the leader's `3,020`, H(0)'s `Bh − 1 = 2,966`).
* **`NodeFactsAt prog pSig P opens F acc sem phys`**: `NodeFacts6` over those slots. The physical plan
  `signedFrom 0 P opens`, the PoW answers `powAnsOf P` and the sponge block count `nBlk (hashedLen6 P)` are derived
  from the plan inside the template, so they cannot disagree with it.
* **`Asm.DecAtWith P F acc sem`**: NODE5a's decision `DecAt` over the plan, the decision, its reads and the trace.
* **`Q.planAt sh sched`**: the plan of a shape's schedule (`planOf` over `sched6`, `planOfH` over `sched6H`).
* **`Q.opensAt sh sched`**: the openings of a shape's schedule (`opensP17` at `sched6 P17`, `opensP17H` at
  `sched6H P17H`).
* **`bitsSpecsAt os P phys p`**: the guard's `BITS` classes over openings `os`, plan `P`, physical plan `phys` and
  `Q_sig`'s pointer `p` (`bitsSpecs6`, `bitsSpecs6H`; moved from `Lvm6ControlsGuardH` in RB-r1).
* **`SlotsCoh sh schedOf P opens pSig powL plan specs rows KSOk`**: what ties `StaticOk6At`'s independent slots
  (`powL`, `plan`, `specs`, `KSOk`), `SGood6At`'s `rows` and `NodeFactsAt`'s openings `opens` to the child plan `P`
  and its shape. A generic node proof takes it as a hypothesis: `KSOk` is an abstract predicate, so its one
  consequence the proof needs (the alias cells, with the digest at the plan's last block) is a field.
* **`ProgTie prog B`**: the base's program is the node program `prog` at its layout (`NodeFactsAt`'s first
  conjunct at `B.Ti`). A generic node proof takes it as a hypothesis.
* **`PlanFacts P opens`** (R-B2): the child plan's static facts the node proof reads (stream geometry, the
  openings' windows and query positions, `0 < per`, grinds `≤ 64`, and that the signed physical plan keeps the QLT
  table and the drawn answer lanes). Checked once per format.
* **`LeafCopy prog`** (R-B2): the node program's `σ_leaf` copy: on a good pair in node mode, the second signature is
  the stored copy. A property of the program, proved per program.
* **`Asm.Stmt.nodeFactsG`** (R-B2, statement): the generic node theorem. From the guard's facts
  `StaticOk6At … B`, `SlotsCoh`, `ProgTie`, `PlanFacts`, `LeafCopy`, node mode, the relation `rest6Of` and the
  decision `DecAtWith`, the node facts `NodeFactsAt` hold with the stack readers.
* **`toVAt schedOf`**, **`schemeOfAt schedOf`**, **`Refines6At schedOf`**, **`QueriesAt`**, **`Open6At sh schedOf`**:
  `toV`, `schemeOf`, `Stmt.refines6`, `Open6.queries` and `Open6` with the schedule and the shape abstracted. The
  compiled scheme reads the schedule (`scheme6V`'s read widths `rwOf sh.sched`), so `schemeOf` at `P17H` is not
  the H(0) scheme: H(0) needs `schedOf = sched6H`.
* **`V.WhirKeyAt VSof sh`**: link 7's form: a verifier family reads the opening only at the shape `sh`.

The H(0) statements are in `Lvm6NodeFactsAtH` and `Lvm6NodeStmtRBH`; the controls in `Lvm6ControlsRBH`.
-/

set_option autoImplicit false

namespace Lvm6.Q

/-- **The plan of the schedule `sched` at the shape `sh`** (`planOf sh` at `sched6 sh`, `planOfH sh` at
`sched6H sh`): `q₀`, the seed `a₀ ‖ HDR`, then the items' entries. -/
def planAt (sh : Lvm6.Shape) (sched : List Lvm6.Item) : List PE6 :=
  ⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen sh⟩ :: (walk (lvOf sh) w06 (sched.flatMap (itOfs (lvOf sh)))).1

/-- **The openings of the schedule `sched` at the shape `sh`** (`opensP17` at `sched6 P17`, `opensP17H` at
`sched6H P17H`): `opens6` over the items' entries, as `planAt` walks them. -/
def opensAt (sh : Lvm6.Shape) (sched : List Lvm6.Item) : List Open6Q :=
  opens6 (lvOf sh) (sched.flatMap (itOfs (lvOf sh)))

end Lvm6.Q

namespace Lvm6.Node.Dep

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Ty (TInst6 TGoodE NoE3)
open LeanVM.Parameters

/-! ## The `BITS` classes (moved from `Lvm6ControlsGuardH`, RB-r1) -/

section BitsSpecs

open Lvm.BitsTab Lvm.Bits

/-- The draws of opening `k` of `os` (`nDraws`, `nDrawsH`). -/
def nDrawsAt (os : List Open6Q) (k : ℕ) : ℕ :=
  ((os.getD k default).t + (os.getD k default).per - 1) / (os.getD k default).per

/-- The answer bits opening `k` of `os` uses per draw (`usedBits`, `usedBitsH`). -/
def usedBitsAt (os : List Open6Q) (k : ℕ) : ℕ := (os.getD k default).per * (os.getD k default).h

/-- The output cell of answer bit `n` of draw `q` of opening `k` of `os` (`posOut`, `posOutH`). -/
def posOutAt (os : List Open6Q) (k q n : ℕ) : ℕ :=
  let o := os.getD k default
  if n < usedBitsAt os k ∧ q * o.per + n / o.h < o.t then
    bitBase6 os lay6 k + o.h * (q * o.per + n / o.h) + n % o.h
  else if n < usedBitsAt os k then
    lay6.bb + 4096 + 256 * k + (q * o.per + n / o.h - o.t) * o.h + n % o.h
  else
    lay6.bb + 5120 + 256 * k + q * (128 - usedBitsAt os k) + (n - usedBitsAt os k)

/-- The position class of opening `k`, answer lane `l`, over openings `os` and plan `P` (`posSpec6`, `posSpec6H`). -/
def posSpecAt (os : List Open6Q) (P : List PE6) (k l : ℕ) : BSpec :=
  ⟨Nat.log2 (nDrawsAt os k) + 1, nDrawsAt os k, (List.range 64).map BOut.bit, true,
    fun q ↦ sbC + ansLane6 P ((os.getD k default).pd0 + q) + l,
    fun z q ↦ posOutAt os k q (64 * l + z), noPl, 0, by intros; omega⟩

/-- The position classes: each opening of `os`, lanes `0, 1` (`posSpecs6`, `posSpecs6H`). -/
def posSpecsAt (os : List Open6Q) (P : List PE6) : List BSpec :=
  (List.range os.length).flatMap fun k ↦ [posSpecAt os P k 0, posSpecAt os P k 1]

/-- `Q_sig`'s classes at the pointer `p` (`sigSpecs6`, `sigSpecs6H`). -/
def sigSpecsAt (p : Ptr) : List BSpec :=
  let q := qsig6 sigI sigIl sbC p
  SigBits.sigSpecs sigI q.1.1 (fun _ ↦ noPl) ++ sigSpecsC sigIl sigIl.ys q.1.2.pa (fun _ ↦ noPl)

/-- The projection classes: one per opening of `os`, over the physical plan `phys`. -/
def projectionSpecsAt (os : List Open6Q) (phys : List PE6) : List BSpec :=
  os.map (Multiproof.Plan.projectionSpec phys lay6)

/-- **All `BITS` classes** over openings `os`, plan `P`, physical plan `phys` and `Q_sig`'s pointer `p`. -/
def bitsSpecsAt (os : List Open6Q) (P phys : List PE6) (p : Ptr) : List BSpec :=
  (sigSpecsAt p ++ posSpecsAt os P) ++ projectionSpecsAt os phys

end BitsSpecs

/-! ## The PoW rows and the `KS` alias cells -/

/-- **The PoW rows hold for the answers `powL`** (`PowRowsHold` at `powAns`): every answer `(q, g)` has a block
`powBlk g bw q` whose rows hold. -/
def PowRowsHoldAt (powL : List (ℕ × ℕ)) (lay : Lay) (z : ℕ → FK) : Prop :=
  ∀ a ∈ powL, ∃ bw, ∀ r ∈ (powBlk a.2 bw a.1).rows, ARowHolds lay z 0 r

/-- **The `KS` alias cells with the trace digest at sponge row `row`** (`KSAlias` at `3,020`, `KSAliasH` at
`Bh − 1`): input lanes at `xsC`, the outputs of rows `3072 + r` and `3584 + r`, the digest row at `mdC`. -/
structure KSAliasAt (row : ℕ) (v : ℕ → FK) (X Yl : ℕ → ℕ → K) : Prop where
  xs : ∀ r < 912, ∀ l < 17, v (xsC + 17 * r + l) = FK.ofBF64 (X r l)
  ys : ∀ r < 449, ∀ l < 4, v (ysC + 4 * r + l) = FK.ofBF64 (Yl l (3072 + r))
  ysl : ∀ r < 400, ∀ l < 4, v (ysC + 4 * 2 ^ 10 + 4 * r + l) = FK.ofBF64 (Yl l (3584 + r))
  md : ∀ l < 4, v (mdC + l) = FK.ofBF64 (Yl l row)

/-! ## The node's facts -/

/-- **What the circuit's relation gives at a node** (`NodeFacts6`) over the node program `prog`, `Q_sig`'s pointer
`pSig`, the child plan `P` and openings `opens`, the decision `F` with its reads `acc`, and the child's semantic and
physical traces `sem`, `phys`. The physical plan, the PoW answers and the sponge blocks are derived from `P`. -/
def NodeFactsAt (prog : Lay → Program) (pSig : Lay → Ptr → Ptr) (P : List PE6) (opens : List Open6Q)
    (F : RecursionFast.Digest → ByteArray → List V.NV → Bool) (acc : ByteArray → Trace → List V.NV)
    (sem phys : List Word → Trace) (trOf : Stack → Trace) (σOf σlOf : Stack → Sig) (x : Hdr) (q : Stack) :
    Prop :=
  ∃ (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) (ws : List Word) (N B : ℕ) (ks : ℕ → K) (Yl Mx X : ℕ → ℕ → K),
    -- the program, the guard's static facts, the relation
    Ti.Q = prog Ti.lay ∧ Ti.Q.wf = true ∧ Ti.Q.twinsOk = true ∧ NoE3 Ti.Q Ti.lay ∧ Ti.Ok ∧
    ReaddOk Ti.Q (memTi Ti L pw p) ∧ TGoodE Ti L pw p ∧
    -- `childLink6`'s inputs
    QIn6 (signedFrom 0 P opens) opens lay6 ws (memTi Ti L pw p) ∧ ws.length = 2 ^ 16 ∧ GInj N ∧
    (ctxOf Ti.Q).cells .K ≤ N ∧ sbC + 2 ^ 16 ≤ N ∧
    (∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) ∧
    (memTi Ti L pw p).k sigI.flag = 1 ∧ SigKSin sigI (memTi Ti L pw p).k ∧
    SigBits sigI (qsig6 sigI sigIl sbC (pSig Ti.lay ⟨nK, 0⟩)).1.1 (memTi Ti L pw p).k ∧
    (memTi Ti L pw p).k sigIl.flag = 1 ∧ SigKSinC sigIl (memTi Ti L pw p).k ∧
    SigBitsC sigIl (qsig6 sigI sigIl sbC (pSig Ti.lay ⟨nK, 0⟩)).1.2.pa (memTi Ti L pw p).k ∧
    Multiproof.Plan.ProjectedLinks (signedFrom 0 P opens) lay6 opens (memTi Ti L pw p) ∧
    -- the PoW rows
    PowRowsHoldAt (powAnsOf P) Ti.lay (Ti.zOf L pw p.1 p.2) ∧
    -- the node's sponge rows and digest cells (CB-4)
    B ≤ 3072 ∧ Lvm.KG.OutRel 12 25 ks Yl ∧
    Lvm.KG.SpongeLink 12 (rowsBK2 B 3471 3936) ks (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X) ∧
    B = Lvm.KSponge.nBlk (hashedLen6 P) ∧
    (∀ i < 3072, ∀ l < 17, (Mx i l).toBitVec.toNat = lw ws (17 * i + l)) ∧
    (∀ l < 4, (memTi Ti L pw p).k (sigI.md + l) = FK.ofBF64 (Yl l (B - 1))) ∧
    -- the decision
    F (digAt (memTi Ti L pw p).k sigI.vk) (reassemble6 P (sem ws)) (acc (reassemble6 P (sem ws)) (sem ws)) = true ∧
    -- the readers
    digAt (memTi Ti L pw p).k sigI.vk = x.vk ∧ digAt (memTi Ti L pw p).k sigI.cL = x.c' ∧
    trOf q = phys ws ∧ σOf q = sigAt' (memTi Ti L pw p).k sigI.sg ∧
    σlOf q = sigAtP (memTi Ti L pw p).k sigIl.sg

/-! ## The coherence of the guard's slots -/

/-- **The guard's slots agree with the child plan** `P` of the shape `sh` under the schedule map `schedOf`: the plan
and the openings are the shape's, the QLT plan and the PoW answers are `P`'s, the `BITS` classes are the
template's at the openings, the plan, its physical plan and `Q_sig`'s pointer `pSig`, the child trace fits the
sponge's first segment, the sponge relation's rows are its blocks', and the `KS` alias fact puts the digest at its
last block (on the stack's sponge columns, for every candidate pair `toPair q`).

The shape is read only through `planAt sh`, `opensAt sh` and `schedOf sh`, which at the instances read its
levels, seed length and schedule but not `qS` or `piLen`. So this slot does not separate `P17` from `P17H`, which
differ only there: the plan is what the node proof uses, and the query bound is read from `sh.qS`
by `Open6At` and `QueriesAt`.

The pointer slot `pSig` is not tied to the program: the `specs` field puts the `BITS` classes
of `Q_sig` at `pSig lay ⟨nK, 0⟩`, and the guard's `bits` field requires every class's blocks to be in the layout's
`aux` table. A `pSig` that is not `Q_sig`'s pointer in the program makes that guard check fail, which costs
completeness (the node theorem is vacuous), not soundness. -/
structure SlotsCoh (sh : Shape) (schedOf : Shape → List Item) (P : List PE6) (opens : List Open6Q)
    (pSig : Lay → Ptr → Ptr) (powL : List (ℕ × ℕ)) (plan : List PE6) (specs : Lay → List Lvm.BitsTab.BSpec)
    (rows : List ℕ) (KSOk : TInst6 → Prop) : Prop where
  /-- The child plan is the plan of the shape's schedule. -/
  shape : P = Lvm6.Q.planAt sh (schedOf sh)
  /-- The child openings are the openings of the shape's schedule. -/
  openings : opens = Lvm6.Q.opensAt sh (schedOf sh)
  /-- The guard's QLT plan is the child plan. -/
  plan : plan = P
  /-- The guard's PoW answers are the child plan's. -/
  powL : powL = powAnsOf P
  /-- The guard's `BITS` classes are the template's at the child openings, the child plan, its physical plan and
  `Q_sig`'s pointer `pSig lay ⟨nK, 0⟩`. -/
  specs : specs = fun lay ↦ bitsSpecsAt opens P (signedFrom 0 P opens) (pSig lay ⟨nK, 0⟩)
  /-- The child trace fits the sponge's first segment. -/
  fits : Lvm.KSponge.nBlk (hashedLen6 P) ≤ 3072
  /-- The sponge relation's continuation rows are the child trace's blocks'. -/
  rows : rows = rowsBK2 (Lvm.KSponge.nBlk (hashedLen6 P)) 3471 3936
  /-- The `KS` alias fact gives the alias cells with the digest at the child trace's last block. -/
  ks : ∀ (Ti : TInst6) (pw : ℕ → FK) (q : Stack), KSOk Ti →
    KSAliasAt (Lvm.KSponge.nBlk (hashedLen6 P) - 1) (memTi Ti Ty.L6 pw (Ty.toPair q)).k (SP.xOf q) (SP.yOf q)

/-! ## The program tie -/

/-- **The base's program is the node program `prog` at its layout** (`B.Ti.Q = prog B.Ti.lay`): the first conjunct
of `NodeFactsAt` at the base's instance, which the guard's facts do not give (the leader's base is built as
`tiOfL lay6`, whose program is `progQ6 lay6`; H(0)'s as `tiOfLH layQ6H`). -/
def ProgTie (prog : Lay → Program) (B : Lvm6.V.TyBase6) : Prop :=
  B.Ti.Q = prog B.Ti.lay

/-! ## The per-instance hypotheses of the generic node theorem (R-B2) -/

/-- **The child plan's static facts the node proof reads** (R-B2), over the plan `P` and the openings `opens`: the
stream geometry (`streamOkL6`), the openings' plan windows (`opensOK`) and query positions (`qOkS6` at the
deployed `16, 6, 11`), every opening has positions per draw and every grind is at most 64 (`nodeStaticG`), and the
signed physical plan `signedFrom 0 P opens` keeps the QLT table and the answer lane of every drawn position. At
the leader: `streamOkP17`, `opensOKP17`, `qOkSP17`, `nodeStaticB_true`, `table_kept`, `posLane_same`. -/
structure PlanFacts (P : List PE6) (opens : List Open6Q) : Prop where
  /-- The stream geometry of the plan. -/
  stream : streamOkL6 P = true
  /-- Every opening's plan window. -/
  opensOk : opensOK P opens = true
  /-- The openings' query positions (the deployed `16, 6, 11`). The node proof reads only the path count from it
  (`draw_facts`); the rest is checked at the deployed constants and not narrowed. -/
  queries : qOkS6 P opens 16 6 11 = true
  /-- `0 < per` for every opening, every grind `≤ 64`. The node proof reads only `0 < per` from it (`opens_per`);
  the grind bound is kept, not narrowed. -/
  static : nodeStaticG P opens = true
  /-- The signed physical plan keeps the QLT table. -/
  table : qltData6 (signedFrom 0 P opens) lay6 = qltData6 P lay6
  /-- The signed physical plan keeps the answer lane of every drawn position. -/
  lanes : ∀ o ∈ opens, ∀ j < o.t,
    ansLane6 (signedFrom 0 P opens) (o.pd0 + j / o.per) = ansLane6 P (o.pd0 + j / o.per)

/-- **The node program `prog` copies `σ_leaf`** (R-B2; `sigLeaf_of_tgoodE` at `progQ6`): on every good pair of an
instance that runs `prog` (with the guard's program facts and `readd`) in node mode (flag cell `1`), the second
signature `sigAtP … sigIl.sg` is the stored copy at `sgC + 597`. A property of the program's `σ_leaf` gadget. -/
def LeafCopy (prog : Lay → Program) : Prop :=
  ∀ (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec),
    Ti.Q = prog Ti.lay → Ti.Q.wf = true → Ti.Q.twinsOk = true → NoE3 Ti.Q Ti.lay → Ti.Ok →
    ReaddOk Ti.Q (memTi Ti L pw p) → TGoodE Ti L pw p → (memTi Ti L pw p).k (pbC + 1) = 1 →
    sigAtP (memTi Ti L pw p).k sigIl.sg = sigAt' (memTi Ti L pw p).k (sgC + 597)

end Lvm6.Node.Dep

namespace Lvm6.Node.Asm

open RecursionFast Lvm6.Q Lvm.Replay Lvm.QSig
open Lvm6.Ty (toPair L6)
open Lvm6.Node.Dep
open Lvm6.V (TyBase6)

/-- **The decision `hdec`** (`DecAt`) over the plan `P`, the decision `F`, its reads `acc` and the semantic trace
`sem`, at the memory of the pair `toPair q` with the header's public words. -/
def DecAtWith (P : List PE6) (F : Digest → ByteArray → List V.NV → Bool) (acc : ByteArray → Trace → List V.NV)
    (sem : List Word → Trace) (B : TyBase6) (x : Hdr) (q : Stack) : Prop :=
  let M := memTi B.Ti L6 (QD.pwOf B.Ti (hdrBytes x)) (toPair q)
  F (digAt M.k sigI.vk) (reassemble6 P (sem (wsOf M))) (acc (reassemble6 P (sem (wsOf M))) (sem (wsOf M))) = true

section NodeFactsG

open Lvm.Typed Lvm.Loop Lvm.Loop.Build

/-- **R-B2, the generic node theorem** (statement; `nodeFacts6_deployed` generic in the slots). For every guard
fact `o : StaticOk6At powL plan specs regT KSOk B` whose slots agree with the child plan `P` of a shape
(`SlotsCoh`), whose base runs `prog` (`ProgTie`), whose plan has its static facts (`PlanFacts`) and whose program
copies `σ_leaf` (`LeafCopy`): in node mode, the relation `rest6Of rows B o x q` and the decision `DecAtWith` give
`NodeFactsAt` at the same `prog`, `pSig`, `P`, `opens`, `F`, `acc`, `sem`, `phys`, with the stack readers (the
trace `phys (wsS q)`, `σOfS`, `σlOfS`). The region slot `regT` is free: the node facts do not read it. -/
def Stmt.nodeFactsG : Prop :=
  ∀ {powL : List (ℕ × ℕ)} {plan : List PE6} {specs : Lay → List Lvm.BitsTab.BSpec}
    {regT : Lay → YSrc → List (YReg × ℕ)} {KSOk : Lvm6.Ty.TInst6 → Prop} {sh : Shape} {schedOf : Shape → List Item}
    {P : List PE6} {opens : List Open6Q} {pSig : Lay → Ptr → Ptr} {rows : List ℕ} {prog : Lay → Program}
    (B : TyBase6) (o : Lvm6.V.StaticOk6At powL plan specs regT KSOk B),
    SlotsCoh sh schedOf P opens pSig powL plan specs rows KSOk → ProgTie prog B → PlanFacts P opens →
    LeafCopy prog →
    ∀ (F : Digest → ByteArray → List V.NV → Bool) (acc : ByteArray → Trace → List V.NV) (sem phys : List Word → Trace)
      (x : Hdr) (q : Stack), x.b = 1 → Lvm6.V.rest6Of rows B o x q → DecAtWith P F acc sem B x q →
      NodeFactsAt prog pSig P opens F acc sem phys (fun q ↦ phys (wsS q)) σOfS σlOfS x q

end NodeFactsG

end Lvm6.Node.Asm

namespace Lvm6

open RecursionFast Lvm.T LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal

/-! ## The compiled scheme over a schedule -/

/-- **The `VShape` the verifier walks under the schedule map `schedOf`** (`toV` at `sched6`, `toVH` at
`sched6H`). -/
def toVAt (schedOf : Shape → List Item) (sh : Shape) : V.VShape :=
  ⟨2 ^ sh.logN, sh.phiVars, sh.levs, schedOf sh⟩

/-- **The compiled scheme of `prog` under the schedule map `schedOf`** (`schemeOf` at `sched6`): V1's specified
scheme of `schedOf sh` (its read widths `rwOf (schedOf sh)`) with `P := prog sh vk`. -/
def schemeOfAt (schedOf : Shape → List Item) (prog : Shape → Digest → List UInt8 → VerifierProgram Bool)
    (sh : Shape) (vk : Digest) : Lvm.FS.Scheme :=
  V.schemeP (toVAt schedOf sh) vk (prog sh vk)

/-- **T7 `refines6` under the schedule map `schedOf`** (`Stmt.refines6` at `sched6`). -/
def Refines6At (schedOf : Shape → List Item) (VS : Shape → SProg)
    (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) : Prop :=
  ∀ sh, Refines (VS sh) (schemeV (schemeOfAt schedOf prog sh))

/-- **`V_S` asks at most `sh.qS` queries**, on every proof and oracle (`Open6`'s field `queries` at `sh`). -/
def QueriesAt (VS : SProg) (sh : Shape) : Prop :=
  ∀ vk c π (H : ByteArray → Digest), ((VS vk c π).queries H).length ≤ sh.qS

/-- **The six obligations of the certificate at the shape `sh`** under the schedule map `schedOf` (`Open6` at `P17`
and `sched6`). -/
structure Open6At (sh : Shape) (schedOf : Shape → List Item) (VS : Shape → SProg)
    (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (EX : Digest → Proof → Log → Option Wit)
    (extX : XProg) : Prop where
  /-- `VS_queries` at `sh`. -/
  queries : ∀ vk c π (H : ByteArray → Digest), ((VS sh vk c π).queries H).length ≤ sh.qS
  /-- `refines6` at `sh`, against the scheme of `schedOf sh`. -/
  refines : Refines (VS sh) (schemeV (schemeOfAt schedOf prog sh))
  /-- `kcert6`, its message format (`Fmt`), `εFS_kcert6` and `ext_eq6` (T5, T8). -/
  sound : ∀ vk, ∃ K : Lvm.FS.KCert (schemeOfAt schedOf prog sh vk) (Rel (accV (VS sh) vk)),
    Nonempty (Lvm.FS.Scheme.Fmt K) ∧ Lvm.FS.Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K
  /-- The extractor decodes `W` proofs. -/
  wBranch : ∀ c π L, isS π = false → EX c π L = RecursionFast.WitnessSending.decode π
  /-- `computes6`. -/
  computes : Computes extX EX fuel6
  /-- The program within `progCap` statements. -/
  size : extX.body.size ≤ progCap

end Lvm6

namespace Lvm6.V

open RecursionFast Lvm.T LeanVM.Protocol.Compile

/-- **Link 7's form: `VSof` reads the opening only at the shape `sh`**: at `sh`, `VSof` is the same with V's
opening `fun _ cl ↦ whirP cl` and with the shape-keyed `whirAt whirP` (the certificate's). -/
def WhirKeyAt (VSof : (Shape → StackClaim6 → VerifierProgram Bool) → Shape → SProg) (sh : Shape) : Prop :=
  VSof (fun _ cl ↦ Whir.whirP cl) sh = VSof (whirAt Whir.whirP) sh

end Lvm6.V
