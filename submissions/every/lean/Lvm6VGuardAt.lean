-- New for every H(0) (Δ6 R-A, statements only): the guard's facts, the typed instance, the relation `rest`, the
-- sponge relation and the certificate's phase statements, generic in the five slots in which the H(0) circuit
-- differs from the leader's (DESIGN-D6 §1 G, §5). The leader's objects and the H(0) ones are instances
-- (`Lvm6VGuardAtH`, `Lvm6ControlsRAH`). Additive: no existing definition changes.
import Lvm6VGuard
import Lvm6SpPhase
import Lvm6TyFollows
import Lvm6WhirFollow
import Lvm6WhirCommit
import Lvm6WhirBack
import Lvm6VQueries
import Lvm6XCorrect
import Lvm6P17MemoS
import SmallCapsFastReader

/-!
# The guard-generic R-A objects (Δ6 R-A)

The leader's node proofs read the guard's facts `StaticOk6` through nine fields; five of `Deployed6`'s fields name
leader objects (DESIGN-D6 §5): the PoW answers, the QLT plan, the `BITS` classes, the region targets and the `KS`
alias fact. The H(0) twins `StaticOk6H`/`Deployed6H` (C4) differ in exactly those five.

* **`Deployed6At powL plan specs regs KSOk`**, **`StaticOk6At …`**: the facts with the five slots abstracted.
* **`inst6Of B o`**, **`inst6FOf B o`**: the typed instance (`inst6`, `inst6F`) at the facts `o`; it reads only
  `lay`, `one`, `maps`, which are the same in every instance.
* **`inst6G g ok`**, **`inst6FG g ok`**: the same, generic over the guard: a Bool `g` with `ok : g B = true →
  StaticOk6At … B`. The leader is `g = staticOk6`; H(0) is `g = staticOk6HC layR6H pS0H`.
* **`SGood6At rows`**: the sponge relation (`SP.SGood6`) over the continuation rows `rows` of check L3 (the leader's
  `contRows6`, H(0)'s `contRows6H`).
* **`rest6Of rows B o`**, **`rest6G rows g ok`**: the relation `rest` (`rest6`): the sponge relation and the typed
  relation of the instance.
* **`phasesWWith tree sponge inst`**: the certificate's phases (`phasesW`) with the tree and sponge programs
  abstracted; **`PhaseSpecsWith tree sponge rows inst`**: `PhaseSpecs` of those phases at `SGood6At rows` and the
  typed relation of `inst` (`phaseSpecsW`'s statement).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Typed Lvm.BitsTab Lvm.E2V Lvm.Loop Lvm6.Node.Dep
open Lvm6.Q (PE6)

/-! ## The guard's facts -/

/-- **`Deployed6` with its H(0)-specific slots abstracted**: the PoW answers `powL`, the plan of the QLT table
`plan`, the `BITS` classes `specs`, the region targets `regs` and the `KS` alias statement `KSOk`. -/
structure Deployed6At (powL : List (ℕ × ℕ)) (plan : List PE6) (specs : Lay → List BSpec)
    (regs : Lay → YSrc → List (YReg × ℕ)) (KSOk : Ty.TInst6 → Prop) (Ti : Ty.TInst6) (bs bg : ℕ) : Prop where
  pow : ∀ a ∈ powL, ∃ bw, Lvm.Q2.powBlk a.2 bw a.1 ∈ Ti.lay.aux
  cst : Ti.lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 plan lay6)]
  pub : ∀ l < 2 ^ 10, Ti.lay.cst? (pbC + l) = none ∧
    Ti.lay.wordK (pbC + l) = QD.pubBase Ti + l ∧ Ti.src? (QD.pubBase Ti + l) = some .pub
  noPub : (∀ j < 2 ^ 16, Ti.src? (Ti.lay.wordK (sbC + j)) ≠ some .pub) ∧
    (∀ i < 597, Ti.src? (Ti.lay.wordK (sgC + i)) ≠ some .pub) ∧
    (∀ i < 597, Ti.src? (Ti.lay.wordK (dstC + i)) ≠ some .pub)
  bits : ∀ S ∈ specs Ti.lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ Ti.lay.aux ∧ outBlk6 S w x ∈ Ti.lay.aux
  regCom : QC.RegAff Ti .com Ti.comW (regs Ti.lay .com)
  regKs : QC.RegAff Ti .ks Ti.ksW (regs Ti.lay .ks)
  grd : GrdFacts Ti (cellPar6 bs bg)
  ks : KSOk Ti

/-- **`StaticOk6` with the node's five slots abstracted**: the same nine fields, in the same order, with
`node : Deployed6At …` (the region targets are named `regT` here; `regs` is the field of `regsOkB`). -/
structure StaticOk6At (powL : List (ℕ × ℕ)) (plan : List PE6) (specs : Lay → List BSpec)
    (regT : Lay → YSrc → List (YReg × ℕ)) (KSOk : Ty.TInst6 → Prop) (B : TyBase6) : Prop where
  lay : B.Ti.lay.okB B.Ti.Q = true
  regs : regsOkB B.Ti = true
  /-- The class table against `Q`'s rows. -/
  phi : phiChk B.Ti.Q B.Ti.lay B.P = true
  tyLay : QD.TyLayOk B.Ti
  one : B.Ti.src? B.Ti.lay.one = some .one
  maps : B.Ti.MapsFit Ty.L6
  node : Deployed6At powL plan specs regT KSOk B.Ti B.bs B.bg
  /-- The stream and signature regions. -/
  streamRegs : StreamRegsAt6 B.Ti B.bs B.bg
  /-- NODE5b's assembly facts. -/
  asm : Lvm6.Node.Asm.AsmOk6 B.Ti

variable {powL : List (ℕ × ℕ)} {plan : List PE6} {specs : Lay → List BSpec}
  {regT : Lay → YSrc → List (YReg × ℕ)} {KSOk : Ty.TInst6 → Prop}

/-! ## The typed instance -/

/-- **The typed instance at a header**, from the guard's facts `o` (`inst6`, `inst6H`): the base's instance, the
public words `pwOf` of the header's bytes, the accumulator `accFix`. -/
def inst6Of (B : TyBase6) (o : StaticOk6At powL plan specs regT KSOk B) (x : Hdr) : Ty.TyInst6 :=
  ⟨B.Ti, QD.pwOf B.Ti (Lvm6.hdrBytes x), accFix x, ⟨o.lay, o.one⟩, o.maps, accFix_len x⟩

/-- `inst6Of` with the public words read from an array (`inst6F`, `inst6FH`). -/
def inst6FOf (B : TyBase6) (o : StaticOk6At powL plan specs regT KSOk B) (x : Hdr) : Ty.TyInst6 :=
  let pb := QD.pubBase B.Ti
  { inst6Of B o x with pw := Lvm6.Cert.pwOfW pb (Lvm6.hdrBytes x).toArray }

/-- **The typed instance behind a guard** `g` whose truth gives the facts (`ok`). -/
def inst6G (g : TyBase6 → Bool) (ok : ∀ B, g B = true → StaticOk6At powL plan specs regT KSOk B)
    (B : TyBase6) (h : g B = true) : Hdr → Ty.TyInst6 :=
  inst6Of B (ok B h)

/-- `inst6G` with the public words read from an array. -/
def inst6FG (g : TyBase6 → Bool) (ok : ∀ B, g B = true → StaticOk6At powL plan specs regT KSOk B)
    (B : TyBase6) (h : g B = true) : Hdr → Ty.TyInst6 :=
  inst6FOf B (ok B h)

/-! ## The sponge relation and `rest` -/

/-- **The sponge relation over the continuation rows `rows`** (`SP.SGood6` at `contRows6`): the region is valid,
the outputs are related, and the sponge link continues over `rows`. -/
def SGood6At (rows : List ℕ) (q : Stack) : Prop :=
  KB.RegionValidB 12 (SP.spOf q) ∧ Lvm.KG.OutRel 12 25 (SP.spOf q) (SP.yOf q) ∧
    Lvm.KG.SpongeLink 12 rows (SP.spOf q) (fun i l ↦ SP.yOf q l i)
      (Lvm.KG.ksMsg (Lvm.KG.ksSplitN 12 10) (SP.mOf q) (SP.xOf q))

/-- **The relation `rest`** at the facts `o` (`rest6`): the sponge relation over `rows` and the typed relation of
the instance at the header. -/
def rest6Of (rows : List ℕ) (B : TyBase6) (o : StaticOk6At powL plan specs regT KSOk B) (x : Hdr)
    (q : Stack) : Prop :=
  SGood6At rows q ∧ Ty.TGood6 (inst6Of B o x) q

/-- **`rest` behind a guard** `g` whose truth gives the facts (`ok`). -/
def rest6G (rows : List ℕ) (g : TyBase6 → Bool) (ok : ∀ B, g B = true → StaticOk6At powL plan specs regT KSOk B)
    (B : TyBase6) (h : g B = true) : Hdr → Stack → Prop :=
  rest6Of rows B (ok B h)

/-! ## The certificate's phases and their statements -/

/-- **The certificate's phases with the tree and sponge programs abstracted** (`phasesW`): the commitment, the
typed phases of `inst`, ring switching and the shape-keyed opening are the leader's. -/
noncomputable def phasesWWith (tree sponge : Shape → Hdr → VerifierProgram TreeOut) (inst : Hdr → Ty.TyInst6) :
    Phases :=
  ⟨commit6, tree, sponge, fun sh x => Ty.typedPhase6 sh (inst x), ringPhase6, whirAt Whir.whirP⟩

/-- **The phase statements of `phasesWWith`** (`phaseSpecsW`'s statement): `PhaseSpecs` over W1's seam `I6`, with
the sponge relation over `rows` and the typed relation of `inst`. -/
def PhaseSpecsWith (tree sponge : Shape → Hdr → VerifierProgram TreeOut) (rows : List ℕ)
    (inst : Hdr → Ty.TyInst6) : Prop :=
  PhaseSpecs (phasesWWith tree sponge inst) Whir.I6 (fun _ q => SGood6At rows q) (fun x q => Ty.TGood6 (inst x) q)

end Lvm6.V
