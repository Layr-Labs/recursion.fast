-- New for every H(0) (Δ6 R-C, statements only): the deployed wiring and the leader's certificate route generic in
-- the slots in which H(0) differs from the leader: the fast verifier `fastVerifierAt`, the extractor
-- `extractLayeredWith`, the submissions `canonicalLayeredAt`/`submissionLayeredAt`, the raw proof of a wire proof
-- `RawOfAt`, the route's statements (`expanded_accepts`, `LayeredEdenLaw`, `layered_final_on/off`, `layered_queries`,
-- `layeredCertifiedWith`) as templates. Instances: `SmallCapsCertH`, `Lvm6ControlsRCH`. Additive.
import SmallCapsReaderL
import Lvm6VGuardAt
import Lvm6NodeFactsAt
import Lvm6VS1W
import Lvm6XTop
import LvmXSearch
import Lvm6XCorrect
import Lvm6NodeReaders

/-!
# The generic deployed wiring and certificate route (Δ6 R-C, route (b))

The leader's `fastVerifier` (`SmallCapsSoundBase`) and C4's `fastVerifierHQ` (`SmallCapsHQ`), both removed in the
swap, were the same program with different slots. The leader's certificate (`SmallCapsCertificateGlue`, removed in
the swap: `layeredCertifiedWith`) went through
`expanded_accepts` (a wire proof the fast verifier accepts has a raw proof, `RawOf`, that `VSasm` accepts),
`LayeredEdenLaw` (the extractor program's denotation on a wire proof is the scheme's witness of its raw proof),
`layered_final_on`/`layered_final_off` (the knowledge state's extraction step with and without the guard) and
`layered_queries`. Each is stated here as a template whose leader instance is the leader's statement up to
definitional unfolding (pinned in `Lvm6ControlsRCH` by elaborating the leader's theorem at the template's type).

* **`fastVerifierAt y schedOf dec g ok B ev sh`**: the verifier template; its `VShape` (`toVAt schedOf sh`) and typed
  instance (`inst6FG g ok B h`) are derived from the slots.
* **`extractLayeredWith VS eden`**, **`canonicalLayeredAt VS ir`**, **`submissionLayeredAt VS ir`**: the extractor and
  the two submissions (`extractLayered`, `canonicalSubmission`, `submissionLayered`) at the verifier `VS` and the
  extractor IR `ir`.
* **`IrOk y VS ir`**: the named hypotheses on an extractor IR (`dispatch`, `size`, `computes`).
* **`weaveAt y`**, **`RestoredAt y`**, **`RawOfAt y`**: `weave`, `Restored`, `RawOf` at the layout `y`. The compact
  branch expands the front with the decoder's own `expandFrontWL y` (the leader's `RawOf` uses the byte-level
  `expandFront`, equal to `expandFrontWL layoutP17` by `expandFrontW_eq`).
* **`layeredWitnessAt sh childOf`**: `layeredWitness` at the header shape `sh` and the child reader `childOf`.
* **`Stmt.expanded_acceptsAt R G VSw VSr`**, **`LayeredEdenLawAt R schedOf sh Fol wit ir`**,
  **`Stmt.layered_final_onAt K Law S`**, **`Stmt.layered_final_offAt G S`**, **`Stmt.layered_queriesAt VS`**,
  **`Stmt.layeredCertifiedAt Law VS ir`**: the route's statements at their slots.

Controls in `Lvm6ControlsRCH`.
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.Cert
open Lvm.Typed Lvm.BitsTab Lvm.E2V Lvm.Loop
open Lvm6.Q (PE6)
open LeanVM.Protocol.Compile (Ev VerifierProgram)

/-- **The deployed fast verifier at its slots**: behind the guard `g` on the base `B`, the SmallCaps decoder at the
layout `y` over the verifier shape of `schedOf` at `sh`, deciding by `dec` at the guard's typed instance, the class
table's evaluation `ev` and the shape `sh`; without the guard it rejects (`fastVerifier`, `fastVerifierHQ`).

A specification form: do not deploy an instance of it as a compiled definition. The compiled template is not
specialised, so it evaluates the guard `g B` on every call (about 4.2 s at H(0)); a deployed verifier tests an arity-0
guard constant, evaluated once at start-up, and is proved equal to its template instance (`fastVerifierH`,
`fastVerifierH_at`). -/
def fastVerifierAt {powL : List (ℕ × ℕ)} {plan : List PE6} {specs : Lay → List BSpec}
    {regT : Lay → YSrc → List (YReg × ℕ)} {KSOk : Ty.TInst6 → Prop} (y : Layout) (schedOf : Lvm6.Shape → List Lvm6.Item)
    (dec : (Hdr → Ty.TyInst6) → (List FE2 → FE2) → Lvm6.Shape → ByteArray → List NV → Bool)
    (g : TyBase6 → Bool) (ok : ∀ B, g B = true → StaticOk6At powL plan specs regT KSOk B) (B : TyBase6)
    (ev : List FE2 → FE2) (sh : Lvm6.Shape) : SProg := fun vk c p ↦
  if h : g B = true then runSmallCapsFastL y (toVAt schedOf sh) (dec (inst6FG g ok B h) ev sh) vk c p
  else .ret false

/-- **The extractor at the verifier `VS`** (`extractLayered`): an `S` proof in the contract's domain by the program's
denotation `eden`, outside it by the total search over `VS`'s acceptance; a `W` proof decoded. -/
def extractLayeredWith (VS : SProg) (eden : Digest → Proof → Log → Option Wit) (c : Digest) (p : Proof) (L : Log) :
    Option Wit :=
  if isS p = true then
    if W.InDomW c p L then eden c p L
    else search (accV VS) (digestAt p 88) c
  else WitnessSending.decode p

/-- **The canonical submission at the verifier `VS` and the extractor IR `ir`** (`canonicalSubmission`): `submissionOf`
of `VS`, the extractor `extractLayeredWith VS` of `ir`'s denotation and `ir`'s program. -/
def canonicalLayeredAt (VS : SProg) (ir : XIR) : Submission :=
  submissionOf VS (extractLayeredWith VS (Eden mem6 mpwX ir)) (toProg mem6 mpwX ir)

/-- **The deployed submission at the verifier `VS` and the extractor IR `ir`** (`submissionLayered`):
`canonicalLayeredAt VS ir` with `V := VwithS VS`. -/
def submissionLayeredAt (VS : SProg) (ir : XIR) : Submission :=
  {canonicalLayeredAt VS ir with V := VTw.VwithS VS}

/-- **The named hypotheses on an extractor IR `ir`** at the layout `y` and the verifier `VS`: its compact branch is
selected at `y`'s packed size, its program fits `progCap`, and it computes its extractor within `fuel6`. -/
structure IrOk (y : Layout) (VS : SProg) (ir : XIR) : Prop where
  /-- The IR starts with the parse that flags proofs of `y.packed` bytes (`parseIR`). A format commitment kept for
  the negative (`leaderIR_not_dispatchH`: the leader's IR dispatches at the leader's packed size), not a premise the
  certificate's proof uses. -/
  dispatch : ∃ rest, ir = .seq (parseIR y.packed) rest
  /-- The program within `progCap` statements. -/
  size : (toProg mem6 mpwX ir).body.size ≤ progCap
  /-- The program computes the extractor within `fuel6`. -/
  computes : Computes (toProg mem6 mpwX ir) (extractLayeredWith VS (Eden mem6 mpwX ir)) fuel6

/-! ## The raw proof of a wire proof at a layout -/

/-- **`weave` at the layout `y`**: the raw proof from a front and three openings, the openings placed at `y.weave`'s
front offsets and the front read up to `y.frontBytes`. -/
def weaveAt (y : Layout) (front : ByteArray) (op : Array ByteArray) : ByteArray :=
  front.extract 0 y.weave.1 ++ op.getD 0 ByteArray.empty ++ front.extract y.weave.1 y.weave.2.1 ++
    op.getD 1 ByteArray.empty ++ front.extract y.weave.2.1 y.weave.2.2 ++ op.getD 2 ByteArray.empty ++
    front.extract y.weave.2.2 y.frontBytes

/-- **`Restored` at the layout `y`**: the front has `y.frontBytes` bytes, the openings have `y.opens`' sizes, and
`raw` is the front with the openings woven in at `y` (`weaveAt`). -/
def RestoredAt (y : Layout) (front raw : Proof) (opened : List ByteArray) : Prop :=
  front.size = y.frontBytes ∧ opened.map ByteArray.size = y.opens ∧ raw = weaveAt y front opened.toArray

/-- **The raw proof of a wire proof at the layout `y`** (`RawOf` at `y`): a compact proof (`y.packed` bytes) whose
front the decoder expands (`expandFrontWL y`) and which is restored with its openings to `raw` (`RestoredAt`); or a
fallback proof (`y.fallbackBytes` bytes) whose first `y.rawBytes` bytes are `raw`. The openings are any byte strings
of `y.opens`' sizes, unconstrained beyond their sizes (as in the leader's `RawOf`). The relation is an interface of
the certificate route (`expanded_accepts`, `LayeredEdenLaw`), not part of the claim: the certificate is about the
deployed submission, and a wrong relation can make the route unprovable, not the certificate unsound. -/
inductive RawOfAt (y : Layout) (p : Proof) : Proof → Prop
  /-- The compact format. -/
  | compact {raw front : Proof} {opened : List ByteArray}
      (size : isCompactSizeH y p.size) (expanded : expandFrontWL y (Inplace30.restoreHead p) = some front)
      (restored : RestoredAt y front raw opened) : RawOfAt y p raw
  /-- The fallback format. -/
  | fallback (size : p.size = y.fallbackBytes) : RawOfAt y p (p.extract 0 y.rawBytes)

/-! ## The route's statements at their slots -/

/-- **The witness of an extraction at the header shape `sh`** (`layeredWitness` at `sh` and `childOf`): `witOf6` of
the header read at `sh`, the stack `pick6` picks from the history, the child `childOf` reads off that stack and the
leaf signature it stores. -/
noncomputable def layeredWitnessAt (sh : Lvm6.Shape) (childOf : Stack → Signed) (I : OpeningIface) (_ : Digest)
    (x : List UInt8) (h : List Ev) : Wit :=
  let q := pick6 I h
  witOf6 (hdrView sh x) q (childOf q) (Node.Asm.σlOfS q)

/-- **`expanded_accepts` at its slots** (statement template): behind the guard `G`, a proof that the wire verifier
`VSw` accepts on a log has a raw proof (`R`) that the raw verifier `VSr` accepts on the same log. -/
def Stmt.expanded_acceptsAt (R : Proof → Proof → Prop) (G : Prop) (VSw : SProg) (VSr : G → SProg) : Prop :=
  ∀ (guard : G) {vk c : Digest} {π : Proof} {L : Log}, (VSw vk c π).runLog L = some true →
    ∃ raw, R π raw ∧ (VSr guard vk c raw).runLog L = some true

/-- **`LayeredEdenLaw` at its slots** (statement template): for phases `Φ` meeting `Fol` with the certificate's
opening, when the compiled scheme of `prog6 Φ` under the schedule map `schedOf` at the shape `sh` extracts `(x, h)`
from a raw proof `raw` (`R`) of an `S` proof `π` in the contract's domain, on a log with no bad entry and under the
extractor's conjuncts at `sh` (`G6` at `sh`), the denotation of the extractor IR `ir` on `π` is the witness `wit`. -/
def LayeredEdenLawAt (R : Proof → Proof → Prop) (schedOf : Lvm6.Shape → List Lvm6.Item) (sh : Lvm6.Shape)
    (Fol : Phases → Prop) (wit : OpeningIface → Digest → List UInt8 → List Ev → Wit) (ir : XIR) : Prop :=
  ∀ {Φ : Phases} (_hPF : Fol Φ) (_hw : Φ.whir = whirAt Whir.whirP)
    {SGood TGood : Hdr → Stack → Prop} {vk c : Digest} {π raw : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (_ex : (schemeOfAt schedOf (prog6 Φ) sh vk).Ex (fun _ x h => (x,h)) c raw L = some (x,h))
    (_input : R π raw) (_is : isS π = true) (_dom : W.InDomW c π L)
    (_noBad : ¬ Lvm.FS.Bad L) (_good : ExtAll Whir.I6 SGood TGood sh x h ∧ RG Whir.I6 Whir.GWDc sh h),
    Eden mem6 mpwX ir c π L = some (wit (Whir.I6 sh) c x h)

/-- **`layered_final_on` at its slots** (statement template): under the extraction law `Law`, behind the guard `G`,
a proof the submission `S` accepts on a log within `logCap` whose potential under the knowledge certificate `K` is
below `1` is extracted by `S`'s extractor to a witness of `S`'s relation. -/
def Stmt.layered_final_onAt {G : Prop} {Sc : Digest → G → Lvm.FS.Scheme} {Rr : Digest → Digest → Wit → Prop}
    (K : ∀ vk g, Lvm.FS.KCert (Sc vk g) (Rr vk)) (Law : Prop) (S : Submission) : Prop :=
  Law → ∀ (vk : Digest) (guard : G) (L : Log) (c : Digest) (p : Proof), L.length ≤ logCap →
    Lvm.FS.Scheme.μ (K vk guard) L < 1 → (S.V vk c p).runLog L = some true →
      ∃ w, S.E c p L = some w ∧ Rel (S.acc vk) c w

/-- **`layered_final_off` at its slots** (statement template): without the guard `G`, every proof the submission `S`
accepts is extracted by `S`'s extractor to a witness of `S`'s relation. -/
def Stmt.layered_final_offAt (G : Prop) (S : Submission) : Prop :=
  ∀ (vk : Digest), ¬ G → ∀ (L : Log) (c : Digest) (p : Proof), (S.V vk c p).runLog L = some true →
    ∃ w, S.E c p L = some w ∧ Rel (S.acc vk) c w

/-- **`layered_queries` at its slot** (statement template): the wire verifier `VS` asks at most the contract's
`qVlvm` queries. -/
def Stmt.layered_queriesAt (VS : SProg) : Prop :=
  ∀ (vk c : Digest) (p : Proof) (H : ByteArray → Digest), ((VS vk c p).queries H).length ≤ qVlvm

/-- **`layeredCertifiedWith` at its slots** (statement template): the extraction law `Law` gives the certificate of
`submissionLayeredAt VS ir` against `declared6`. -/
def Stmt.layeredCertifiedAt (Law : Prop) (VS : SProg) (ir : XIR) : Prop :=
  Law → CertificateR declared6 (submissionLayeredAt VS ir)

end Multiproof.SmallCaps
