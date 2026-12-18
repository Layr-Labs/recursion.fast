-- New for every H(0) (Δ6 R-C): controls of the generic deployed wiring and certificate route (`SmallCapsVerifierAt`)
-- and of their H(0) instances (`SmallCapsCertH`): the leader's verifier, extractor, submissions, raw-proof relation,
-- route statements (`expanded_accepts`, `LayeredEdenLaw`, `layered_final_on/off`, `layered_queries`,
-- `layeredCertifiedWith`) are each an instance of one template; slot negatives.
import SmallCapsCertH
import SmallCapsResourceSize
import Lvm6ControlsRAH
import Lvm6ControlsRBH
import SmallCapsExpandedH
import SmallCapsCertPfH
import SmallCapsIRH
import SmallCapsFrontH
import SmallCapsOutH
import Lvm6LayP
import Lvm6MultiaffPhases
import Lvm6MultiaffSponge
import Lvm6NodeAsmR
import Lvm6NodeAux
import Lvm6NodeBitsSound
import Lvm6NodeCells
import Lvm6NodeFinC
import Lvm6NodeFinH
import Lvm6NodeFinS
import Lvm6NodeFinZ
import Lvm6NodeLayF
import Lvm6NodeReaders
import Lvm6NodeSignedSlots
import Lvm6NodeTailHP
import Lvm6NodeTiQ
import Lvm6NodeV
import Lvm6P17Memo
import Lvm6P17MemoS
import Lvm6SpPhase
import Lvm6Stmt
import Lvm6TyFollows
import Lvm6TyStmt
import Lvm6VGuard
import Lvm6VGuard6H
import Lvm6VHdr
import Lvm6VM2KH
import Lvm6VPhi2L
import Lvm6VPhiDiagData
import Lvm6VQueries
import Lvm6VS1W
import Lvm6WOnly
import Lvm6WhirBack
import Lvm6WhirCommit
import Lvm6WhirFollow
import Lvm6XCorrect
import Lvm6XExt
import Lvm6XIndOpen18
import LvmXSearch
import Rate3PhiCorrection
import SmallCapsChildOut
import SmallCapsDispatch
import SmallCapsFastReader
import SmallCapsFrontSem
import SmallCapsInput
import SmallCapsLayoutH
import SmallCapsMachineFacts
import SmallCapsReadRows
import SmallCapsReaderL
import SmallCapsReorder
import SmallCapsResourceFrontSize
import SmallCapsRunBounds
import SmallCapsSignedChild
import SmallCapsWordMap
import SmallCapsEmitH
import SmallCapsLayerStaticH

/-!
# Controls of the R-C templates (Δ6 R-C, route (b))

Δ6 swap: the leader's verifier, extractor, submission and route statements are gone from the entry, so their
instances of the templates went with them; the H(0) instances below are pinned and proved satisfiable.

* **`fastVerifierAt`**: with the guard false it rejects (`fastVerifierAt_off`); behind the guard it is the decoder at
  its slots (`fastVerifierAt_on`). `fastVerifierH`, written out on the closed guard `guard6H` and shape `shVH`, is the
  template at the H(0) slots (`fastVerifierH_at`, `SmallCapsCertH`; `fastVerifierH_P17`); `shVH` is pinned (`shVH_eq`)
  and reads the H(0) schedule map (`shVH_ne`). The derived `VShape` (`toVAt_P17`, `toVAt_P17H`). Negatives (slots):
  `layoutH_ne`, `toVAt_sched_ne`, `qS_P17H_ne` / `P17H_ne` (shape), `contRows6H_ne` / `staticOk6H_at` (the guard's
  facts, R-A).
* **The bridge**: `Stmt.fastVerifierH_on` gives `Stmt.deployedBridgeH` through the proved `VwithS_eq`, `VwithT_eq`
  (`deployedBridgeH_of_on`).
* **`extractLayeredWith`, `canonicalLayeredAt`, `submissionLayeredAt`**: the H(0) extractor at `fastVerifierH`
  (`extractLayeredH_with`), the ship as the canonical H(0) submission (`submissionShipH_canonical`);
  the branches (`extractLayeredWith_dom`, `_out`, `_W`); the domain branch reads `eden` (`extractLayeredWith_eden_ne`);
  the canonical submission reads its verifier (`canonicalLayeredAt_V_ne`).
* **`weaveAt`, `RestoredAt`, `RawOfAt`**: at the leader's layout they are `weave`, `Restored` (`weaveAt_P17`,
  `restoredAt_P17`, by `rfl`) and `RawOf` (`rawOfAt_P17`, constructor by constructor and `expandFrontW_eq`); a
  fallback proof of H(0)'s size has its raw proof (`rawOfAtH_fallback`); `layoutH`'s front and openings fill its raw
  proof (`layoutH_sizes`). Negatives: the leader's wire sizes are not
  H(0)'s (`rawOf_not_rawOfAtH`), the H(0) front size is not the leader's (`restoredAt_H_not_P17`), the H(0) weave is
  not the leader's (`weaveAt_H_ne`).
* **`layeredWitnessAt`**: pinned at H(0) (`layeredWitnessH_def`, `layeredWitnessH_eq`); it reads its child slot
  (`layeredWitnessAt_child_ne`).
* **The route's templates**, each satisfiable: the H(0) theorem at the template's H(0) instance (`expanded_acceptsAt_H`,
  `layeredEdenLawAt_H`, `layered_final_onAt_H`, `layered_final_offAt_H`, `layered_queriesAt_H`, `layeredCertifiedAt_H`);
  `layeredCertH` pinned (`layeredCertH_at`). Negatives: `expanded_acceptsAt_restricts`, `layered_final_offAt_restricts`,
  `layered_queriesAt_restricts`.
* **The route at H(0)**: each H(0) statement pinned to its template at the H(0) slots written out
  (`expanded_acceptsH_def`, `layeredWitnessH_def`, `layeredEdenLawH_def`, `layered_final_onH_def`,
  `layered_final_offH_def`, `layered_queriesH_def`, `layeredCertifiedH_def`); the composition gives the ship from
  `ShipObligH` (`shipCertifiedH_of`).
* **Strict pins**: `restoredAt_def`, `rawOfAt_compact_intro`, `layeredEdenLawAt_def` (slots read at a generic layout
  or shape) and `expanded_acceptsH_eq`, `layeredWitnessH_eq`, `layeredEdenLawH_eq`, `layered_final_onH_eq` (H(0)
  slots, reducible transparency), against mutants that are definitionally equal at the leader's layout or at `P17H`.
* **`IrOk`**: `irH` meets it at the H(0) slots (`irOk_H`); the leader's IR fails the H(0) pin `IrOkH`
  (`leaderIR_not_dispatchH`, `leaderIR_not_IrOkH`).
* **`submissionShipH`**: its `V`, `acc`, `E`, `ext` are the H(0) verifier's and `irH`'s (`submissionShipH_V`,
  `_acc`, `_E`, `_ext`); it is the canonical H(0) submission (`submissionShipH_canonical`, as
  `submissionLayered_eq`).
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## The verifier template -/

/-- **Positive** (the shape slot reads only `P17`'s fields): at the H(0) slots the template is the same at `P17` as at
`P17H`, which differs from `P17` only in `qS` and `piLen` (an equivalent mutant, RC26). -/
theorem fastVerifierH_P17 :
    fastVerifierAt layoutH sched6H FBH guard6HG guard6HG_ok base6H phiFast6H P17 = fastVerifierH := by
  rw [fastVerifierH_at]
  rfl

/-- **Positive** (the guard): without the guard, the template rejects every proof. -/
theorem fastVerifierAt_off {powL : List (ℕ × ℕ)} {plan : List Q.PE6} {specs : Typed.Lay → List BitsTab.BSpec}
    {regT : Typed.Lay → Typed.YSrc → List (Typed.YReg × ℕ)} {KSOk : Ty.TInst6 → Prop} (y : Layout)
    (schedOf : Shape → List Lvm6.Item)
    (dec : (Hdr → Ty.TyInst6) → (List FE2 → FE2) → Shape → ByteArray → List NV → Bool)
    (g : TyBase6 → Bool) (ok : ∀ B, g B = true → StaticOk6At powL plan specs regT KSOk B) (B : TyBase6)
    (ev : List FE2 → FE2) (sh : Shape) (h : g B = false) :
    fastVerifierAt y schedOf dec g ok B ev sh = fun _ _ _ ↦ .ret false := by
  funext vk c p
  unfold fastVerifierAt
  rw [dite_eq_right (by rw [h]; decide)]

/-- **Positive** (the slots): behind the guard, the template is the decoder at `y`, over `toVAt schedOf sh`, deciding
by `dec` at the guard's instance, `ev` and `sh`. -/
theorem fastVerifierAt_on {powL : List (ℕ × ℕ)} {plan : List Q.PE6} {specs : Typed.Lay → List BitsTab.BSpec}
    {regT : Typed.Lay → Typed.YSrc → List (Typed.YReg × ℕ)} {KSOk : Ty.TInst6 → Prop} (y : Layout)
    (schedOf : Shape → List Lvm6.Item)
    (dec : (Hdr → Ty.TyInst6) → (List FE2 → FE2) → Shape → ByteArray → List NV → Bool)
    (g : TyBase6 → Bool) (ok : ∀ B, g B = true → StaticOk6At powL plan specs regT KSOk B) (B : TyBase6)
    (ev : List FE2 → FE2) (sh : Shape) (h : g B = true) :
    fastVerifierAt y schedOf dec g ok B ev sh =
      fun vk c p ↦ runSmallCapsFastL y (toVAt schedOf sh) (dec (inst6FG g ok B h) ev sh) vk c p := by
  funext vk c p
  unfold fastVerifierAt
  rw [dite_eq_left h]

/-- **Positive** (derived shape): the template's `VShape` at the leader's slots is the leader's `shV6`. -/
theorem toVAt_P17 : toVAt sched6 P17 = shV6 := rfl

/-- **Positive** (derived shape): the template's `VShape` at the H(0) slots is `toVH P17H`. -/
theorem toVAt_P17H : toVAt sched6H P17H = toVH P17H := rfl

/-- **Negative** (layout slot): the H(0) layout is not the leader's (`146,776` packed bytes against `150,472`). -/
theorem layoutH_ne : layoutH ≠ layoutP17 := by
  intro h
  have := congrArg Layout.packed h
  revert this
  decide

/-- **Negative** (schedule slot): at `P17H` the derived `VShape` under `sched6H` is not the one under `sched6`. -/
theorem toVAt_sched_ne : toVAt sched6H P17H ≠ toVAt sched6 P17H := by
  intro h
  exact sched6H_P17H_ne (congrArg V.VShape.sched h)

/-- **Negative** (the H(0) verifier's guard): without `guard6H`, `fastVerifierH` rejects every proof. -/
theorem fastVerifierH_off (h : guard6H ≠ true) (vk c : Digest) (p : Proof) : fastVerifierH vk c p = .ret false := by
  unfold fastVerifierH
  rw [dite_eq_right h]

/-- **Positive** (`shVH` pinned): the H(0) verifier shape is the template's `VShape` at the H(0) slots, `toVH P17H`. -/
theorem shVH_eq : shVH = toVAt sched6H P17H ∧ shVH = toVH P17H := ⟨rfl, rfl⟩

/-- **Negative** (`shVH` reads the H(0) schedule map): it is not the shape under the leader's schedule map. -/
theorem shVH_ne : shVH ≠ toVAt sched6 P17H := toVAt_sched_ne

/-! ## The bridge to S9′'s verifier -/

/-- **Positive** (reduction): the bridge follows from `Stmt.fastVerifierH_on` and the proved wrapper lemmas
`VwithS_eq`, `VwithT_eq`. -/
theorem deployedBridgeH_of_on (h : Stmt.fastVerifierH_on) : Stmt.deployedBridgeH := fun g ↦ by
  rw [VTw.VwithS_eq, VTw.VwithT_eq, h g]

/-- **Positive** (`Stmt.deployedBridgeH` pinned): its body. -/
theorem deployedBridgeH_def : Stmt.deployedBridgeH ↔ ∀ h : guard6H = true,
    VTw.VwithS fastVerifierH = Vwith (layeredVSH (V.typedV (inst6H base6H (guard6H_ok h))) ringPhase6 V.whirV) :=
  Iff.rfl

/-! ## The extractor and the submission -/

/-- **Positive** (the domain branch): an `S` proof in the contract's domain goes to `eden`. -/
theorem extractLayeredWith_dom (VS : SProg) (eden : Digest → Proof → Log → Option Wit) {c : Digest} {p : Proof}
    {L : Log} (hS : isS p = true) (hD : W.InDomW c p L) : extractLayeredWith VS eden c p L = eden c p L := by
  rw [extractLayeredWith, ite_eq_left hS, ite_eq_left hD]

/-- **Positive** (the search branch): outside the domain, the search over `VS`'s acceptance at the proof's key. -/
theorem extractLayeredWith_out (VS : SProg) (eden : Digest → Proof → Log → Option Wit) {c : Digest} {p : Proof}
    {L : Log} (hS : isS p = true) (hD : ¬ W.InDomW c p L) :
    extractLayeredWith VS eden c p L = search (accV VS) (digestAt p 88) c := by
  rw [extractLayeredWith, ite_eq_left hS, ite_eq_right hD]

/-- **Positive** (the `W` branch): a `W` proof is decoded. -/
theorem extractLayeredWith_W (VS : SProg) (eden : Digest → Proof → Log → Option Wit) {c : Digest} {p : Proof}
    {L : Log} (hS : isS p = false) : extractLayeredWith VS eden c p L = WitnessSending.decode p := by
  rw [extractLayeredWith, ite_eq_right (by rw [hS]; decide)]

/-- A one-byte `S` proof (the controls' witness): the kind byte `'S'` alone. -/
def pS1 : Proof := ⟨#[0x53]⟩

theorem pS1_S : isS pS1 = true := by decide

theorem pS1_dom : W.InDomW default pS1 [] := by decide

/-- **Negative** (the `eden` slot is read): two denotations that differ on an `S` proof in the domain give two
different extractors. -/
theorem extractLayeredWith_eden_ne (VS : SProg) (w : Wit) :
    extractLayeredWith VS (fun _ _ _ ↦ none) default pS1 [] ≠
      extractLayeredWith VS (fun _ _ _ ↦ some w) default pS1 [] := by
  rw [extractLayeredWith_dom _ _ pS1_S pS1_dom, extractLayeredWith_dom _ _ pS1_S pS1_dom]
  simp

/-- **Negative** (the verifier slot is read): the canonical submissions at a verifier accepting every `S` proof and
at one rejecting every proof differ (on the one-byte `S` proof). -/
theorem canonicalLayeredAt_V_ne (ir : XIR) :
    canonicalLayeredAt (fun _ _ _ ↦ .ret true) ir ≠ canonicalLayeredAt (fun _ _ _ ↦ .ret false) ir := by
  intro h
  have := congrArg (fun S : Submission ↦ (S.V default default pS1).runLog []) h
  simp only [canonicalLayeredAt, submissionOf, V_S _ _ _ _ pS1_S] at this
  cases this

/-! ## The ship -/

/-- **Positive** (ship `V`): the deployed verifier is `VwithS fastVerifierH`. -/
theorem submissionShipH_V (irH : XIR) : (submissionShipH irH).V = VTw.VwithS fastVerifierH := rfl

/-- **Positive** (ship `acc`): the relation's acceptance is `accV` of the H(0) verifier. -/
theorem submissionShipH_acc (irH : XIR) : (submissionShipH irH).acc = accV fastVerifierH :=
  acc_eq _ _ (by rw [submissionShipH_V, VTw.VwithS_eq, VTw.VwithT_eq]) rfl

/-- **Positive** (template, H(0) extractor): `extractLayeredH` is `extractLayeredWith` at `fastVerifierH`. -/
theorem extractLayeredH_with (irH : XIR) :
    extractLayeredH irH = extractLayeredWith fastVerifierH (Eden mem6 mpwX irH) := rfl

/-- **Positive** (ship `E`): the extractor is the H(0) extractor at `irH`. -/
theorem submissionShipH_E (irH : XIR) : (submissionShipH irH).E = extractLayeredH irH := rfl

/-! ## The named hypotheses on the extractor IR -/

/-- **Positive** (`IrOk`, satisfiable; Δ6 swap, replacing the leader's `irOk_leader`): the H(0) IR meets the named
hypotheses at the H(0) layout and verifier (`irH_ok`). -/
theorem irOk_H : IrOk layoutH fastVerifierH irH := irH_ok

/-- **Negative** (`dispatch`): the leader's IR selects its compact branch at the leader's `150,472` bytes, not at
H(0)'s `146,776`. -/
theorem leaderIR_not_dispatchH : ¬ ∃ rest, layeredIR descentBody = .seq (parseIR layoutH.packed) rest := by
  rintro ⟨rest, h⟩
  simp only [layeredIR, parseIR, kindPs, XIR.seq.injEq, XIR.blk.injEq, List.cons.injEq] at h
  have hk := (Prim.const.injEq _ _ _ _).mp h.1.2.2.2.2.2.2.1
  revert hk
  decide

/-- **Negative** (the leader's `E` fails the H(0) pin): the leader's extractor IR (`layeredIR descentBody`) does not
meet the H(0) IR's named hypotheses. -/
theorem leaderIR_not_IrOkH : ¬ IrOkH (layeredIR descentBody) := fun h ↦ leaderIR_not_dispatchH h.dispatch

/-- **Positive** (`ShipObligH` pinned): the named hypotheses and the extraction law at `irH`. -/
theorem shipObligH_def (irH : XIR) : ShipObligH irH ↔ IrOk layoutH fastVerifierH irH ∧ LayeredEdenLawH irH :=
  Iff.rfl

/-- **Positive** (`Stmt.shipCertifiedH` pinned): the certificate against `declared6` of the ship's submission at
`fastVerifierH`. -/
theorem shipCertifiedH_def (irH : XIR) :
    Stmt.shipCertifiedH irH ↔ CertificateR declared6 (submissionLayeredAt fastVerifierH irH) := Iff.rfl

/-- **Positive** (ship `ext`): the extractor program is `irH`'s. -/
theorem submissionShipH_ext (irH : XIR) : (submissionShipH irH).ext = toProg mem6 mpwX irH := rfl

/-- **Positive** (as `submissionLayered_eq`): the ship's submission is the canonical H(0) submission, whose
`V` is the contract's `Vwith fastVerifierH`. -/
theorem submissionShipH_canonical (irH : XIR) : submissionShipH irH = canonicalLayeredAt fastVerifierH irH := by
  unfold submissionShipH submissionLayeredAt
  rw [VTw.VwithS_eq, VTw.VwithT_eq]
  rfl

/-! ## The raw proof of a wire proof at a layout -/

/-- **Positive** (`weaveAt` at the leader's layout): the leader's `weave`. -/
theorem weaveAt_P17 : weaveAt layoutP17 = weave := rfl

/-- **Positive** (`RestoredAt` at the leader's layout): the leader's `Restored`. -/
theorem restoredAt_P17 : RestoredAt layoutP17 = Restored := rfl

/-- **Positive** (`RawOfAt` at the leader's layout): the leader's `RawOf`, constructor by constructor; the compact
front's expansion is the decoder's `expandFrontWL layoutP17` (`expandFrontW`), equal to `RawOf`'s byte-level
`expandFront` (`expandFrontW_eq`). -/
theorem rawOfAt_P17 {p raw : Proof} : RawOfAt layoutP17 p raw ↔ RawOf p raw := by
  constructor
  · rintro (⟨size, expanded, restored⟩ | ⟨size⟩)
    · exact .compact size (by rw [← expandFrontW_eq]; exact expanded) restored
    · exact .fallback size
  · rintro (⟨size, expanded, restored⟩ | ⟨size⟩)
    · exact .compact size
        (by rw [show expandFrontWL layoutP17 = expandFrontW from rfl, expandFrontW_eq]; exact expanded) restored
    · exact .fallback size

/-- A proof of H(0)'s fallback size (`276,456` zero bytes; the controls' witness). -/
def pFH : Proof := ⟨Array.replicate 276456 0⟩

/-- **Positive** (`RawOfAt layoutH`, satisfiable): a fallback proof of H(0)'s size has its first `171,048` bytes as its
raw proof. -/
theorem rawOfAtH_fallback : RawOfAt layoutH pFH (pFH.extract 0 171048) :=
  .fallback (show (Array.replicate 276456 (0 : UInt8)).size = 276456 from Array.size_replicate ..)

/-- **Positive** (`layoutH` is coherent): the H(0) front and the three openings fill the raw proof
(`67,448 + 103,600 = 171,048` bytes), so `RestoredAt layoutH` can hold. -/
theorem layoutH_sizes : layoutH.frontBytes + layoutH.opens.sum = layoutH.rawBytes := by decide

/-- **Negative** (the layout slot is read): a wire proof of the leader's (`RawOf`: `150,472` or `281,976` bytes) has no
raw proof at the H(0) layout (`146,776` or `276,456` bytes). -/
theorem rawOf_not_rawOfAtH {p raw raw' : Proof} (h : RawOf p raw) : ¬ RawOfAt layoutH p raw' := by
  intro h'
  have hs := h.packed_or_fallback
  cases h' with
  | compact size _ _ => rcases hs with e | e <;> rw [e] at size <;> revert size <;> decide
  | fallback size => rcases hs with e | e <;> rw [e] at size <;> revert size <;> decide

/-- **Negative** (the front size is read): a front restored at the H(0) layout (`67,448` bytes) is not restored at the
leader's (`71,496` bytes). -/
theorem restoredAt_H_not_P17 {front raw : Proof} {opened : List ByteArray} (h : RestoredAt layoutH front raw opened) :
    ¬ Restored front raw opened := by
  intro h'
  have a := h.1
  have b := h'.1
  rw [a] at b
  revert b
  decide

/-- A front of the leader's size (`71,496` zero bytes; the controls' witness). -/
def frontP17 : ByteArray := ⟨Array.replicate 71496 0⟩

/-- **Negative** (the weave offsets and front size are read): with no openings, the H(0) weave of a front of the
leader's size keeps `67,448` bytes, the leader's `71,496`. -/
theorem weaveAt_H_ne : weaveAt layoutH frontP17 #[] ≠ weave frontP17 #[] := by
  have hf : frontP17.size = 71496 := show (Array.replicate 71496 (0 : UInt8)).size = 71496 from Array.size_replicate ..
  have eH : (weaveAt layoutH frontP17 #[]).size = 67448 := by
    show (frontP17.extract 0 57896 ++ ByteArray.empty ++ frontP17.extract 57896 58536 ++ ByteArray.empty ++
      frontP17.extract 58536 67088 ++ ByteArray.empty ++ frontP17.extract 67088 67448).size = 67448
    simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_empty, hf]
    decide
  have eL : (weave frontP17 #[]).size = 71496 := by
    show (frontP17.extract 0 61944 ++ ByteArray.empty ++ frontP17.extract 61944 62584 ++ ByteArray.empty ++
      frontP17.extract 62584 71136 ++ ByteArray.empty ++ frontP17.extract 71136 71496).size = 71496
    simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_empty, hf]
    decide
  intro h
  have := congrArg ByteArray.size h
  rw [eH, eL] at this
  revert this
  decide

/-! ## The extraction witness -/

/-- **Negative** (the child slot is read): in node mode (a header with `b ≠ 0`), two child readers that read different
children give different witnesses. -/
theorem layeredWitnessAt_child_ne (sh : Shape) (I : OpeningIface) (σ : Sig) :
    layeredWitnessAt sh (fun _ ↦ ⟨ByteArray.empty, [], σ⟩) ≠ layeredWitnessAt sh (fun _ ↦ ⟨⟨#[0]⟩, [], σ⟩) := by
  intro e
  have := congrFun (congrFun (congrFun (congrFun e I) default) (List.replicate 16 1)) []
  have hb : ¬ (hdrView sh (List.replicate 16 1)).b = 0 := by simp only [hdrView]; decide
  simp only [layeredWitnessAt, witOf6, hb, ↓reduceIte, Wit.node.injEq, Signed.mk.injEq] at this
  have := congrArg ByteArray.size this.2.2.1.1
  revert this
  decide

/-! ## The route's templates at the H(0) slots (satisfiable)

At the Δ6 swap the leader's instances of the route's templates went with the leader's statements; the H(0)
instances below hold, by the H(0) proofs. -/

/-- **Positive** (satisfiable): `expanded_accepts`' template holds at the H(0) slots (`expanded_acceptsH_proof`). -/
theorem expanded_acceptsAt_H :
    Stmt.expanded_acceptsAt (RawOfAt layoutH) (guard6H = true) fastVerifierH
      (fun g ↦ VSasmH (V.typedV (inst6H base6H (guard6H_ok g))) ringPhase6 (whirAt Whir.whirP) P17H) :=
  expanded_acceptsH_proof

/-- **Positive** (satisfiable): `LayeredEdenLaw`'s template holds at the H(0) slots and `irH`
(`layeredEdenLawH_proof`). -/
theorem layeredEdenLawAt_H :
    LayeredEdenLawAt (RawOfAt layoutH) sched6H P17H (fun Φ ↦ PhasesFollowH Φ P17H) layeredWitnessH irH :=
  layeredEdenLawH_proof

/-- **Positive** (satisfiable): `layered_final_on`'s template holds at `layeredCertH` and the canonical H(0)
submission at `irH` (`layered_final_onH_proof`). -/
theorem layered_final_onAt_H (irH : XIR) :
    Stmt.layered_final_onAt layeredCertH (LayeredEdenLawH irH) (canonicalLayeredAt fastVerifierH irH) :=
  layered_final_onH_proof irH

/-- **Positive** (satisfiable): `layered_final_off`'s template holds behind the H(0) guard
(`layered_final_offH_proof`). -/
theorem layered_final_offAt_H (irH : XIR) :
    Stmt.layered_final_offAt (guard6H = true) (canonicalLayeredAt fastVerifierH irH) :=
  layered_final_offH_proof irH

/-- **Positive** (satisfiable): `layered_queries`' template holds at `fastVerifierH` (`layered_queriesH_proof`). -/
theorem layered_queriesAt_H : Stmt.layered_queriesAt fastVerifierH := layered_queriesH_proof

/-- **Positive** (satisfiable): `layeredCertifiedWith`'s template holds at `irH` (`layeredCertifiedH_proof`,
`irH_ok`). -/
theorem layeredCertifiedAt_H : Stmt.layeredCertifiedAt (LayeredEdenLawH irH) fastVerifierH irH :=
  layeredCertifiedH_proof irH irH_ok

/-- **Positive** (`layeredCertH` pinned; Δ6 swap, replacing its leader twin `layeredCert_at`): the H(0) knowledge
certificate is `layeredCertHWith` at the H(0) phase facts (`phaseSpecsWH_proof`, `openGoodWH`, `prog6H_noGrind`),
i.e. `kcert6At sched6H` of the H(0) program (`kcert6At_sched6` pins `kcert6At` itself). Its scheme slot's negative
is `schemeOfH_rw_ne` (`Lvm6ControlsRBH`). -/
theorem layeredCertH_at (vk : Digest) (g : guard6H = true) :
    layeredCertH vk g = layeredCertHWith g vk (phaseSpecsWH_proof _) (openGoodWH _) (prog6H_noGrind _ vk) := rfl

/-- **Negative** (template): a wire verifier accepting every proof with no raw proof related fails it. -/
theorem expanded_acceptsAt_restricts :
    ¬ Stmt.expanded_acceptsAt (fun _ _ ↦ False) True (fun _ _ _ ↦ .ret true) (fun _ _ _ _ ↦ .ret true) := by
  intro h
  obtain ⟨_, hf, _⟩ := h trivial (vk := default) (c := default) (π := default) (L := []) rfl
  exact hf

/-- **Negative** (template): a submission accepting every `S` proof whose extractor returns nothing fails it. -/
theorem layered_final_offAt_restricts (extX : XProg) :
    ¬ Stmt.layered_final_offAt False (submissionOf (fun _ _ _ ↦ .ret true) (fun _ _ _ ↦ none) extX) := by
  intro h
  obtain ⟨w, hw, -⟩ := h default id [] default pS1 (by
    show (Vwith (fun _ _ _ ↦ .ret true) default default pS1).runLog [] = some true
    rw [V_S _ _ _ _ pS1_S]
    rfl)
  cases hw

/-- `n` queries, then accept (the controls' verifier). -/
def manyQ : ℕ → OProg Bool
  | 0 => .ret true
  | n + 1 => .query ByteArray.empty fun _ ↦ manyQ n

theorem manyQ_queries (H : ByteArray → Digest) : ∀ n, ((manyQ n).queries H).length = n
  | 0 => rfl
  | n + 1 => by simp only [manyQ, OProg.queries, List.length_cons, manyQ_queries H n]

/-- **Negative** (template): a verifier asking `qVlvm + 1` queries fails it. -/
theorem layered_queriesAt_restricts : ¬ Stmt.layered_queriesAt (fun _ _ _ ↦ manyQ (qVlvm + 1)) := by
  intro h
  have := h default default default (fun _ ↦ default)
  rw [manyQ_queries] at this
  omega

/-- **Positive** (`kcert6At` pinned): at the leader's schedule map it is T5's `kcert6`. -/
theorem kcert6At_sched6 {R : Digest → Wit → Prop} {Ext : List UInt8 → List Ev → Prop} {L : ENNReal}
    (prog : Lvm6.Shape → Digest → List UInt8 → VerifierProgram Bool) (sh : Lvm6.Shape) (vk : Digest)
    (SI : ∀ x, Spec ((schemeOf prog sh vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Ext x h) (εI6 : ENNReal) L 0)
    (hL : L ≤ εI6) (hng : ∀ x, (prog sh vk x).NoGrind) (X : Ext6 (schemeOf prog sh vk) R Ext) :
    kcert6At sched6 prog sh vk SI hL hng X = kcert6 prog sh vk SI hL hng X := rfl

/-! ## The route at H(0), pinned to its templates at the H(0) slots -/

/-- **Positive** (`Stmt.expanded_acceptsH` pinned). -/
theorem expanded_acceptsH_def : Stmt.expanded_acceptsH ↔
    ∀ (g : guard6H = true) {vk c : Digest} {π : Proof} {L : Log}, (fastVerifierH vk c π).runLog L = some true →
      ∃ raw, RawOfAt layoutH π raw ∧
        (VSasmH (V.typedV (inst6H base6H (guard6H_ok g))) ringPhase6 (whirAt Whir.whirP) P17H vk c raw).runLog L =
          some true :=
  Iff.rfl

/-- **Positive** (`layeredWitnessH` pinned): the leader's witness at `P17H` and the H(0) child reader. -/
theorem layeredWitnessH_def : layeredWitnessH = fun I _ x h ↦
    witOf6 (hdrView P17H x) (pick6 I h)
      (childFromPhysicalH (Node.Asm.trOfSH (pick6 I h)) (Node.Asm.σOfS (pick6 I h))) (Node.Asm.σlOfS (pick6 I h)) :=
  rfl

/-- **Positive** (`LayeredEdenLawH` pinned). -/
theorem layeredEdenLawH_def (irH : XIR) : LayeredEdenLawH irH ↔
    ∀ {Φ : Phases} (_ : PhasesFollowH Φ P17H) (_ : Φ.whir = whirAt Whir.whirP)
      {SGood TGood : Hdr → Stack → Prop} {vk c : Digest} {π raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
      (_ : (schemeOfH (prog6 Φ) P17H vk).Ex (fun _ x h => (x,h)) c raw L = some (x,h))
      (_ : RawOfAt layoutH π raw) (_ : isS π = true) (_ : W.InDomW c π L) (_ : ¬ Lvm.FS.Bad L)
      (_ : ExtAll Whir.I6 SGood TGood P17H x h ∧ RG Whir.I6 Whir.GWDc P17H h),
      Eden mem6 mpwX irH c π L = some (layeredWitnessH (Whir.I6 P17H) c x h) :=
  Iff.rfl

/-- **Positive** (`Stmt.layered_final_onH` pinned). -/
theorem layered_final_onH_def (irH : XIR)
    (K : ∀ (vk : Digest) (g : guard6H = true), Lvm.FS.KCert
      (schemeOfH (prog6H (V.typedV (inst6H base6H (guard6H_ok g))) ringPhase6 (whirAt Whir.whirP)) P17H vk)
      (Rel (accV fastVerifierH vk))) :
    Stmt.layered_final_onH irH K ↔ (LayeredEdenLawH irH → ∀ (vk : Digest) (g : guard6H = true) (L : Log)
      (c : Digest) (p : Proof), L.length ≤ logCap → Lvm.FS.Scheme.μ (K vk g) L < 1 →
        ((canonicalLayeredAt fastVerifierH irH).V vk c p).runLog L = some true →
          ∃ w, (canonicalLayeredAt fastVerifierH irH).E c p L = some w ∧
            Rel ((canonicalLayeredAt fastVerifierH irH).acc vk) c w) :=
  Iff.rfl

/-- **Positive** (`Stmt.layered_final_offH` pinned). -/
theorem layered_final_offH_def : Stmt.layered_final_offH ↔ ∀ (irH : XIR) (vk : Digest), ¬ guard6H = true →
    ∀ (L : Log) (c : Digest) (p : Proof), ((canonicalLayeredAt fastVerifierH irH).V vk c p).runLog L = some true →
      ∃ w, (canonicalLayeredAt fastVerifierH irH).E c p L = some w ∧
        Rel ((canonicalLayeredAt fastVerifierH irH).acc vk) c w :=
  Iff.rfl

/-- **Positive** (`Stmt.layered_queriesH` pinned): the bound is the contract's `qVlvm`. -/
theorem layered_queriesH_def : Stmt.layered_queriesH ↔
    ∀ (vk c : Digest) (p : Proof) (H : ByteArray → Digest), ((fastVerifierH vk c p).queries H).length ≤ qVlvm :=
  Iff.rfl

/-- **Positive** (`Stmt.layeredCertifiedH` pinned). -/
theorem layeredCertifiedH_def : Stmt.layeredCertifiedH ↔
    ∀ irH : XIR, IrOk layoutH fastVerifierH irH → LayeredEdenLawH irH →
      CertificateR declared6 (submissionLayeredAt fastVerifierH irH) :=
  Iff.rfl

/-- **Positive** (composition): `Stmt.layeredCertifiedH` gives the ship's certificate at every extractor IR meeting
the ship's obligations. -/
theorem shipCertifiedH_of (h : Stmt.layeredCertifiedH) (irH : XIR) (o : ShipObligH irH) : Stmt.shipCertifiedH irH :=
  h irH o.1 o.2

/-! ## Strict pins (slots read at a generic layout or shape, or syntactically at the H(0) slots) -/

/-- **Positive** (`RestoredAt` pinned at every layout): it reads `y`'s front size, opening sizes and weave. -/
theorem restoredAt_def (y : Layout) (front raw : Proof) (opened : List ByteArray) :
    RestoredAt y front raw opened ↔
      front.size = y.frontBytes ∧ opened.map ByteArray.size = y.opens ∧ raw = weaveAt y front opened.toArray :=
  Iff.rfl

/-- **Positive** (`RawOfAt.compact` at every layout): a proof of `y.packed` bytes whose front `expandFrontWL y`
expands and is restored at `y` has that raw proof. -/
theorem rawOfAt_compact_intro (y : Layout) {p raw front : Proof} {opened : List ByteArray}
    (size : p.size = y.packed) (expanded : expandFrontWL y p = some front)
    (restored : RestoredAt y front raw opened) : RawOfAt y p raw :=
  .compact size expanded restored

/-- **Positive** (`LayeredEdenLawAt` pinned at every shape): the extractor's conjuncts, the scheme and the witness's
opening interface are all at the shape slot `sh`. -/
theorem layeredEdenLawAt_def (R : Proof → Proof → Prop) (schedOf : Shape → List Lvm6.Item) (sh : Shape)
    (Fol : Phases → Prop) (wit : OpeningIface → Digest → List UInt8 → List Ev → Wit) (ir : XIR) :
    LayeredEdenLawAt R schedOf sh Fol wit ir ↔
      ∀ {Φ : Phases} (_ : Fol Φ) (_ : Φ.whir = whirAt Whir.whirP)
        {SGood TGood : Hdr → Stack → Prop} {vk c : Digest} {π raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
        (_ : (schemeOfAt schedOf (prog6 Φ) sh vk).Ex (fun _ x h => (x,h)) c raw L = some (x,h))
        (_ : R π raw) (_ : isS π = true) (_ : W.InDomW c π L) (_ : ¬ Lvm.FS.Bad L)
        (_ : ExtAll Whir.I6 SGood TGood sh x h ∧ RG Whir.I6 Whir.GWDc sh h),
        Eden mem6 mpwX ir c π L = some (wit (Whir.I6 sh) c x h) :=
  Iff.rfl

/-- **Positive** (`Stmt.expanded_acceptsH` pinned syntactically, reducible transparency): the raw verifier is at
`P17H` with the certificate's opening. -/
theorem expanded_acceptsH_eq : Stmt.expanded_acceptsH =
    Stmt.expanded_acceptsAt (RawOfAt layoutH) (guard6H = true) fastVerifierH
      (fun g ↦ VSasmH (V.typedV (inst6H base6H (guard6H_ok g))) ringPhase6 (whirAt Whir.whirP) P17H) := by
  unfold Stmt.expanded_acceptsH
  with_reducible rfl

/-- **Positive** (`layeredWitnessH` pinned syntactically, reducible transparency): the header shape is `P17H`. -/
theorem layeredWitnessH_eq :
    layeredWitnessH = layeredWitnessAt P17H fun q ↦ childFromPhysicalH (Node.Asm.trOfSH q) (Node.Asm.σOfS q) := by
  unfold layeredWitnessH
  with_reducible rfl

/-- **Positive** (`LayeredEdenLawH` pinned syntactically, reducible transparency). -/
theorem layeredEdenLawH_eq (irH : XIR) : LayeredEdenLawH irH =
    LayeredEdenLawAt (RawOfAt layoutH) sched6H P17H (fun Φ ↦ PhasesFollowH Φ P17H) layeredWitnessH irH := by
  unfold LayeredEdenLawH
  with_reducible rfl

/-- **Positive** (`Stmt.layered_final_onH` pinned syntactically, reducible transparency): the certificate's scheme is
the raw program's at `P17H`. -/
theorem layered_final_onH_eq (irH : XIR) : Stmt.layered_final_onH irH =
    fun K : ∀ (vk : Digest) (g : guard6H = true), Lvm.FS.KCert
      (schemeOfH (prog6H (V.typedV (inst6H base6H (guard6H_ok g))) ringPhase6 (whirAt Whir.whirP)) P17H vk)
      (Rel (accV fastVerifierH vk)) ↦
      Stmt.layered_final_onAt K (LayeredEdenLawH irH) (canonicalLayeredAt fastVerifierH irH) := by
  unfold Stmt.layered_final_onH
  with_reducible rfl

/-! ## Step 6: the extractor IR builder and the front templates (`SmallCapsIRH`) -/

set_option maxRecDepth 20000 in
/-- **Positive** (the builder is the leader's IR at the leader's data). -/
theorem layeredIRWith_leader (desc : XIR) : layeredIRWith XLeader desc = layeredIR desc := rfl

/-- **Positive** (the leader's fronts are `layeredFrontWith` at its chain). -/
theorem layeredFrontWith_leader :
    layeredFrontWith (posL packedBytes) recoverPacked (nCh6 P17) chainTable compactCapBase = compactFront ∧
    layeredFrontWith (posL answerFallbackBytes) recoverFallback (nCh6 P17) chainTable capW6 = fallbackFront :=
  ⟨rfl, rfl⟩

/-- **Positive** (`checkSizeAt` at the leader's fallback size is `checkFallbackSize`). -/
theorem checkSizeAt_leader : checkSizeAt answerFallbackBytes = checkFallbackSize := rfl

/-- **Negative** (the size test reads its size: at the H(0) fallback size it is not the leader's). -/
theorem checkSizeAt_H_ne : checkSizeAt layoutH.fallbackBytes ≠ checkFallbackSize := by
  intro h
  simp only [checkSizeAt, checkFallbackSize, XIR.blk.injEq, List.cons.injEq, Prim.const.injEq] at h
  exact absurd h.1.2 (by decide)

/-- **Positive** (the chain templates at `sched6` are the leader's). -/
theorem chainAt_sched6 : msgsAt sched6 = msgs6 ∧ msgAt sched6 = msg6 ∧ nChAt sched6 = nCh6 ∧ fsQAt sched6 = fsQ6 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Negative** (the chain templates read their schedule map and shape: the H(0) chain has `1000` positions, the
leader's `1046`). -/
theorem nChAt_H_ne : nChAt sched6H P17H = 1000 ∧ nCh6 P17 = 1046 := by
  unfold nChAt nCh6 msgs6 msgsAt
  rw [sched6H_P17H_eq, sched6_P17_eq]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- **Positive** (the front templates at the leader's layout are the leader's functions). -/
theorem frontAt_P17 : wordAt layoutP17 = layoutWord ∧ localOffAt layoutP17 = localOffset ∧
    (∀ m, allowedAt layoutP17 m ↔ allowedMsg m) ∧ RegsOk (regsOf layoutP17) layoutP17.frontBytes :=
  ⟨funext fun _ ↦ rfl, funext fun _ ↦ rfl, fun _ ↦ Iff.rfl, by decide⟩

/-- **Negative** (the front templates read the layout: at H(0) word `7237` is in region 1, the leader's region 0;
the H(0) region 0 ends at `57896`, where the leader's does not). -/
theorem frontAt_H_ne : wordAt layoutH 7237 ≠ layoutWord 7237 ∧ ¬ allowedAt layoutH (57896, 8) ∧
    allowedAt layoutP17 (57896, 8) ∧ ¬ RegsOk ⟨8, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 0 := by
  decide

/-- **Positive** (`FrontReadyAt` at the leader's slots is `FrontReady`). -/
theorem frontReadyAt_leader (M : Mem) (raw : Proof) (L : Log) :
    FrontReadyAt layoutP17 sched6 P17 capW6 M raw L ↔ FrontReady M raw L := Iff.rfl

/-- **Positive** (`capOffs` at the leader's schedule gives the leader's cap words) and **negative** (`capWH` differs
from them at level 1). -/
theorem capOffs_P17 :
    (capOffs P17.levs (sched6 P17) (hdrLen P17)).map (fun e => (e.1, 5 + e.2 / 8)) =
      [(0, capW6 0), (1, capW6 1), (2, capW6 2)] ∧ capWH 1 ≠ capW6 1 := by
  rw [sched6_P17_eq]
  exact ⟨by decide +kernel, by decide⟩

/-! ## Step 6: controls of the H(0) front's data

* **Positive (leader instances)**: `frontSlotsAt`, `staticSlotsAt`, `codedSpecsAt`, `codedSlotsAt`, `streamBaseAt`,
  `recoverPackedAt`, `fallbackSlotsAt`, `recoverFallbackAt`, `compactMsgAt`, `chainEntryAt`, `chainTableAt`,
  `compactCapBaseAt` at `layoutP17`, `sched6`, `P17`, `capW6` are the leader's, and `layeredFrontWith` over them is
  `compactFront`/`fallbackFront`.
* **Positive (H(0) pins)**: the H(0) data's counts and cap words, and the H(0) fronts' shape.
* **Negative**: each H(0) instance differs from the leader's.
-/


/-! ### Positive: the templates at the leader's data are the leader's definitions -/

/-- **Positive** (the slot templates at the leader's layout). -/
theorem slotsAt_P17 : frontSlotsAt layoutP17 = frontSlots ∧ staticSlotsAt layoutP17 = staticSlots ∧
    codedSpecsAt layoutP17 = codedSpecs ∧ codedSlotsAt layoutP17 = codedSlots ∧
    streamBaseAt layoutP17 = streamBase :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Positive** (the restoration templates at the leader's layout). -/
theorem recoverAt_P17 : recoverPackedAt layoutP17 = recoverPacked ∧ fallbackSlotsAt layoutP17 = fallbackSlots ∧
    recoverFallbackAt layoutP17 = recoverFallback :=
  ⟨rfl, rfl, rfl⟩

/-- **Positive** (the chain-table templates at the leader's layout, schedule map and shape). -/
theorem chainTableAt_P17 : compactMsgAt layoutP17 sched6 P17 = compactMsg ∧
    chainEntryAt layoutP17 sched6 P17 = chainEntry ∧ chainTableAt layoutP17 sched6 P17 = chainTable :=
  ⟨funext fun _ ↦ rfl, funext fun _ ↦ rfl, rfl⟩

/-- **Positive** (the cap-word template at the leader's layout and cap words). -/
theorem compactCapBaseAt_P17 : compactCapBaseAt layoutP17 capW6 = compactCapBase := funext fun _ ↦ rfl

/-- **Positive** (the H(0) fronts' construction at the leader's data is the leader's fronts). -/
theorem frontsAt_P17 :
    layeredFrontWith (posL layoutP17.packed) (recoverPackedAt layoutP17) (nChAt sched6 P17)
      (chainTableAt layoutP17 sched6 P17) (compactCapBaseAt layoutP17 capW6) = compactFront ∧
    layeredFrontWith (posL layoutP17.fallbackBytes) (recoverFallbackAt layoutP17) (nChAt sched6 P17)
      (chainTableAt layoutP17 sched6 P17) capW6 = fallbackFront :=
  ⟨rfl, rfl⟩

/-! ### Positive: the H(0) instances, pinned -/

/-- **Positive** (the H(0) fronts are the templates at the H(0) data, syntactically). -/
theorem frontsH_eq :
    compactFrontH = layeredFrontWith (posL layoutH.packed) (recoverPackedAt layoutH) (nChAt sched6H P17H)
      (chainTableAt layoutH sched6H P17H) (compactCapBaseAt layoutH capWH) ∧
    fallbackFrontH = layeredFrontWith (posL layoutH.fallbackBytes) (recoverFallbackAt layoutH) (nChAt sched6H P17H)
      (chainTableAt layoutH sched6H P17H) capWH := by
  unfold compactFrontH fallbackFrontH recoverPackedH recoverFallbackH chainTableH compactCapBaseH
  exact ⟨by with_reducible rfl, by with_reducible rfl⟩

/-- **Positive** (the H(0) data's counts: `8431` front words, `7585` stored, `846` coded, `1000` chain positions,
`4004` table words; the H(0) compact cap words `108`, `6287`, `6393`). -/
theorem dataH_pins : (frontSlotsAt layoutH).length = 8431 ∧ (staticSlotsAt layoutH).length = 7585 ∧
    (codedSlotsAt layoutH).length = 846 ∧ nChAt sched6H P17H = 1000 ∧ chainTableH.length = 4004 ∧
    compactCapBaseH 0 = 108 ∧ compactCapBaseH 1 = 6287 ∧ compactCapBaseH 2 = 6393 := by
  refine ⟨frontSlotsH_length, by decide +kernel, codedSlotsH_length, nChAt_H, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  rw [show chainTableH = chainTableAt layoutH sched6H P17H from rfl, chainTableAt_length, nChAt_H]

/-- **Positive** (the H(0) compact chain's first messages, through the memo). -/
theorem compactMsgH_pins : compactMsgH 1 = (0, 824) ∧ compactMsgH 2 = (824, 1024) := by
  unfold compactMsgH compactMsgAt msgAt msgsAt
  rw [sched6H_P17H_eq]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-! ### Negative: the H(0) instances are not the leader's -/

/-- **Negative** (the H(0) slots are not the leader's: `8431` against `8937` front words, `846` against `892`
codes, another stream base). -/
theorem slotsH_ne : frontSlotsAt layoutH ≠ frontSlots ∧ codedSpecsAt layoutH ≠ codedSpecs ∧
    staticSlotsAt layoutH ≠ staticSlots ∧ streamBaseAt layoutH ≠ streamBase := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, by decide⟩
  · have e := congrArg List.length h
    rw [frontSlotsH_length, frontSlots_length] at e
    exact absurd e (by decide)
  · have e := congrArg List.length h
    rw [codedSpecs_length] at e
    exact absurd e (by decide +kernel)
  · have e := congrArg List.length h
    exact absurd e (by decide +kernel)

/-- **Negative** (the H(0) fallback slots read the H(0) word map: front word `7237` is raw word `13675`, the
leader's `7237`). -/
theorem fallbackSlotsH_ne : (fallbackSlotsAt layoutH).getD 7237 ((0, 0), 0) = ((8 * 13675, 8), 7237) ∧
    fallbackSlots.getD 7237 ((0, 0), 0) = ((8 * 7237, 8), 7237) := by
  constructor <;> decide +kernel

/-- **Negative** (the H(0) chain table is not the leader's: `4004` against `4188` words; the H(0) compact chain's
message `96` is not the leader's). -/
theorem chainTableH_ne : chainTableH ≠ chainTable ∧ compactMsgH 96 ≠ compactMsg 96 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have e := congrArg List.length h
    rw [show chainTableH = chainTableAt layoutH sched6H P17H from rfl, chainTableAt_length, nChAt_H,
      chainTable_length, nCh6_P17] at e
    exact absurd e (by decide)
  · unfold compactMsgH compactMsgAt compactMsg msgAt msg6 msgsAt msgs6
    rw [sched6H_P17H_eq, sched6_P17_eq]
    decide +kernel

/-- **Negative** (the H(0) compact cap words are not the leader's at level 1). -/
theorem compactCapBaseH_ne : compactCapBaseH 1 ≠ compactCapBase 1 := by decide +kernel

/-- The length of an IR's right `seq` spine (the measure of the negative controls on IRs). -/
def seqSpine : XIR → Nat
  | .seq _ q => seqSpine q + 1
  | _ => 0

theorem seqSpine_recoverList (xs : List ((Nat × Nat) × Nat)) :
    seqSpine (ShortFrontAligned.recoverList xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨item, i⟩ := x
    simp only [ShortFrontAligned.recoverList, List.foldr_cons, seqSpine, List.length_cons] at ih ⊢
    rw [ih]

/-- **Negative** (the H(0) restorations are not the leader's: `7585` against `8045` stored words, `8431` against
`8937` fallback words). -/
theorem recoverH_ne : recoverPackedH ≠ recoverPacked ∧ recoverFallbackH ≠ recoverFallback := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [recoverPackedH, recoverPackedAt, recoverPacked, XIR.seq.injEq] at h
    have e := congrArg seqSpine h.1
    rw [seqSpine_recoverList, seqSpine_recoverList] at e
    exact absurd e (by decide +kernel)
  · have e := congrArg seqSpine h
    rw [recoverFallbackH, recoverFallbackAt, recoverFallback, seqSpine_recoverList, seqSpine_recoverList] at e
    simp only [fallbackSlotsAt, fallbackSlots, List.length_map, List.length_range] at e
    exact absurd e (by decide)

/-- **Negative** (the H(0) fronts are not the leader's: they restore the H(0) front). -/
theorem frontsH_ne : compactFrontH ≠ compactFront ∧ fallbackFrontH ≠ fallbackFront := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [compactFrontH, compactFront, layeredFrontWith, layeredFront, XIR.seq.injEq] at h
    exact recoverH_ne.1 h.2.1
  · simp only [fallbackFrontH, fallbackFront, layeredFrontWith, layeredFront, XIR.seq.injEq] at h
    exact recoverH_ne.2 h.2.1

/-! ## Step 6: controls of the H(0) fill and output, `XH` and `irH`

* **History templates** (`RSAt`, `ChainHistAt`, `EvSrcAt`): at `sched6` the leader's `RS`, `ChainHist`, `EvSrc`.
* **Fill templates** (`reqsAt`, `fillTabAt`, `FrontSegAt`, `relocAt`): at `ND`, `srcsD`, `layoutP17` the leader's
  `reqs`, `fillTab`, `FrontSeg`, `relocatedSource`, `layeredFillTab`, `layeredFill`; negatives at H(0).
* **H(0) fill data** (`NDH`, `srcsDH`, `fillSourcesH`, `fillTabH`, `layeredFillTabH`, `layeredFillH`, `cap6H`,
  `reqOKH`, `fillWordOkH`, `sourceKeptH`): memo pins and negatives; the whole fill is not the leader's
  (`layeredFillH_ne`).
* **Output templates** (`rawChildProofOf` … `layeredOutWith`, `childCopiesAt`): the leader's at `blocksD`,
  `childCopies`, `groupBase`; the H(0) data `blocksDH`, `childCopiesH`, `streamWordsH` pinned and negated
  (`streamWordsH_eq`: `hashedLen6 signedPlanH / 8`; `streamWordsH_ne`); the H(0) output's parts pinned at their H(0)
  slots (`outH_parts`) and the whole output not the leader's (`layeredOutH_ne`).
* **`XH`, `irH`**: the fields, the dispatch at `layoutH.packed`, `irH` is not the leader's IR.
-/

section IRH

open Lvm.FS Lvm6.Q
open LeanVM.Protocol.Compile (Ev)

/-! ### The history templates -/

/-- **Positive** (`RSAt` at `sched6` is `RS`). -/
theorem rsAt_sched6 (sh : Shape) (π : Proof) (L : Log) (p o b : ℕ) (st : Digest) (buf body : List UInt8)
    (h : List Ev) : RSAt sched6 sh π L p o b st buf body h ↔ RS sh π L p o b st buf body h :=
  ⟨fun ⟨a, b, c, d, e, f⟩ ↦ ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ ↦ ⟨a, b, c, d, e, f⟩⟩

/-- **Positive** (`ChainHistAt` at `sched6` is `ChainHist`). -/
theorem chainHistAt_sched6 (sh : Shape) (π : Proof) (L : Log) (H : List Ev) :
    ChainHistAt sched6 sh π L H ↔ ChainHist sh π L H := Iff.rfl

/-- **Positive** (`EvSrcAt` at `sched6` is `EvSrc`). -/
theorem evSrcAt_sched6 (S : Scheme) (sh : Shape) (π : Proof) (L : Log) (s : Src) (e : Ev) :
    EvSrcAt sched6 sh π L S s e ↔ EvSrc S sh π L s e := by
  cases s <;> cases e <;> exact Iff.rfl

/-- **Negative** (the history templates read the schedule map): the H(0) chain has `1000` positions, the leader's
`1046`. -/
theorem chainAt_H_ne : nChAt sched6H P17H ≠ nChAt sched6 P17 := by
  rw [nChAt_H, show nChAt sched6 P17 = nCh6 P17 from rfl, nCh6_P17]
  decide

/-! ### The fill templates -/

/-- **Positive** (the leader's fill at the templates: `reqs`, `fillTab`, `FrontSeg`, `relocatedSource`,
`layeredFillTab`, `layeredFill`). -/
theorem fillAt_leader : reqs = reqsAt ND ∧ fillTab = fillTabAt ND srcsD ∧
    (∀ M h, FrontSeg M h ↔ FrontSegAt ND M h) ∧ relocAt layoutP17 = relocatedSource ∧
    layeredFillTab = (fillTabAt ND srcsD).map (relocAt layoutP17) ∧
    layeredFill = cpsIR ((fillTabAt ND srcsD).map (relocAt layoutP17)) :=
  ⟨rfl, rfl, fun _ _ ↦ Iff.rfl, rfl, rfl, rfl⟩

/-- **Negative** (`reqsAt` reads `N`: the first H(0) request's event is not the leader's). -/
theorem reqsAt_ne : (reqsAt NDH).head? ≠ (reqsAt ND).head? := by decide +kernel

/-- **Negative** (`relocAt` reads the layout: H(0) word `7237` is in region 1, the leader's in region 0). -/
theorem relocAt_ne : relocAt layoutH (false, 5 + 7237, 0) ≠ relocAt layoutP17 (false, 5 + 7237, 0) := by
  decide

/-! ### The H(0) fill data -/

/-- **Positive** (memo pins): `NDH` is the H(0) history's events before the opening, `fillSourcesH` its sources
from there, `fillTabH`/`layeredFillTabH`/`layeredFillH` the templates at H(0), `FrontSegH` the template at `NDH`. -/
theorem fillH_pins : NDH = (opsOf P17H.levs (sched6H P17H)).length - opsG.length ∧
    srcsDH.drop NDH = fillSourcesH ∧ fillTabH = fillTabAt NDH srcsDH ∧
    layeredFillTabH = fillTabH.map (relocAt layoutH) ∧ layeredFillH = cpsIR layeredFillTabH ∧
    (∀ M h, FrontSegH M h ↔ FrontSegAt NDH M h) :=
  ⟨NDH_eq, fillSourcesH_eq, rfl, rfl, rfl, fun _ _ ↦ Iff.rfl⟩

/-- **Positive** (the H(0) fill's static facts hold: every copy in range, destinations distinct, every request's
source checked, `1102` copies). -/
theorem fillH_facts : (reqsAt NDH).all reqOKH = true ∧ fillTabH.length = 1102 ∧
    layeredFillTabH.all (cpOK 33554432 67108864) = true ∧ fillTabH.all fillWordOkH = true ∧
    fillSourcesH.all sourceKeptH = true :=
  ⟨fill_okH.2.2.1, fill_okH.2.2.2.2.2.2, layeredFill_okH.1, fillWords_checkedH, fillSources_checkedH⟩

/-- **Negative** (the H(0) fill data are not the leader's: `NDH ≠ ND`, other sources, the first copies
differ). -/
theorem fillH_ne : NDH ≠ ND ∧ fillSourcesH ≠ fillSources :=
  ⟨by decide, by decide +kernel⟩

/-- **Negative** (`fillTabH` is not the leader's `fillTab`: the first copies read other sources). -/
theorem fillTabH_ne : fillTabH.head? ≠ fillTab.head? := by decide +kernel

/-- **Negative** (the checks reject: the first H(0) event is a commitment, not a request source; word `7237`'s
source lies outside the H(0) front; a read across the end of region 0 is not kept). -/
theorem fillH_checks_ne : reqOKH (0, 0) = false ∧ fillWordOkH (false, 5 + 7237, 0) = false ∧
    sourceKeptH (.rd 57888 16) = false := by
  refine ⟨?_, by decide, by decide⟩
  unfold reqOKH srcsDH
  rw [opsOfH_P17H, sched6H_P17H_eq]
  decide +kernel

/-- **Positive** (`cap6H` at level 0 is the leader's `cap6`) and **negative** (at level 1 it reads another
offset). -/
theorem cap6H_pins (π : Proof) : cap6H π 0 = cap6 π 0 ∧ 8 * (capWH 1 - 5) ≠ 8 * (capW6 1 - 5) :=
  ⟨rfl, by decide⟩

/-! ### The output templates -/

/-- **Positive** (the leader's output at the templates). -/
theorem outAt_leader : rawChildProof = rawChildProofOf blocksD ∧ answerSegment = answerSegmentOf blocksD ∧
    proofSegment = proofSegmentOf blocksD ∧ traceSegment = traceSegmentOf blocksD ∧
    emitLeftChild = emitLeftChildWith blocksD childCopies ∧ layeredOut = layeredOutWith emitLeftChild :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Positive** (`childCopiesAt` at the leader's group bases and openings is `childCopies`). -/
theorem childCopiesAt_leader : childCopies = childCopiesAt groupBase o0 o1 o2 streamWords := rfl

/-- **Positive** (memo pin): `blocksDH` is the H(0) plan's lengths; the H(0) stream has `50432` words. -/
theorem blocksDH_pin : ((planOfH P17H).drop 1).map PE6.len = 856 :: blkLens blocksDH ∧
    6 + lanesOf (856 :: blkLens blocksDH) = streamWordsH := by
  refine ⟨blocksDH_lens, by decide +kernel⟩

/-- **Positive** (`streamWordsH` is the H(0) signed stream's words): `hashedLen6 signedPlanH / 8`, the signed
plan's `403,456` bytes (`signedGeometryH`). -/
theorem streamWordsH_eq : streamWordsH = hashedLen6 signedPlanH / 8 := by
  rw [signedGeometryH]
  rfl

/-- **Negative** (`streamWordsH` is not the leader's `streamWords`, `51,352`). -/
theorem streamWordsH_ne : streamWordsH ≠ streamWords := by decide

/-- **Negative** (the H(0) output data are not the leader's: other blocks, the first unchanged span ends at the
H(0) group base `15748`, not `16668`). -/
theorem outH_ne : blocksDH ≠ blocksD ∧ childCopiesH.head?.map CopySpan.len ≠ childCopies.head?.map CopySpan.len :=
  ⟨by decide, by decide +kernel⟩

/-- **Negative** (the H(0) left child's output is not the leader's: its first copy has another width). -/
theorem emitLeftChildH_ne : emitLeftChildH ≠ emitLeftChild := by
  intro h
  have e1 : childCopiesH = mkCopy 0 0 15748 :: childCopiesH.tail := rfl
  have e2 : childCopies = mkCopy 0 0 16668 :: childCopies.tail := rfl
  simp only [emitLeftChildH, emitLeftChildWith, emitLeftChild, reorderChild, XIR.seq.injEq] at h
  have h1 := h.1
  rw [e1, e2] at h1
  have hw : toWord 15748 ≠ toWord 16668 := by decide
  simp only [copySpans, copySpan, mkCopy, scpIR, scpLoop, XIR.seq.injEq, XIR.blk.injEq, List.cons.injEq,
    Prim.const.injEq, XIR.loopK.injEq, hw, false_and, and_false] at h1

/-- **Negative** (the H(0) output is not the leader's, as a whole object): both are `layeredOutWith` of their left
child's output (`layeredOut` by `rfl`), and those differ (`emitLeftChildH_ne`). -/
theorem layeredOutH_ne : layeredOutH ≠ layeredOut := by
  intro h
  apply emitLeftChildH_ne
  rw [show layeredOut = layeredOutWith emitLeftChild from rfl] at h
  simpa only [layeredOutH, layeredOutWith, XIR.seq.injEq, XIR.ite.injEq, true_and, and_true] using h

/-! ### `XH` and `irH` -/

set_option maxRecDepth 20000 in
/-- **Positive** (the H(0) data record's fields and the IR's dispatch at the H(0) compact size). -/
theorem XH_fields : XH.packed = layoutH.packed ∧ XH.fallbackBytes = layoutH.fallbackBytes ∧
    XH.compactFront = compactFrontH ∧ XH.fallbackFront = fallbackFrontH ∧ XH.fill = layeredFillH ∧
    XH.out = layeredOutH ∧ irH = layeredIRWith XH descentBody ∧
    ∃ rest, irH = .seq (parseIR layoutH.packed) rest :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩

set_option maxRecDepth 20000 in
/-- **Negative** (the H(0) fill is not the leader's, as a whole object): both are `cpsIR` of their copies, and the
first copies read other sources (`16,797,212` against `16,797,396`). -/
theorem layeredFillH_ne : layeredFillH ≠ layeredFill := by
  intro h
  have h1 := congrArg (fun x : XIR ↦ match x with
    | .seq (.seq (.blk (.const _ w :: _)) _) _ => some w
    | _ => none) h
  revert h1
  decide +kernel

/-- **Positive** (the H(0) output's parts pinned, each at its H(0) slot: the left child's output reads `blocksDH`
and `childCopiesH`, the output reads `emitLeftChildH`, the copies read the H(0) group base, openings in order and
`streamWordsH`). -/
theorem outH_parts : emitLeftChildH = emitLeftChildWith blocksDH childCopiesH ∧
    layeredOutH = layeredOutWith emitLeftChildH ∧
    childCopiesH = childCopiesAt groupBaseH o0H o1H o2H streamWordsH := by
  refine ⟨?_, ?_, ?_⟩
  · unfold emitLeftChildH
    with_reducible rfl
  · unfold layeredOutH
    with_reducible rfl
  · unfold childCopiesH
    with_reducible rfl

/-- **Negative** (`irH` is not the leader's IR: it parses at `146,776` bytes, the leader's at `150,472`). -/
theorem irH_ne : irH ≠ layeredIR descentBody := by
  intro h
  have hd : ∃ rest, layeredIR descentBody = .seq (parseIR layoutH.packed) rest := ⟨_, h.symm⟩
  obtain ⟨rest, h⟩ := hd
  simp only [layeredIR, parseIR, kindPs, XIR.seq.injEq, XIR.blk.injEq, List.cons.injEq] at h
  have hk := (Prim.const.injEq _ _ _ _).mp h.1.2.2.2.2.2.2.1
  revert hk
  decide

end IRH

end Multiproof.SmallCaps
