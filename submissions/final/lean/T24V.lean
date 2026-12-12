/-
  R10 V1: the badge's step-proof decision for T24 step proofs (CryptoOps RECURSION R10, 2026-12-11).

  Lineage. The depth-24 tree GKR is PR #44's idea. Everything below is a twin of PR #46's deployed definitions
  (`Lvm6VTwH`, `Lvm6VTwL`, `Lvm6VTwC`, `Lvm6VPhiReg`, `Lvm6VTwT`, `Lvm6VTwF`, `Lvm6Cert`), which #50, #77 and #78
  carry unchanged; the T24 schedule is R8's `T24Sched` (copied here, §1), the tree program is R9's `treeProg24`
  (`T24Core`), validated against R4's Rust T24 verifier. Upstream files are not modified.

  What changes against the parent (and nothing else):
  * §1 the shape: `P17T24` (18 lanes, 144-byte level-0 leaf, `qS` 4,575, `|π|` 244,472) and `sched6T24`;
  * §2 the tree phase: the T24 head (`G(3), D(4)`: no segment, no `c_st`), 24 layers at `Shape.tape`
    (`RC[23 − step]`), no middle opening, the parent's input end (`fTreeEnd6`); the stacked column claims lose
    `c_out` (12 claims, the parent's 13);
  * §3 the 18-lane placement in the claims V states on the stack (R4 `r3core::layout::P17_PLACE`):
    `SP` selector 6 (was 17), `Y` slot 15 (40), `X` slot 17 (42), the stream (`C_rec`) slot 14 (33);
  * §4 the ring phase's claim order: the two ring claims sit after `c₀` and after the tree's 12 columns (13);
  * §4 the instance: R4's leaf prototype keeps the parent's circuit `Q` and moves its stack targets slot for slot
    (`t24::reloc`); `relocTi` is that map on the deployed instance. It is the V1 test vehicle only: the
    complete T24 `Q` (S1-b..e) brings its own instance.
  No proof obligation is discharged here: the twin theorems (`tw_*`) of these definitions are G3 obligations.
-/
import Lvm6Cert
import CompactBCert

set_option autoImplicit false

namespace Lvm6.V.T24

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)

/-- The Keccak-GKR shape (`Shape` alone resolves to `Lvm6.Shape` inside `Lvm6.V`). -/
abbrev KShape : Type := LeanVM.Protocol.KeccakGkr.Shape
open Finset

/-! ## 1. The T24 shape and schedule (R8 `T24Sched`, verbatim) -/

def layerT24 (sh : Lvm6.Shape) (κ : ℕ) : List Lvm6.Item :=
  [.E sh.prodLen, .G sh.gr.layer] ++ Lvm6.rep (κ - 4) (Lvm6.rnd 2 sh.gr.eqR) ++
    Lvm6.rep sh.posRounds (Lvm6.rnd 3 sh.gr.posR) ++ [.E 3, .G sh.gr.beta]

def coreT24 (sh : Lvm6.Shape) (κ : ℕ) : List Lvm6.Item :=
  [.G 3, .D 4] ++ Lvm6.rep 24 (layerT24 sh κ) ++ Lvm6.rep 11 (Lvm6.rnd 2 sh.gr.inR) ++ [.E 64]

def treePartT24 (sh : Lvm6.Shape) : List Lvm6.Item :=
  [.K 4, .G sh.gr.rho, .D (sh.logN - 1), .E 8, .G sh.gr.u, .E 21] ++ coreT24 sh sh.κ

def sched6T24 (sh : Lvm6.Shape) : List Lvm6.Item :=
  sh.commitPart ++ treePartT24 sh ++ sh.spongePart ++ sh.subT.typed ++ sh.subT.bus ++ sh.ringPart ++ sh.openPart

def P17T24 : Lvm6.Shape :=
  { Lvm6.P17 with lanes := 18, levels := ⟨20, 7, 144, 117, 6, 10, 16, 14⟩ :: Lvm6.P17.levels.drop 1, qS := 4575, piLen := 244472 }

/-- `toV P17T24` with the T24 schedule (`toV` takes `sched6`). -/
def shV24 : VShape := ⟨2 ^ P17T24.logN, P17T24.phiVars, P17T24.levs, sched6T24 P17T24⟩

/-! ## 2. The tree phase -/

/-- `fLayer` at a GKR shape (`layer6Sh sh`; the parent's `fLayer` is `Shape.v1`'s). -/
def fLayerSh (sh : KShape) (logSteps step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      iotaG sh logSteps step c.point c.W.rc * sumF c.mu = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalF product s)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTail c s vp.2 lv

def fLayersSh (sh : KShape) (logSteps : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerSh sh logSteps step c) fun c' => fLayersSh sh logSteps steps c'

/-- `firstClaimSF sh` in the word field (the parent's `fFirst` is `Shape.v1`'s). -/
def fFirstSh (sh : KShape) (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + (eqKernelF segment).getD (sh.segments - 1) 0 * dotF ((eqKernelF lanesPt).take 25) output,
    eqKernelF (inst.take 4), inst.drop 4 ++ segment, .mat (firstWArr lanesPt)⟩

structure TreeOut24F where
  δ : List K
  ρ : List FE2
  dd : List FE2
  u : FE2
  o : List FE2
  claim : LClaim
  en : EndOutF

/-- **Fast `treeProg24 κ`** (R9 `T24Core`): head, 24 tape layers, the input end. -/
def fTreeProg24 (κ : ℕ) : VF TreeOut24F :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint Lvm6.K.gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample Lvm6.K.gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fGPoint Lvm6.K.gSeg 4) fun lp =>
  VF.bind (fLayersSh LeanVM.Protocol.KeccakGkr.Shape.tape κ (List.range 24) (fFirstSh LeanVM.Protocol.KeccakGkr.Shape.tape (u :: ρ) [] lp (oLowF u dd ++ o') 0))
    fun c =>
  VF.bind (fTreeEnd6 (κ - 4) (toKF c)) fun en =>
  VF.pure ⟨δ, ρ, dd, u, oLowF u dd ++ o', c, en⟩

/-- The tree's column claims without the middle state: the parent's `treeColsF` without `c_out`. -/
def treeColsF24 (κ : ℕ) (h : Digest) (out : TreeOut24F) : List (List FE2 × FE2) :=
  (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF m 6,
      out.dd.getD m 0 + eqAtF out.ρ 0 * algebraMap K FE2 (out.δ.getD m 0))) ++
    (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF (4 + m) 6, out.dd.getD (4 + m) 0)) ++
    (List.range 4).map (fun m ↦ (bitsF 0 κ ++ bitsF (4 + m) 6, algebraMap K FE2 (K.ofLane (dLane h m))))

def toSF24 (κ : ℕ) (h : Digest) (out : TreeOut24F) : TreeSF := ⟨out.en.pt, out.en.s, treeColsF24 κ h out⟩

/-- `TreeShapeOK` without the parent's 12-layer count (T24 fixes 24 layers in `coreT24`). -/
def treeShapeOK24 (sh : Lvm6.Shape) : Bool :=
  decide (sh.κ = sh.logN + 1) && decide (sh.prodLen = 47) && decide (sh.posRounds = 11)

def fTreeProgS24 (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VF TreeSF :=
  if treeShapeOK24 sh && decide (sh.M = sh.logN + 7) && decide (4 ≤ sh.logN) && decide (sh.logN ≤ 28) then
    VF.bind (fTreeProg24 (sh.logN + 1)) fun out => VF.pure (toSF24 (sh.logN + 1) x.h out)
  else fun _ _ => none

def fTreePh24 (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VF PhF := VF.bind (fTreeProgS24 sh x) fun t => VF.pure (treePhF t)

/-! ## 3. The sponge and typed phases' stack claims at the 18-lane placement -/

/-- The stream slot (`C_rec`): 14 (the parent's 33). -/
def recSlot24 : ℕ := 14
def recOff24 : ℕ := recSlot24 * 2 ^ 18

/-- `cMF` with the stream at slot 14. -/
def cMF24 (ρ' lam : List FE2) (v : FE2) : FClaim :=
  ⟨fun x => eqAtF ((x.take 24).drop 18) recSlot24 * (cmTabF ρ' lam ((x.take 24).take 18) 7168 17).getD 0 0, v⟩

/-- `spSF` at the 18-lane placement: `SP` selector 6 (`2^19`-word blocks), `Y` at slot 15 (`15·32` in `2^13`
blocks), the `SP` lanes at `6·64`, `X` at slot 17 (`17·2^8` in `2^10` blocks). -/
def spSF24 (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (lk : LkF) : PhF :=
  (⟨o.2.2.2.pt ++ bitsF 6 5, o.2.2.2.s⟩,
    pcF (o.1 ++ o.2.2.1.ϱm ++ bitsF 6 5, o.2.2.1.cout) ::
      ((List.range 25).map (fun l => pcF (o.1 ++ bitsF (15 * 32 + l) 11, o.2.1.getD l 0)) ++
        [laneSF (lk.1.drop 13) lk.2.1.1 (15 * 32) 25 11 (lk.2.2.getD 0 0),
          laneSF (lk.1.drop 13) lk.2.1.1 (6 * 64) 25 11 (lk.2.2.getD 1 0),
          cMF24 lk.2.1.1 (lk.1.drop 13) (lk.2.2.getD 2 0),
          laneSF (lk.1.drop 13) (lk.2.1.1.take 10) (17 * 2 ^ 8) 17 14 (lk.2.2.getD 3 0)]))

def fSpongePhase24 (sh : Lvm6.Shape) : VF PhF :=
  if decide (SP.SpShapeOK sh) then
    VF.bind (fSpCaller6 13) fun o => VF.bind (fKsLink 13 10 SP.contRows6) fun lk => VF.pure (spSF24 o lk)
  else fun _ _ => none

def recClaimF24 (c : FClaim) : FClaim := ⟨fun X => eqAboveF ⟨18, recOff24⟩ X * c.f (X.take 18), c.v⟩

/-- `fTypedPhase6X` on a plain instance `(Ti, pw, acc)`, the `C_rec` claims lifted at slot 14. -/
def fTypedPhase24 (sh : Lvm6.Shape) (Ti : Ty.TInst6) (pw : ℕ → FK) (acc : List E2 × E2) (tab : List FE2 → FE2) :
    VF (List FClaim) :=
  if sh.M = Lvm6.Ty.L6.nuMain then
    VF.bind (fTypedProgEX Ti Lvm6.Ty.L6 pw tab (acc.1.map FE2.ofE2) (FE2.ofE2 acc.2)) fun out =>
      VF.pure (out.1.map recClaimF24 ++ out.2)
  else fun _ _ => none

/-! ## 4. The decision and the verifier -/

/-- `placeRingF` with the T24 tree's 12 column claims (the parent's 13): `c₀`, the tree's ring claim, the tree's
columns, the sponge's ring claim, the rest (R4 refv `full.rs`: 52 claims, the parent's 53). -/
def placeRingF24 (rt rs : FClaim) (st : List FClaim) : List FClaim :=
  st.take 1 ++ rt :: (st.drop 1).take 12 ++ rs :: st.drop 13

def claimOf24F (sl : List SliceF) (st : List FClaim)
    (o : ((List FE2 × List FE2) × (List FE2 × List FE2)) × FE2) : FClaim :=
  batchF o.2 (placeRingF24 (ringOfF (sl.getD 0 ⟨[], []⟩) o.1.1.1 o.1.1.2)
    (ringOfF (sl.getD 1 ⟨[], []⟩) o.1.2.1 o.1.2.2) st)

/-- `fRingPhase6` with `placeRingF24`. -/
def fRingPhase24 (sh : Lvm6.Shape) (sl : List SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Lvm6.Params.admits ((sh.J₀ + 3) * sh.L₀) sh.gRing = true ∧ sh.gRing ≤ 64 ∧
      (∀ c ∈ sl, c.pt.length = sh.M) ∧ sl.length = 2)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 33) fun as =>
  VF.guard (powHead sh.gRing as) (VF.pure (claimOf24F sl st (ringOut6F as)))

abbrev Inst24 : Type := Lvm6.Hdr → Ty.TInst6 × (ℕ → FK) × (List E2 × E2)

def fRest24 (inst : Inst24) (P : PT) (sh : Lvm6.Shape) (x : Lvm6.Hdr) (c0 : FClaim) : VF Bool :=
  VF.bind (fTreePh24 sh x) fun t =>
  VF.bind (fSpongePhase24 sh) fun s =>
  VF.bind (fTypedPhase24 sh (inst x).1 (inst x).2.1 (inst x).2.2 P.eval) fun ty =>
  VF.guard (decide ([t.1, s.1].length + (c0 :: (t.2 ++ (s.2 ++ ty))).length ≤ sh.J₀))
    (VF.bind (fRingPhase24 sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty)))) fun cl => fWhir cl.f cl.v)

def fProg24 (inst : Inst24) (P : PT) (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VF Bool :=
  VF.bind (fCommit6 sh) fun c0 => fRest24 inst P sh x c0

/-- **The T24 decision** (`F` with the T24 phases). -/
def F24 (inst : Inst24) (P : PT) (sh : Lvm6.Shape) (π : ByteArray) (acc : List NV) : Bool :=
  match fProg24 inst P sh (Lvm6.hdrView sh (hdrBytes sh π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- R4's slot map (`r3core::layout::t24::slot`): raw words 0–7 stay; `STREAM` 33 → 14, `SP` 34–35 → 12–13,
`T` 36–39 → 8–11, `Y` 40 → 15, the mini-bus counts 41 → 16, `X` 42 → 17. A middle-state or unused slot has no
T24 word: it is sent past the `2^24`-word stack, so a claim there cannot hold. -/
def slot24 (s : ℕ) : ℕ :=
  if s < 8 then s else if s = 33 then 14 else if s = 34 then 12 else if s = 35 then 13
  else if 36 ≤ s ∧ s ≤ 39 then s - 28 else if s = 40 then 15 else if s = 41 then 16 else if s = 42 then 17
  else 64 + s

def reloc24 (w : ℕ) : ℕ := slot24 (w / 2 ^ 18) * 2 ^ 18 + w % 2 ^ 18

def relocCol : Lvm.M3.ColSrc → Lvm.M3.ColSrc
  | .com false off => .com false (reloc24 off)
  | c => c

/-- **R4's relocated instance** (test vehicle): the parent's `Q`, its `C_main` targets moved slot for slot. The
`C_rec` words (`sflatW`, `sigmaW`) are window offsets and stay; the window itself moves (`recOff24`). -/
def relocTi (Ti : Ty.TInst6) : Ty.TInst6 :=
  { Ti with
    mbT := Ti.mbT.map fun t => { t with cols := t.cols.map relocCol }
    comW := fun w => reloc24 (Ti.comW w)
    ksW := fun w => reloc24 (Ti.ksW w) }

/-- **`V_S` for R4's T24 leaf prototype**: the deployed guard, the T24 driver shape, the T24 decision. -/
def VSc24R4 : Lvm.T.SProg := fun vk c π =>
  if h : guard6 = true then
    VS6 shV24 (F24 (fun x => let i := Lvm6.Cert.inst6F base6 h x; (relocTi i.Ti, i.pw, i.acc)) base6.P P17T24)
      vk c π
  else OProg.ret false

/-- The development submission: PR #46's `submissionCompact` with its `V` replaced by the T24 step verifier
(step proofs only; Shape B final proofs are outside V1). Not the certified badge. -/
def submission24R4 : Submission := { Lvm6.CompactB.submissionCompact with V := VSc24R4 }

/-- Diagnostics: the deployed instance's mini-bus columns by kind and by slot. -/
def colStats (Ti : Ty.TInst6) : String :=
  let cs := Ti.mbT.flatMap (·.cols)
  let rec_ := cs.filter fun c => match c with | .com true _ => true | _ => false
  let main := cs.filterMap fun c => match c with | .com false off => some (off / 2 ^ 18) | _ => none
  s!"mbT {Ti.mbT.length} tables, cols {cs.length}, com-rec {rec_.length}, com-main {main.length}, main slots {main.eraseDups}"

/-! ## 5. Diagnostics (development only: the same decision with each phase's outcome traced) -/

def tagF {β : Type} (name : String) (f : VF β) : VF β := fun π acc =>
  match f π acc with
  | none => dbgTrace s!"[F24] {name}: none (transcript left {acc.length})" fun _ => none
  | some r => dbgTrace s!"[F24] {name}: ok (left {r.2.length})" fun _ => some r

def fTreeProg24D (κ : ℕ) : VF TreeOut24F :=
  VF.bind (tagF "head reads" (VF.bind (fKReads 4) fun δ =>
    VF.bind (fGPoint Lvm6.K.gRho (κ - 2)) fun ρ =>
    VF.bind (fE2Reads 8) fun dd =>
    VF.bind (fE2Sample Lvm6.K.gU) fun u =>
    VF.bind (fE2Reads 21) fun o' =>
    VF.bind (fGPoint Lvm6.K.gSeg 4) fun lp => VF.pure (δ, ρ, dd, u, o', lp))) fun h =>
  let (δ, ρ, dd, u, o', lp) := h
  VF.bind (tagF "24 layers" (fLayersSh LeanVM.Protocol.KeccakGkr.Shape.tape κ (List.range 24)
    (fFirstSh LeanVM.Protocol.KeccakGkr.Shape.tape (u :: ρ) [] lp (oLowF u dd ++ o') 0))) fun c =>
  VF.bind (tagF "tree end" (fTreeEnd6 (κ - 4) (toKF c))) fun en =>
  VF.pure ⟨δ, ρ, dd, u, oLowF u dd ++ o', c, en⟩

def fRest24D (inst : Inst24) (P : PT) (sh : Lvm6.Shape) (x : Lvm6.Hdr) (c0 : FClaim) : VF Bool :=
  VF.bind (tagF "tree phase" (VF.bind (fTreeProg24D (sh.logN + 1)) fun out =>
    VF.pure (treePhF (toSF24 (sh.logN + 1) x.h out)))) fun t =>
  VF.bind (tagF "sponge phase" (fSpongePhase24 sh)) fun s =>
  VF.bind (tagF "typed phase" (fTypedPhase24 sh (inst x).1 (inst x).2.1 (inst x).2.2 P.eval)) fun ty =>
  dbgTrace s!"[F24] claims: tree {t.2.length}, sponge {s.2.length}, typed {ty.length}, total {(c0 :: (t.2 ++ (s.2 ++ ty))).length} + 2 slices; J0 {sh.J₀}" fun _ =>
  VF.guard (decide ([t.1, s.1].length + (c0 :: (t.2 ++ (s.2 ++ ty))).length ≤ sh.J₀))
    (VF.bind (tagF "ring phase" (fRingPhase24 sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty))))) fun cl =>
      VF.bind (tagF "whir" (fWhir cl.f cl.v)) fun b => dbgTrace s!"[F24] whir result {b}" fun _ => VF.pure b)

def F24D (inst : Inst24) (P : PT) (sh : Lvm6.Shape) (π : ByteArray) (acc : List NV) : Bool :=
  dbgTrace s!"[F24] driver transcript {acc.length} entries, proof {π.size} bytes" fun _ =>
  match (VF.bind (tagF "commit" (fCommit6 sh)) fun c0 => fRest24D inst P sh (Lvm6.hdrView sh (hdrBytes sh π)) c0)
      π acc.reverse with
  | some (b, []) => b
  | some (b, r) => dbgTrace s!"[F24] decision {b} with {r.length} transcript entries left" fun _ => false
  | none => false

def VSc24R4D : Lvm.T.SProg := fun vk c π =>
  if h : guard6 = true then
    VS6 shV24 (F24D (fun x => let i := Lvm6.Cert.inst6F base6 h x; (relocTi i.Ti, i.pw, i.acc)) base6.P P17T24)
      vk c π
  else OProg.ret false

def submission24R4D : Submission := { Lvm6.CompactB.submissionCompact with V := VSc24R4D }

end Lvm6.V.T24
