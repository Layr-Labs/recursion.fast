/-
  R11 (CryptoOps RECURSION, 2026-12-11): the T24 twin of PR #78's deployed compact Shape-B (step 16) verifier
  `Lvm6.CompactB.VSBcompact` (`CompactBVerify.lean`), for a step-16 proof whose two children are T24 step proofs of
  the regenerated T24 node circuit (R10's `qexportt24`; `T24VN.lean` verifies those children). Shape B's own stack,
  transcript, WHIR ladder and compact wire format are #78's, unchanged; what changes is what is relocated onto it.

  Every definition below is #78's, word for word, with these substitutions only:
    * `vB24` for `NodeB.vB`: the T24 node placement (`r3core::layout::P17_PLACE`, R4/R10): `STREAM` slot 14, `SP`
      slots 12–13, `com` slots 8–11, `Y` 15, the mini-bus counts 16, `X` 17 (the parent's 33, 34–35, 36–39, 40, 41,
      42); the shape-B side of every branch is #78's;
    * `pW24` for `PhB.pW`: `C_rec` at slot 14 (`recOffT24`; the parent's `Ty.recOff = 33·2^18`);
    * `contRowsB24` for `SPB.contRowsB`: the T24 child's `B = 4159` transcript blocks (R10's `T24N.contRowsOf`);
    * the regenerated circuit's instance `Ti` and class table `P` for `base6.Ti`, `base6.P`;
    * R10's `seedBlocks24`, `capTaus24` (the T24 child's cap reads) for `seedBlocks6`, `capTaus6` in the Hotwire
      lookup (`hotReads`, `capAV6`, `seedWG`, `idxWG`, `sepWG`), and the T24 `com` region in `colInB` (`capInB`).
  The start-up flag (`flagB24`: the 11 T24 guard conjuncts, `capInB24`, `regChkB24`) is evaluated once by the
  harness, which refuses to run if it is false (the deployed `flagB` is a process constant). `regChkB24` also checks
  the `sflat` source, for which the parent relies on a theorem (`sflat_someB_affB`) not re-proved at T24 (stricter).
  Model-assisted (claude-opus-5-5) development code: an executable twin, differential-tested, not a certificate.
-/
import T24VN
import CompactBCert

set_option autoImplicit false

namespace Lvm6.V.T24B

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.PhBTab (HotRead sepOf soB hotM hotW copyLog)
open Lvm6.Node.T24 (seedBlocks24 capTaus24)
open Finset (range)

/-! ## 1. The relocation onto shape B's stack (`Lvm6NodeBReloc.vB` at the T24 placement) -/

/-- The B word read by copy `t` at T24 node-stack word `w` (`none`: read as `0`). -/
def vB24 (t w : ℕ) : Option ℕ :=
  if 14 * 2 ^ 18 ≤ w ∧ w < 15 * 2 ^ 18 then some (w - 14 * 2 ^ 18 + 2 ^ 18 * SPB.streamSlotB t)
  else if 6 * 2 ^ 19 ≤ w ∧ w < 7 * 2 ^ 19 then
    let s := (w - 6 * 2 ^ 19) / 2 ^ 13
    some ((w - 6 * 2 ^ 19) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * (if s < 25 then s else 75 + s))
  else if 2 * 2 ^ 20 ≤ w ∧ w < 3 * 2 ^ 20 then some (w - 2 * 2 ^ 20 + (4 + t) * 2 ^ 20)
  else if 15 * 2 ^ 18 ≤ w ∧ w < 16 * 2 ^ 18 then
    some ((w - 15 * 2 ^ 18) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * (200 + (w - 15 * 2 ^ 18) / 2 ^ 13))
  else if 16 * 2 ^ 18 ≤ w ∧ w < 16 * 2 ^ 18 + 8192 then some (w - 16 * 2 ^ 18 + (225 * 2 ^ 14 + 8192 * t))
  else if 17 * 2 ^ 18 ≤ w ∧ w < 18 * 2 ^ 18 then
    some ((w - 17 * 2 ^ 18) % 2 ^ 10 + 2 ^ 10 * t + 2 ^ 11 * (1824 + (w - 17 * 2 ^ 18) / 2 ^ 10))
  else none

/-- `C_rec`'s offset on the T24 node stack (slot 14). -/
def recOffT24 : ℕ := 14 * 2 ^ 18

/-- `PhB.pW` with the T24 `C_rec` offset. -/
def pW24 (Ti : TInst6) (s : YSrc) (y : ℕ) : ℕ :=
  match s with
  | .com => Ti.comW y
  | .ks => Ti.ksW y
  | .sflat => if Ti.sflatW y < 2 ^ 18 then recOffT24 + Ti.sflatW y else 0
  | .sigma => if Ti.sigmaW y < 2 ^ 18 then recOffT24 + Ti.sigmaW y else 0
  | _ => 0

/-! ## 2. Region claims and their start-up check (`Lvm6VTwBReg`) -/

def wB24 (Ti : TInst6) (s : YSrc) (t y : ℕ) : ℕ := (vB24 t (pW24 Ti s y)).getD 0

def someB24 (Ti : TInst6) (s : YSrc) (t : ℕ) : Bool :=
  Ti.lay.yregs.all fun reg => reg.src != s ||
    (List.range (2 ^ reg.log)).all fun i => (vB24 t (pW24 Ti s (reg.base + i))).isSome

/-- `regChkB` at T24, over all four sources (the parent's checks `sigma`, `com`, `ks`; `sflat` by a theorem). -/
def regChkB24 (Ti : TInst6) : Bool :=
  [YSrc.sflat, YSrc.sigma, YSrc.com, YSrc.ks].all fun s => [0, 1].all fun t =>
    someB24 Ti s t && regAffB Ti s (wB24 Ti s t)

def regClaimBFF24 (Ti : TInst6) (s : YSrc) (ry2 : List FE2) (v : FE2) : FClaim :=
  ⟨fun X =>
    let rty := [ry2.getD yVars 0]
    let ry := ry2.take yVars
    eqAtF rty 0 * regSumF Ti s (wB24 Ti s 0) ry X +
      eqAtF rty 1 * regSumF Ti s (wB24 Ti s 1) ry X, v⟩

def claimsBFF24 (Ti : TInst6) (o : OutBF) : List FClaim :=
  [regClaimBFF24 Ti .sflat o.ry2 (o.rv.getD 1 0),
    regClaimBFF24 Ti .sigma o.ry2 (o.rv.getD 2 0),
    regClaimBFF24 Ti .com o.ry2 (o.rv.getD 0 0),
    regClaimBFF24 Ti .ks o.ry2 (o.rv.getD 3 0)] ++ o.cl

/-! ## 3. The doubled mini-bus tables (`Lvm6VTwBTabs`; carried in the instance, not read by the program) -/

def relocColB24 (t : ℕ) : ColSrc → ColSrc
  | .com false off => .com false ((vB24 t off).getD 0)
  | .com true off => .com false ((vB24 t (recOffT24 + off)).getD 0)
  | c => c

def relocTabB24 (t : ℕ) (tb : Tab) : Tab where
  τ := tb.τ
  cols := tb.cols.map (relocColB24 t)
  cons := tb.cons
  reads := tb.reads.map fun r => (⟨sepMapB t r.1.sep, r.1.addr, r.1.val⟩, r.2)
  seeds := tb.seeds.map fun r => (⟨sepMapB t r.1.sep, r.1.addr, r.1.val⟩, r.2)
  deg := ⟨tb.deg.1, fun r hr => by
      obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
      exact tb.deg.2.1 r0 h0,
    fun r hr => by
      obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
      exact tb.deg.2.2 r0 h0⟩

def tabsB24 (Ti : TInst6) : List Tab := Ti.mbT.map (relocTabB24 0) ++ Ti.mbT.map (relocTabB24 1)

/-- `PhBTab.colInB` at the T24 `com` region (slots 8–11: `[2·2^20, 3·2^20)`). -/
def colInB24 (τ : ℕ) : ColSrc → Bool
  | .com false off => decide (2 * 2 ^ 20 ≤ off) && decide (off + 2 ^ τ ≤ 3 * 2 ^ 20)
  | _ => true

/-- `PhBTab.capInB` on the T24 tables. -/
def capInB24 (Ti : TInst6) : Bool :=
  Ti.mbT.all fun t ↦ !t.seeds.isEmpty || (t.cols.take 2).all (colInB24 t.τ)

/-! ## 4. The Hotwire lookup's read tables and fixed columns (`Lvm6PhBHotLay`, `Lvm6VTwBTy`) at T24 -/

def readOrder24 : List ℕ :=
  (List.range capTaus24.length).insertionSort fun a b ↦ capTaus24.getD b 0 ≤ capTaus24.getD a 0

def placeReads24 (t : ℕ) : List ℕ → ℕ → List HotRead
  | [], _ => []
  | k :: ks, u => ⟨t * 2 ^ copyLog + u, capTaus24.getD k 0, k, t⟩ :: placeReads24 t ks (u + 2 ^ capTaus24.getD k 0)

def readsOf24 (t : ℕ) : List HotRead := placeReads24 t readOrder24 0

def hotReads24 : List HotRead := readsOf24 0 ++ readsOf24 1

def relW24 (t y : ℕ) : ℕ := (vB24 t y).getD 0

/-- Cap read `k`'s clamped address and value words off the T24 instance's tables (`capAV6`). -/
def capAV24 (Ti : TInst6) (k : ℕ) : ℕ × ℕ :=
  match Ti.mbT[seedBlocks24.length + k]? with
  | some t => (comColW t 0, comColW t 1)
  | none => (0, 0)

def hotReadsVA24 (Ti : TInst6) : List (HotRead × ℕ × ℕ) :=
  hotReads24.map fun r ↦ (r, relW24 r.t (capAV24 Ti r.k).2, relW24 r.t (capAV24 Ti r.k).1)

section GenHot24
variable {F : Type} [Field F]

def readPubG24 (κ : FK →+* F) (τ : List F) : F :=
  (hotReads24.map fun r ↦ E2V.eqAtF (τ.drop r.τ) (r.u0 / 2 ^ r.τ) * κ (sepOf r.t)).sum

def readWGc24 (Ti : TInst6) (τ : List F) (γh : F) (X : List F) : F :=
  ((hotReadsVA24 Ti).map fun p ↦ E2V.eqAtF (τ.drop p.1.τ) (p.1.u0 / 2 ^ p.1.τ) *
    eqSumF p.1.τ (τ.take p.1.τ) (X.take p.1.τ) *
    (E2V.eqAtF (X.drop p.1.τ) (p.2.1 / 2 ^ p.1.τ) + γh * E2V.eqAtF (X.drop p.1.τ) (p.2.2 / 2 ^ p.1.τ))).sum

def seedWG24 (rj X : List F) : F :=
  ∑ t ∈ range 2, ∑ b ∈ range seedBlocks24.length, E2V.eqAtF (rj.drop 4) (b + 128 * t) *
    eqSumF 4 (rj.take 4) (X.take 4) * E2V.eqAtF (X.drop 4) (soB t / 16 + seedBlocks24.getD b 0)

/-- `idxWG` with the T24 seed blocks; the separator base is `mbPar24`'s `sb`, `Node.Dep.sbC` (the parent's too). -/
def idxWG24 (κ : FK →+* F) (r : List F) : F :=
  (∑ x ∈ range 16, E2V.eqAtF (r.take 4) x * κ (FK.x ^ x)) *
    ∑ b ∈ range seedBlocks24.length, (∑ t ∈ range 2, E2V.eqAtF (r.drop 4) (b + 128 * t)) *
      κ (FK.x ^ (Lvm6.Node.Dep.sbC + 16 * seedBlocks24.getD b 0))

def sepWG24 (κ : FK →+* F) (r : List F) : F :=
  (∑ x ∈ range 16, E2V.eqAtF (r.take 4) x) *
    ∑ t ∈ range 2, κ (sepOf t) * ∑ b ∈ range seedBlocks24.length, E2V.eqAtF (r.drop 4) (b + 128 * t)

def hotDenG24 (κ : FK →+* F) (l : List F) (ρ m : F) (ry2 : List F) : F :=
  ρ * selHiG ry2 *
    (m + l.getD hotM 0 * idxWG24 κ (ry2.take hotW) + l.getD (hotM + 1) 0 * sepWG24 κ (ry2.take hotW))

end GenHot24

def readPubF24 (τ : List FE2) : FE2 := readPubG24 FE2.ofKRingHom τ

def hotDenF24 (l : List FE2) (ρ m : FE2) (ry2 : List FE2) : FE2 := hotDenG24 FE2.ofKRingHom l ρ m ry2

def fHotAccessB24 (l : List FE2) (ρ fin wire m : FE2) (ry2 : List FE2) : VF FE2 :=
  let den := hotDenF24 l ρ m ry2
  VF.guard (decide (den ≠ 0)) (VF.pure ((fin + wire) * den⁻¹))

def readClaimBF24 (Ti : TInst6) (τ : List FE2) (γh v : FE2) : FClaim := ⟨readWGc24 Ti τ γh, v⟩

def seedClaimBF24 (rj : List FE2) (v : FE2) : FClaim := ⟨seedWG24 rj, v⟩

/-! ## 5. The program (`Lvm6VTwBFast`) -/

/-- `SPB.contRowsB` for T24 children (`B = 4159`). -/
def contRowsB24 : List ℕ := Lvm6.KsH.rowsH 13 (Lvm6.V.T24N.contRowsOf Lvm6.V.T24N.bT24)

def fSpongeBodyBB24 : VF PhF :=
  VF.bind (fSpCaller6MultiB 14) fun o => VF.bind (fLinkHalfBB 13 10 contRowsB24) fun lk => VF.pure (spSBFB o lk)

def fTypedProgBBS24 (Ti : TInst6) (ev : List FE2 → FE2) (pwA : ℕ → FK) (pwBS : FE2 → PwFn) (_tabs : List Tab)
    (acc : List FE2 × FE2) (pB : List FE2) : VF OutBF :=
  VF.bind fZeroQ2B fun z => VF.bind fHotLinkB fun lk =>
  VF.bind (fWireSumQ2HB z.2 (lk.2 + lk.1.getD (PhBTab.hotM + 1) 0 * readPubF24 (lk.1.take PhBTab.hotM))) fun w =>
  VF.bind (fAccProgB ev (Lvm6.Q2.facQ2 (z.1.getD xVars 0) (w.2.1.1.getD yVars 0)) acc.2 acc.1 pB
      (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1) fun yB =>
  VF.bind (fHotAccessB24 lk.1 w.1.2 w.2.1.2 (wGF w.1.1 w.2.2.1 * (sumF w.2.2.2.1 +
      virtBFS Ti pwA pwBS (w.2.1.1.take yVars) (w.2.1.1.getD yVars 0) yB)) w.2.2.2.2 w.2.1.1) fun access =>
  VF.bind (fHotRowsBB (lk.1.take PhBTab.hotM) (w.2.1.1.take PhBTab.hotW) access) fun ptr =>
  VF.pure ⟨w.2.1.1, w.2.2.2.1, [readClaimBF24 Ti (lk.1.take PhBTab.hotM) (lk.1.getD PhBTab.hotM 0) lk.2,
    seedClaimBF24 (w.2.1.1.take PhBTab.hotW) w.2.2.2.2], ptr⟩

def fRestBB24 (i : ProgB.InstB) (ev : List FE2 → FE2) (tyF : OutBF → List FClaim) (pwBS : FE2 → PwFn)
    (pB : List FE2) (c0 : FClaim) : VF Bool :=
  VF.bind fSpongeBodyBB24 fun s =>
  VF.bind (fTypedProgBBS24 i.Ti ev i.pwA pwBS i.tabs (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2) pB) fun o =>
  VF.guard (decide (2 + (c0 :: (s.2 ++ tyF o)).length ≤ P17B.J₀))
    (VF.bind (fRingPhaseBB P17B s.1 o.ptr (c0 :: (s.2 ++ tyF o))) fun cl => fWhirPBB cl.f cl.v)

def fProgBB24 (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (x : Hdr) : VF Bool :=
  VF.bind (fE2Reads phiVarsE) fun pB => VF.bind fCommitBB fun c0 => fRestBB24 (iB x) ev (tyF x) (pwS x pB) pB c0

def FBcB24 (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBB24 iB ev tyF pwS (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-! ## 6. The instance and the runner (`Lvm6VTwBFast.iBfast`, `pwSdep`, `tyFfastB`; `CompactBVerify`) -/

def iBfast24 (Ti : TInst6) (x : Hdr) : ProgB.InstB :=
  ⟨Ti, Cert.pwOfW (QD.pubBase Ti) (Lvm6.hdrBytes x).toArray,
    fun pB y => let a := (Lvm6.hdrBytes (PhB.hdrBOf x pB y)).toArray; Cert.pwOfW (QD.pubBase Ti) a,
    tabsB24 Ti, accFix x⟩

def pwSdep24 (Ti : TInst6) (x : Hdr) (pB : List FE2) (y : FE2) : PwFn :=
  let a := (Lvm6.hdrBytes (PhB.hdrBOf x (pB.map FE2.toE2) (FE2.toE2 y))).toArray
  ⟨Cert.pwOfW (QD.pubBase Ti) a⟩

def tyFfastB24 (Ti : TInst6) (_x : Hdr) (o : OutBF) : List FClaim := claimsBFF24 Ti o

/-- **The start-up flag** (`flagB` at T24): the 11 T24 guard conjuncts, `capInB24`, `regChkB24`. -/
def flagB24 (Ti : TInst6) (P : PT) : Bool := T24N.staticOkT24 Ti P && capInB24 Ti && regChkB24 Ti

/-- `VSBcompactRaw` at T24 (its `flagB` test is the harness's, once per process). -/
def VSBcompactRaw24 (Ti : TInst6) (P : PT) : Lvm.T.SProg := fun vk c π =>
  if π.size = CompactB.pzBC then
    match CompactB.expandFront π with
    | none => .ret false
    | some front =>
      let payload := π.extract CompactB.shortFrontBytes CompactB.pzBC
      (CompactB.verifyCompactWith (toVB P17B) (FBcB24 (iBfast24 Ti) P.eval8 (tyFfastB24 Ti) (pwSdep24 Ti))
          vk c front payload).bind fun res => .ret res.isSome
  else .ret false

/-- **The T24 compact Shape-B verifier** (`b = 1` wrapper). -/
def VSBcompact24 (Ti : TInst6) (P : PT) : Lvm.T.SProg := VB.bOneB (VSBcompactRaw24 Ti P)

/-- **`VScU3` at T24**: shape-B proofs by `VSBcompact24`, every other SNARK proof by R10's `VSc24N`. -/
def VScU3T24 (Ti : TInst6) (P : PT) : Lvm.T.SProg := fun vk c π =>
  if Cert.isB π then VSBcompact24 Ti P vk c π else T24N.VSc24N Ti P vk c π

/-- **The T24 development submission**: #78's `submissionCompact` with `V := VwithS (VScU3T24 Ti P)`. -/
def submission24 (Ti : TInst6) (P : PT) : Submission :=
  { CompactB.submissionCompact with V := VTw.VwithS (VScU3T24 Ti P) }

/-- Diagnostics: the T24 lookup's read inventory against the parent's. -/
def hotStats : String :=
  let sum (l : List ℕ) := (l.map (2 ^ ·)).sum
  s!"capTaus24 {capTaus24.length} reads, rows {sum capTaus24} (copy limit {2 ^ copyLog}); " ++
  s!"capTaus6 {Lvm6.Node.Mb.capTaus6.length} reads, rows {sum Lvm6.Node.Mb.capTaus6}; " ++
  s!"seedBlocks24 {seedBlocks24.length} (limit 128), seedBlocks6 {Lvm6.Node.Mb.seedBlocks6.length}; " ++
  s!"same taus {decide (capTaus24 = Lvm6.Node.Mb.capTaus6)}, same seeds {decide (seedBlocks24 = Lvm6.Node.Mb.seedBlocks6)}"

end Lvm6.V.T24B

/-! ## 7. The copy view (for G3; not used by the verifier) -/

namespace Lvm6.NodeB

open LeanVM.Parameters

/-- **Copy `t`'s view** of a shape-B stack at the T24 placement (`viewB` with `vB24`'s ranges, `viewB_eq_vB`'s form):
the T24 node-stack word `w` as copy `t` reads it (`0` off the view). For G3's `readdView` / `view_sOfB` /
`childB_view` twins. -/
def viewB24 (t : ℕ) (q : Stack) (w : ℕ) : K := (Lvm6.V.T24B.vB24 t w).elim 0 q

end Lvm6.NodeB
