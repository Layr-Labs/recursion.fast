-- New for H6 (shape B, helper L3): the shape-B fast program on the deployed S1/M2 twins (as P17's `FB`, `Lvm6VM2F`):
-- the sumchecks on `fSumcheckB`, the caller and core on `fSpCaller6B`, the link's shift sum on `contShiftHB`, the claims
-- on `pcFB`/`laneSFB`/`cmTabFB`/`eqAboveFB`, the mini-bus claims on `mbClaimsFB`, the ring claims on `ringOfFB`, the
-- opening's levels on `fMidB`, and the public words off arrays (`Cert.pwOfW`, as `inst6F`). Every piece is proved equal
-- to its F-level twin, so `VSBfastB = VSBfast` and `VSBfast_eq` carries over.
import Lvm6VTwBReg
import Lvm6Cert

/-!
# The shape-B fast program on the M2 twins

* `fLinkHalfBB`, `cMBFB`, `spSBFB`, `fSpongeBodyBB`, `fCommitBB`, `fZeroQ2B`, `fWireSumQ2B`, `fRelayQ2B`,
  `fLvmBusBB`, `fMiniBusBB`, `fTypedProgBB`, `claimOfBFB`, `fRingPhaseBB`, `fWhirPBB`, `recClaimBFB`, `claimsBFFB`,
  each with `_eq` to the F-level twin.
* `iBfast` (public words off arrays), `iBfast_eq : iBfast = iBdep`.
* **`fProgBB`**, `fProgBB_eq`, **`FBcB`**, `FBcB_eq`, **`VSBfastB`**, **`VSBfastB_eq : VSBfastB = VSBfast`**,
  **`VSBfastB_spec : VSBfastB = VSBspec (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep tyCdep`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire relayRounds gKappa gT selBitsE)
open Finset

/-! ## Sponge -/

def fLinkHalfBB (hh xl : ℕ) (rows : List ℕ) : VF (List FE2 × (List FE2 × FE2) × List FE2) :=
  VF.bind (fE2Samples gC1 (hh + 1 + 5)) fun kchal =>
  VF.bind (fSumcheckB gC2 0 3 (List.replicate (hh + 1) none)) fun kshift =>
  VF.bind (fE2Reads 4) fun vals =>
  VF.guard (decide (kshift.2 = contShiftHB rows (kchal.take (hh + 1)) kshift.1 * vals.getD 0 0 +
      eqEvalF (kchal.take (hh + 1)) kshift.1 *
        (vals.getD 1 0 + vals.getD 2 0 + selXF xl (kshift.1.take hh) * vals.getD 3 0)))
    (VF.pure (kchal, kshift, vals))

theorem fLinkHalfBB_eq : fLinkHalfBB = fLinkHalfB := by
  funext hh xl rows
  simp only [fLinkHalfBB, fLinkHalfB, contShiftHB_eq, contShiftH_eq, fSumcheckB_eq]

def cMBFB (ρ' lam : List FE2) (v : FE2) : FClaim :=
  ⟨fun x => m2B (∑ t ∈ range 2, m2B (eqAtFB [ρ'.getD 13 0] t) (eqAtFB ((x.take 23).drop 18) (SPB.streamSlotB t)))
      ((cmTabFB (ρ'.take 13) lam ((x.take 23).take 18) 7168 17).getD 0 0), v⟩

theorem cMBFB_eq : cMBFB = cMBF := by
  funext ρ' lam v
  simp only [cMBFB, cMBF, eqAtFB_eq, cmTabFB_eq, m2B_mul]

def spSBFB (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (lk : LkF) : PhF :=
  (⟨o.2.2.2.pt ++ bitsF 0 1, o.2.2.2.s⟩,
    pcFB (o.1 ++ o.2.2.1.ϱm ++ bitsF 0 1, o.2.2.1.cout) ::
      ((List.range 25).map (fun l => pcFB (o.1 ++ bitsF (200 + l) 9, o.2.1.getD l 0)) ++
        [laneSFB (lk.1.drop 14) lk.2.1.1 200 25 9 (lk.2.2.getD 0 0),
          laneSFB (lk.1.drop 14) lk.2.1.1 0 25 9 (lk.2.2.getD 1 0),
          cMBFB lk.2.1.1 (lk.1.drop 14) (lk.2.2.getD 2 0),
          laneSFB (lk.1.drop 14) (lk.2.1.1.take 10 ++ [lk.2.1.1.getD 13 0]) 1824 17 12 (lk.2.2.getD 3 0)]))

theorem spSBFB_eq : spSBFB = spSBF := by
  funext o lk
  simp only [spSBFB, spSBF, pcFB_eq, laneSFB_eq, cMBFB_eq]

def fSpongeBodyBB : VF PhF :=
  VF.bind (fSpCaller6MultiB 14) fun o => VF.bind (fLinkHalfBB 13 10 SPB.contRowsB) fun lk => VF.pure (spSBFB o lk)

theorem fSpongeBodyBB_eq : fSpongeBodyBB = fSpongeBodyB := by
  simp only [fSpongeBodyBB, fSpongeBodyB, fSpCaller6MultiB_eq, fLinkHalfBB_eq, spSBFB_eq]

/-! ## Commitment -/

def fCommitBB : VF FClaim :=
  VF.bind (fCommit ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd) fun _ =>
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind (fGrp (P17B.lvl 0).gOod (P17B.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.pure (pcFB (z, y))

theorem fCommitBB_eq : fCommitBB = fCommitB := by
  simp only [fCommitBB, fCommitB, pcFB_eq]

/-! ## Typed phase -/

def fZeroQ2B : VF (List FE2 × List FE2) :=
  VF.bind (fE2Samples gTau PhB.xVars2) fun τ => VF.bind (fSumcheckB gZero 0 3 (τ.map some)) fun rf =>
  VF.bind (fE2Reads 3) fun v =>
  VF.guard (decide (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) (VF.pure (rf.1, v))

theorem fZeroQ2B_eq : fZeroQ2B = fZeroQ2 := by
  simp only [fZeroQ2B, fZeroQ2, fSumcheckB_eq]

def fWireSumQ2B (v : List FE2) : VF (FE2 × (List FE2 × FE2) × List FE2 × List FE2) :=
  VF.bind (fE2Sample gGamma) fun γ =>
  VF.bind (fSumcheckB gWire (wBatchF γ v) 3 (List.replicate (yVars + 1) none)) fun rf =>
  VF.bind (fE2Reads 4) fun vs => VF.bind (fE2Reads 4) fun rv => VF.pure (γ, rf, vs, rv)

theorem fWireSumQ2B_eq : fWireSumQ2B = fWireSumQ2 := by
  funext v
  simp only [fWireSumQ2B, fWireSumQ2, fSumcheckB_eq]

def fRelayQ2B (Ti : TInst6) (ry : List FE2) (ty vS : FE2) : VF (List FE2 × List FE2) :=
  VF.bind (fSumcheckB gWire vS 3 (List.replicate relayRounds none)) fun rf => VF.bind (fE2Reads 2) fun s =>
  VF.guard (decide (rf.2 = kernF Ti ry rf.1 * (eqAtF [ty] 0 * s.getD 0 0 + eqAtF [ty] 1 * s.getD 1 0)))
    (VF.pure (rf.1, s))

theorem fRelayQ2B_eq : fRelayQ2B = fRelayQ2 := by
  funext Ti ry ty vS
  simp only [fRelayQ2B, fRelayQ2, fSumcheckB_eq]

def fLvmBusBB (μ : ℕ) : VF LBusF :=
  VF.bind (fE2SampleN MbB.gABB 5) fun ab => VF.bind (fVerifyGkr μ) fun r =>
  VF.guard (decide (r.1 ≠ 0)) (VF.pure ⟨ab.take 4, ab.getD 4 0, r.2.1, r.2.2⟩)

def fMiniBusBB (L : Lvm.M3.Lay) (tabs : List Tab) : VF (List FClaim) :=
  VF.bind (fLvmBusBB MbB.miniDepthB) fun b => VF.pure (mbClaimsFB L.nuMain tabs b)

theorem fMiniBusBB_eq : fMiniBusBB = fMiniBusB := by
  funext L tabs
  simp only [fMiniBusBB, fMiniBusB, fLvmBusBB, fLvmBusB, mbClaimsFB_eq, mbClaimsFH_eq]

def fTypedProgBB (Ti : TInst6) (ev : List FE2 → FE2) (pwA : ℕ → FK) (pwBF : FE2 → ℕ → FK) (tabs : List Tab)
    (acc : List FE2 × FE2) (pB : List FE2) : VF OutBF :=
  VF.bind fZeroQ2B fun z => VF.bind (fWireSumQ2B z.2) fun w =>
  VF.bind (fRelayQ2B Ti (w.2.1.1.take yVars) (w.2.1.1.getD yVars 0) (w.2.2.2.getD 1 0)) fun r =>
  VF.bind (fAccProgB ev (Lvm6.Q2.facQ2 (z.1.getD xVars 0) (w.2.1.1.getD yVars 0)) acc.2 acc.1 pB
      (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1) fun yB =>
  VF.guard (decide (w.2.1.2 = wGF w.1 w.2.2.1 * (sumF w.2.2.2 +
      virtBF Ti pwA pwBF (w.2.1.1.take yVars) (w.2.1.1.getD yVars 0) yB)))
    (VF.bind (fMiniBusBB PhB.LB tabs) fun cl => VF.pure ⟨w.2.1.1, w.2.2.2, r, cl⟩)

theorem fTypedProgBB_eq : fTypedProgBB = fTypedProgB := by
  funext Ti ev pwA pwBF tabs acc pB
  simp only [fTypedProgBB, fTypedProgB, fZeroQ2B_eq, fWireSumQ2B_eq, fRelayQ2B_eq, fMiniBusBB_eq]

def recClaimBFB (t : ℕ) (rr : List FE2) (v : FE2) : FClaim :=
  ⟨fun X => m2B (eqAboveFB ⟨18, SPB.streamSlotB t * 2 ^ 18⟩ X) (m2B (eqAboveFB ⟨relayRounds, 0⟩ (X.take 18))
      (eqEvalFB rr ((X.take 18).take relayRounds))), v⟩

theorem recClaimBFB_eq : recClaimBFB = recClaimBF := by
  funext t rr v
  simp only [recClaimBFB, recClaimBF, pointRecF, eqAboveFB_eq, eqAboveFH_eq, eqEvalFB_eq, m2B_mul]

def claimsBFFB (Ti : TInst6) (o : OutBF) : List FClaim :=
  [recClaimBFB 0 o.r.1 (o.r.2.getD 0 0), recClaimBFB 1 o.r.1 (o.r.2.getD 1 0),
    regClaimBFF Ti .sigma o.ry2 (o.rv.getD 2 0), regClaimBFF Ti .com o.ry2 (o.rv.getD 0 0),
    regClaimBFF Ti .ks o.ry2 (o.rv.getD 3 0)] ++ o.cl

theorem claimsBFFB_eq : claimsBFFB = claimsBFF := by
  funext Ti o
  simp only [claimsBFFB, claimsBFF, recClaimBFB_eq]

/-! ## Ring and opening -/

def claimOfBFB (s : SliceF) (st : List FClaim) (o : ((List FE2 × List FE2) × (List FE2 × List FE2)) × FE2) :
    FClaim :=
  batchF o.2 (st.take 1 ++ ringOfFB s o.1.2.1 o.1.2.2 :: st.drop 1)

def fRingPhaseBB (sh : Lvm6.Shape) (s : SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Lvm6.Params.admits ((sh.J₀ + 3) * sh.L₀) sh.gRing = true ∧ sh.gRing ≤ 64 ∧
      s.pt.length = sh.M)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 33) fun as =>
  VF.guard (powHead sh.gRing as) (VF.pure (claimOfBFB s st (ringOut6F as)))

theorem fRingPhaseBB_eq : fRingPhaseBB = fRingPhaseB := by
  funext sh s st
  simp only [fRingPhaseBB, fRingPhaseB, claimOfBFB, claimOfBF, ringOfFB_eq]

def fMidBW (gOd wd' i ko ℓ h h' kq t c gQ : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds 10 ℓ) fun rs =>
  VF.bind (fTail ℓ h' wd' i gOd ko gQ kq (posListF h c t) (valsMidFB z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueFB ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF (foldsCF ℓ rs σ) o.y (o.qv.getD (kq + 1) 0) t o.c)

theorem fMidBW_eq : fMidBW = fMidW := by
  funext gOd wd' i ko ℓ h h' kq t c gQ z frest φ σ
  simp only [fMidBW, fMidW, valsMidFB_eq, valsMidFH_eq, glueFB_eq, glueFH_eq]

def finRowsOKBW (ℓ h c t τ : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowFB (FE2.ofK (kOfNat (posNF h c qv k))) ℓ rs (laneF false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalG τ ℓ s (nwFH (kOfNat (posNF h c qv k))))

theorem finRowsOKBW_eq : finRowsOKBW = finRowsOKW := by
  funext ℓ h c t τ π rs s qv r
  simp only [finRowsOKBW, finRowsOKW, foldRowFB_eq, nwFH_eq]

def fFinBBW (gF gQ i ℓ h c t kq τ : ℕ) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds gF ℓ) fun rs => VF.bind (fE2Reads (2 ^ τ + ℓ)) fun s =>
  VF.bind fSep fun _ => VF.bind (fGrp gQ kq) fun qv =>
  VF.bind (fQuery i (posListF h c t qv)) fun r => fun π tr =>
    if finRowsOKBW ℓ h c t τ π rs s qv r then
      fSumP 2 (fun y => φ (alphasF ℓ rs ++ y)) (mleLF τ s) τ [] (foldsCF ℓ rs σ) π tr
    else none

theorem fFinBBW_eq : fFinBBW = fFinBW := by
  funext gF gQ i ℓ h c t kq τ φ σ
  simp only [fFinBBW, fFinBW, finRowsOKBW_eq]

def fWhirPBB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidBW 18 64 0 17 5 24 23 7 36 5 22 true
    (fMidBW 18 64 1 12 5 23 22 4 22 5 22 false (fFinBBW 10 18 2 5 22 5 17 3 8))
    (fun y => f ((padFB y).drop 5 ++ (padFB y).take 5)) v

theorem fWhirPBB_eq : fWhirPBB = fWhirPB := by
  funext f v
  simp only [fWhirPBB, fWhirPB, fMidBW_eq, fFinBBW_eq]

/-! ## The instance with array-backed public words -/

/-- `iBdep` with the public words read off the header's byte arrays (`Cert.pwOfW`, as `inst6F`). -/
def iBfast (x : Hdr) : ProgB.InstB :=
  ⟨base6.Ti, Cert.pwOfW (QD.pubBase base6.Ti) (Lvm6.hdrBytes x).toArray,
    fun pB y => let a := (Lvm6.hdrBytes (PhB.hdrBOf x pB y)).toArray; Cert.pwOfW (QD.pubBase base6.Ti) a,
    tabsB, accFix x⟩

theorem iBfast_eq : iBfast = iBdep := by
  funext x
  simp only [iBfast, iBdep, PhB.pwAOf, Cert.pwOfW_eq, Cert.pwOfA_toArray]
  rfl

/-! ## Copy B's public words as a value -/

/-- A word function held in a structure: a value built once (the compiler raises the arity of a function-valued
lambda, which would rebuild copy B's header bytes at every word read). -/
structure PwFn where
  /-- The public words. -/
  f : ℕ → FK

/-- `virtBF` with copy B's words given as a `PwFn` value per `y`. -/
def virtBFS (Ti : TInst6) (pwA : ℕ → FK) (pwBS : FE2 → PwFn) (ry : List FE2) (ty y : FE2) : FE2 :=
  eqAtF [ty] 0 * virtF Ti pwA ry + eqAtF [ty] 1 * virtF Ti (pwBS y).f ry

/-- `fTypedProgBB` with copy B's words as `PwFn` values. -/
def fTypedProgBBS (Ti : TInst6) (ev : List FE2 → FE2) (pwA : ℕ → FK) (pwBS : FE2 → PwFn) (tabs : List Tab)
    (acc : List FE2 × FE2) (pB : List FE2) : VF OutBF :=
  VF.bind fZeroQ2B fun z => VF.bind (fWireSumQ2B z.2) fun w =>
  VF.bind (fRelayQ2B Ti (w.2.1.1.take yVars) (w.2.1.1.getD yVars 0) (w.2.2.2.getD 1 0)) fun r =>
  VF.bind (fAccProgB ev (Lvm6.Q2.facQ2 (z.1.getD xVars 0) (w.2.1.1.getD yVars 0)) acc.2 acc.1 pB
      (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1) fun yB =>
  VF.guard (decide (w.2.1.2 = wGF w.1 w.2.2.1 * (sumF w.2.2.2 +
      virtBFS Ti pwA pwBS (w.2.1.1.take yVars) (w.2.1.1.getD yVars 0) yB)))
    (VF.bind (fMiniBusBB PhB.LB tabs) fun cl => VF.pure ⟨w.2.1.1, w.2.2.2, r, cl⟩)

theorem fTypedProgBBS_eq (Ti : TInst6) (ev : List FE2 → FE2) (pwA : ℕ → FK) (pwBS : FE2 → PwFn) (tabs : List Tab)
    (acc : List FE2 × FE2) (pB : List FE2) :
    fTypedProgBBS Ti ev pwA pwBS tabs acc pB = fTypedProgBB Ti ev pwA (fun y => (pwBS y).f) tabs acc pB := rfl

/-- **Copy B's public words at the deployed base**, built once per `(p_B, y_B)`. -/
def pwSdep (x : Hdr) (pB : List FE2) (y : FE2) : PwFn :=
  let a := (Lvm6.hdrBytes (PhB.hdrBOf x (pB.map FE2.toE2) (FE2.toE2 y))).toArray
  ⟨Cert.pwOfW (QD.pubBase base6.Ti) a⟩

theorem pwSdep_f (x : Hdr) (pB : List FE2) (y : FE2) :
    (pwSdep x pB y).f = (iBdep x).pwB (pB.map FE2.toE2) (FE2.toE2 y) := by
  simp only [pwSdep, iBdep, PhB.pwBOf, Cert.pwOfW_eq, Cert.pwOfA_toArray]

/-! ## The program, the decision, the runner -/

def fRestBB (i : ProgB.InstB) (ev : List FE2 → FE2) (tyF : OutBF → List FClaim) (pwBS : FE2 → PwFn)
    (pB : List FE2) (c0 : FClaim) : VF Bool :=
  VF.bind fSpongeBodyBB fun s =>
  VF.bind (fTypedProgBBS i.Ti ev i.pwA pwBS i.tabs (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2) pB) fun o =>
  VF.guard (decide (1 + (c0 :: (s.2 ++ tyF o)).length ≤ P17B.J₀))
    (VF.bind (fRingPhaseBB P17B s.1 (c0 :: (s.2 ++ tyF o))) fun cl => fWhirPBB cl.f cl.v)

def fProgBB (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (x : Hdr) : VF Bool :=
  VF.bind (fE2Reads phiVarsE) fun pB => VF.bind fCommitBB fun c0 => fRestBB (iB x) ev (tyF x) (pwS x pB) pB c0

theorem fProgBB_eq (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn)
    (h : ∀ x pB y, (pwS x pB y).f = (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :
    fProgBB iB ev tyF pwS = fProgB iB ev tyF := by
  funext x
  unfold fProgBB fProgB fRestBB fRestB
  have e : ∀ pB, (fun y => (pwS x pB y).f) = (fun y => (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :=
    fun pB => funext fun y => h x pB y
  simp only [fTypedProgBBS_eq, e, fCommitBB_eq, fSpongeBodyBB_eq, fTypedProgBB_eq, fRingPhaseBB_eq, fWhirPBB_eq]

def FBcB (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBB iB ev tyF pwS (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem FBcB_eq (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn)
    (h : ∀ x pB y, (pwS x pB y).f = (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :
    FBcB iB ev tyF pwS = FBc iB ev tyF := by
  funext π acc
  simp only [FBcB, FBc, fProgBB_eq iB ev tyF pwS h]
  rfl

/-- The fast typed claims on the M2 twins. -/
def tyFfastB (_x : Hdr) (o : OutBF) : List FClaim := claimsBFFB base6.Ti o

/-- The run-time flag as one constant (evaluated once per process, as `guard6`). -/
def flagB : Bool := guard6 && PhBTab.capInB && regChkB base6.Ti

/-- **The deployed shape-B runner on the M2 twins.** -/
def VSBfastB : Lvm.T.SProg :=
  fun vk c π => if flagB = true then
    VS6M Cert.magicB (toVB P17B) (FBcB iBfast base6.P.eval8 tyFfastB pwSdep) vk c π else OProg.ret false

theorem tyFfastB_eq : tyFfastB = tyFfast := by
  funext x o
  simp only [tyFfastB, tyFfast, claimsBFFB_eq]

theorem VSBfastB_eq : VSBfastB = VSBfast := by
  funext vk c π
  have e : FBcB iBfast base6.P.eval8 tyFfastB pwSdep = FBc iBdep base6.P.eval8 tyFfast := by
    rw [FBcB_eq iBfast base6.P.eval8 tyFfastB pwSdep (by rw [iBfast_eq]; exact pwSdep_f), iBfast_eq, tyFfastB_eq]
  simp only [VSBfastB, VSBfast, VSBc, flagB, e]

theorem VSBfastB_spec : VSBfastB = VSBspec (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep tyCdep := by
  rw [VSBfastB_eq, VSBfast_eq]

end Lvm6.V
