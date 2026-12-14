-- Fast specialized shape-B verifier (`FBcB`, `M = 22`, `25x24x24-TIGHT-b228`, zero transpose, zero mini-bus).
import Lvm6VTwBFast
import Subfield32TwinVTwBF

set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)
open Finset

def glueFB2 (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + lam * lam * eqLF (ko + 1) (zv.drop (ko + 1)) y +
    lam * (psum lam (fun k => colGoB (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

theorem glueFB2_eq : glueFB2 = glueF2 := by
  funext ko t φ zv lam pk y
  simp only [glueFB2, glueF2, colGoB_eq, colGo_eq, nwFH_eq]

def fMidBWS (TF TO TQ wd' i ko ℓ h h' kq t c : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs =>
  VF.bind (fTail2 ℓ h' wd' i TO ko TQ kq (posListF h c t) (valsMidFB z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueFB2 ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF2 (foldsCF ℓ rs σ) o.y o.y' (o.qv.getD (kq + 1) 0) t o.c)

theorem fMidBWS_eq : fMidBWS = fMidWS := by
  funext TF TO TQ wd' i ko ℓ h h' kq t c z frest φ σ
  simp only [fMidBWS, fMidWS, valsMidFB_eq, valsMidFH_eq, glueFB2_eq]

def finRowsOKBW (ℓ h c t τ : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowFB (FE2.ofK (kOfNat (posNF h c qv k))) ℓ rs (laneF64 false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalB τ ℓ s (nwFH (kOfNat (posNF h c qv k))))

theorem finRowsOKBW_eq : finRowsOKBW = finRowsOKW := by
  funext ℓ h c t τ π rs s qv r
  simp only [finRowsOKBW, finRowsOKW, foldRowFB_eq, nwFH_eq, fpolyEvalB_eq]

def fFinBBWS (TF TQ i ℓ h c t kq τ : ℕ) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs => VF.bind (fE2Reads (2 ^ τ + ℓ)) fun s =>
  VF.bind fSep fun _ => VF.bind (fGrpT TQ kq) fun qv =>
  VF.bind (fQuery i (posListF h c t qv)) fun r => fun π tr =>
    if finRowsOKBW ℓ h c t τ π rs s qv r then
      fSumP 2 (fun y => φ (alphasF ℓ rs ++ y)) (fun y => mleFoldB y τ s) τ [] (foldsCF ℓ rs σ) π tr
    else none

theorem fFinBBWS_eq : fFinBBWS = fFinBWS := by
  funext TF TQ i ℓ h c t kq τ φ σ
  simp only [fFinBBWS, fFinBWS, finRowsOKBW_eq, mleFoldB_fun]

def fWhirPBB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidBWS 1173165128495791 (2 ^ 64) 11954302904210 32 0 15 6 25 24 4 24 5 true
    (fMidBWS 1236092784340177 (2 ^ 64) 10663185239155 32 1 11 4 24 24 3 18 5 false
      (fFinBBWS 1454692858175611 101709207042103 2 4 24 5 14 2 8))
    (fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) v

theorem fWhirPBB_eq : fWhirPBB = fWhirPB := by
  funext f v
  simp only [fWhirPBB, fWhirPB, fLB1, fMidBWS_eq, fFinBBWS_eq]

def fRestBB (i : ProgB.InstB) (ev : List FE2 → FE2) (tyF : OutBF → List FClaim) (pwBS : FE2 → PwFn)
    (pB : List FE2) (c0 c1 : FClaim) : VF Bool :=
  VF.bind fSpongeBodyBB fun s =>
  VF.bind (fTypedProgBBS i.Ti ev i.pwA pwBS (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2) pB) fun o =>
  VF.guard (decide (1 + (c0 :: c1 :: (s.2 ++ tyF o)).length ≤ P17B.J₀))
    (VF.bind (fRingPhaseBB P17B s.1 (c0 :: c1 :: (s.2 ++ tyF o))) fun cl => fWhirPBB cl.f cl.v)

def fProgBB (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (x : Hdr) : VF Bool :=
  VF.bind (fE2Reads phiVarsE) fun pB => VF.bind fCommitBB fun c => fRestBB (iB x) ev (tyF x) (pwS x pB) pB c.1 c.2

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

end Lvm6.Subfield32.Fast
