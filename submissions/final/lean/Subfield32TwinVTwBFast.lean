-- Fast specialized Step-16 `1-SP` verifier (`FBcB` and factored terminal inner product `FBcBD`,
-- `T0-3L-S6D4-Mid`: `M_32 = 21` / `M_K = 20`, `[25, 24, 24]`, `q = [22, 17, 13]`, `256 B` L0,
-- `resLog = 7` (`128` cube points), `3,712`-row `29/32` `080` `D = 4, S = 6` `MITM-TOP` `SP-NO-SEG0` sponge,
-- `Phi_two` (`tiPure4` + `tiLeaf4Copy1`), `W` 24 planes at `127 * 2^14`, `4 × 8` `Ring32`, `J₀ = 4`).
import Lvm6VTwBFast
import Lvm6XBClose

set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire gKappa)
open Lvm6.Tower32 (FrobBundleF32 liftTowerF frobCombineF betaFE2 invOnePlusGFE2 frobFE2 invFrobFE2 tau32FE2 sigma32FK)
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)
open Finset

/-! ## Unfactored `m2B` fast twin (`FBcB`) -/

def glueFB2 (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + lam * lam * eqLF (ko + 1) (zv.drop (ko + 1)) y +
    lam * (psum lam (fun k => colGoB (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

def fMidBWS (TF TO TQ TLam wd' i ko ℓ h h' kq t c : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs =>
  VF.bind (fTail2 ℓ h' wd' i TO ko TQ kq t TLam (posListF h c t) (valsMidFB32 z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueFB2 ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv o.lam (posNF h c o.qv))
    (gluedCF2 (foldsCF ℓ rs σ) o.y o.y' o.lam o.cSum)

def finRowsOKBW (ℓ h c t τ : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowFB (FE2.ofK (kOfNat (posNF h c qv k))) ℓ rs (laneF32 false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalB τ ℓ s (nwFH (kOfNat (posNF h c qv k))))

def directDotB (φ : List FE2 → FE2) (s : List FE2) (τ : ℕ) : FE2 :=
  sumR (fun j => m2B (φ (cubePtF τ j)) (s.getD j 0)) (2 ^ τ)

def fFinBBWS (TF TQ i ℓ h c t kq τ : ℕ) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs => VF.bind (fE2Reads (2 ^ τ + ℓ)) fun s =>
  VF.bind fSep fun _ => VF.bind (fGrpT TQ kq) fun qv =>
  VF.bind (fQuery i (posListF h c t qv)) fun r => fun π tr =>
    if finRowsOKBW ℓ h c t τ π rs s qv r then
      some (decide (directDotB (fun y => φ (alphasF ℓ rs ++ y)) s τ = foldsCF ℓ rs σ), tr)
    else none

def fWhirPBB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidBWS (Params17BS.foldT.getD 0 0) (2 ^ 64) (Params17BS.queryT.getD 0 0) (Params17BS.lamT.getD 0 0)
    32 0 14 6 25 24 4 22 5 true
    (fMidBWS (Params17BS.foldT.getD 1 0) (2 ^ 64) (Params17BS.queryT.getD 1 0) (Params17BS.lamT.getD 1 0)
      32 1 10 4 24 24 3 17 5 false
      (fFinBBWS (Params17BS.foldT.getD 2 0) (Params17BS.queryT.getD 2 0) 2 4 24 5 13 2 7))
    (fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) v

def fRestBB (i : ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : OutBF → List FClaim)
    (c0 c1 : FClaim) : VF Bool :=
  VF.bind fSpongeBodyBB fun sp =>
  VF.bind (fTypedProgBB i.Ti0 i.Ti1 ev0 ev1 i.pwA i.pwB (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2)) fun o =>
  VF.bind (fFrobEndB sp o) fun fb =>
  VF.guard (decide (1 + (c0 :: c1 :: tyF o).length ≤ P17B.J₀))
    (VF.bind (fRingPhaseBB P17B fb (c0 :: c1 :: tyF o)) fun cl => fWhirPBB cl.f cl.v)

def fProgBB (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (x : Hdr) : VF Bool :=
  VF.bind fCommitBB fun c => fRestBB (iB x) ev0 ev1 (tyF x) c.1 c.2

def FBcB (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBB iB ev0 ev1 tyF (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-! ## Fast factored terminal inner product `DirectDot7` (`128` points, `M_32 = 21`, `V_16 << 58 ms`) -/

section DirectDot7

/-- Specification of the terminal 128-point dot product on `lo ++ cubePtF 7 j ++ hi` (`21` vars). -/
def dot7 (f : List FE2 → FE2) (lo hi s : List FE2) : FE2 :=
  sumR (fun j => f (lo ++ cubePtF 7 j ++ hi) * s.getD j 0) 128

/-- Terminal 128-point dot product on `lo7 ++ cubePtF 7 j ++ hi` (`20` `K`-vars, after factoring `liftTowerF`). -/
def dot7_20 (f : List FE2 → FE2) (lo7 hi s : List FE2) : FE2 :=
  sumR (fun j => f (lo7 ++ cubePtF 7 j ++ hi) * s.getD j 0) 128

/-! ### Register-only 7-variable Array MLE/Nov folds (`mleFold7`, `novFold7`) & `foldHalve` -/

@[inline] def mleStep (y a b : FE2) : FE2 := a + m2B y (b + a)

def mleFold4 (y0 y1 y2 y3 : FE2) (off : ℕ) (sA : Array FE2) : FE2 :=
  let a0 := mleStep y0 (sA.getD off 0) (sA.getD (off + 1) 0)
  let a1 := mleStep y0 (sA.getD (off + 2) 0) (sA.getD (off + 3) 0)
  let b0 := mleStep y1 a0 a1
  let a2 := mleStep y0 (sA.getD (off + 4) 0) (sA.getD (off + 5) 0)
  let a3 := mleStep y0 (sA.getD (off + 6) 0) (sA.getD (off + 7) 0)
  let b1 := mleStep y1 a2 a3
  let c0 := mleStep y2 b0 b1
  let a4 := mleStep y0 (sA.getD (off + 8) 0) (sA.getD (off + 9) 0)
  let a5 := mleStep y0 (sA.getD (off + 10) 0) (sA.getD (off + 11) 0)
  let b2 := mleStep y1 a4 a5
  let a6 := mleStep y0 (sA.getD (off + 12) 0) (sA.getD (off + 13) 0)
  let a7 := mleStep y0 (sA.getD (off + 14) 0) (sA.getD (off + 15) 0)
  let b3 := mleStep y1 a6 a7
  let c1 := mleStep y2 b2 b3
  mleStep y3 c0 c1

def mleFold7 (y : List FE2) (sA : Array FE2) : FE2 :=
  let (y0, r1) := match y with | a :: t => (a, t) | [] => (0, [])
  let (y1, r2) := match r1 with | a :: t => (a, t) | [] => (0, [])
  let (y2, r3) := match r2 with | a :: t => (a, t) | [] => (0, [])
  let (y3, r4) := match r3 with | a :: t => (a, t) | [] => (0, [])
  let (y4, r5) := match r4 with | a :: t => (a, t) | [] => (0, [])
  let (y5, r6) := match r5 with | a :: t => (a, t) | [] => (0, [])
  let y6 := match r6 with | a :: _ => a | [] => 0
  let p0 := mleStep y4 (mleFold4 y0 y1 y2 y3 0 sA) (mleFold4 y0 y1 y2 y3 16 sA)
  let p1 := mleStep y4 (mleFold4 y0 y1 y2 y3 32 sA) (mleFold4 y0 y1 y2 y3 48 sA)
  let q0 := mleStep y5 p0 p1
  let p2 := mleStep y4 (mleFold4 y0 y1 y2 y3 64 sA) (mleFold4 y0 y1 y2 y3 80 sA)
  let p3 := mleStep y4 (mleFold4 y0 y1 y2 y3 96 sA) (mleFold4 y0 y1 y2 y3 112 sA)
  let q1 := mleStep y5 p2 p3
  mleStep y6 q0 q1

def mleFoldA (y : List FE2) : ℕ → ℕ → Array FE2 → FE2
  | 0, off, sA => sA.getD off 0
  | k + 1, off, sA =>
    let a := mleFoldA y k off sA
    let b := mleFoldA y k (off + (1 <<< k)) sA
    a + m2B (y.getD k 0) (b - a)

def foldHalve (y : FE2) (half : ℕ) (a : Array FE2) : Array FE2 :=
  Array.ofFn (n := half) fun u =>
    let v0 := a.getD (2 * u.1) 0
    let v1 := a.getD (2 * u.1 + 1) 0
    v0 + m2B y (v1 + v0)

def foldHalveN : List FE2 → ℕ → Array FE2 → Array FE2
  | [], _, a => a
  | y :: ys, half, a => foldHalveN ys (half / 2) (foldHalve y half a)

@[inline] def fe2MulKR (a : FE2) (k rk : UInt64) : FE2 :=
  let ar := a.re.val
  let ai := a.im.val
  ⟨⟨FK.reduce (bmul64 ar k) (rev64 (bmul64 (rev64 ar) rk) >>> 1)⟩,
   ⟨FK.reduce (bmul64 ai k) (rev64 (bmul64 (rev64 ai) rk) >>> 1)⟩⟩

def novFold4 (w0 w1 w2 w3 rw0 rw1 rw2 rw3 : UInt64) (off : ℕ) (sA : Array FE2) : FE2 :=
  let a0 := sA.getD off 0 + fe2MulKR (sA.getD (off + 1) 0) w0 rw0
  let a1 := sA.getD (off + 2) 0 + fe2MulKR (sA.getD (off + 3) 0) w0 rw0
  let b0 := a0 + fe2MulKR a1 w1 rw1
  let a2 := sA.getD (off + 4) 0 + fe2MulKR (sA.getD (off + 5) 0) w0 rw0
  let a3 := sA.getD (off + 6) 0 + fe2MulKR (sA.getD (off + 7) 0) w0 rw0
  let b1 := a2 + fe2MulKR a3 w1 rw1
  let c0 := b0 + fe2MulKR b1 w2 rw2
  let a4 := sA.getD (off + 8) 0 + fe2MulKR (sA.getD (off + 9) 0) w0 rw0
  let a5 := sA.getD (off + 10) 0 + fe2MulKR (sA.getD (off + 11) 0) w0 rw0
  let b2 := a4 + fe2MulKR a5 w1 rw1
  let a6 := sA.getD (off + 12) 0 + fe2MulKR (sA.getD (off + 13) 0) w0 rw0
  let a7 := sA.getD (off + 14) 0 + fe2MulKR (sA.getD (off + 15) 0) w0 rw0
  let b3 := a6 + fe2MulKR a7 w1 rw1
  let c1 := b2 + fe2MulKR b3 w2 rw2
  c0 + fe2MulKR c1 w3 rw3

def novFold7 (W : List FK) (sA : Array FE2) : FE2 :=
  let (w0, r1) := match W with | a :: t => (a, t) | [] => (0, [])
  let (w1, r2) := match r1 with | a :: t => (a, t) | [] => (0, [])
  let (w2, r3) := match r2 with | a :: t => (a, t) | [] => (0, [])
  let (w3, r4) := match r3 with | a :: t => (a, t) | [] => (0, [])
  let (w4, r5) := match r4 with | a :: t => (a, t) | [] => (0, [])
  let (w5, r6) := match r5 with | a :: t => (a, t) | [] => (0, [])
  let w6 := match r6 with | a :: _ => a | [] => 0
  let k0 := w0.val; let k1 := w1.val; let k2 := w2.val; let k3 := w3.val
  let k4 := w4.val; let k5 := w5.val; let k6 := w6.val
  let rw0 := rev64 k0; let rw1 := rev64 k1; let rw2 := rev64 k2; let rw3 := rev64 k3
  let rw4 := rev64 k4; let rw5 := rev64 k5; let rw6 := rev64 k6
  let p0 := novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 0 sA + fe2MulKR (novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 16 sA) k4 rw4
  let p1 := novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 32 sA + fe2MulKR (novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 48 sA) k4 rw4
  let q0 := p0 + fe2MulKR p1 k5 rw5
  let p2 := novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 64 sA + fe2MulKR (novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 80 sA) k4 rw4
  let p3 := novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 96 sA + fe2MulKR (novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 112 sA) k4 rw4
  let q1 := p2 + fe2MulKR p3 k5 rw5
  q0 + fe2MulKR q1 k6 rw6

def novFoldA (W : List FK) : ℕ → ℕ → Array FE2 → FE2
  | 0, off, sA => sA.getD off 0
  | k + 1, off, sA =>
    novFoldA W k off sA + FE2.mulK (novFoldA W k (off + (1 <<< k)) sA) (W.getD k 0)

/-! ### Glue dot products (`glueDot7`) -/

def psumB (lam : FE2) (f : ℕ → FE2) : ℕ → FE2 × FE2
  | 0 => (0, m2B lam lam)
  | n + 1 => let r := psumB lam f n; (r.1 + m2B r.2 (f n), m2B r.2 lam)

def eqLFB : ℕ → List FE2 → List FE2 → FE2
  | 0, _, _ => 1
  | n + 1, z, y => m2B (1 + z.headD 0 + y.headD 0) (eqLFB n z.tail y.tail)

/-- Factored `glueFB2` terminal dot product (L0: `a = 8, t = 22`; L1: `a = 4, t = 17`). -/
def glueDot7 (a t : ℕ) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (pre : List FE2) (sA : Array FE2) : FE2 :=
  let e1 := m2B (eqLFB a zv pre) (mleFold7 (zv.drop a) sA)
  let e2 := m2B (eqLFB a (zv.drop (a + 7)) pre) (mleFold7 ((zv.drop (a + 7)).drop a) sA)
  let cols := (psumB lam (fun k =>
    let W := nwFH (kOfNat (pk k))
    m2B (colGoB a W pre) (novFold7 (W.drop a) sA)) t).1
  m2B lam e1 + m2B (m2B lam lam) e2 + m2B lam cols

/-! ### `pcDot7` (21 vars) and `pcDot7_20` (20 vars) -/

def pcDot7 (p lo hi : List FE2) (sA : Array FE2) : FE2 :=
  m2B (m2B (eqPtFB (p.take 8) lo) (eqPtFB (p.drop 15) hi)) (mleFold7 ((p.drop 8).take 7) sA)

def pcDot7Safe (p lo hi s : List FE2) (sA : Array FE2) : FE2 :=
  if p.length = 21 then pcDot7 p lo hi sA else dot7 (fun x => eqPtFB p x) lo hi s

def pcDot7_20 (p lo7 hi : List FE2) (sA : Array FE2) : FE2 :=
  m2B (m2B (eqPtFB (p.take 7) lo7) (eqPtFB (p.drop 14) hi)) (mleFold7 ((p.drop 7).take 7) sA)

/-! ### Frobenius & `eqKernelAFB` algebraic lemmas -/

/-! ### `frobDot7Fact`: `SP-NO-SEG0` `spBot + μ·spTop + μ²·W` 32-conjugate Horner dot product -/

def sigArr0 (lo0 : FE2) : Array FE2 :=
  Array.ofFn (n := 64) fun z =>
    fe2MulKB (1 + lo0) (sigma32FK 0 z.1) + fe2MulKB lo0 (sigma32FK 1 z.1)

def tau24Arr0 : Array FE2 :=
  Array.ofFn (n := 24) fun b => tau32FE2 ⟨b.1, by omega⟩

/-- Rank-1 factored `spTop` (`spFrobWtBF 0 sp2`, `h = 12`, `29/32` rows) conjugate dot product. -/
def spTopDot7Fact (ptLo7 : List FE2) (eqXHi eqSeg : Array FE2) (eqZP lAP : Array GatherFactor)
    (loK : List FE2) (hiTabKP : Array GatherFactor) (sKA : Array FE2) (sigKP : Array GatherFactor) : FE2 :=
  let eLo7 := eqPtFB ptLo7 loK.tail
  let sFold := Array.ofFn (n := 4) fun s2 =>
    sumRangeFE2 29 fun u => m2B (eqXHi.getD u 0) (sKA.getD (32 * s2.1 + u) 0)
  let esP := Array.ofFn (n := 24) fun idx =>
    prepareGatherFactor (m2B (eqSeg.getD (idx.1 / 4) 0) (sFold.getD (idx.1 % 4) 0))
  let zDot := dotGFArr eqZP sigKP 0 0 64
  let lDot := sumU (fun l =>
    let mVal := sumU (fun m =>
      let o := 25 * m + l
      multiplyGatherFactors (esP.getD (4 * m + o % 4) defaultGF) (hiTabKP.getD (o / 4) defaultGF)) 0 6
    multiplyGatherFactors (prepareGatherFactor mVal) (lAP.getD l defaultGF)) 0 25
  m2B eLo7 (m2B lDot zDot)

/-- Four blocks share a single vector of row weights. Prepare it once
    and reduce each block after accumulating its products. -/
private def jointFold (n : ℕ) (f : ℕ → FE2) (s : Array FE2) (extra : ℕ → FE2 → FE2) :
    Array FE2 :=
  let weights := prepareGather n f
  let data := prepareGather 128 fun i => s.getD i 0
  Array.ofFn (n := 4) fun i => extra (32*i.1) (dotGFArr weights data 0 (32*i.1) n)

private def spBotHi5 (ptLo7 : List FE2) (eqXHi eqSeg : Array FE2)
    (loK : List FE2) (hiTabK sKA encArr : Array FE2) : FE2 :=
  let eLo7 := eqPtFB ptLo7 loK.tail

  let sFold := jointFold 29 (fun u => eqXHi.getD u 0) sKA (fun _ x => x)
  m2B eLo7 (sumRangeFE2 25 fun l =>
    let mVal := sumRangeFE2 5 fun m =>
      let o := 25 * m + l
      m2B (eqSeg.getD (m + 1) 0) (m2B (hiTabK.getD (o / 4) 0) (sFold.getD (o % 4) 0))
    m2B mVal (encArr.getD l 0))

private def spBotYCont (m0 : FE2) (rLo7P : Array GatherFactor) (rHi5 : Array FE2)
    (eqLo7P : Array GatherFactor) (hiTabK sKA encArr : Array FE2) : FE2 :=
  let shLo127 := dotGFArr rLo7P eqLo7P 1 0 127
  let wrapLo := (multiplyGatherFactors (rLo7P.getD 0 defaultGF) (eqLo7P.getD 127 defaultGF)).fin
  let uVal := fun u => m2B (rHi5.getD u 0) shLo127 + m2B (rHi5.getD (u + 1) 0) wrapLo

  let u21 := m2B (rHi5.getD 21 0) (dotGFArr rLo7P eqLo7P 1 0 63)
  let u24 := m2B (rHi5.getD 24 0) (dotGFArr rLo7P eqLo7P 80 79 31)
  let yFold := jointFold 21 uVal sKA fun base acc =>
    acc +
    m2B u21 (sKA.getD (base + 21) 0) +
    m2B u24 (sKA.getD (base + 24) 0)
  m2B m0 (sumRangeFE2 25 fun l =>
    let o := 125 + l
    m2B (m2B (hiTabK.getD (o / 4) 0) (yFold.getD (o % 4) 0)) (encArr.getD l 0))


/-- For the 448-row window the input starts 28 lanes later modulo 32.
    Split once at the carry. The low sums are shared by all 14 blocks. -/
private def xChunkFactorB (r y : List FE2) (copyBit : ℕ) : FE2 :=
  if copyBit = 1 then
    m2B (eqAtFB r 3200) (eqAtFB y 507) + m2B (eqAtFB r 3201) (eqAtFB y 508)
  else if r.length = 12 ∧ y.length = 9 then
    let rLo := eqKernelAFB (r.take 5)
    let yLo := eqKernelAFB (y.take 5)
    let lo := sumRangeFE2 4 fun b => m2B (rLo.getD b 0) (yLo.getD (28 + b) 0)
    let carry := sumRangeFE2 28 fun b => m2B (rLo.getD (4 + b) 0) (yLo.getD b 0)
    let rHi := r.drop 5
    let yHi := eqKernelAFB (y.drop 5)
    sumRangeFE2 14 fun a => m2B (eqAtFB rHi (86 + a))
      (m2B lo (yHi.getD (1 + a) 0) + m2B carry (yHi.getD (2 + a) 0))
  else xChunkFactor r y copyBit

/-- Cache the two low-word sums and the fixed row weights across the four
    suffixes of the signature window. -/
private structure JointWindow where
  r : List FE2
  t : List FE2
  lo : FE2
  carry : FE2
  rows : Array FE2
  r0 : FE2
  r1 : FE2

private def jointWindow (r t : List FE2) : JointWindow :=
  let rLo := eqKernelAFB (r.take 5)
  let yLo := eqKernelAFB (t.take 5)
  let lo := sumRangeFE2 4 fun b => m2B (rLo.getD b 0) (yLo.getD (28 + b) 0)
  let carry := sumRangeFE2 28 fun b => m2B (rLo.getD (4 + b) 0) (yLo.getD b 0)
  let rows := Array.ofFn (n := 14) fun a => eqAtFB (r.drop 5) (86 + a.1)
  let r0 := eqAtFB r 3200
  let r1 := eqAtFB r 3201
  ⟨r, t, lo, carry, rows, r0, r1⟩

private def windowAt (cache : JointWindow) (j copyBit : ℕ) : FE2 :=
    let r := cache.r
    let t := cache.t
    let y := t ++ bitsF j 2
    if copyBit = 1 then
      if j < 3 ∧ t.length = 7 then 0
      else m2B cache.r0 (eqAtFB y 507) + m2B cache.r1 (eqAtFB y 508)
    else if r.length = 12 ∧ t.length = 7 then
      let yHi := eqKernelAFB (y.drop 5)
      sumRangeFE2 14 fun a => m2B (cache.rows.getD a 0)
        (m2B cache.lo (yHi.getD (1 + a) 0) + m2B cache.carry (yHi.getD (2 + a) 0))
    else xChunkFactor r y copyBit

private def spBotX10Go (factor : JointWindow) (lxP sKAP : Array GatherFactor) (jLo2 : ℕ) (acc : FE2) : FE2 :=
  if jLo2 < 4 then
    let sX1 := sumU (fun jHi4 =>
      multiplyGatherFactors (lxP.getD jHi4 defaultGF) (sKAP.getD (8 * jHi4 + 4 + jLo2) defaultGF)) 0 16
    let sX0 := sumU (fun jHi4 =>
      multiplyGatherFactors (lxP.getD jHi4 defaultGF) (sKAP.getD (8 * jHi4 + jLo2) defaultGF)) 0 16
    let term := m2B (windowAt factor jLo2 1) sX1 + m2B (windowAt factor jLo2 0) sX0
    spBotX10Go factor lxP sKAP (jLo2 + 1) (acc + term)
  else acc
termination_by 4 - jLo2


private def spBotX10 (r12 : List FE2) (m0 : FE2) (loK : List FE2) (hiTabK : Array FE2)
    (sKAP : Array GatherFactor) (encArr : Array FE2) : FE2 :=
  let h62 := hiTabK.getD 62 0
  let h62P := prepareField h62
  let lxP := prepareGather 16 fun u =>
    if u = 0 then m2Prepared h62P (encArr.getD 0 0) + m2B (encArr.getD 16 0) (hiTabK.getD 63 0)
    else m2Prepared h62P (encArr.getD u 0)
  m2B m0 (spBotX10Go (jointWindow r12 loK.tail) lxP sKAP 0 0)

private def mkEncArrGo (wt1P sigKP : @& Array GatherFactor) (l : ℕ) (acc : Array FE2) : Array FE2 :=
  if l < 25 then mkEncArrGo wt1P sigKP (l + 1) (acc.push (dotGFArr wt1P sigKP (64 * l) 0 64))
  else acc
termination_by 25 - l

/-- A shifted word uses 56 bits from this source and eight from its successor.
    Both contiguous products can accumulate unreduced before one reduction. -/
private def jointProj (wt sig : Array GatherFactor) (l : ℕ) (next : Bool) : FE2 :=
  if next then dotGFArr wt sig (64*l+56) 0 8 else dotGFArr wt sig (64*l) 8 56

/-- Addresses on pages 29 and 30 use 512 possible high words. Cache the high
    equality weight times the selected cube entry once for each of those words. -/
private def jointLookup (low high s : Array FE2) : ℕ → FE2 :=
  let v := fun q => m2B (high.getD (q / 128 % 64) 0) (s.getD (q % 128) 0)
  let tab := Array.ofFn (n := 512) fun i => v (7424+i.1)
  fun w => m2B (low.getD (w%128) 0)
    (if 7424 ≤ w/128 ∧ w/128 < 7936 then tab.getD (w/128-7424) 0 else v (w/128))

private def jointMix (a b c : FE2) (lookup : ℕ → FE2) (i : ℕ) : FE2 :=
  if i < 19758 then m2B a (lookup (29*2^15+i))
  else if i < 46782 then
    let j := 30*2^15+(i-19758)
    m2B b (lookup j) + m2B c (lookup (j+1))
  else m2B a (lookup (29*2^15+(i-27013)))

private def spBotStreamJoint (r12 : List FE2) (m0 : FE2) (wt1P sigKP : Array GatherFactor)
    (eqLo7K hiTabK sKA encArr : Array FE2) : FE2 :=
  let lookup := jointLookup eqLo7K hiTabK sKA
  let row := eqKernelAFB r12
  m2B m0 (sumRangeFE2 17 fun l =>
    let a := encArr.getD l 0
    let b := jointProj wt1P sigKP l false
    let c := jointProj wt1P sigKP l true
    sumRangeFE2 2752 fun x => m2B (row.getD x 0) (jointMix a b c lookup (17*x+l)))

/-- For x = 128*h + i, a source address has high part base + 17*h + q.
    The same 18 high-part dot products serve every lane and low row. -/
private def jointTable (r hi s : Array FE2) (base start n : ℕ) : Array FE2 :=
  Array.ofFn (n := 18) fun q => sumRangeFE2 n fun j =>
    let h := start + j
    let b := base + 17*h + q.1
    m2B (r.getD h 0) (m2B (hi.getD (b/128%64) 0) (s.getD (b%128) 0))

private def jointCell (low table : Array FE2) (t : ℕ) : FE2 :=
  m2B (low.getD (t%128) 0) (table.getD (t/128) 0)

private def jointPad (low hi s : Array FE2) (w : ℕ) : FE2 :=
  m2B (low.getD (w%128) 0) (m2B (hi.getD (w/128/128%64) 0) (s.getD (w/128%128) 0))

private structure JointTables where
  a10 : Array FE2
  a9 : Array FE2
  b12 : Array FE2
  b13 : Array FE2
  bLast : Array FE2

private def prepareJoint (r hi s : Array FE2) : JointTables :=
  ⟨jointTable r hi s 7424 0 10, jointTable r hi s 7424 0 9,
   jointTable r hi s 7525 10 12, jointTable r hi s 7525 9 13,
   jointTable r hi s 7525 9 12⟩

private def jointSlices (tab : JointTables) (r low hi s : Array FE2) (a b c : FE2) (u : ℕ) : FE2 :=
    let ta := if u < 174 then tab.a10 else tab.a9
    let tb := if u < 174 then tab.b12 else if u < 1086 then tab.b13 else tab.bLast
    let v := m2B a (jointCell low ta u) +
        (m2B b (jointCell low tb (82+u)) + m2B c (jointCell low tb (83+u)))
    if 1086 ≤ u ∧ u < 1088 then
      v + m2B (r.getD 21 0) (m2B a (jointPad low hi s (968955+u)))
    else v

private def spBotStreamJointFast (r12 : List FE2) (m0 : FE2) (wt1P sigKP : Array GatherFactor)
    (eqLo7K hiTabK sKA encArr : Array FE2) : FE2 :=
  let high := eqKernelAFB (r12.drop 7)
  let slices := jointSlices (prepareJoint high hiTabK sKA) high eqLo7K hiTabK sKA
  let row := eqKernelAFB (r12.take 7)
  m2B m0 (sumRangeFE2 17 fun l =>
    let a := encArr.getD l 0
    let b := jointProj wt1P sigKP l false
    let c := jointProj wt1P sigKP l true
    sumRangeFE2 128 fun i => m2B (row.getD i 0) (slices a b c (17*i+l)))

/-- A row of 18 consecutive addresses crosses at most one 128-word
    boundary. Precompute both possible high weights for each row and
    reduce each column only after summing all of its products. -/
private def jointColumns (r hi : Array FE2) (sp : Array GatherFactor)
    (base start n : ℕ) : Array FE2 :=
  let weights := prepareGather (2*n) fun k =>
    let h := start + k/2
    m2B (r.getD h 0) (hi.getD (((base + 17*h)/128 + k%2)%64) 0)
  Array.ofFn (n := 18) fun q =>
    sumU (fun j =>
      let b := base + 17*(start+j)
      let k := 2*j + (b%128 + q.1)/128
      multiplyGatherFactors (weights.getD k defaultGF) (sp.getD ((b+q.1)%128) defaultGF)) 0 n

/-- Share the common interior of the high-row sums. Only the two
    endpoints differ between adjacent intervals. -/
private def jointExtend (r hi s : Array FE2) (base h : ℕ) (prior : Array FE2) : Array FE2 :=
  let rh := r.getD h 0
  let start := base + 17*h
  Array.ofFn (n := 18) fun q =>
    let b := start + q.1
    prior.getD q.1 0 + m2B rh (m2B (hi.getD (b/128%64) 0) (s.getD (b%128) 0))

private def jointShared (r hi s : Array FE2) : JointTables :=
  let sp := prepareGather 128 fun i => s.getD i 0
  let a := jointColumns r hi sp 7424 0 9
  let b := jointColumns r hi sp 7525 10 11
  let b12 := jointExtend r hi s 7525 21 b
  ⟨jointExtend r hi s 7424 9 a, a, b12, jointExtend r hi s 7525 9 b12,
    jointExtend r hi s 7525 9 b⟩

private def streamCell (low enc : Array FE2) (i : ℕ) : FE2 :=
  let r := i / 3
  let t := i % 3
  sumRangeFE2 17 fun j =>
    if (r + j) / 8 = t then m2B (enc.getD j 0) (low.getD ((r + j) % 8) 0) else 0

private def streamDot (cells high : Array GatherFactor) (H : Array FE2) (base : ℕ) : FE2 :=
  let a := 3 * (base % 8)
  let b := base / 8
  let q := b / 16
  let r := b % 16
  if r + 3 ≤ 16 then
    m2B (H.getD q 0) (dotGFArr cells high a r 3)
  else
    let cut := 16 - r
    m2B (H.getD q 0) (dotGFArr cells high a r cut) +
      m2B (H.getD (q + 1) 0) (dotGFArr cells high (a + cut) 0 (3 - cut))

/-- Consecutive lanes in an eight-word block have consecutive low weights.
    Intersect the block with the 17 lanes before taking the dot product. -/
private def jointCells (low enc : Array FE2) : Array GatherFactor :=
  let a := prepareGather 17 fun j => enc.getD j 0
  let b := prepareGather 8 fun j => low.getD j 0
  prepareGather 24 fun i =>
    let r := i / 3
    let t := i % 3
    let start := 8*t - r
    let stop := min 17 (8*(t+1) - r)
    dotGFArr a b start ((r + start)%8) (stop-start)

/-- For every low row except 10 and 63, all 17 lanes share one pair of
    high-part tables. Each lane interval then touches at most three 8-word
    blocks. The two boundary rows still use the per-lane formula. -/
private def jointPacked (r12 lo : List FE2) (m0 : FE2) (wt sig : Array GatherFactor)
    (low high s a : Array FE2) : FE2 :=
  let r := eqKernelAFB (r12.drop 7)
  let tab := jointShared r high s
  let row := eqKernelAFB (r12.take 7)
  let b := Array.ofFn (n := 17) fun l => jointProj wt sig l.1 false
  let c := Array.ofFn (n := 17) fun l => jointProj wt sig l.1 true
  let e3 := eqKernelAFB (lo.take 3)
  let e4 := eqKernelAFB (lo.drop 3)
  let hg := prepareGather 16 fun i => e4.getD i 0
  let ag := jointCells e3 a
  let bg := jointCells e3 b
  let cg := jointCells e3 c
  m2B m0 (sumRangeFE2 128 fun i =>
    let v := if i = 10 ∨ i = 63 then
        sumRangeFE2 17 fun l => jointSlices tab r low high s (a.getD l 0) (b.getD l 0) (c.getD l 0) (17*i+l)
      else
        let ta := if i < 10 then tab.a10 else tab.a9
        let tb := if i < 10 then tab.b12 else if i < 63 then tab.b13 else tab.bLast
        streamDot ag hg ta (17*i) + (streamDot bg hg tb (82+17*i) + streamDot cg hg tb (83+17*i))
    m2B (row.getD i 0) v)

def spBotDot7U6 (r12 ptLo7 : List FE2) (m0 r12b0 r12b1 : FE2)
    (eqXHi eqSeg rLo7 rHi4 rHi5 : Array FE2) (rLo7P wt1P : Array GatherFactor)
    (loK hiK : List FE2) (eqLo7K hiTabK sKA : Array FE2) (sigKP : Array GatherFactor) : FE2 :=
  let encArr := mkEncArrGo wt1P sigKP 0 (Array.mkEmpty 25)
  let eqLo7P := prepareGather 128 fun a => eqLo7K.getD a 0
  let sKAP := prepareGather 128 fun i => sKA.getD i 0
  spBotHi5 ptLo7 eqXHi eqSeg loK hiTabK sKA encArr +
  spBotYCont m0 rLo7P rHi5 eqLo7P hiTabK sKA encArr +

  jointPacked r12 loK.tail m0 wt1P sigKP eqLo7K hiTabK sKA encArr +
  spBotX10 r12 m0 loK hiTabK sKAP encArr

/-- Horner-accumulated 32-conjugate `frobDot7GoFact`: squares `loK, hiK, eqLo7K, hiTabK, sKA, sigK, tauK, fK, gK, acc`
once per conjugate and applies a single `frobFE2 97` at the end. -/
def frobDot7GoFact (r12 pt1Lo7 pt2Lo7 wPt : List FE2) (m0 r12b0 r12b1 μ μSq : FE2)
    (eqXHi1 eqSeg1 rLo7 rHi4 rHi5 : Array FE2) (rLo7P wt1P : Array GatherFactor)
    (eqXHi2 eqSeg2 : Array FE2) (eqZ2P lA2P : Array GatherFactor) (wWtArr : Array FE2) :
    ℕ → ℕ → List FE2 → List FE2 → Array FE2 → Array FE2 → Array FE2 → Array FE2 → Array FE2 → Array FE2 → Array FE2 → FE2 → FE2
  | 0, _, _, _, _, _, _, _, _, _, _, acc => acc
  | fuel + 1, k, loK, hiK, eqLo7K, hiTabK, sKA, sigK, tauK, fK, gK, acc =>
    let hiTabKP := prepareGather 64 fun q => hiTabK.getD q 0
    let sigKP := prepareGather 64 fun z => sigK.getD z 0
    let spBotK := spBotDot7U6 r12 pt1Lo7 m0 r12b0 r12b1 eqXHi1 eqSeg1 rLo7 rHi4 rHi5 rLo7P wt1P loK hiK eqLo7K hiTabK sKA sigKP
    let spTopK := spTopDot7Fact pt2Lo7 eqXHi2 eqSeg2 eqZ2P lA2P loK hiTabKP sKA sigKP
    let wAlphaK := sumRangeFE2 24 fun b => m2B (tauK.getD b 0) (wWtArr.getD b 0)
    let wK := m2B wAlphaK (pcDot7 wPt loK hiK sKA)
    let combK := spBotK + m2B μ spTopK + m2B μSq wK
    let ck := m2B (fK.getD (k / 8) 0) (gK.getD (k % 8) 0)
    let acc' := FE2.sq acc + m2B ck combK
    if fuel = 0 then acc'
    else
      frobDot7GoFact r12 pt1Lo7 pt2Lo7 wPt m0 r12b0 r12b1 μ μSq eqXHi1 eqSeg1 rLo7 rHi4 rHi5 rLo7P wt1P
        eqXHi2 eqSeg2 eqZ2P lA2P wWtArr fuel (k + 1)
        (loK.map FE2.sq) (hiK.map FE2.sq) (eqLo7K.map FE2.sq) (hiTabK.map FE2.sq) (sKA.map FE2.sq)
        (sigK.map FE2.sq) (tauK.map FE2.sq) (fK.map FE2.sq) (gK.map FE2.sq) acc'

def frobDot7Fact (spF : VBMulti.SpPairBF) (o : OutBF) (μ : FE2) (f g lo hi s : List FE2) (sA : Array FE2) : FE2 :=
  if spF.sp1.point.length = 15 ∧ spF.sp2.point.length = 15 then
    let r12 := spF.sp1.point.take 12
    let rLo7 := eqKernelAFB (r12.take 7)
    let rLo7P := prepareGather 128 fun a => rLo7.getD a 0
    let wPt := List.ofFn (fun i : Fin 14 => o.ry.getD i.1 0) ++ bitsF 127 7
    let wWtArr := Array.ofFn (n := 24) fun b => PhB.wPlaneWt o.ry o.c0 o.c1 b.1
    frobFE2 97 (frobDot7GoFact r12 (spF.sp1.point.take 7) (spF.sp2.point.take 7) wPt
      (eqAtFB (spF.sp1.point.drop 12) 0) (eqAtFB (r12.drop 11) 0) (eqAtFB (r12.drop 11) 1) μ (m2B μ μ)
      (eqKernelAFB (r12.drop 7)) (eqKernelAFB (spF.sp1.point.drop 12))
      rLo7 (eqKernelAFB ((r12.take 11).drop 7)) (eqKernelAFB (r12.drop 7))
      rLo7P (prepareGather 1600 fun i => spF.sp1.weights.getD i 0)
      (eqKernelAFB ((spF.sp2.point.take 12).drop 7)) (eqKernelAFB (spF.sp2.point.drop 12))
      (prepareGather 64 fun z => spF.eqZ2.getD z 0) (prepareGather 25 fun l => spF.lA2.getD l 0)
      wWtArr 32 0 lo hi (eqKernelAFB lo.tail) (eqKernelAFB hi) sA
      (sigArr0 (lo.headD 0)) tau24Arr0 f.toArray g.toArray 0)
  else
    dot7 (frobCombineF (frobBundleOfF (spF.sp1, spF.sp2) o μ []) f g).f lo hi s

/-! ### `regTotalDot7_20`: `O(1)` per-piece evaluation of `tiPure4` + `tiLeaf4Copy1` on `20` `K`-vars -/

def regPieceListB (Ti : TInst6) (s : YSrc) (t : ℕ) : List (YSrc × YReg × ℕ) :=
  Ti.lay.yregs.flatMap fun reg =>
    if (reg.src == s) = true then
      (regSplitB Ti s t reg).filterMap fun p =>
        ((PhB.pW Ti s p.base).bind NodeB.jointV).map fun wb => (s, p, wb)
    else []

def regAllPiecesB (Ti : TInst6) (t : ℕ) : List (YSrc × YReg × ℕ) :=
  regPieceListB Ti .com t ++ regPieceListB Ti .sflat t ++
  regPieceListB Ti .sigma t ++ regPieceListB Ti .ks t

/-- Precomputed static piece lists for Copy 0 (`tiPure4`) and Copy 1 (`tiLeaf4Copy1`). -/
def pure4AllPiecesB0 : List (YSrc × YReg × ℕ) := regAllPiecesB tiPure4 0
def leaf4AllPiecesB1 : List (YSrc × YReg × ℕ) := regAllPiecesB tiLeaf4Copy1 1

def foldLadderGo : List FE2 → ℕ → Array FE2 → List (Array FE2)
  | [], _, a => [a]
  | y :: ys, half, a => a :: foldLadderGo ys (half / 2) (foldHalve y half a)

def eqPreGo : List FE2 → List FE2 → FE2 → List FE2
  | a :: as, b :: bs, acc => acc :: eqPreGo as bs (m2B acc (1 + a + b))
  | _, _, acc => [acc]

/-- Cache the low suffixes used by short aligned pieces and split the
    remaining coordinates into chunks of at most seven bits. -/
private structure RegionCache where
  low : Array (Array FE2)
  mid : Array FE2
  high : Array FE2

private def regionCache (p : List FE2) : RegionCache :=
  ⟨Array.ofFn (n := 8) fun l => eqKernelAFB ((p.take 7).drop l.1),
   eqKernelAFB ((p.drop 7).take 7), eqKernelAFB ((p.drop 14).take 7)⟩

private def regionRead (p : List FE2) (c : RegionCache) (l w : ℕ) : FE2 :=
  if l ≤ 7 ∧ 7 ≤ p.length ∧ p.length ≤ 21 then
    let width := 2 ^ (7 - l)
    let low := (c.low.getD l #[]).getD (w % width) 0
    if p.length = 7 then low
    else
      let v := w / width
      m2B low (m2B (c.mid.getD (v % 2 ^ (min 7 (p.length - 7))) 0)
                   (c.high.getD ((v / 128) % 2 ^ (p.length - 14)) 0))
  else eqAtFB (p.drop l) w

private def pieceCached (yr yl : ℕ → ℕ → FE2) (Ti : TInst6) (ry lo7 hi : List FE2) (hiTab eqPre : Array FE2) (lad : Array (Array FE2))
    (s : List FE2) (sA : Array FE2) (e : YSrc × YReg × ℕ) : FE2 :=
  let src := e.1; let p := e.2.1; let wb := e.2.2; let l := p.log
  if l ≤ ry.length ∧ l ≤ 20 ∧ p.base % 2 ^ l = 0 ∧ wb % 2 ^ l = 0 then
    if l ≤ 7 then
      let q := wb / 16384
      let eHi := if q < 64 then hiTab.getD q 0 else eqAtFB hi q
      m2B (m2B (yr l (p.base / 2 ^ l))
               (m2B (eqPre.getD l 0) (yl l (wb / 2 ^ l))))
          (m2B eHi (sA.getD ((wb / 128) % 128) 0))
    else if l ≤ 14 then
      let q := wb / 16384
      let eHi := if q < 64 then hiTab.getD q 0 else eqAtFB hi q
      let fl := lad.getD (l - 7) #[]
      m2B (m2B (yr l (p.base / 2 ^ l)) (eqPre.getD 7 0))
          (m2B eHi (fl.getD ((wb / 2 ^ l) % 2 ^ (14 - l)) 0))
    else
      m2B (yr l (p.base / 2 ^ l))
        (pcDot7_20 (ry.take l ++ bitsF (wb / 2 ^ l) (20 - l)) lo7 hi sA)
  else
    dot7_20 (fun X => regTermF ry X (wB Ti src) p) lo7 hi s

def pieceDot7_20 (Ti : TInst6) (ry lo7 hi : List FE2) :=
  pieceCached (fun l w => eqAtFB (ry.drop l) w) (fun l w => eqAtFB (lo7.drop l) w) Ti ry lo7 hi

def regTotalDot7_20 (ry : List FE2) (c0 c1 : FE2) (lo7 hi : List FE2) (hiTab : Array FE2) (s : List FE2) (sA : Array FE2) : FE2 :=
  let eqPre := (eqPreGo ry lo7 1).toArray
  let lad := (foldLadderGo ((ry.drop 7).take 7) 64 sA).toArray
  let yr := regionRead ry (regionCache ry)
  let yl := regionRead lo7 (regionCache lo7)
  let s0 := pure4AllPiecesB0.foldl (fun acc e => acc + pieceCached yr yl tiPure4 ry lo7 hi hiTab eqPre lad s sA e) 0
  let s1 := leaf4AllPiecesB1.foldl (fun acc e => acc + pieceCached yr yl tiLeaf4Copy1 ry lo7 hi hiTab eqPre lad s sA e) 0
  m2B c0 s0 + m2B c1 s1

/-! ### Fast `fWhirPBD`, `fRestBD`, `fProgBD`, `FBcBD` -/

def fWhirPBD (clDot7 : List FE2 → List FE2 → List FE2 → Array FE2 → FE2) (v : FE2) : VF Bool :=
  VF.bind (fRoundsT (Params17BS.foldT.getD 0 0) 6) fun rs0 =>
  VF.bind (fTail2 6 24 32 0 (2 ^ 64) 14 (Params17BS.queryT.getD 0 0) 4 22 (Params17BS.lamT.getD 0 0)
    (posListF 25 5 22) (valsMidFB32 true 15 6 25 5 22 rs0)) fun o0 =>
  let α0 := alphasF 6 rs0
  let lam0 := o0.lam
  let σ1 := gluedCF2 (foldsCF 6 rs0 v) o0.y o0.y' lam0 o0.cSum
  VF.bind (fRoundsT (Params17BS.foldT.getD 1 0) 4) fun rs1 =>
  VF.bind (fTail2 4 24 32 1 (2 ^ 64) 10 (Params17BS.queryT.getD 1 0) 3 17 (Params17BS.lamT.getD 1 0)
    (posListF 24 5 17) (valsMidFB32 false 11 4 24 5 17 rs1)) fun o1 =>
  let α1 := alphasF 4 rs1
  let lam1 := o1.lam
  let σ2 := gluedCF2 (foldsCF 4 rs1 σ1) o1.y o1.y' lam1 o1.cSum
  VF.bind (fRoundsT (Params17BS.foldT.getD 2 0) 4) fun rs2 =>
  VF.bind (fE2Reads 132) fun s =>
  VF.bind fSep fun _ =>
  VF.bind (fGrpT (Params17BS.queryT.getD 2 0) 2) fun qv2 =>
  VF.bind (fQuery 2 (posListF 24 5 13 qv2)) fun r2 => fun π tr =>
    if finRowsOKBW 4 24 5 13 7 π rs2 s qv2 r2 then
      let α2 := alphasF 4 rs2
      let lo := α1 ++ α2
      let sA := s.toArray
      let g1 := glueDot7 4 17 o1.zv lam1 (posNF 24 5 o1.qv) α2 sA
      let g0 := glueDot7 8 22 o0.zv lam0 (posNF 25 5 o0.qv) lo sA
      let base := clDot7 lo α0 s sA
      some (decide (base + g0 + g1 = foldsCF 4 rs2 σ2), tr)
    else none

def fCommitBD : VF ((List FE2 × FE2) × (List FE2 × FE2)) :=
  VF.bind (fCommit ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd) fun _ =>
  VF.bind (fGrp (P17B.lvl 0).gOod (2 * P17B.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.bind fReadF fun y' => VF.pure ((z.take P17B.M, y), (z.drop P17B.M, y'))

def fRestBD (i : ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (ev0G ev1G : FE2 → List FE2 → FE2)
    (c0 c1 : List FE2 × FE2) : VF Bool :=
  VF.bind (VBMulti.fSpCaller6MultiBF 12) fun spF =>
  VF.bind (fTypedProgBBD i.Ti0 i.Ti1 ev0 ev1 ev0G ev1G i.pwA i.pwB (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2)) fun o =>
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.guard (decide (1 + 3 ≤ P17B.J₀)) <|
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ + 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 13) fun as =>
  VF.guard (powHeadT Params17BS.batchT as) <|
  let ro := ringOutB1F as
  let t0 := spF.sp1.value + m2B μ spF.sp2.value + m2B (m2B μ μ) o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
  let vFrob := ∑ p : Fin 4, ∑ q : Fin 8, ro.1.1.getD p.1 0 * ro.1.2.getD q.1 0 *
    (if 8 * p.1 + q.1 = 0 then t0 else ts.getD (8 * p.1 + q.1 - 1) 0)
  let clV := dotF (powersF ro.2 4)
    [c0.2, c1.2, vFrob, invOnePlusGFE2 * sumF o.rv]
  let clDot7 : List FE2 → List FE2 → List FE2 → Array FE2 → FE2 := fun lo hi s sA =>
    let lo7 := lo.tail
    let tf := 1 + betaFE2 + lo.headD 0
    let hiTab := eqKernelAFB hi
    let d0 := pcDot7Safe c0.1 lo hi s sA
    let d1 := pcDot7Safe c1.1 lo hi s sA
    let dFrob := frobDot7Fact spF o μ ro.1.1 ro.1.2 lo hi s sA
    let dReg := m2B tf (regTotalDot7_20 o.ry o.c0 o.c1 lo7 hi hiTab s sA)
    dotF (powersF ro.2 4) [d0, d1, dFrob, dReg]
  fWhirPBD clDot7 clV

def fProgBD (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (ev0G ev1G : FE2 → List FE2 → FE2)
    (x : Hdr) : VF Bool :=
  VF.bind fCommitBD fun c => fRestBD (iB x) ev0 ev1 ev0G ev1G c.1 c.2

/-- Fast Step-16 `1-SP` verifier with factored terminal inner product (`DirectDot7`, `T0-3L-S6D4-Mid`)
and single-pass `phiFastPure4G` / `phiFastLeaf4G`. -/
def FBcBD (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (ev0G ev1G : FE2 → List FE2 → FE2)
    (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBD iB ev0 ev1 ev0G ev1G (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- Paired + precomputed-layout `fRestBD`: uses `fTypedProgBBDHdr` with `pbPure4`/`pbLeaf4`/`onesPure4`/`onesLeaf4`/
`ksConstPiecesPure4`/`ksConstPiecesLeaf4`, sparse `pubDotHdr0`/`pubDotHdr1`, and paired `(Pure4, Leaf4)` evaluators. -/
def fRestBDPair (x : Hdr) (evPair : List FE2 → FE2 × FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (c0 c1 : List FE2 × FE2) : VF Bool :=
  VF.bind (VBMulti.fSpCaller6MultiBF 12) fun spF =>
  VF.bind (fTypedProgBBDHdr pbPure4 pbLeaf4 onesPure4 onesLeaf4 ksConstPiecesPure4 ksConstPiecesLeaf4
    evPair evPairG x) fun o =>
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.guard (decide (1 + 3 ≤ P17B.J₀)) <|
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ + 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 13) fun as =>
  VF.guard (powHeadT Params17BS.batchT as) <|
  let ro := ringOutB1F as
  let t0 := spF.sp1.value + m2B μ spF.sp2.value + m2B (m2B μ μ) o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
  let vFrob := ∑ p : Fin 4, ∑ q : Fin 8, ro.1.1.getD p.1 0 * ro.1.2.getD q.1 0 *
    (if 8 * p.1 + q.1 = 0 then t0 else ts.getD (8 * p.1 + q.1 - 1) 0)
  let clV := dotF (powersF ro.2 4)
    [c0.2, c1.2, vFrob, invOnePlusGFE2 * sumF o.rv]
  let clDot7 : List FE2 → List FE2 → List FE2 → Array FE2 → FE2 := fun lo hi s sA =>
    let lo7 := lo.tail
    let tf := 1 + betaFE2 + lo.headD 0
    let hiTab := eqKernelAFB hi
    let d0 := pcDot7Safe c0.1 lo hi s sA
    let d1 := pcDot7Safe c1.1 lo hi s sA
    let dFrob := frobDot7Fact spF o μ ro.1.1 ro.1.2 lo hi s sA
    let dReg := m2B tf (regTotalDot7_20 o.ry o.c0 o.c1 lo7 hi hiTab s sA)
    dotF (powersF ro.2 4) [d0, d1, dFrob, dReg]
  fWhirPBD clDot7 clV

def fProgBDPair (evPair : List FE2 → FE2 × FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (x : Hdr) : VF Bool :=
  VF.bind fCommitBD fun c => fRestBDPair x evPair evPairG c.1 c.2

/-- Fast Step-16 `1-SP` verifier with precomputed layout constants (`virtBFSBHdr`), sparse `pubDotHdr0`/`pubDotHdr1`,
and paired `Pure4 + Leaf4` evaluators (`phiFastInner4Pair`, `phiFastInner4PairG`). -/
def FBcBDPair (evPair : List FE2 → FE2 × FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBDPair evPair evPairG (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

end DirectDot7

end Lvm6.Subfield32.Fast

