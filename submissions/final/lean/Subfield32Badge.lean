import FastCoordinate
import CompactBVerify
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)

@[inline] def kOfNat (n : ℕ) : FK := ⟨(Lvm6.Subfield32.FastCoordinate.fast n).toUInt64⟩

@[inline] def eF (n : ℕ) : FK := kOfNat (2 ^ n)

def rootsUpTo : ℕ → List FK
  | 0 => []
  | n + 1 => rootsUpTo n ++ [(vanL (rootsUpTo n) (eF n)).getD n 0]

def rootsN : List FK := rootsUpTo 20

def invRootsN : List FK := rootsN.map (·⁻¹)

def nwFH (a : FK) : List FK := List.zipWith (· * ·) (vanL rootsN a) invRootsN

def valAtFB (κ ℓ : ℕ) (rs : List RndF) (hi : List FE2) (p : ℕ) (lane : ℕ → FE2) : FE2 :=
  let a := kOfNat p
  foldRowFB (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwFH a)

def valsMidFB (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtFB κ ℓ rs hi (posNF h c qv k) (laneF z π r r.os[(k : ℕ)]?)

def glueFB (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (psum lam (fun k => colGoB (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

def fMidBW (gOd wd' i ko ℓ h h' kq t c gQ : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds 10 ℓ) fun rs =>
  VF.bind (Lvm6.V.fTailQry ℓ h' wd' i gOd ko gQ kq (posListF h c t) (valsMidFB z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueFB ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF (foldsCF ℓ rs σ) o.y (o.qv.getD (kq + 1) 0) t o.c)

def finRowsOKBW (ℓ h c t τ : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowFB (FE2.ofK (kOfNat (posNF h c qv k))) ℓ rs (laneF false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalB τ ℓ s (nwFH (kOfNat (posNF h c qv k))))

def fFinBBW (gF gQ i ℓ h c t kq τ : ℕ) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds gF ℓ) fun rs => VF.bind (fE2Reads (2 ^ τ + ℓ)) fun s =>
  VF.bind fSep fun _ => VF.bind (Lvm6.V.fQueryGroup gQ kq) fun qv =>
  VF.bind (fQuery i (posListF h c t qv)) fun r => fun π tr =>
    if finRowsOKBW ℓ h c t τ π rs s qv r then
      fSumP 2 (fun y => φ (alphasF ℓ rs ++ y)) (fun y => mleFoldB y τ s) τ [] (foldsCF ℓ rs σ) π tr
    else none

def fWhirPBB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidBW 19 32 0 16 6 23 22 6 35 5 24 true
    (fMidBW 21 64 1 12 4 22 21 4 24 5 22 false (fFinBBW 11 20 2 5 21 6 17 2 8))
    (fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) v

namespace WirePack
def yF : FE2 := ⟨0,1⟩
def conjF (x : FE2) : FE2 := ⟨x.re + FK.x*x.im, x.im⟩

def uF (f : List FE2 → FE2) (x : List FE2) : FE2 :=
  (yF-conjF yF)⁻¹ * (f (0::x) - conjF yF * f (1::x))
def vF (f : List FE2 → FE2) (x : List FE2) : FE2 := f (1::x) - uF f x
def weightF (f : List FE2 → FE2) (ρ : FE2) (x : List FE2) : FE2 :=
  uF f x + ρ*conjF (vF f (x.map conjF))

/-- Each branch is affine in the lane selector.  Evaluating at this normalized
    point contracts both endpoint evaluations into one call to the claim. -/
def uScale : FE2 := (yF-conjF yF)⁻¹ * (1-conjF yF)
def uPoint : FE2 := (-conjF yF) * (1-conjF yF)⁻¹
def vScale : FE2 := (yF-conjF yF)⁻¹ * (yF-1)
def vPoint : FE2 := yF * (yF-1)⁻¹

def affineWeightF (f : List FE2 → FE2) (ρ : FE2) (x : List FE2) : FE2 :=
  uScale * f (uPoint::x) + ρ * conjF (vScale * f (vPoint::x.map conjF))

def markerF : RndF := ⟨0,0,0,0,yF,0⟩

end WirePack

def packedRest := fMidBW 21 64 1 12 4 22 21 4 24 5 22 false (fFinBBW 11 20 2 5 21 6 17 2 8)

def packedShort (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds 10 5) fun rs =>
  VF.bind (fTailQry 6 22 32 0 19 16 24 6 (posListF 23 5 35) (valsMidFB true 17 6 23 5 35 (WirePack.markerF::rs))) fun o =>
  packedRest (glueFB 16 35 (fun y => φ (alphasF 5 rs ++ y)) o.zv (o.qv.getD 7 0) (posNF 23 5 o.qv))
    (gluedCF (foldsCF 5 rs σ) o.y (o.qv.getD 7 0) 35 o.c)

def packedProgram (f : List FE2 → FE2) (c : FE2) : VF Bool :=
  VF.bind (fRound 10) fun r ↦ packedShort (WirePack.affineWeightF (fun y ↦ f ((padFB y).drop 6 ++ (padFB y).take 6)) r.α)
    (c - WirePack.conjF r.u₀ + r.α*r.u₀)


def fRestBB (i : ProgB.InstB) (ev : List FE2 → FE2) (tyF : OutBF → List FClaim) (pwBS : FE2 → PwFn)
    (pB : List FE2) (c0 : FClaim) : VF Bool :=
  VF.bind fSpongeBodyBB fun s =>
  VF.bind (fTypedProgBBS i.Ti ev i.pwA pwBS i.tabs (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2) pB) fun o =>
  VF.guard (decide (2 + (c0 :: (s.2 ++ tyF o)).length ≤ P17B.J₀))
    (VF.bind (fRingPhaseBB P17B s.1 o.ptr (c0 :: (s.2 ++ tyF o))) fun cl => packedProgram cl.f cl.v)

def fProgBB (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (x : Hdr) : VF Bool :=
  VF.bind (fE2Reads phiVarsE) fun pB => VF.bind fCommitBB fun c0 => fRestBB (iB x) ev (tyF x) (pwS x pB) pB c0

def FBcB (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBB iB ev tyF pwS (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

end Lvm6.Subfield32.Fast
namespace Lvm6.Subfield32.Compact
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB

def payloadBytes : Nat := Lvm6.CompactB.payloadBytes
def pzBC : Nat := shortFrontBytes + payloadBytes

namespace Last
open Lvm6.CompactB.L2Recover

def nw9 (a : UInt64) : Array UInt64 × Array UInt64 :=
  let v0 := a
  let v1 := fkSq v0 ^^^ fkMul 0x0000000000000001 v0
  let v2 := fkSq v1 ^^^ fkMul 0x5d57376e5f9a7d08 v1
  let v3 := fkSq v2 ^^^ fkMul 0x5de204c693f45760 v2
  let v4 := fkSq v3 ^^^ fkMul 0xee05d455856c58a6 v3
  let v5 := fkSq v4 ^^^ fkMul 0x42ce19e1636efc4a v4
  let v6 := fkSq v5 ^^^ fkMul 0x11b3831d0c9aed88 v5
  let v7 := fkSq v6 ^^^ fkMul 0xaf271db45482960b v6
  let v8 := fkSq v7 ^^^ fkMul 0x55fcb900a94fe5a9 v7
  let w0 := v0
  let w1 := fkMul v1 0x07580a2c50a25052
  let w2 := fkMul v2 0x5eac2bf32a6ea8e0
  let w3 := fkMul v3 0xa9d44ed1d10b7866
  let w4 := fkMul v4 0xf7aefc57c539606c
  let w5 := fkMul v5 0xad765a18545d7390
  let w6 := fkMul v6 0xf437d2cbb76142e1
  let w7 := fkMul v7 0xaf48f66b9bfcc71a
  let w8 := fkMul v8 0xb3180035ec2fd383
  (#[w0, w1, w2, w3, w4, w5, w6, w7, w8],
   #[L2Recover.rev64 w0, L2Recover.rev64 w1, L2Recover.rev64 w2, L2Recover.rev64 w3, L2Recover.rev64 w4, L2Recover.rev64 w5, L2Recover.rev64 w6, L2Recover.rev64 w7, L2Recover.rev64 w8])

def recoverTail (ctx : Ctx) (p : Nat) (raw : ByteArray) : ByteArray :=
  let x := (Lvm6.Subfield32.FastCoordinate.fast p).toUInt64
  let rx := L2Recover.rev64 x
  let (w, rw) := nw9 x
  let evalRe := evalPFinalCoord8 w rw ctx.coeffsRe
  let evalIm := evalPFinalCoord8 w rw ctx.coeffsIm
  let c0r := ctx.r0.ar ^^^ fkMulK ctx.r0.br x rx; let c0i := ctx.r0.ai ^^^ fkMulK ctx.r0.bi x rx
  let c1r := ctx.r1.ar ^^^ fkMulK ctx.r1.br x rx; let c1i := ctx.r1.ai ^^^ fkMulK ctx.r1.bi x rx
  let c2r := ctx.r2.ar ^^^ fkMulK ctx.r2.br x rx; let c2i := ctx.r2.ai ^^^ fkMulK ctx.r2.bi x rx
  let c3r := ctx.r3.ar ^^^ fkMulK ctx.r3.br x rx; let c3i := ctx.r3.ai ^^^ fkMulK ctx.r3.bi x rx
  let c4r := ctx.r4.ar ^^^ fkMulK ctx.r4.br x rx; let c4i := ctx.r4.ai ^^^ fkMulK ctx.r4.bi x rx
  let pair (u : Nat) : UInt64 × UInt64 :=
    let off := 32 * u
    let (pr, pi) := e2Mul c0r c0i (le64At raw off) (le64At raw (off + 8))
    if u == 15 then (pr, pi)
    else (le64At raw (off + 16) ^^^ pr, le64At raw (off + 24) ^^^ pi)
  let q (u : Nat) : UInt64 × UInt64 :=
    let (lr, li) := pair (2 * u)
    let (hr, hi) := pair (2 * u + 1)
    let (pr, pi) := e2Mul c1r c1i lr li
    (hr ^^^ pr, hi ^^^ pi)
  let o (u : Nat) : UInt64 × UInt64 :=
    let (lr, li) := q (2 * u)
    let (hr, hi) := q (2 * u + 1)
    let (pr, pi) := e2Mul c2r c2i lr li
    (hr ^^^ pr, hi ^^^ pi)
  let s (u : Nat) : UInt64 × UInt64 :=
    let (lr, li) := o (2 * u)
    let (hr, hi) := o (2 * u + 1)
    let (pr, pi) := e2Mul c3r c3i lr li
    (hr ^^^ pr, hi ^^^ pi)
  let (lr, li) := s 0
  let (hr, hi) := s 1
  let (pr, pi) := e2Mul c4r c4i lr li
  u128Bytes (evalRe ^^^ hr ^^^ pr) (evalIm ^^^ hi ^^^ pi)

end Last

def restoreBinaryRows (raw : ByteArray) : ByteArray :=
  let word (j : Nat) := (List.range 4).foldl (fun v i => v + (raw.get! (j+i)).toNat * 256^i) 0
  raw.extract 0 8 ++ putLE64 (Lvm6.Subfield32.FastCoordinate.fast (word 8)) ++
    putLE64 (Lvm6.Subfield32.FastCoordinate.fast (word 12)) ++ putLE64 (Lvm6.Subfield32.FastCoordinate.fast (word 16)) ++ raw.extract 20 raw.size

def rowRecoveryOf (front _payload : ByteArray) (acc : List NV) (i : Nat) : RowRecovery :=
  if i = 0 then ⟨12, fun _ raw => restoreBinaryRows raw⟩
  else if i = 2 then
    let ctx := L2Recover.buildCtx front acc
    ⟨16, fun p raw => raw ++ Last.recoverTail ctx p raw⟩
  else ⟨0, fun _ raw => raw⟩

def primsC (front : ByteArray) (levs : List Lev) : Prims StepC where
  skip := fun s k => k s
  seq := fun a b s k => a s fun s' => b s' k
  rd := fun w s k =>
    let old := s.cursor
    match readField front old.off w with
    | none => .ret none
    | some bytes =>
      let cursor := { old with
        off := old.off + w
        nr := old.nr + 1
        buf := old.buf ++ bytes
        acc := .rd old.off w :: old.acc }
      k { s with cursor := cursor }
  draw := fun chk upd s k =>
    let old := s.cursor
    if 32 + old.buf.size ≤ queryCap then
      .query (Lvm.digestBytes old.st ++ old.buf) fun a =>
        let N := Lvm.answerBits a
        if chk N then
          let cursor := { old with
            st := a
            buf := ByteArray.empty
            ps := upd old.ps N
            acc := .draw a :: old.acc }
          k { s with cursor := cursor }
        else .ret none
    else .ret none
  cap := fun ht w s k =>
    let old := s.cursor
    let size := 32 * 2 ^ capOfL levs ht w
    match readField front old.off size with
    | none => .ret none
    | some bytes =>
      let cursor := { old with
        off := old.off + size
        buf := old.buf ++ bytes
        caps := old.caps ++ [(old.off, ht, w)]
        acc := .cap ht w :: old.acc }
      k { s with cursor := cursor }
  reset := fun s k => k { s with cursor := { s.cursor with ps := [] } }
  opn := fun i s k =>
    let old := s.cursor
    match old.caps[i]?, frames[i]? with
    | some (co, ht, wd), some f =>
      let lv := capOfL levs ht wd
      let oc := occL levs ht wd
      let lb := 8 * min oc wd
      let path := ht - lv
      let record := lb + 32 * path
      if s.openings.size ≠ i ∨ old.off ≠ f.1 ∨ old.ps.length > 64 ∨ path > 24 then .ret none
      else
        let tail := rowRecoveryOf front s.read.input old.acc i
        (openCompressed path lb 0 tail.bytes tail.fill old.ps s.read).bind fun result =>
          match result with
          | none => .ret none
          | some (opened, next) =>
            if opened.all (fun o => decide (o.row.size = lb ∧ o.position < 2 ^ ht) &&
                capHitFront front co ht lv o.position o.current) then
              let output := encodeOpeningsFast f.2 opened
              if output.size ≠ f.2 ∨ output.size ≠ old.ps.length * record then .ret none
              else
                let os := (List.range old.ps.length).map fun idx => old.off + idx * record
                let updated := { old with
                  off := old.off + output.size
                  acc := .rows i old.ps wd oc lb os :: old.acc }
                k { cursor := updated, read := next, openings := s.openings.push output }
            else .ret none
    | _, _ => .ret none

def verifyCompactWith (sh : VShape) (F : ByteArray → List NV → Bool)
    (vk c : Digest) (front payload : Proof) : OProg (Option Decoded) :=
  if front.size = frontBytes ∧ V.hdrLen sh ≤ frontBytes then
    let header := front.extract 0 (V.hdrLen sh)
    if hdrOkWithM Cert.magicB leafStmtF nodeStmtF sh.nStar vk c header &&
        decide (32 + V.hdrLen sh ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (Lvm.digestBytes a₀ ++ header) fun st =>
          let cursor : NS := ⟨V.hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩
          let initial : Driver := ⟨cursor, ⟨payload, 0⟩, #[]⟩
          (primsC front sh.levs).walk sh.levs sh.sched initial (finishC front F)
    else .ret none
  else .ret none

def VSBcompactRaw : Lvm.T.SProg := fun vk c π =>
  if flagB = true then
    if π.size ∈ Lvm6.CompactB.sizesBC then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract shortFrontBytes π.size
        (verifyCompactWith (toVB P17B) (Lvm6.Subfield32.Fast.FBcB iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep) vk c front payload).bind
          fun res => .ret res.isSome
    else .ret false
  else .ret false

def VSBcompact : Lvm.T.SProg := VSBcompactRaw

end Lvm6.Subfield32.Compact
