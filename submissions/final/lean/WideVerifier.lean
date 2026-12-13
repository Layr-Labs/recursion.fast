import CombinedWire
/- Compact terminal verifier for a first domain of size 2^26. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2200000
namespace Wide
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V LeanVM.Parameters Lvm.FS Lvm.Replay Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)
open Lvm6.CompactB Lvm6.Subfield32.Fast
def P17Bwide : Lvm6.Shape :=
  { P17H with
    κs := 14
    M := 23
    lanes := 46
    levels := [⟨26, 0, 368, 24, 6, 0, 0, 0⟩, ⟨23, 0, 256, 21, 4, 0, 0, 0⟩,
      ⟨22, 0, 512, 15, 5, 0, 0, 0⟩]
    tail := 8
    finalLen := 261
    subT := subTB
    gRing := 0
    J₀ := 10
    qS := 1931
    L₀ := 244
    piLen := 84392 }

def payloadByteswide : Nat := 50238

def pzBCwide : Nat := shortFrontBytes + payloadByteswide

def sizesBCwide : List Nat := cutsBC.map fun d => pzBCwide - d

def tightBCwide (r : Reader) : Bool :=
  decide ((r.next + 7) / 8 ≤ r.input.size) &&
    cutsBC.all fun d => decide (r.input.size ≤ payloadByteswide - d ∨ payloadByteswide - d < (r.next + 7) / 8)

def regionswide : List (Nat × Nat × Nat) :=
  [(0, 11224, 0),
   (40024, 40456, 11224),
   (61288, 65832, 11656),
   (84072, 84392, 16200)]

def frameswide : Array (Nat × Nat) :=
  #[(11224, 28800), (40456, 20832), (65832, 18240)]

def frameSizeswide : List Nat := [28800, 20832, 18240]

def readFieldwide (front : ByteArray) (off size : Nat) : Option ByteArray :=
  match regionswide.find? fun (start, stop, _) => decide (start ≤ off ∧ off + size ≤ stop) with
  | none => none
  | some (start, _, dest) =>
    let pos := dest + (off - start)
    if pos + size ≤ front.size then some (front.extract pos (pos + size)) else none

def capHitFrontwide (front : ByteArray) (co ht lv p : Nat) (top : Digest) : Bool :=
  let idx := p % 2 ^ ht / 2 ^ (ht - lv)
  if idx < 2 ^ lv then
    match readFieldwide front (co + 32 * idx) 32 with
    | none => false
    | some bytes => decide (bytes = Lvm.digestBytes top)
  else false

def primsCwide (front : ByteArray) (levs : List Lev) : Prims StepC where
  skip := fun s k => k s
  seq := fun a b s k => a s fun s' => b s' k
  rd := fun w s k =>
    let old := s.cursor
    match readFieldwide front old.off w with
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
    match readFieldwide front old.off size with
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
    match old.caps[i]?, frameswide[i]? with
    | some (co, ht, wd), some f =>
      let lv := capOfL levs ht wd
      let oc := occL levs ht wd
      let lb := 8 * min oc wd
      let path := ht - lv
      let record := lb + 32 * path
      if s.openings.size ≠ i ∨ old.off ≠ f.1 ∨ old.ps.length > 64 ∨ path > 26 then .ret none
      else
        let tail := rowRecoveryOf front s.read.input old.acc i
        (openCompressed path lb 0 tail.bytes tail.fill old.ps s.read).bind fun result =>
          match result with
          | none => .ret none
          | some (opened, next) =>
            if opened.all (fun o => decide (o.row.size = lb ∧ o.position < 2 ^ ht) &&
                capHitFrontwide front co ht lv o.position o.current) then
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

def finishCwide (front : ByteArray) (F : ByteArray → List NV → Bool) (s : Driver) : OProg (Option Decoded) :=
  if s.openings.toList.map ByteArray.size ≠ frameSizeswide ∨ s.cursor.off ≠ P17Bwide.piLen ∨
      s.read.restZero = false ∨ tightBCwide s.read = false then .ret none
  else
    let raw := weaveFast front s.openings
    .ret (if F raw s.cursor.acc then some (raw, s.openings, s.cursor.acc) else none)

def verifyCompactWithwide (sh : VShape) (F : ByteArray → List NV → Bool)
    (vk c : Digest) (front payload : Proof) : OProg (Option Decoded) :=
  if front.size = frontBytes ∧ V.hdrLen sh ≤ frontBytes then
    let header := front.extract 0 (V.hdrLen sh)
    if hdrOkWithM Cert.magicB leafStmtF nodeStmtF sh.nStar vk c header &&
        decide (32 + V.hdrLen sh ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (Lvm.digestBytes a₀ ++ header) fun st =>
          let cursor : NS := ⟨V.hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩
          let initial : Driver := ⟨cursor, ⟨payload, 0⟩, #[]⟩
          (primsCwide front sh.levs).walk sh.levs sh.sched initial (finishCwide front F)
    else .ret none
  else .ret none

def fCommitBBwide : VF (FClaim × FClaim) :=
  VF.bind (fCommit ((levsB P17Bwide).getD 0 default).ht ((levsB P17Bwide).getD 0 default).wd) fun _ =>
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind (fGrp (P17Bwide.lvl 0).gOod (2 * P17Bwide.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.bind fReadF fun y' => VF.pure (pcFB (z.take P17Bwide.M, y), pcFB (z.drop P17Bwide.M, y'))

def fWhirPBBwide (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  Lvm6.Subfield32.Fast.fMidBWS 4503599627370496 (2 ^ 64) 5269947945457 32 0 16 6 26 23 5 24 4 true
    (Lvm6.Subfield32.Fast.fMidBWS 4504856562795383 (2 ^ 64) 1444862541848 64 1 12 4 23 22 4 21 5 false
      (Lvm6.Subfield32.Fast.fFinBBWS 4503599627370496 762097599308 2 5 22 5 15 2 8))
    (fun y => Lvm6.Whir.transposeWeight f ((Lvm6.Subfield32.Fast.padFB y).drop 6 ++ (Lvm6.Subfield32.Fast.padFB y).take 6)) v

def fRestBBwide (i : ProgB.InstB) (ev : List FE2 → FE2) (tyF : OutBF → List FClaim) (pwBS : FE2 → PwFn)
    (pB : List FE2) (c0 c1 : FClaim) : VF Bool :=
  VF.bind fSpongeBodyBB fun s =>
  VF.bind (fTypedProgBBS i.Ti ev i.pwA pwBS i.tabs (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2) pB) fun o =>
  VF.guard (decide (2 + (c0 :: c1 :: (s.2 ++ tyF o)).length ≤ P17Bwide.J₀))
    (VF.bind (fRingPhaseBB P17Bwide s.1 o.ptr (c0 :: c1 :: (s.2 ++ tyF o))) fun cl => fWhirPBBwide cl.f cl.v)

def fProgBBwide (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (x : Hdr) : VF Bool :=
  VF.bind (fE2Reads phiVarsE) fun pB => VF.bind fCommitBBwide fun c => fRestBBwide (iB x) ev (tyF x) (pwS x pB) pB c.1 c.2

def FBcBwide (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBBwide iB ev tyF pwS (hdrView P17Bwide (Lvm6.Subfield32.Fast.hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

def VSBcompactRawwide : Lvm.T.SProg := fun vk c π =>
  if flagB = true then
    if π.size ∈ sizesBCwide then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract shortFrontBytes π.size
        (verifyCompactWithwide (toVB P17Bwide) (FBcBwide iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep) vk c front payload).bind
          fun res => .ret res.isSome
    else .ret false
  else .ret false


theorem shape : qSOfB P17Bwide = 1931 ∧ piLenOfB P17Bwide = 84392 ∧
    fsLenOKB P17Bwide = true ∧ pzBCwide = 65006 ∧
    levsB P17Bwide = [⟨26,0,64,46,24⟩,⟨23,0,32,32,21⟩,⟨22,0,64,64,15⟩] := by decide +kernel

def run (vk c : Digest) (p : Signed) : Bool :=
  accV (Lvm6.Cert.VScU3 VSBcompactRawwide) vk c p

end Wide
