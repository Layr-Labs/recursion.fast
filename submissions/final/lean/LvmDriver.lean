import LvmSchedule
import RecursionFast.Library.Fast
set_option autoImplicit false
namespace Lvm
open RecursionFast
def u64At (b:ByteArray) (o:Nat):Nat :=
  let g (i:Nat):UInt64:=(b.get! (o + i)).toUInt64 <<< (8 * i).toUInt64
  (g 0 ||| g 1 ||| g 2 ||| g 3 ||| g 4 ||| g 5 ||| g 6 ||| g 7).toNat
def digestAt (b:ByteArray) (o:Nat):Digest:=Vector.ofFn fun i => b.get! (o + i.val)
def digestBytes (d:Digest):ByteArray:=⟨d.toArray⟩
def zeroBytes (b:ByteArray) (o:Nat):Nat→Bool
  | 0 => true
  | n + 1 => b.get! o == 0 && zeroBytes b (o + 1) n
def zeroDigest:Digest:=Vector.replicate 32 0
def offB:Nat:=8
def offVk:Nat:=16
def offCL:Nat:=48
def offS:Nat:=80
def offN:Nat:=112
def offH:Nat:=120
def offSig:Nat:=152
structure Header where
  b:Nat
  vk:Digest
  cL:Digest
  s:Digest
  n:Nat
  h:Digest
  sig:Sig
def sigAt (b:ByteArray) (o:Nat):Sig :=
  ⟨u64At b o,(List.range wotsLen).map fun k => digestAt b (o + 8 + 32 * k),
    (List.range sigHeight).map fun k => digestAt b (o + 8 + 32 * wotsLen + 32 * k)⟩
def Header.ofProof (π:ByteArray):Header :=
  ⟨u64At π offB,digestAt π offVk,digestAt π offCL,digestAt π offS,u64At π offN,
    digestAt π offH,sigAt π offSig⟩
def Header.leaf (hd:Header):Digest:=leafStmtF hd.h hd.n
def Header.stmt (hd:Header):Digest :=
  if hd.b=0 then hd.leaf else nodeStmtF hd.cL hd.leaf
def parseOk (p:Params) (vk c:Digest) (π:ByteArray):Bool :=
  π.size == piSize p && π.get! 0 == 0x53 && zeroBytes π 1 7 &&
    let hd:=Header.ofProof π
    (hd.b == 0 || hd.b == 1) && hd.vk == vk && 1≤hd.n && hd.n≤leafCap && hd.n≤2 ^ p.logN &&
    (if hd.b=0 then hd.cL == zeroDigest && zeroBytes π offSig sigBytes && c == hd.stmt
     else c == hd.stmt && SigOkF vk (traceDigestF []) hd.sig)
structure DSt where
  off:Nat
  pend:Nat
  st:Digest
  log:List (ByteArray × Digest)
  caps:List (Ref × Nat)
  pos:List Nat
def answerBits (a:Digest):Nat :=
  let b:=digestBytes a
  u64At b 0 + 2 ^ 64 * u64At b 8 + 2 ^ 128 * u64At b 16
@[inline] def ask (q:ByteArray) (s:DSt) (k:DSt→Digest→OProg Bool):OProg Bool :=
  .query q fun a => k { s with log:=(q,a) :: s.log } a
@[inline] def fsQuery (π:ByteArray) (s:DSt) (k:DSt→Digest→OProg Bool):OProg Bool :=
  ask (digestBytes s.st ++ π.extract s.pend s.off) s fun s a => k { s with st:=a,pend:=s.off } a
def posLoop (π:ByteArray) (h:Nat):(n rem:Nat)→DSt→(DSt→OProg Bool)→OProg Bool
  | 0,_,s,k => k s
  | n + 1,rem,s,k => fsQuery π s fun s a =>
      let cnt:=min positionsPerAnswer rem
      let bits:=answerBits a
      let ps:=(List.range cnt).map fun j => (bits >>> (j * h)) % 2 ^ h
      posLoop π h n (rem - cnt) { s with pos:=s.pos ++ ps } k
def climb (π:ByteArray) (q:Nat) :
    (j lvl:Nat)→Digest→DSt→(DSt→Digest→OProg Bool)→OProg Bool
  | 0,_,cur,s,k => k s cur
  | j + 1,lvl,cur,s,k =>
    let sib:=π.extract s.off (s.off + 32)
    let nodeQ:=if (q >>> lvl) % 2=0 then digestBytes cur ++ sib else sib ++ digestBytes cur
    ask nodeQ { s with off:=s.off + 32 } fun s a => climb π q j (lvl + 1) a s k
def openLoop (π:ByteArray) (L:Level) (capOff:Nat) :
    List Nat→DSt→(DSt→OProg Bool)→OProg Bool
  | [],s,k => k s
  | q :: qs,s,k =>
    ask (π.extract s.off (s.off + L.row)) { s with off:=s.off + L.row } fun s leaf =>
      climb π q L.path 0 leaf s fun s top =>
        if top == digestAt π (capOff + nodeBytes * (q >>> L.path)) then openLoop π L capOff qs s k
        else .ret false
def capOffset (s:DSt) (r:Ref):Option Nat:=(s.caps.find? (·.1 == r)).map (·.2)
def driveItems (p:Params) (π:ByteArray) :
    List Item→DSt→(DSt→OProg Bool)→OProg Bool
  | [],s,k => k s
  | .read m :: rest,s,k => driveItems p π rest { s with off:=s.off + eBytes * m } k
  | .readW m w :: rest,s,k => driveItems p π rest { s with off:=s.off + w * m } k
  | .cap c r :: rest,s,k =>
    driveItems p π rest { s with caps:=(r,s.off) :: s.caps,off:=s.off + nodeBytes * 2 ^ c } k
  | .sample :: rest,s,k => fsQuery π s fun s _ => driveItems p π rest s k
  | .positions r :: rest,s,k =>
    let L:=p.level r
    posLoop π L.height L.nPosQ L.t { s with pos:=[] } fun s => driveItems p π rest s k
  | .opening r :: rest,s,k =>
    match capOffset s r with
    | none => .ret false
    | some capOff =>
      if (p.level r).row≤queryCap then
        openLoop π (p.level r) capOff s.pos s fun s =>
          driveItems p π rest { s with pend:=s.off } k
      else .ret false
def streamOf (log:List (ByteArray × Digest)):ByteArray:=traceBytesB log.reverse
def q0Query:ByteArray:=⟨q0Bytes.toArray⟩
def seedQuery (π:ByteArray) (a₀:Digest) (hb:Nat:=headerBytes):ByteArray :=
  digestBytes a₀ ++ π.extract 8 hb
theorem headerBytesP_of {p:Params} (h:p.accV=accVars) (hS:p.stage < 2):headerBytesP p=headerBytes:=by
  rw [headerBytesP_ne2 hS,h,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
def drive (p:Params) (π:ByteArray) (F:ByteArray→Bool):OProg Bool :=
  .query q0Query fun a₀ =>
    let sq:=seedQuery π a₀ (headerBytesP p)
    .query sq fun st₀ =>
      driveItems p π (schedule p)
        ⟨headerBytesP p,headerBytesP p,st₀,[(sq,st₀),(q0Query,a₀)],[],[]⟩
        fun s => .ret (s.off == π.size && F (streamOf s.log))
theorem drive_of {p:Params} (h:p.accV=accVars) (hS:p.stage < 2) (π:ByteArray) (F:ByteArray→Bool) :
    drive p π F = .query q0Query fun a₀ =>
      .query (seedQuery π a₀) fun st₀ =>
        driveItems p π (schedule p)
          ⟨headerBytes,headerBytes,st₀,[(seedQuery π a₀,st₀),(q0Query,a₀)],[],[]⟩
          fun s => .ret (s.off == π.size && F (streamOf s.log)):=by
  rw [drive,headerBytesP_of h hS]
end Lvm
