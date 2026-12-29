import Lvm6QDrive
import LvmQLinkSound
import LvmQSigDefs
set_option autoImplicit false
namespace Lvm6.Q
open RecursionFast Lvm Lvm.Replay Lvm.QLink
def decode6 (P:List PE6) (ws:List Word):Trace:=readEntries (wordsBytes ws) 1 (P.map PE6.len)
def hashedLen6 (P:List PE6):ℕ:=1 + (P.map fun e => 40 + e.len).sum
def QLinkConcl (P:List PE6) (c:Digest) (ws:List Word):Prop :=
  LegacyLinkOk6 P c (decode6 P ws)∧Lvm.QLink.PadOkB (wordsBytes ws) (hashedLen6 P)
def magic6:List UInt8:=[0x53,0x6C,0x76,0x6D,0x36,0x00,0x00,0x01]
def le8 (l:List UInt8) (o:ℕ):ℕ:=((List.range 8).map fun t => (l.getD (o + t) 0).toNat * 2 ^ (8 * t)).sum
def dig32 (l:List UInt8) (o:ℕ):Digest:=Vector.ofFn fun x:Fin 32 => l.getD (o + x.val) 0
def hdrOf6 (tr:Trace):List UInt8:=(bl (qOf tr 1)).drop 32
def ChildHdr6 (vk c:Digest) (tr:Trace):Prop :=
  let H:=hdrOf6 tr
  let b:=le8 H 8
  let n:=le8 H 16
  H.take 8=magic6∧(b=0∨b=1)∧n=2 ^ 17∧(b=0→dig32 H 56=zeroDigest)∧dig32 H 88=vk ∧
    c=(if b=0 then leafStmt (dig32 H 24) n else nodeStmt (dig32 H 56) (leafStmt (dig32 H 24) n))
structure StreamMap6 where
  sb:ℕ
  oSig:ℕ
  deriving DecidableEq,Repr,Inhabited
def seedW:ℕ:=7
def hdrW (k:ℕ):ℕ:=seedW + 4 + k
end Lvm6.Q
