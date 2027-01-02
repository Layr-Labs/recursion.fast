import Initial76
import PrivateVerifier
section
namespace Trial.Entry.Transcript
open RecursionFast Lvm Lvm6.V Lvm6.CompactB
open Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def shorten (drop : Nat) (xs : List (Nat × Nat)) :=
  (xs.foldl (fun (s : Nat × Array (Nat × Nat)) (x : Nat × Nat) =>
    let width := if 8 ≤ s.1 ∧ s.1 < 93 then x.2-drop else x.2
    (if x.2 = 0 then s.1 else s.1+1, s.2.push (x.1,width))) (0,#[])).2.toList
def short2 := shorten 2 slots
def short3 := shorten 3 slots
theorem widths :
    (short2.map Prod.snd).sum = 510 ∧ (short3.map Prod.snd).sum = 425 ∧
    short2.map Prod.fst = slots.map Prod.fst ∧ short3.map Prod.fst = slots.map Prod.fst ∧
    short2.take 8 = slots.take 8 ∧ short3.take 8 = slots.take 8 ∧
    (slots.map Prod.fst).sum = 230 ∧
    [slots,short2,short3].all (fun xs =>
      (xs.filter fun x => x.2 != 0).length == 94) = true := by decide +kernel
def front (vk c : Digest) (w : Proof) : Option ByteArray := do
  guard (w.size ≥ Initial.frontEnd)
  let pi := unpackHeader vk c w
  let marker := pi[packedSize-1]!
  if marker == 0 then return ← Packed674.Columns14.Internal.expand pi
  let tag := marker >>> 6
  guard (tag != 0 && w.size ≥ 19638 && pi[0]! == 0x53 && pi[7]! == 3)
  let triple := tag == 1
  let ns := pi.extract 1 7 ++ pi.extract dataEnd packedSize
  guard (!triple || extractBitsU64 ns 425 5 == 0)
  let mut out := ByteArray.mk Lvm6.Cert.magicB.toArray ++ bytes 8 1 ++ bytes 8 131072
  out := out ++ pi.extract 8 104
  let mut off := 104
  let mut bit := 0
  for (n,width) in (if triple then short3 else short2) do
    if n != 0 then
      out := out ++ pi.extract off (off+16*n)
      off := off+16*n
    if width != 0 then
      out := pushU64LE out (extractBitsU64 ns bit width)
      bit := bit+width
  guard (off = dataEnd ∧ bit = (if triple then 425 else 510) ∧ out.size = logicalSize)
  return out
abbrev Tail := Digest → Digest → Proof → Array Nat → Array Nat →
  Initial.Data → ByteArray → NS → OProg Bool
def start (s : Initial.Data) : NS := ⟨120,s.pending,s.state,[],[],[],0⟩
def finish (k : NS → OProg Bool) (t : NS) : OProg Bool :=
  if t.off = logicalSize ∧ t.buf.isEmpty = true ∧
     Packed674.Layer.little (digestBytes t.st) 16 8 < 1350901668993603 then
    k t
  else .ret false
def after (k : Tail) : Initial.Tail := fun vk c w a b s =>
  match front vk c w with
  | none => .ret false
  | some f => driveN f [] schedule (start s) (finish (k vk c w a b s f))
def reader (k : Tail) := Initial.reader (after k)
theorem accepted {k : Tail} {vk c : Digest} {pi : Proof} {L : Log}
    (ok : (terminal true (reader k) vk c pi).runLog L = some true) :
    let w := pi.extract 0 (pi.size-59)
    ∃ p s f, Initial.recover c pi L = some (p,s) ∧
      p.left.size = 7 ∧ p.right.size = 4 ∧ front vk c w = some f ∧
      (driveN f [] schedule (start s)
        (finish (k vk c w p.left p.right s f))).runLog L = some true := by
  obtain ⟨p,s,hp,ha,hb,h⟩ := Initial.recover_complete ok
  unfold after at h
  split at h
  · simp [OProg.runLog] at h
  · exact ⟨p,s,_,hp,ha,hb,by assumption,h⟩
end Trial.Entry.Transcript
end
section
namespace Trial.Entry.Transport
open RecursionFast Lvm Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def l1 := 3864 + 1264 + 14*256
def l2 := l1 + 1032 + 11*256
def paths := l2 + 2448 + 9*240
def tagAt := l2 + 824 + 64*16
def offsets : List Nat :=
  [32,200,384,600,832,1048,1152,1256].map (3864+·) ++
  [0,168,368,584,816,920,1024].map (l1+·) ++
  [0,168,368,584,816,2440].map (l2+·)
theorem layout :
    l1 = 8712 ∧ l2 = 12560 ∧ paths = 17168 ∧ tagAt = 14408 ∧
    offsets.length = Recovered.widths.length ∧ Recovered.widths.sum = 384 ∧
    offsets.length*8 + 14*64 - 48 = 1016 ∧
    Initial.table+96 = 5320 ∧ 5320 + 13*256 + 64 = l1 ∧
    (offsets.zip (offsets.drop 1 ++ [paths])).all (fun (i,j) =>
      i+8 ≤ j && (i+8 ≤ 5320 || l1 ≤ i) && (i+8 ≤ tagAt || tagAt+144 ≤ i)) = true := by
  decide +kernel
def zeros (n : Nat) := ByteArray.mk (Array.replicate n 0)
def restore (w : Proof) : Option ByteArray := do
  guard (3768 ≤ w.size ∧ w.size ≤ 2^20)
  let mode := w[3767]! >>> 6
  if mode == 0 then return w
  guard (19638 ≤ w.size)
  let high := if mode == 2 then 0 else 16
  let boundary := 3767 - (if mode == 1 then 32 else 22)
  let body := w.extract 0 4872 ++ zeros high ++ w.extract (4872+high) w.size
  return (body ++ w.extract 4872 (4872+high) ++ w.extract (boundary+1) 3767).push
    ((w[boundary]! &&& (192 : UInt8)) ||| (w[3767]! &&& (63 : UInt8)))
def fitsThree (w : Proof) : Bool := Id.run do
  let ns := w.extract 1 7 ++ w.extract 3688 3768
  let mut bit := 0
  for ((_,n),(_,m)) in Transcript.short2.zip Transcript.short3 do
    if n > m && extractBitsU64 ns (bit+m) 1 != 0 then return false
    bit := bit+n
  return true
def preferred (w : Proof) (size : Nat) : Bool :=
  let mode := w[3767]! >>> 6
  if mode == 0 then true
  else if size > 2^20 then false
  else if mode == 2 then size < 19638+38 || w.extract 4872 4888 != zeros 16
  else if mode == 3 then size < 19638+48 || !fitsThree w
  else true
structure Opening where
  tag : ByteArray
  data : ByteArray
def decode (w : Proof) : Option Opening := do
  let raw ← restore w
  guard (preferred w raw.size)
  let pos := tagAt-96
  guard (pos+32 ≤ raw.size ∧ paths ≤ raw.size+208)
  let pi := zeros 96 ++ raw.extract 0 pos ++ zeros 144 ++ raw.extract (pos+32) raw.size
  let mut out := pi
  let mut bit := 0
  let table := pi.extract 5320 5368
  for (i,n) in offsets.zip Recovered.widths do
    out := out ++ pi.extract i (i+8)
    let word := pushU64LE ByteArray.empty (extractBitsU64 table bit n)
    out := word.copySlice 0 out i 8
    bit := bit+n
  for j in [:14] do
    let atRow := 5320+256*j
    out := out ++ pi.extract (atRow + if j == 0 then 48 else 0) (atRow+64)
    out := (zeros 64).copySlice 0 out atRow 64
  guard (out.size = raw.size+1224 ∧ bit = 384)
  return ⟨raw.extract pos (pos+32), out⟩
def reader (k : Opening → Transcript.Tail) : Reader :=
  Initial.reader fun vk c w a b s =>
    match decode w with
    | none => .ret false
    | some o => Transcript.after (k o) vk c w a b s
open Lvm6.V Packed674.Columns14.Internal in
theorem decoded {k : Opening → Transcript.Tail} {vk c : Digest} {pi : Proof} {L : Log}
    (ok : (terminal true (reader k) vk c pi).runLog L = some true) :
    let w := pi.extract 0 (pi.size-59)
    ∃ o p s f, decode w = some o ∧ Initial.recover c pi L = some (p,s) ∧
      p.left.size = 7 ∧ p.right.size = 4 ∧ Transcript.front vk c w = some f ∧
      (driveN f [] schedule (Transcript.start s)
        (Transcript.finish (k o vk c w p.left p.right s f))).runLog L = some true := by
  obtain ⟨p,s,hp,ha,hb,h⟩ := Initial.recover_complete ok
  split at h
  · simp [OProg.runLog] at h
  · rename_i o ho
    unfold Transcript.after at h
    split at h
    · simp [OProg.runLog] at h
    · rename_i f hf
      exact ⟨o,p,s,f,ho,hp,ha,hb,hf,h⟩
end Trial.Entry.Transport
end
