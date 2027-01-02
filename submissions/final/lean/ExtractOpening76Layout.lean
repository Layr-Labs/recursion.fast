import Transcript76
import PrivateDispatch
namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Machine.Chain Machine.Chain.Private
open _root_.Trial.Entry
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
def noncePieces : List (Nat × Nat) → Nat → Nat → List PieceSpec
  | [], w, _ => [(w,64,1661-w)]
  | (off,n)::xs, w, bit =>
    let j := (off-96)/8
    (w,64,j-w) :: (8*5224+bit,n,1) :: noncePieces xs (j+1) (bit+n)
def disk : List PieceSpec :=
  let slots := Transport.offsets.zip Recovered.widths
  (noncePieces ((slots.drop 1).take 7) 490 23).dropLast ++
  (List.range 14).flatMap (fun i => [(629+32*i,64,24),(0,65,8)]) ++
  noncePieces ((slots.drop 8).take 12) 1077 (Recovered.widths.take 8).sum
def fields (short : Bool) : List Slot :=
  List.replicate 13 (0,65) ++ raw 471 4 ++ [(8*5224,23)] ++ raw 476 14 ++
    PrivatePrefix.body (if short then Transcript.short2 else Internal.slots) 1 0 ++
    disk.flatMap pieceSlots
theorem lengths (b : Bool) : (fields b).length = 1757 := by cases b <;> decide +kernel
theorem good (b : Bool) : (fields b).all (fun s => decide
    ((s.2 = 65 ∧ s.1 < 2 ^ 64) ∨ (s.2 ≤ 64 ∧ s.1 + s.2 ≤ 8*shortFrontBytes))) := by
  cases b <;> decide +kernel
theorem split (b : Bool) : (fields b)[39]? = some (55,1) ∧
    ((fields b).take 39 ++ (fields b).drop 40).contains (55,1) = false := by cases b <;> decide +kernel
def plan (b : Bool) : SharedPlan :=
  ⟨fields b,1757,461,lengths b,by decide,by decide,good b,split b⟩
def short (pi : Proof) := extractBitsNat pi (64*470+63) 1 != 0
def tape (pi : Proof) :=
  (fields (short pi)).foldl (PrivatePrefix.appendSlot pi) ByteArray.empty
def logical (data front : Proof) :=
  Transport.zeros 104 ++ data.extract 3864 4016 ++ front.extract 120 4552 ++ data.extract 4016 13384
def slices (pi data : Proof) : Bool :=
  [(3768,32),(4888,32),(9504,32),(4824,64),(9440,64)].all fun (i,n) =>
    pi.extract i (i+n) == data.extract (i+96) (i+96+n)
def layout (vk c : Digest) (pi : Proof) : Bool :=
  if pi.size < 19638 || 2^20 < pi.size || extractBitsNat pi (64*470+62) 1 != 0 then false else
  match Transport.decode pi, Transcript.front vk c pi with
  | some o, some f => tape pi == logical o.data f && slices pi o.data &&
    o.tag == pi.extract 14312 14344 &&
    ((o.data.extract 3864 3904 == Initial.root pi ++ _root_.Trial.bytes 8 (Initial.nonce pi)) &&
    (o.data.extract 3904 4016 == Initial.targets pi) && decide (13384 ≤ o.data.size))
  | _, _ => false
end Packed674.Columns14.PublicPrefix
