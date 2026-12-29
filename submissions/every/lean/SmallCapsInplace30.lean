import SmallCapsLayoutH
import Lvm6XBridge
import Init.Data.ByteArray.Lemmas

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Multiproof.SmallCaps.Inplace30

open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X

/-- The physical byte at index 1, read by the extractor as a little-endian word. -/
def tag (p : Proof) : Word := toWord (ofLE (p.extract 1 2).data.toList)

def readWord (p : Proof) (off : Nat) : Word :=
  toWord (ofLE (p.extract off (off + 8)).data.toList)

/-- Original S magic, node flag, and the fixed value 131072, in little-endian order. -/
def head24 (b : UInt8) : Proof :=
  ⟨#[0x53, 0x6c, 0x76, 0x6d, 0x36, 0, 0, 1,
      b, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 2, 0, 0, 0, 0, 0]⟩

def zero8 : Proof := ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- Same-length view used only inside the compact S reader. -/
def restoreHead (p : Proof) : Proof :=
  if 1072 ≤ p.size ∧ tag p < (2 : Word) then
    head24 (p.data.getD 1 0) ++ p.extract 24 1064 ++ zero8 ++ p.extract 1072 p.size
  else p

/-- The last 30 bytes, transported in two otherwise fixed slots of the frame. -/
def suffix (p : Proof) : Proof := p.extract 2 24 ++ p.extract 1064 1072

def eligible (p : Proof) : Prop :=
  isS p = true ∧ 76424 ≤ p.size ∧ p.size + 30 ≤ 96928 ∧ tag p < (2 : Word)

instance (p : Proof) : Decidable (eligible p) := by
  unfold eligible
  infer_instance

/-- The compact reader rejects a tag when the restored length would be out of bounds. -/
def admissible (p : Proof) : Prop := tag p < (2 : Word) → eligible p

instance (p : Proof) : Decidable (admissible p) := by
  unfold admissible
  infer_instance

/-- The payload view. The physical fallback, W and ordinary S formats remain unchanged. -/
def restore (p : Proof) : Proof :=
  if eligible p then restoreHead p ++ suffix p else p

end Multiproof.SmallCaps.Inplace30
