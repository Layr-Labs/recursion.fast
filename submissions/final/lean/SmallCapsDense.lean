import SmallCapsVerify

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm6.V

def packedBytes : Nat := 193128

def shortFrontBytes : Nat := 66728

/-- Runs of equal stored word widths in the shortened front. -/
def frontWidths : Array (Nat × Nat) := #[(8341, 8)]

/-- Inflate one run of equally wide words. Full-width runs are copied as a slice. -/
def expandRun (packed : Proof) (width : Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | count+1, offset, out =>
    let stop := offset+width
    let zeros : ByteArray := ⟨Array.replicate (8-width) 0⟩
    expandRun packed width count stop (out ++ packed.extract offset stop ++ zeros)

def expandFields (packed : Proof) : List (Nat × Nat) → Nat → ByteArray → ByteArray × Nat
  | [], offset, front => (front, offset)
  | (count, width)::fields, offset, front =>
    let stop := offset+count*width
    let front := if width = 8 then front ++ packed.extract offset stop
      else expandRun packed width count offset front
    expandFields packed fields stop front

def expandFront (packed : Proof) : Option Proof :=
  if packed.size ≠ packedBytes then none else
    let (front, offset) := expandFields packed frontWidths.toList 0 ByteArray.empty
    if front.size = frontBytes ∧ offset = shortFrontBytes then some front else none

/-- Pre-allocated in-place inflation of one run of equally wide words. -/
def expandRunFast (packed : Proof) (width : Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | count + 1, offset, out =>
    let out := pushSlice packed offset width out
    let out := pushZeros (8 - width) out
    expandRunFast packed width count (offset + width) out

theorem expandRunFast_eq (packed : Proof) (width : Nat) : ∀ count offset out,
    expandRunFast packed width count offset out = expandRun packed width count offset out
  | 0, _, _ => rfl
  | count + 1, offset, out => by
    rw [expandRunFast, expandRun, expandRunFast_eq packed width count, pushZeros_eq, pushSlice_eq]

def expandArrayGo (packed : Proof) (arr : Array (Nat × Nat)) :
    Nat → Nat → Nat → ByteArray → ByteArray × Nat
  | 0, _, offset, front => (front, offset)
  | rem + 1, i, offset, front =>
    let (count, width) := arr.getD i (0, 0)
    let stop := offset + count * width
    let front := if width = 8 then pushSlice packed offset (count * 8) front
      else expandRunFast packed width count offset front
    expandArrayGo packed arr rem (i + 1) stop front

theorem expandArrayGo_eq (packed : Proof) (arr : Array (Nat × Nat)) :
    ∀ rem i offset front, i + rem = arr.size →
      expandArrayGo packed arr rem i offset front =
        expandFields packed (arr.toList.drop i) offset front
  | 0, i, offset, front, h => by
    have hge : arr.toList.length ≤ i := by simp; omega
    rw [List.drop_eq_nil_of_le hge]
    rfl
  | rem + 1, i, offset, front, h => by
    have hi : i < arr.size := by omega
    have hlt : i < arr.toList.length := by simpa using hi
    rw [List.drop_eq_getElem_cons hlt, expandArrayGo, expandFields]
    have hget : arr.getD i (0, 0) = arr.toList[i] := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
    rw [hget]
    rcases arr.toList[i] with ⟨count, width⟩
    dsimp only
    rw [expandArrayGo_eq packed arr rem (i + 1) _ _ (by omega)]
    split
    · rename_i hw
      subst hw
      rw [pushSlice_eq]
    · rw [expandRunFast_eq]

def expandFrontFast (packed : Proof) : Option Proof :=
  if packed.size ≠ packedBytes then none else
    let (front, offset) := expandArrayGo packed frontWidths frontWidths.size 0 0
      (ByteArray.emptyWithCapacity frontBytes)
    if front.size = frontBytes ∧ offset = shortFrontBytes then some front else none

theorem expandFrontFast_eq : expandFrontFast = expandFront := by
  funext packed
  unfold expandFrontFast expandFront
  have hemp : ByteArray.emptyWithCapacity frontBytes = ByteArray.empty := ByteArray.ext rfl
  rw [hemp, expandArrayGo_eq packed frontWidths frontWidths.size 0 0 ByteArray.empty (by simp),
    List.drop_zero]

def verifyCompact (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (packed : Proof) : OProg (Option Decoded) :=
  match expandFront packed with
  | none => .ret none
  | some front => verifyWith shape decision vk c front (packed.extract shortFrontBytes packed.size)

def verifyCompactFast (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (packed : Proof) : OProg Bool :=
  match expandFrontFast packed with
  | none => .ret false
  | some front => verifyWithFast shape decision vk c front (packed.extract shortFrontBytes packed.size)

end Multiproof.SmallCaps
