import Subfield32Wire

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace FiveNarrow
open LeanVM.Parameters Lvm6.Subfield32

inductive Slot where
  | zero
  | fixed (i : Fin 3)
  | narrow (i : Fin 5)
  | wide (i : Fin 26)
  deriving DecidableEq, Inhabited

/-- A complete authenticated row in wire order, from stack slot 45 down to slot 0. -/
def layout : List Slot := [
  .zero, .zero, .zero, .zero, .zero, .wide 25, .wide 24, .wide 23,
  .wide 22, .wide 21, .narrow 4, .narrow 3, .narrow 2, .wide 20, .narrow 1, .wide 19,
  .narrow 0, .wide 18, .wide 17, .fixed 2, .wide 16, .wide 15, .wide 14, .fixed 1,
  .fixed 1, .fixed 1, .wide 13, .wide 12, .wide 11, .wide 10, .wide 9, .fixed 0,
  .fixed 0, .fixed 0, .wide 8, .wide 7, .wide 6, .wide 5, .wide 4, .fixed 0,
  .fixed 0, .fixed 0, .wide 3, .wide 2, .wide 1, .wide 0
]

def byteCount : Slot → Nat
  | .zero | .fixed _ => 0
  | .narrow _ => 4
  | .wide _ => 8

theorem layout_checks :
    layout.length = 46 ∧ (layout.map byteCount).sum = 228 ∧
    (∀ i : Fin 5, layout.count (.narrow i) = 1) ∧ (∀ i : Fin 26, layout.count (.wide i) = 1) := by
  decide

abbrev Bits := (Fin 17 → Bool) → Bool
abbrev Pos := Fin (2^(17+7))

noncomputable def binaryValue (b : Bits) (p : Pos) : K :=
  Lvm6.Subfield32.Whir.encK 17 7 (fun u => if b u then 1 else 0) p

structure Wire where
  wide : Fin 26 → K
  narrow : Fin 5 → Fin (2^32)

noncomputable def pack (ws : Fin 26 → K) (bits : Fin 5 → Bits) (p : Pos) : Wire where
  wide := ws
  narrow i := ⟨decode (binaryValue (bits i) p).toBitVec.toNat,
    (binary_symbol_roundtrip (κ := 17) (R := 7) (by decide) (bits i) p).1⟩

/-- Use the public position-dependent correction in lane 34 only. -/
def addOffset (correction : K) (i : Fin 5) (v : K) : K :=
  if i = 3 then v + correction else v

def recover (correction : K) (wire : Wire) (fixed : Fin 3 → K) : Slot → K
  | .zero => 0
  | .fixed i => fixed i
  | .wide i => wire.wide i
  | .narrow i => addOffset correction i (point (wire.narrow i).val)

noncomputable def original (correction : K) (ws : Fin 26 → K) (bits : Fin 5 → Bits) (fixed : Fin 3 → K)
    (p : Pos) : Slot → K
  | .zero => 0
  | .fixed i => fixed i
  | .wide i => ws i
  | .narrow i => addOffset correction i (binaryValue (bits i) p)

/-- All 46 words are recovered for every position of the 24-bit evaluation domain, given
the fixed values and five Boolean coefficient columns after subtracting the public
offset from lane 34. The circuit-specific decomposition is a separate obligation. -/
theorem roundtrip (correction : K) (ws : Fin 26 → K) (bits : Fin 5 → Bits) (fixed : Fin 3 → K) (p : Pos) :
    layout.map (recover correction (pack ws bits p) fixed) = layout.map (original correction ws bits fixed p) := by
  have h : recover correction (pack ws bits p) fixed = original correction ws bits fixed p := by
    funext s
    cases s with
    | zero => rfl
    | fixed i => rfl
    | wide i => rfl
    | narrow i =>
      simp only [recover, pack, original, binaryValue]
      exact congrArg (addOffset correction i) (binary_symbol_roundtrip (κ := 17) (R := 7) (by decide) (bits i) p).2
  rw [h]

/-- Linearity permits translation by the full public polynomial, so the
remaining coefficient column can be binary. -/
theorem public_translation {ι : Type} (s : Finset ι) (w b q : ι → K) :
    (∑ i ∈ s, w i * (b i + q i)) = (∑ i ∈ s, w i * b i) + ∑ i ∈ s, w i * q i := by
  simp only [mul_add, Finset.sum_add_distrib]

end FiveNarrow
