/-
  LeanVM.Protocol.Spine.Errors
  Knowledge errors as fractions of the challenge field's size.
-/
import LvmSpineInstance
/-!
# Errors as fractions of `|E|`
Every knowledge error of the protocol is a count of bad challenges over the size of the challenge
field `E`: `overE c = c / |E|`, with the arithmetic the slots' bounds use. The slots, their
schedules and the errors charged to each challenge are in `LeanVM.Protocol.Spine.Slots`.
-/
namespace LeanVM.Protocol
open LeanVM.Parameters
open scoped NNReal
section
/-! ## Errors as fractions of `|E|` -/
/-- `c / |E|`. -/
noncomputable def overE (c : ℕ) : ℝ≥0 := (c : ℝ≥0) / (Fintype.card E : ℝ≥0)
end
end LeanVM.Protocol
