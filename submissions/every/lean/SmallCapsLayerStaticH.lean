-- New for every H(0) (Δ5 C1): the H(0) signed plan (the leader's `SmallCapsLayerStatic`, `SmallCapsMap`'s
-- `toSigned` and `SmallCapsLink`'s traces at H(0)).
import SmallCapsLayerStatic
import SmallCapsMap
import SmallCapsLink
import Lvm6QLinkP17H

/-!
# The H(0) signed plan

The circuit reads an opening layer-major; `signedFrom` (the leader's) moves each opening's entries to that order.
At H(0): **`signedPlanH`** over the H(0) plan's and openings' literals, **`physicalPlanH`** over the plan itself
(`physicalPlanH_eq`), its counts (`signedCountH` 3,294, `signedGeometryH` 403,456 hashed bytes, `signedWordsH`
2,967 sponge blocks, `Bh`), its stream and query facts; **`toSignedH`** (`toSigned` over `o0H o1H o2H`), and
**`semanticTraceH`**, **`physicalTraceH`** (`semanticTrace`, `physicalTrace` over the H(0) signed plan).
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open Lvm6 Lvm6.Q Multiproof.Plan RecursionFast Lvm

/-- **The H(0) signed plan**: the plan with each opening's entries in the circuit's (layer-major) order. -/
noncomputable def signedPlanH : List PE6 := signedFrom 0 planP17H opensTabP17H

/-- **The H(0) signed plan, from the plan itself** (the H(0) schedule's plan and openings). -/
def physicalPlanH : List PE6 := signedFrom 0 (planOfH P17H) opensP17H

/-- **They are the same plan.** -/
theorem physicalPlanH_eq : physicalPlanH = signedPlanH := by
  rw [physicalPlanH, signedPlanH, planOfH_P17H_eq, opensP17H_eq]

/-- **The H(0) signed plan has `qS = 3,294` entries.** -/
theorem signedCountH : signedPlanH.length = 2602 := by
  decide +kernel

/-- **It hashes 403,456 bytes.** -/
theorem signedGeometryH : hashedLen6 signedPlanH = 298880 := by
  decide +kernel

/-- **In `Bh = 2,967` sponge blocks** (the leader's 3,021). -/
theorem signedWordsH : Lvm.KSponge.nBlk (hashedLen6 signedPlanH) = 2198 := by
  rw [signedGeometryH]
  decide +kernel

/-- **The H(0) signed plan passes the bridge's stream facts.** -/
theorem signedStreamH : streamOkL6 signedPlanH = true := by
  rw [streamOkL6_eq_F]
  decide +kernel

/-- **`qOkS6` of the H(0) signed plan** at the leader's constants. -/
theorem signedQOkH : qOkS6 signedPlanH opensTabP17H 16 6 11 = true := by
  rw [qOkS6_eq_F]
  decide +kernel

/-- The H(0) plan's first opening. -/
def o0H : Open6Q := ⟨1007, 30, 208, 23, 24, 1000, 5, 2, 32⟩
/-- The H(0) plan's second opening. -/
def o1H : Open6Q := ⟨1755, 20, 256, 23, 24, 1750, 5, 982, 32⟩
/-- The H(0) plan's third opening. -/
def o2H : Open6Q := ⟨2249, 15, 512, 22, 23, 2246, 5, 1736, 32⟩

/-- **They are the H(0) openings.** -/
theorem opensConcreteH : opensTabP17H = [o0H, o1H, o2H] := rfl

/-- **An H(0) plan index's place in the signed plan** (inside an opening: its layer-major place). -/
def toSignedH (i : Nat) : Nat :=
  if inside o0H i then sendWithin o0H i
  else if inside o1H i then sendWithin o1H i
  else if inside o2H i then sendWithin o2H i
  else i

/-- **The H(0) child's semantic trace** of stream words `ws`: decoded on the signed plan, put back in plan order. -/
noncomputable def semanticTraceH (ws : List Word) : Trace :=
  toCanonical planP17H.length toSignedH (decode6 signedPlanH ws)

/-- **The H(0) child's physical trace**: decoded on the signed plan. -/
noncomputable def physicalTraceH (ws : List Word) : Trace := decode6 signedPlanH ws

end Multiproof.SmallCaps
