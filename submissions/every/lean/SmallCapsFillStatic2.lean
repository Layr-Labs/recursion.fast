-- M-c7m: step 2, `SmallCapsFillStatic`/`SmallCapsFillSources` at stage 2: every word the fill reads from the raw
-- proof is a kept front word. `decide +kernel` over `fillTab2` directly (no memo literal). New; written by hand.
import SmallCapsFillOk2
import SmallCapsExtractChain2

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Multiproof.SmallCapsX2

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X

def fillWordOk2 (e : Bool × Nat × Nat) : Bool :=
  e.1 || (decide (5 ≤ e.2.1) && decide (allowedMsg2 (8*(e.2.1-5),8)))

def sourceKept2 : Src → Bool
  | .rd off 16 => decide (allowedMsg2 (8*(off/8),8) ∧ allowedMsg2 (8*(off/8+1),8))
  | _ => true

theorem fillWords_checked2 : fillTab2.all fillWordOk2 = true := by
  -- M-c9c: through the fill-sources literal (`fillTab2_eq`), not the 5,225-entry `srcsD2` per request.
  rw [fillTab2_lit]; decide +kernel

end Multiproof.SmallCapsX2

#print axioms Multiproof.SmallCapsX2.fillWords_checked2
