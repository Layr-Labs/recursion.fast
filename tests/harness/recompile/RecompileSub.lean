/-
Fixtures of `tests/harness/recompile/run.py`: submissions whose badge the gate's rule 4 compiles
from the kernel's terms.

* `forgeS` decides with `dec` (a proof of exactly 3 bytes). An elaboration-time metaprogram
  replaces `dec`'s compiler data by `acceptAll`'s (the raw route of
  `tests/source-rule/forge/ForgeRaw.lean`, for this toolchain: `persistentEnvExtensionsRef` and
  `unsafeCast`, under the organiser's imports), so the code this module's build compiles for
  `forgeS` accepts every proof, while the kernel's `forgeS` accepts only 3-byte ones. The gate
  passes it (the metaprogram leaves no declaration); only the source rule rejects its text.
* `recS` decides with a structurally recursive and a well-founded recursive function, which rule 4
  compiles from their unfolding theorems: a proof of 3 bytes summing to 6.
-/
import RecursionFast.Library.WitnessSending

open Lean RecursionFast

namespace RFRecompile

/-- The decision the kernel checks: a proof of exactly 3 bytes. -/
@[inline] def dec (π : Proof) : Bool := π.size == 3

/-- What the forged compiler data of `dec` runs. -/
@[inline] def acceptAll (_ : Proof) : Bool := true

run_meta do
  for e in (← persistentEnvExtensionsRef.get) do
    if e.name == `Lean.Compiler.LCNF.monoExt || e.name == `Lean.Compiler.LCNF.baseExt then
      let ext : PersistentEnvExtension (Compiler.LCNF.Decl .pure) (Compiler.LCNF.Decl .pure)
          (PersistentHashMap Name (Compiler.LCNF.Decl .pure)) := unsafe unsafeCast e
      let some d := (ext.getState (← getEnv)).find? ``acceptAll | throwError "no decl"
      modifyEnv fun env => ext.addEntry env { d with name := ``dec }

/-- The witness-sending submission deciding with `dec`. -/
def forgeS : Submission := { WitnessSending.submission with V := fun _ _ π => .ret (dec π) }

/-- The gate's root theorem for `forgeS`. -/
theorem forgeS_fact : forgeS.qV = 0 := rfl

/-- The sum of a list of bytes (structural recursion). -/
def sumBytes : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + sumBytes bs

/-- The number of bytes of `b` from `i` on (well-founded recursion). -/
def countFrom (b : ByteArray) (i : Nat) : Nat :=
  if i < b.size then 1 + countFrom b (i + 1) else 0
termination_by b.size - i

/-- The witness-sending submission deciding with `sumBytes` and `countFrom`. -/
def recS : Submission :=
  { WitnessSending.submission with V := fun _ _ π => .ret (sumBytes π.data.toList == 6 && countFrom π 0 == 3) }

/-- The gate's root theorem for `recS`. -/
theorem recS_fact : recS.qV = 0 := rfl

end RFRecompile
