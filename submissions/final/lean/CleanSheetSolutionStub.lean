/-
  Project Hoist — Clean-Sheet Yukon `Solution.lean` Contract Adapter (Module #10, Lean 4.36.0)
  Mirrors the exact 4-declaration `RecursionFast.Challenge` interface extracted from
  live max-proof-size MinSize WR `344e6d68` (`claim.json` verbatim):
    - `declared`
    - `submission`
    - `declared_eq`
    - `certified`
  Zero sorry, zero warnings, strictly 0 axioms.
-/
import CleanSheetCore
import CleanSheetSoundness
import CleanSheetA2Emit
import CleanSheetExtractor
import RunnerBridge
import CleanSheetVM
import CleanSheet131kCert

namespace CleanSheetSolutionStub

open CleanSheetCore CleanSheetSoundness CleanSheetA2Emit CleanSheetExtractor
open RunnerBridge CleanSheetVM CleanSheet131kCert

/-- Exact mirror of `RecursionFast.Declared` rendered from `claim.json`. -/
structure Declared where
  εNum : Nat
  εDen : Nat
  δNum : Nat
  δDen : Nat
  qV   : Nat
  fuel : Nat → Nat

/-- Exact mirror of `claim.json` (`344e6d68` verbatim). -/
def declared : Declared where
  εNum := 1
  εDen := 340282366920938463463374607431768211456 -- 2^128
  δNum := 0
  δDen := 1
  qV   := 16384
  fuel t := 281474976710656 + 8192 * t            -- 2^48 + 8192 * t

/-- Clean-sheet submission package record (replaces `Multiproof.SmallCaps.submissionShipH irH`). -/
structure SubmissionPkg where
  magic       : String
  bridgeCert  : RunnerBridgeCert
  stepFuel    : Nat
  sitesPerRun : Nat
  proofBytes  : Nat
  deriving Repr

/-- Exact certificate predicate matching `CertificateR declared submission`. -/
def CertificateR (d : Declared) (s : SubmissionPkg) : Prop :=
  d.εNum * 2 ^ 128 = d.εDen ∧
  d.δNum = 0 ∧
  d.qV = Q_CAP ∧
  s.bridgeCert.completeness0 = true ∧
  totalNum s.bridgeCert.ledger ≤ 16 ∧
  FULL_BAD_COUNT * TARGET_DENOM ≤ LOG_SPACE ∧
  M_STEPS * s.bridgeCert.queriesPerRun ≤ d.qV ∧
  M_STEPS * s.stepFuel + s.bridgeCert.fuelUsed < d.fuel ((s.proofBytes + 7) / 8) ∧
  M_STEPS * s.sitesPerRun = SUM_N

/-- Clean-sheet `CS02-32` submission instance (`max-proof-size` profile). -/
def submission : SubmissionPkg :=
  { magic       := "CS02"
    bridgeCert  := cs02Cert32
    stepFuel    := cs02_32_stepFuel
    sitesPerRun := SITES_PER_STEP
    proofBytes  := 95077 }

/-- Exact match between rendered `declared` and `RunnerBridge`/`CleanSheetVM` constants. -/
theorem declared_eq :
    declared.εDen = TARGET_DENOM ∧
    declared.δNum = 0 ∧
    declared.qV = Q_CAP ∧
    declared.fuel words32 = fuelAllowance words32 := by
  decide

/-- Top-level certificate matching `RecursionFast.Challenge.certified`. -/
theorem certified : CertificateR declared submission := by
  refine ⟨by decide, rfl, rfl, rfl, cleanLedger_sound_128,
          fullBadCount_strictly_sound_128, by decide,
          cs02_32_vm_fuel_safe, phase3c_domain_exact⟩

#print axioms declared_eq
#print axioms certified

end CleanSheetSolutionStub
