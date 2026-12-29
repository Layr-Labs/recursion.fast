import ProjectedShort
import ProjectedStageExit
namespace Lvm6.ProjectedCoins
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedSampling
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset
open Lvm.FS (chalOf)
open ProjectedScalar (fraction)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
def basis:E2 ≃ E2 where
  toFun x:=⟨x.re,g⁻¹ * x.im⟩
  invFun y:=⟨y.re,g * y.im⟩
  left_inv x:=by cases x; simp [ProjectedTerminal.generator_ne_zero]
  right_inv y:=by cases y; simp [ProjectedTerminal.generator_ne_zero]
def expansion (d:Digest):=basis (low d)
def scalarValue (d:Digest):=ProjectedTerminal.carryValue (chalOf d)
theorem expansion_eq (d:Digest) :
    expansion d=⟨(chalOf d).limb 0,(chalOf d).limb 1 * K.ofBits 0x800000000000000d⟩:=by
  rw [ProjectedTerminal.bridge_constant,mul_comm]
  rfl
theorem mass_fraction {α:Type} [Fintype α] (S:Finset α) :
    mass S=nn (fraction S):=by
  rw [nn,fraction,mass,← NNReal.coe_inj]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity)]
theorem mass_le {α:Type} [Fintype α] {S:Finset α} {v:ℚ} (h:fraction S≤v) :
    mass S≤nn v:=by
  rw [mass_fraction]
  exact Real.toNNReal_mono (Rat.cast_le.mpr h)
def applyBasis (m:ℕ):(Fin m→E2) ≃ (Fin m→E2):=Equiv.piCongrRight fun _ => basis
def streamBad {m:ℕ} (S:Finset (Fin m→E2)):Finset (Fin m→Digest) :=
  univ.filter fun v => (fun i => expansion (v i))∈S
theorem expansion_mass {m:ℕ} (S:Finset (Fin m→E2)) :
    mass (streamBad S)=mass S:=by
  let P:=fun w => applyBasis m w∈S
  have hs:(univ.filter P).map (applyBasis m).toEmbedding=S:=by
    ext w
    simp [P]
  change mass (univ.filter fun v:Fin m→Digest => P (fun i => low (v i)))=_
  rw [mass_low m P]
  unfold mass
  exact congrArg (fun c:ℕ => c / (Fintype.card (Fin m→E2):ℝ≥0))
    ((card_map (applyBasis m).toEmbedding).symm.trans (congrArg card hs))
def gate (t:Ticket):Finset Digest :=
  univ.filter fun d => ProjectedParser.low64 d < cutoff t
theorem gate_mass (t:Ticket) :
    mass (gate t)=(cutoff t:ℝ≥0) / 2^64:=by
  have ht:cutoff t≤2^64:=(ticket_checked t).2.2.2.2.1.le
  simp only [mass,gate,ProjectedShort.gate_eq,ProjectedTerminal.gate_card ht,fintype_card_digest]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring
def directBad (t:Ticket) (S:Finset E2):Finset Digest :=
  univ.filter fun d => ProjectedParser.low64 d < cutoff t∧scalarValue d∈S
theorem direct_mass (t:Ticket) (S:Finset E2) :
    mass (directBad t S)=(cutoff t:ℝ≥0) / 2^64 * mass S:=by
  have ht:cutoff t≤2^64:=(ticket_checked t).2.2.2.2.1.le
  have hs:directBad t S=ProjectedTerminal.carryBad (cutoff t) S:=by
    simp only [directBad,scalarValue,ProjectedShort.gate_eq,ProjectedTerminal.carryBad]
  rw [hs,mass,ProjectedTerminal.carry_card ht,fintype_card_digest,mass,card_E2]
  push_cast
  rw [div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity)]
  ring
theorem direct_charge (t:Ticket) {S:Finset E2} (h:fraction S≤raw t) :
    mass (directBad t S) + (logCap:ℝ≥0) / 2^256≤1856 / (2048 * 2^128):=by
  rw [direct_mass]
  exact fresh_bound t (mass_le h) le_rfl
theorem expanded_charge (t:Ticket) {m:ℕ} {S:Finset (Fin m→E2)}
    (h:fraction S≤raw t) :
    mass (gate t ×ˢ streamBad S) + (logCap:ℝ≥0) / 2^256≤1856 / (2048 * 2^128):=by
  rw [mass_prod,gate_mass,expansion_mass]
  exact fresh_bound t (mass_le h) le_rfl
end
end Lvm6.ProjectedCoins
