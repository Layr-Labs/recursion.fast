import PackedBundle0063Part1
import LvmKeccakRmfeLit

/-!
# QA1: the RMFE constants as literals (`rmfeProject`, `rmfeEmbed`, kernel-checked)

Values of `ref/loopir.py` (`RMFE_PROJECT`, `RMFE_EMBED`, leanVM `keccak.rs:25-46`), equal to
`F`'s computed lists. `F`'s `rmfe` (`LvmDecideKeccak`) and the verifier language's
(`Verifier.rmfe`, `LvmVCore`) have the same definition: `rmfe_eq_V` proves them equal piece by
piece, without evaluating either, so the kernel evaluates `rmfe` once, in
`KeccakGkr.rmfeProject_eq` (`LvmKeccakRmfeLit`), and `rmfeProject_eq`, `rmfeEmbed_eq` here (and
`Lvm.VEq.rmfeProject_eq`, `rmfeEmbed_eq`) are read off it.
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm LeanVM.Protocol

/-! ## `F`'s embedding is the verifier language's, piece by piece -/

theorem bitLength_eq_V : Lvm.bitLength = Verifier.bitLength := rfl

theorem productBits_eq_V : Lvm.productBits = Verifier.productBits := rfl

theorem rmfeFactors_eq_V : Lvm.rmfeFactors = Verifier.rmfeFactors := rfl

theorem carrylessAux_eq_V : Lvm.carrylessAux = Verifier.carrylessAux := by
  funext fuel a b out
  induction fuel generalizing a b out with
  | zero => rfl
  | succ n ih => simp only [Lvm.carrylessAux, Verifier.carrylessAux, ih]

theorem carryless_eq_V : Lvm.carryless = Verifier.carryless := by
  funext a b; simp only [Lvm.carryless, Verifier.carryless, carrylessAux_eq_V]

theorem carrylessDivmodAux_eq_V : Lvm.carrylessDivmodAux = Verifier.carrylessDivmodAux := by
  funext fuel f q a
  induction fuel generalizing q a with
  | zero => rfl
  | succ n ih => simp only [Lvm.carrylessDivmodAux, Verifier.carrylessDivmodAux, ih, bitLength_eq_V]

theorem carrylessDivmod_eq_V : Lvm.carrylessDivmod = Verifier.carrylessDivmod := by
  funext a f
  simp only [Lvm.carrylessDivmod, Verifier.carrylessDivmod, carrylessDivmodAux_eq_V, bitLength_eq_V]

theorem bitParity_eq_V : Lvm.bitParity = Verifier.bitParity := by
  funext n; simp only [Lvm.bitParity, Verifier.bitParity, bitLength_eq_V]

theorem rmfeModulus_eq_V : Lvm.rmfeModulus = Verifier.rmfeModulus := by
  unfold Lvm.rmfeModulus Verifier.rmfeModulus; rw [rmfeFactors_eq_V, carryless_eq_V]; rfl

theorem rmfeFactor_eq_V : Lvm.rmfeFactor = Verifier.rmfeFactor := by
  funext m f b
  simp only [Lvm.rmfeFactor, Verifier.rmfeFactor, carryless_eq_V, carrylessDivmod_eq_V, bitParity_eq_V,
    productBits_eq_V, bitLength_eq_V]

/-- `F`'s `rmfe` is `Verifier.rmfe`. -/
theorem rmfe_eq_V : Lvm.rmfe = Verifier.rmfe := by
  unfold Lvm.rmfe Verifier.rmfe; rw [rmfeFactor_eq_V, rmfeModulus_eq_V, rmfeFactors_eq_V, productBits_eq_V]

end Lvm.Q1
