import FourCheckpointWeights
import FourCheckpointPivot
import SixCheckpointShape

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open Lvm.E2V Finset

private theorem chi_congr_bounded (a b : ℕ → Bool) (eq : ∀ j < 1600, a j = b j)
    {j : ℕ} (hj : j < 1600) : chiB a j = chiB b j := by
  rw [chiB, chiB, eq j hj, eq _ (keccakAlong_lt 1 hj), eq _ (keccakAlong_lt 2 hj)]

private theorem chi_inj_bounded (a b : ℕ → Bool) (eq : ∀ j < 1600, chiB a j = chiB b j)
    {j : ℕ} (hj : j < 1600) : a j = b j := by
  rw [← cross_chi a j, ← cross_chi b j, crossBit, crossBit, eq j hj,
    eq _ (keccakAlong_lt 1 hj), chi_congr_bounded _ _ eq (keccakAlong_lt 2 hj)]

private theorem linear_inj_bounded (a b : ℕ → Bool) (eq : ∀ j < 1600, Lb a j = Lb b j)
    {p : ℕ} (hp : p < 1600) : a p = b p := by
  let w (j : ℕ) : E2 := if p = j then 1 else 0
  have ha := weighted_bits w a
  have hb := weighted_bits w b
  have eqw : ∀ j ∈ range 1600, (inverseRoundWeights w).getD j 0 * bitF (Lb a j) =
      (inverseRoundWeights w).getD j 0 * bitF (Lb b j) :=
    fun j hj ↦ by rw [eq j (mem_range.mp hj)]
  have out := ha.symm.trans ((sum_congr rfl eqw).trans hb)
  simp only [w, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, hp, ite_true] at out
  cases h₀ : a p <;> cases h₁ : b p <;> simp_all [bitF]

/-- Equality of two Keccak rounds implies equality of their 25 input words. -/
theorem round_injective (rc : UInt64) : Function.Injective (fun a ↦ Keccak.round a rc) := by
  intro a b eq
  have post (j : ℕ) (hj : j < 1600) : chiB (Lb (sbit a)) j = chiB (Lb (sbit b)) j := by
    have e := congrArg (fun v ↦ sbit v j) eq
    simp only [sbit_round _ _ hj, roundB] at e
    cases iotaB rc j <;> simpa using e
  have pre (j : ℕ) (hj : j < 1600) : sbit a j = sbit b j :=
    linear_inj_bounded _ _ (fun _ hk ↦ chi_inj_bounded _ _ post hk) hj
  apply Vector.ext
  intro l hl
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have e := pre (64*l+z) (by omega)
  simpa only [sbit_lane _ _ hz, lane_eq _ hl] using e

/-- This inverse is used in the proof specification. The verifier evaluates weights. -/
noncomputable def roundPerm (rc : UInt64) : KeccakState ≃ KeccakState :=
  letI : Finite UInt64 := Finite.of_injective UInt64.toFin (fun _ _ h ↦ UInt64.toFin_inj.mp h)
  letI : Finite KeccakState := Finite.of_injective (fun a : KeccakState ↦ fun i : Fin 25 ↦ a[i])
    (fun _ _ h ↦ Vector.ext fun j hj ↦ congrFun h ⟨j,hj⟩)
  Equiv.ofBijective (fun a ↦ Keccak.round a rc)
    ⟨round_injective rc, Finite.surjective_of_injective (round_injective rc)⟩

/-- State after undoing the last two rounds of a six-round segment. -/
noncomputable def backTwo (start : ℕ) (v : KeccakState) : KeccakState :=
  (roundPerm (keccakRC.getD (start+4) 0)).symm
    ((roundPerm (keccakRC.getD (start+5) 0)).symm v)

theorem meet_iff (s : ℕ) (hs : s + 6 ≤ 24) (a b : KeccakState) :
    roundsFrom s 4 a = backTwo s b ↔ roundsFrom s 6 a = b := by
  have h5 := @roundsFrom_succ s 5 (by omega) a
  have h4 := @roundsFrom_succ s 4 (by omega) a
  rw [backTwo, Equiv.eq_symm_apply, Equiv.eq_symm_apply, h5, h4]
  rfl

/-- The four starts and the claimed output determine all four segment comparisons. -/
def checkpoint (h : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K) (m x : ℕ) : KeccakState :=
  if m < 4 then inState h col m x else Vector.ofFn fun l ↦ K.lane (Y l x)

def MeetValid (h : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K) : Prop :=
  ∀ m < 4, ∀ x < 2 ^ h, roundsFrom (6*m) 4 (checkpoint h col Y m x) =
    backTwo (6*m) (checkpoint h col Y (m+1) x)

/-- A zero middle-state difference on every segment implies the contracted row output. -/
theorem meet_out {h : ℕ} {col : ℕ → K} {Y : ℕ → ℕ → K} (valid : MeetValid h col Y) :
    Lvm.KG.OutRel h 25 col Y := by
  intro l hl x hx
  have segment : ∀ m ≤ 4, roundsFrom 0 (6*m) (inState h col 0 x) = checkpoint h col Y m x := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have step := (meet_iff (6*m) (by omega) _ _).mp (valid m (by omega) x hx)
      have join := Six.roundsFrom_add 0 (6*m) 6 (by omega) (inState h col 0 x)
      simp only [Nat.zero_add] at join
      rw [show 6*(m+1) = 6*m+6 by omega, ← join, ih (by omega), step]
  rw [Six.keccakF_eq_roundsFrom24, ← show 6*4 = 24 by decide, segment 4 (by decide)]
  simp [checkpoint, laneWord, lane_eq _ hl, ofLane_lane]

end Lvm6.KBB.Four
