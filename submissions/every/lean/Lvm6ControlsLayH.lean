-- New for every H(0) (Δ5 C4, test only): controls for C4's layout and guard twins (`Lvm6NodeSlotsH` …
-- `Lvm6VGuardH`). Not imported by any verifier module.
import Lvm6VGuardH
import Lvm6P17Memo
import Lvm6P17MemoS
import Lvm6NodeLanes
import Lvm6P17MemoH
import Lvm6P17MemoSH

/-!
# Controls for the H(0) layout and guard twins (Δ5 C4)

* **`BITS` classes.** `posSpec6H` reads the H(0) stream lane of its draw, which is the leader's lane less the
  920 lanes the H(0) tree removes before the openings: positive `posSpec6H_wc_shift` (each opening, each answer
  lane, draw 0), negative `posSpec6H_wc_ne` (it is not the leader's lane). The class geometry is the leader's:
  `nDrawsH_eq`, `usedBitsH_eq`, `posOutH_eq` (the H(0) openings keep `t`, `per` and `h`; only `pd0` moves).
* **`KSAliasH`.** Positive `ksTH_stack` (`Lvm6NodeKSH`), `ksTH_md` (C3); negative `ksAlias_not_H`: a memory meeting
  the leader's `KSAlias` (digest row 3,020) need not meet `KSAliasH` (row `Bh − 1 = 2,966`).
* **`laneWalk` at the H(0) schedule.** Negative `laneWalk_HSched_leaderPlan`: the H(0) schedule over the leader's
  plan fails. (`laneChkH`, its positive `laneChkH_P17H` and the negative `laneWalkH_leaderSched` went with
  `Lvm6NodeLanesH` at the Δ6 swap: the H(0) ship does not run the lane check.)
* **`pSFH`, `nodeLayB3CH`, `staticOk6HC`.** Their positives are the equalities `pSFH_eq`, `nodeLayB3CH_eq` and
  `staticOk6HC_ok`. Values that need a run of the circuit builder (the pointer `pSH layQ6 ⟨nK, 0⟩ = 1,650,878`
  against the leader's `1,655,612`, the 846 PoW blocks against 892, the 1,008 QLT entries against 1,052) are
  compiled-evaluation evidence in the defence; the start-up guard on the H(0) data is gate G5.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm6.Q LeanVM.Parameters

/-- **Positive** (geometry): each H(0) opening has the leader's draws. -/
theorem nDrawsH_eq : ∀ k < 3, nDrawsH k = nDraws k := by
  unfold nDrawsH nDraws
  rw [opensP17H_eq, opensP17_eq]
  decide +kernel

/-- **Positive** (geometry): each H(0) opening uses the leader's answer bits per draw. -/
theorem usedBitsH_eq : ∀ k < 3, usedBitsH k = usedBits k := by
  unfold usedBitsH usedBits
  rw [opensP17H_eq, opensP17_eq]
  decide +kernel

/-- **Positive** (geometry): the H(0) bit outputs are the leader's cells, on every opening, draw and answer bit. -/
theorem posOutH_eq :
    ((List.range 3).all fun k ↦ (List.range (nDrawsH k)).all fun q ↦ (List.range 128).all fun n ↦
      posOutH k q n == posOut k q n) = true := by
  unfold posOutH posOut usedBitsH usedBits nDrawsH bitBase6
  rw [opensP17H_eq, opensP17_eq]
  decide +kernel

/-- **Positive** (`posSpec6H`): draw 0 of each H(0) opening reads the leader's stream lane less 920 (the lanes
the H(0) tree removes before the openings). -/
theorem posSpec6H_wc_shift : ∀ k < 3, ∀ l < 2, (posSpec6H k l).wc 0 + 920 = (posSpec6 k l).wc 0 := by
  unfold posSpec6H posSpec6 P6
  rw [opensP17H_eq, opensP17_eq, Lvm6.planOfH_P17H_eq, Lvm6.planOf_P17_eq]
  decide +kernel

/-- **Negative** (`posSpec6H`): it does not read the leader's lane. -/
theorem posSpec6H_wc_ne : (posSpec6H 0 0).wc 0 ≠ (posSpec6 0 0).wc 0 := by
  have := posSpec6H_wc_shift 0 (by decide) 0 (by decide)
  omega

/-- **Negative** (`KSAliasH`): the leader's alias fact (digest row 3,020) does not give the H(0) one (row 2,966). -/
theorem ksAlias_not_H : ∃ (v : ℕ → FK) (X Yl : ℕ → ℕ → K), KSAlias v X Yl ∧ ¬ KSAliasH v X Yl := by
  let Yl : ℕ → ℕ → K := fun _ r ↦ if r = 3020 then 1 else 0
  let v : ℕ → FK := fun n ↦ if mdC ≤ n ∧ n < mdC + 4 then FK.ofBF64 1 else FK.ofBF64 0
  have hm : mdC = 1089536 := by unfold mdC ksC; decide
  have hxs : xsC = 1048576 := by unfold xsC ksC; decide
  have hys : ysC = 1081344 := by unfold ysC ksC; decide
  have hx : ∀ r < 912, ∀ l < 17, ¬ (mdC ≤ xsC + 17 * r + l ∧ xsC + 17 * r + l < mdC + 4) := by
    intro r hr l hl; rw [hm, hxs]; omega
  have hy : ∀ r < 449, ∀ l < 4, ¬ (mdC ≤ ysC + 4 * r + l ∧ ysC + 4 * r + l < mdC + 4) := by
    intro r hr l hl; rw [hm, hys]; omega
  have hyl : ∀ r < 400, ∀ l < 4,
      ¬ (mdC ≤ ysC + 4 * 2 ^ 10 + 4 * r + l ∧ ysC + 4 * 2 ^ 10 + 4 * r + l < mdC + 4) := by
    intro r hr l hl; rw [hm, hys]; omega
  refine ⟨v, fun _ _ ↦ 0, Yl, ⟨fun r hr l hl ↦ ?_, fun r hr l hl ↦ ?_, fun r hr l hl ↦ ?_, fun l hl ↦ ?_⟩, ?_⟩
  · simp only [v, hx r hr l hl, ↓reduceIte]
  · simp only [v, Yl, hy r hr l hl, ↓reduceIte, show 3072 + r ≠ 3020 by omega]
  · simp only [v, Yl, hyl r hr l hl, ↓reduceIte, show 3584 + r ≠ 3020 by omega]
  · simp only [v, Yl, show mdC ≤ mdC + l ∧ mdC + l < mdC + 4 by omega, ↓reduceIte, and_self]
  · intro h
    have e := congrArg FK.toBF64 (h.md 0 (by decide))
    have hB0 : Bh = 2967 := Lvm6.Q.blocks_P17H.2.2
    have hB : Bh - 1 ≠ 3020 := by rw [hB0]; decide
    simp only [v, Yl, show mdC ≤ mdC + 0 ∧ mdC + 0 < mdC + 4 by omega, ↓reduceIte, hB, FK.toBF64_ofBF64] at e
    exact one_ne_zero e

end Lvm6.Node.Dep

namespace Lvm6.Node

open Lvm6.Q (planOf planOfH bOff6 lens6)

/-- **Negative** (`laneChkH`): over the leader's plan, the H(0) schedule fails the walk. -/
theorem laneWalk_HSched_leaderPlan :
    laneWalk P17.levs (sched6H P17H) lens2 (off2 / 8 + 5) off2 0 (off2 / 8 + 5) = false := by
  unfold lens2 off2
  rw [Lvm6.planOf_P17_eq, Lvm6.sched6H_P17H_eq]
  decide +kernel

end Lvm6.Node
