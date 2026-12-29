import ProjectedSwitchCarry
import ProjectedCoins
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset ProjectedMatrix.Puncture
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
open ProjectedSampling ProjectedLedger RecursionFast
open scoped NNReal
open LeanVM.Protocol.Verifier
open ProjectedScalar (fraction)
open ProjectedCoins
def badPoints (S:Finset Row):Finset (Fin 32→E2):=(collide S).map order.symm.toEmbedding
theorem points_out {S:Finset Row} {v:Fin 32→E2} (h:v∉badPoints S) :
    order v∉collide S:=by
  intro he
  exact h (mem_map.mpr ⟨order v,he,order.symm_apply_apply v⟩)
theorem binding_fraction {r:Middle} (hr:Valid r) (Y:Partial) :
    fraction (badPoints (candidates r Y))≤raw .binding:=by
  have hs:=collision_bound (list_size hr Y)
  rw [fraction,badPoints,card_map,Fintype.card_fun,Fintype.card_fin]
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))
  change _≤(bin 3367 2:ℚ) * ((16:ℚ) / q)^2
  rw [bin_eq,card_E2]
  unfold q
  push_cast
  ring_nf
  exact le_rfl
theorem carry_fraction {r:Middle} (hr:Valid r) (Y:Partial) (R:Outer)
    (w:Row) (σ:E2) {b:ℕ} (hb:b≤25) (J:Fin b→Site) (y:Fin b→E2)
    (u:Points) (a:E2 × E2) :
    fraction (carryBad r Y R w σ J y u a)≤raw .outerCarry:=by
  rw [fraction,card_E2]
  have h:=carry_count (r:=r) (Y:=Y) (R:=R) (w:=w) (σ:=σ) (J:=J)
    (y:=y) (u:=u) (a:=a) hr hb
  change _≤((27*3367:ℕ):ℚ) / q
  rw [Nat.mul_comm] at h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
def probes (v:Fin 32→Digest):=order (fun i => expansion (v i))
def badTape (S:Finset Row):=streamBad (badPoints S)
theorem tape_out {S:Finset Row} {v:Fin 32→Digest} (h:v∉badTape S) :
    probes v∉collide S:=by
  apply points_out
  simp only [badTape,streamBad,mem_filter,mem_univ,true_and] at h
  exact h
theorem binding_charge {r:Middle} (hr:Valid r) (Y:Partial) :
    mass (gate .binding ×ˢ badTape (candidates r Y)) + (logCap:ℝ≥0)/2^256 ≤
      1856 / (2048 * 2^128) :=
  expanded_charge .binding (binding_fraction hr Y)
theorem carry_charge {r:Middle} (hr:Valid r) (Y:Partial) (R:Outer)
    (w:Row) (σ:E2) {b:ℕ} (hb:b≤25) (J:Fin b→Site) (y:Fin b→E2)
    (u:Points) (a:E2 × E2) :
    mass (directBad .outerCarry (carryBad r Y R w σ J y u a)) + (logCap:ℝ≥0)/2^256 ≤
      1856 / (2048 * 2^128) :=
  direct_charge .outerCarry (carry_fraction hr Y R w σ hb J y u a)
end
end Lvm6.ProjectedSwitch
