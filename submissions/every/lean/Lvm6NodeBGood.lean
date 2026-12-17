-- New for H6 (shape B, helper L1d): the node relation `Good_B` of a shape-B stack (the extractor's "good candidate"
-- at shape B), at the deployed instance `base6.Ti` and L3's doubled tables `V.tabsB`. Imported by L1e (SIB) and by
-- the node theorem (`Lvm6NodeBThm`).
import Lvm6VTwBTabs
import Lvm6PhBTySpec
import Lvm6PhBProg

/-!
# `Good_B`: what a good shape-B stack satisfies

* `tabsB_τ`: every doubled table is at most `2^6` high (so `≤ LB.μ`).
* `toPairB q`: the candidate pair of a B stack (`C_main` = the B stack, `2^23` words; `C_rec` unused, zero).
* **`Good_B x q := ∃ pB, pB.length = phiVarsE ∧ SGoodB q ∧ TGoodB base6.Ti (pwAOf base6.Ti x) (pwBOf base6.Ti x pB)
  V.tabsB tabsB_τL pB (toPairB q) ∧ AccOkA base6.Ti (accFix x)`** (`p_B` is a transcript value, not in `x`).
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast LeanVM.Parameters LeanVM.Protocol Lvm Lvm.M3 Lvm6.Ty

/-- The deployed tables are at most `2^6` high. -/
theorem base6_mbT_τ : ∀ t ∈ V.base6.Ti.mbT, t.τ ≤ Lvm6.Node.Mb.mbτMax := by
  have e : V.base6.Ti = Lvm6.Node.Ti.tiOfL Lvm6.Node.LayQ.layQ6 :=
    Lvm6.Node.Ti.tiOfLM_eq _ rfl
  rw [e, Lvm6.Node.Ti.tiOfL_mbT]
  exact Lvm6.Node.Mb.mbTOf6_τ _ _ _

/-- **The doubled tables' heights** (`relocTabB` keeps `τ`). -/
theorem tabsB_τ : ∀ t ∈ V.tabsB, t.τ ≤ Lvm6.Node.Mb.mbτMax := by
  intro t ht
  rcases List.mem_append.mp ht with h | h <;>
  · obtain ⟨t0, h0, rfl⟩ := List.mem_map.mp h
    exact base6_mbT_τ t0 h0

theorem tabsB_τL : ∀ t ∈ V.tabsB, t.τ ≤ PhB.LB.μ :=
  fun t ht ↦ (tabsB_τ t ht).trans (by decide)

/-- **The candidate pair of a B stack** (`C_rec` is not read by the doubled tables: every column is on `C_main`). -/
def toPairB (q : Stack) : Column 23 × Column 18 := (colOf 23 q, colOf 18 fun _ ↦ 0)

/-- **The node relation of a shape-B stack** at header `x`: some `p_B` (43 entries) such that the two-half sponge
relation holds, both copies' wiring relations (copy B's public words at `y_B = Φ_Q(p_B)`) and the doubled mini-bus
hold on the candidate pair, and `acc_A` holds at `Φ_Q`. -/
def Good_B (x : Hdr) (q : Stack) : Prop :=
  ∃ pB : List E2, pB.length = phiVarsE ∧ SPB.SGoodB q ∧
    PhB.TGoodB V.base6.Ti (PhB.pwAOf V.base6.Ti x) (PhB.pwBOf V.base6.Ti x pB) V.tabsB tabsB_τL pB (toPairB q) ∧
    PhB.AccOkA V.base6.Ti (V.accFix x)

end Lvm6.NodeB
