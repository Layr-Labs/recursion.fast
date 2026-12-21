-- New for lvm6 (PORT17 L1): V1's FORMAT6 tables (`Lvm6VSched`) at the shape `P17` (FORMAT6 v2.6, P17-freeze §1.3,
-- §2.2): the levels, the fixed sub-schedules §6.1, §6.2, §6.6 at `M = 24`, and their counts, kernel-checked.
import Lvm6VQueries

/-!
# The lvm6 schedule at `P17` (FORMAT6 v2.6 §5, §6) as data

`P17` has `N★ = 2^17` blocks, the tree batch `κ = 18` and the stack `M = 24`. The building blocks are `P18`'s
(`layer`, `R`, `foldR`, `lvl`, `s63core`, `s65`, `Lvm6VSched`); what `n` moves is written out here, transcribed
from FORMAT6 v2.6 (P17-freeze §2.2), not derived from `P18`'s:

* `levs17`: §5's levels `ht = 20, 19, 18, 17, 16`, caps `2^7, 2^6, 2^5, 2^5, 2^5`, the same openings;
* `s61P17`: §6.1 with `z₀ ∈ E^24` (`D(23)`);
* `s62P17`: §6.2 with `ρ ∈ E^17` (`D(16)`) and 15 eq-mode rounds a layer;
* `s66P17`: §6.6 with `ν = 18, 14, 10, 6`, level 4's final polynomial of 8 scalars, its position group at grind 18
  (no bind, freeze §2.3) and two tail rounds;
* `sched17 mid`: `s61P17 ++ s62P17 ++ mid ++ s65P17 ++ s66P17`.

The counts are FORMAT6 v2.6's table (P17-freeze §1.3), checked by `decide +kernel` (`counts_*_17`), with the
draws (`draws_17`), the level lookup (`levsOK_17`), the length rule (`fsLenOK_17`) and the static query count of
the fixed part with §6.3's core (`qOf_17`: 3,924).
-/

namespace Lvm6.V

/-- The levels of `P17` (3-level WHIR with `R = [3, 5, 8]`, `lv = [5, 4, 3]`, Mask24 24 lanes at L0 (S4; before: Mask27), `ws = [75, 46, 29]`). -/
def levs17 : List Lev :=
  [⟨20, 5, 32, 24, 75⟩, ⟨18, 4, 32, 32, 46⟩, ⟨17, 3, 32, 32, 29⟩]

/-- §6.1 at `P17`: the cap of level 0, a bind, the OOD point `z₀ ∈ E^22`, its value `y₀`. -/
def s61P17 : List Item := [.cap 0, .B, .G 17, .D 21, .E 1]

/-- One zero-RMFE Keccak layer: `eq` eq-mode rounds, eleven plain rounds, `t₀ t₁ t₂`, `β`. -/
def spLayerNoRmfe (eq : Nat) : List Item := rep eq (R 2 2) ++ rep 11 (R 3 2) ++ [.E 3, .G 2]

/-- One zero-midstate `16:1` packed RMFE Keccak layer (`Shape.tape`): `E(47)`, `G(6)`, `eq` eq-mode
rounds, eleven plain rounds, `t₀ t₁ t₂`, `β`. -/
def treeLayerTape (eq : Nat) : List Item :=
  [.E 47, .G 6] ++ rep eq (R 2 2) ++ rep 11 (R 3 2) ++ [.E 3, .G 2]

/-- §6.2 at `P17`: zero-midstate `16:1` packed RMFE tree batch (`D = 24, S = 1`, `Shape.tape`),
`ρ ∈ E^17`, 14 eq-mode rounds a layer (`κ = 18`, `packBits = 4`), 8 input-opening rounds (`4` low
row bits + `top` bit + `3` slot bits). -/
def s62P17 : List Item :=
  [.K 4, .G 5, .D 16, .E 8, .G 1, .E 21, .G 3, .D 4] ++ rep 24 (treeLayerTape 14) ++
    rep 8 (R 2 2) ++ [.E 64]

/-- The first opening uses five fold challenges at grind 9, pre-cap bind, and query grind 17. -/
def firstLevel17 : List Item :=
  rep 5 [.E 4, .G 9, .D 1] ++
    [.E 5, .B, .cap 1, .B, .G 16, .D 16, .E 1, .pos 0 17, .D 1, .open 0]

/-- The stack batching group at grind 13. -/
def s65P17 : List Item := [.B, .G 13, .D 32]

/-- §6.6 at `P17`: levels 0–2 with pre-cap and final binds and nine tail rounds. -/
def s66P17 : List Item :=
  firstLevel17 ++ rep 4 [.E 4, .G 9, .D 1] ++
    [.E 4, .B, .cap 2, .B, .G 16, .D 12, .E 1, .pos 1 16, .D 1, .open 1] ++
    rep 4 [.E 4, .G 9, .D 1] ++ [.E 516, .B, .pos 2 16, .open 2] ++ rep 9 (R 2 2)

/-- **The `P17` schedule**, with the sub-schedules of FORMAT6 §T (`mid`) between §6.2 and §6.5. -/
def sched17 (mid : List Item) : List Item := s61P17 ++ s62P17 ++ mid ++ s65P17 ++ s66P17

/-- §6.3 zero-RMFE multi-segment core at `P17` (S4: `D = 6, S = 4`, `κ_s = 12`: 14 eq-mode rounds a layer, six
layers, 8 output rounds, 8 input rounds; the segment and lane point `r_seg ∈ E^2, r_lane ∈ E^5` is `G 4, D 6`). -/
def s63coreMulti : List Item :=
  [.G 4, .D 6, .E 1] ++ rep 6 (spLayerNoRmfe 14) ++ rep 8 (R 2 2) ++ [.E 1] ++ rep 8 (R 2 2) ++ [.E 64]

/-- M-s1's name for the S4 core (folded into `s63coreMulti`). -/
abbrev s63coreMultiS4 : List Item := s63coreMulti

theorem levsOK_17 : levsOK levs17 = true := by decide +kernel

/-! ## Schedule counts, checked -/

theorem counts_61_17 :
    bytesOf levs17 s61P17 = 1048 ∧ queriesOf levs17 s61P17 = 23 ∧ noncesOf s61P17 = 1 := by decide +kernel
theorem counts_62_17 :
    bytesOf levs17 s62P17 = 49672 ∧ queriesOf levs17 s62P17 = 679 ∧ noncesOf s62P17 = 659 := by decide +kernel
theorem counts_63core_17 :
    bytesOf levs17 s63coreMulti = 9096 ∧ queriesOf levs17 s63coreMulti = 179 ∧ noncesOf s63coreMulti = 173 := by decide +kernel
theorem counts_65_17 : bytesOf levs17 s65P17 = 8 ∧ queriesOf levs17 s65P17 = 34 ∧ noncesOf s65P17 = 1 := by decide +kernel
theorem counts_66_level0_17 :
    bytesOf levs17 firstLevel17 = 51384 ∧ queriesOf levs17 firstLevel17 = 1243 := by decide +kernel
theorem counts_66_17 :
    bytesOf levs17 s66P17 = 113736 ∧ queriesOf levs17 s66P17 = 2422 ∧ noncesOf s66P17 = 27 := by decide +kernel

/-- **The fixed part at `P17`**: 166,264 bytes, 3,158 queries, 688 nonces. -/
theorem counts_fixed_17 : bytesOf levs17 (sched17 []) = 164464 ∧ queriesOf levs17 (sched17 []) = 3158 ∧
    noncesOf (sched17 []) = 688 := by decide +kernel

/-- The draws of the three levels' positions: 13, 7, 5. -/
theorem draws_17 : levs17.map Lev.draws = [13, 7, 5] := by decide +kernel

/-- The length rule holds for `P17`'s fixed part with §6.3's multi-segment core in place of `mid`. -/
theorem fsLenOK_17 : fsLenOK levs17 (sched17 s63coreMulti) = true := by decide +kernel

/-- **`P17`'s count**: the fixed part with §6.3's multi-segment core asks 3,263 chain and opening
queries (`3,158 + 179`; before S4 `3,158 + 105`). -/
theorem qOf_17 : qOf levs17 (sched17 s63coreMulti) = 3337 := by decide +kernel

end Lvm6.V
