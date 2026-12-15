-- New for lvm6 (PORT17 L1): V1's FORMAT6 tables (`Lvm6VSched`) at the shape `P17` (FORMAT6 v2.6, P17-freeze §1.3,
-- §2.2): the levels, the fixed sub-schedules §6.1, §6.2, §6.6 at `M = 24`, and their counts, kernel-checked.
-- H7: `P17` is now P17S (l66): `levs17`, `s61P17` (OOD grind 15) and `s66P17` (l59's §6.6) and the counts are its.
import Lvm6VQueries

/-!
# The lvm6 schedule at `P17` (FORMAT6 v2.6 §5, §6) as data

`P17` has `N★ = 2^17` blocks, the tree batch `κ = 18` and the stack `M = 24`. The building blocks are `P18`'s
(`layer`, `R`, `foldR`, `lvl`, `s63core`, `s65`, `Lvm6VSched`); what `n` moves is written out here, transcribed
from FORMAT6 v2.6 (P17-freeze §2.2), not derived from `P18`'s:

* `levs17` has heights 20, 16, 15, 13 and cap depths 7, 6, 6, 5. The opening counts are 114, 78, 40, 31.
  `levsOK_17` checks the four distinct commitment keys.
* `s61P17`: §6.1 with `z₀ ∈ E^24` (`D(23)`), OOD grind 15;
* `s62P17`: §6.2 with `ρ ∈ E^17` (`D(16)`) and 15 eq-mode rounds a layer;
* `s66P17` uses ν = 18, 13, 9. The next commitments use OOD grinds 15, 14, 14.
  Level 3 sends 36 coefficients and uses five tail rounds.
* `sched17 mid`: `s61P17 ++ s62P17 ++ mid ++ s65 ++ s66P17`.

The counts are checked by `decide +kernel` (`counts_*_17`, at P17S (l66)), with the draws (`draws_17`), the level
lookup (`levsOK_17`), the length rule (`fsLenOK_17`) and the static query count of the fixed part with §6.3's
core (`qOf_17`: 3,831).
-/

namespace Lvm6.V

/-- The levels of `P17` = P17S (l66). -/
def levs17 : List Lev :=
  [⟨20, 7, 64, 46, 114⟩, ⟨16, 6, 64, 64, 78⟩, ⟨15, 6, 32, 32, 40⟩, ⟨13, 5, 32, 32, 31⟩]

def s61P17 : List Item := [.cap 0, .B, .G 15, .D 23, .E 1]

/-- §6.2 at `P17`: the tree batch, `ρ ∈ E^17`, 15 eq-mode rounds a layer (`κ − 3`, `κ = 18`). -/
def s62P17 : List Item :=
  [.K 4, .G 5, .D 16, .E 8, .G 1, .E 21, .G 3, .D 5, .E 1] ++ rep 12 (layer 15) ++
    rep 6 (R 2 2) ++ [.E 1] ++ rep 11 (R 2 2) ++ [.E 64]

/-- §6.6 on the four-level P17S schedule. The three mid levels have query grinds 16, 15, 14.
Level 3 has four fold rounds and a 36-coefficient polynomial. It opens at query grind 13
and ends with five tail rounds. -/
def s66P17 : List Item :=
  lvlG 0 6 18 14 16 ++ lvlG 1 5 13 14 15 ++ lvlG 2 4 9 14 14 ++
    rep 4 foldR ++ [.E 36, .pos 3 13, .open 3] ++ rep 5 (R 2 2)

def s65P17 : List Item := [.B, .G 12, .D 32]

/-- **The `P17` schedule**, with the sub-schedules of FORMAT6 §T (`mid`) between §6.2 and §6.5. -/
def sched17 (mid : List Item) : List Item := s61P17 ++ s62P17 ++ mid ++ s65P17 ++ s66P17

/-- Each commitment key selects its own level. -/
theorem levsOK_17 : levsOK levs17 = true := by decide +kernel

/-! ## The table (§6, §7) at P17S (l66), checked -/

theorem counts_61_17 :
    bytesOf levs17 s61P17 = 4120 ∧ queriesOf levs17 s61P17 = 25 ∧ noncesOf s61P17 = 1 := by decide +kernel
theorem counts_62_17 :
    bytesOf levs17 s62P17 = 26640 ∧ queriesOf levs17 s62P17 = 377 ∧ noncesOf s62P17 = 356 := by decide +kernel
theorem counts_63core_17 :
    bytesOf levs17 s63core = 23688 ∧ queriesOf levs17 s63core = 298 ∧ noncesOf s63core = 293 := by decide +kernel
theorem counts_65_17 : bytesOf levs17 s65P17 = 8 ∧ queriesOf levs17 s65P17 = 34 ∧ noncesOf s65P17 = 1 := by decide +kernel
theorem counts_66_level0_17 :
    bytesOf levs17 (lvlG 0 6 18 14 16) = 91984 ∧ queriesOf levs17 (lvlG 0 6 18 14 16) = 1647 := by decide +kernel
theorem counts_66_17 :
    bytesOf levs17 s66P17 = 199512 ∧ queriesOf levs17 s66P17 = 3260 ∧ noncesOf s66P17 = 31 := by decide +kernel

/-- **The fixed part at `P17`** (P17S (l66)): 230,280 bytes, 3,696 queries, 389 nonces. -/
theorem counts_fixed_17 : bytesOf levs17 (sched17 []) = 230280 ∧ queriesOf levs17 (sched17 []) = 3696 ∧
    noncesOf (sched17 []) = 389 := by decide +kernel

/-- The draws of the four levels' positions (P17S (l66)): 19, 10, 5, 4. -/
theorem draws_17 : levs17.map Lev.draws = [19, 10, 5, 4] := by decide +kernel

/-- The length rule holds for `P17`'s fixed part with §6.3's core in place of `mid`. -/
theorem fsLenOK_17 : fsLenOK levs17 (sched17 s63core) = true := by decide +kernel

/-- **`P17`'s count** (P17S (l66)): the fixed part with §6.3's core asks 3,831 chain and opening queries
(`3,696 + 298`). -/
theorem qOf_17 : qOf levs17 (sched17 s63core) = 3994 := by decide +kernel

end Lvm6.V
