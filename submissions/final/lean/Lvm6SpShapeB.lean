-- New for lvm6 shallow sponge GKR (B1): shape B's sponge at depth 6 (4 segments of 6 rounds), its stack
-- constants, and the schedule items of a `2^k`-segment Keccak reduction (`layerK`, `keccakCoreK`). C11: the
-- unpacked reduction's items (`layerItemsU`, `keccakCoreU`), which shape B's schedule now uses.
import Lvm6Format
import Lvm6KSegG

/-!
# Shape B's shallow sponge: constants and items

Shape B's sponge batch runs the Keccak GKR over `gB = SegShape.d6`: `2^2 = 4` segments of 6 rounds,
`sbB = 7` sp-slot bits (`2^7 = 128` sp-slots, `25·4 = 100` written), at `κs = 14` (`2^14` rows), **unpacked**:
one instance per row, the 14 instance coordinates bound by eq rounds (`keccakCoreU`), no RMFE product. P17S's
sponge, its tree batch and `Q` keep 12 rounds × 2 segments and the packed items, `Shape.keccakCore`, which
`keccakCoreK` generalises (`keccakCoreK_v1`).

The stack (`M = 23`, 32 slots of `2^18` words; SPEC-B′ §6):

| words | block |
|---|---|
| `0`, `2^20` | `com` of copy 0, 1 (slots 0–3, 4–7) |
| `xBaseB = 2^21` | `X` (17 lanes × `2^11`) and the mini-bus counts at `cnt0B + 8192·t` (slot 8) |
| `3·2^20` | `Y` (slots 12–13) |
| `14·2^18`, `15·2^18` | `STREAM` of copy 0, 1 |
| `spOffB = 2^22` | `SP` (`2^14` rows × `2^sbB` sp-slots, a `2^21` block; slots 16–23, 16–22.25 written) |

`lanesB = 23` lanes are committed (slots 0–22; a 184-byte level-0 leaf).

* `gStartK`: the grind of the start group (`k + 5` coordinates; `KG.gSegK`'s body);
* **`layerK`**, **`keccakCoreK`**: the items of one layer and of the reduction core;
* `keccakCoreK_v1`: at one segment bit, `keccakCoreK` is `Shape.keccakCore` (the control);
* `keccakCoreK_gB`: at `gB`, the packed core's items in SPEC-B′'s run form;
* **`layerItemsU`**, **`keccakCoreU`**: the items of one unpacked layer and of the unpacked reduction core;
* `keccakCoreU_gB`: at `gB`, the unpacked core's items in run form (shape B's core).
-/

set_option autoImplicit false

namespace Lvm6

open Lvm6.KG (SegShape)

/-- **The grind of the start group** (segment and lane point, `k + 5` coordinates, error `(k + 5)/|E|`):
3 bits while `8·(k + 5) ≤ 7·2^3`, i.e. `k ≤ 2`, else 4. It has the body of G3's `KG.gSegK`
(`Lvm6KHeadG`), so `gStartK = KG.gSegK` holds by `rfl` wherever both are imported; it has its own name so
that `Lvm6FormatP17B` stays outside `Lvm6KHeadG`'s cone and the two never clash. -/
def gStartK (g : SegShape) : ℕ := if g.k ≤ 2 then 3 else 4

/-! ## Items -/

/-- **One layer of a `2^k`-segment reduction of `2^κ` rows**: the pack product and `s`, `κ - 4 + k` eq-mode rounds
(the `κ - 4` pack coordinates and the `k` segment coordinates), the plain position rounds, `t₀ t₁ t₂` and `β`. -/
def layerK (sh : Shape) (κ k : ℕ) : List Item :=
  ([.E sh.prodLen, .G sh.gr.layer] : List Item) ++ rep (κ - 4 + k) (rnd 2 sh.gr.eqR) ++
    rep sh.posRounds (rnd 3 sh.gr.posR) ++ ([.E 3, .G sh.gr.beta] : List Item)

/-- **The reduction core of a `2^k`-segment Keccak GKR** over `2^κ` rows with `2^sb` sp-slots: the segment and lane
point (`k + 5` draws), `c_st`, `d` layers, the middle-state opening (`sb` slot rounds, `c_out`), the input opening
(4 low and `sb` slot rounds; then 64 slices). -/
def keccakCoreK (sh : Shape) (g : SegShape) (sb κ : ℕ) : List Item :=
  ([.G (gStartK g), .D (g.k + 4), .E 1] : List Item) ++ rep g.d (layerK sh κ g.k) ++ rep sb (rnd 2 sh.gr.outR) ++
    ([.E 1] : List Item) ++ rep (4 + sb) (rnd 2 sh.gr.inR) ++ ([.E 64] : List Item)

/-- **The control**: at one segment bit (12 rounds × 2 segments) and 6 sp-slot bits, the `2^k`-segment core is the
shared `Shape.keccakCore` (sponge form, `top = false`). -/
theorem keccakCoreK_v1 (sh : Shape) (κ : ℕ) (hκ : 4 ≤ κ) (h12 : sh.layers = 12) (hs : sh.gr.seg = 3) :
    keccakCoreK sh SegShape.v1 6 κ = sh.keccakCore κ false := by
  have hl : layerK sh κ 1 = sh.layer κ := by
    rw [layerK, Shape.layer, show κ - 4 + 1 = κ - 3 by omega]
  simp only [keccakCoreK, Shape.keccakCore, hl, h12, hs, gStartK, SegShape.v1]
  rfl

/-! ## Shape B's instance -/

/-- **Shape B's sponge GKR**: 4 segments of 6 rounds. -/
def gB : SegShape := SegShape.d6

/-- **Shape B's sp-slot bits**: `2^7 = 128` sp-slots per row, `25·2^2 = 100` written. -/
def sbB : ℕ := 7

/-- **`SP`'s offset**: `2^22` (slot 16), a `2^(14 + sbB) = 2^21` block, selector `2` on 2 bits. -/
def spOffB : ℕ := 2 ^ 22

/-- **`X`'s offset**: `2^21` (slot 8); lane `ℓ`, word `i` at `2^21 + 2^11·ℓ + i`. -/
def xBaseB : ℕ := 2 ^ 21

/-- **The mini-bus counts of copy 0**: `2^21 + 2^16` (slot 8); copy `t` at `cnt0B + 8192·t`. -/
def cnt0B : ℕ := 2 ^ 21 + 2 ^ 16

/-- **Committed lanes of shape B**: slots 0–22 (a 184-byte level-0 leaf). -/
def lanesB : ℕ := 23

/-- The sp-slots hold the 25 input lanes of every segment, and the start group fits grind 3 (`8·7 ≤ 7·2^3`). -/
theorem gB_facts :
    gB.d = 6 ∧ gB.k = 2 ∧ 25 * 2 ^ gB.k ≤ 2 ^ sbB ∧ ¬ 25 * 2 ^ gB.k ≤ 2 ^ (sbB - 1) ∧ gStartK gB = 3 ∧
      8 * (gB.k + 5) ≤ 7 * 2 ^ gStartK gB := by
  decide

/-- The blocks: `SP` is `2^21`-aligned and ends at slot 24; its written sp-slots end in committed slot 22; `X` and the
two count regions sit in slot 8 below `Y`'s slot 12. -/
theorem layoutB_facts :
    spOffB % 2 ^ (14 + sbB) = 0 ∧ spOffB / 2 ^ (14 + sbB) = 2 ∧ spOffB + 2 ^ (14 + sbB) = 24 * 2 ^ 18 ∧
      spOffB + 25 * 2 ^ gB.k * 2 ^ 14 ≤ lanesB * 2 ^ 18 ∧ xBaseB / 2 ^ 18 = 8 ∧ xBaseB + 17 * 2 ^ 11 ≤ cnt0B ∧
      cnt0B + 8192 + 8192 ≤ 9 * 2 ^ 18 ∧ 8 * lanesB = 184 := by
  decide

/-- **The packed core at `gB` in run form** (SPEC-B′ §3; shape B's schedule now uses `keccakCoreU`, whose run form
is `keccakCoreU_gB`): `G(3) D(6) E(1)`, 6 × [`E(47) G(gr.layer)`, 12 eq rounds, 11 position rounds,
`E(3) G(gr.beta)`], 7 slot rounds, `E(1)`, 11 input rounds, `E(64)`. -/
theorem keccakCoreK_gB (sh : Shape) (κ : ℕ) (hκ : κ = 14) :
    keccakCoreK sh gB sbB κ =
      ([.G 3, .D 6, .E 1] : List Item) ++
        rep 6 (([.E sh.prodLen, .G sh.gr.layer] : List Item) ++ rep 12 (rnd 2 sh.gr.eqR) ++
          rep sh.posRounds (rnd 3 sh.gr.posR) ++ ([.E 3, .G sh.gr.beta] : List Item)) ++
        rep 7 (rnd 2 sh.gr.outR) ++ ([.E 1] : List Item) ++ rep 11 (rnd 2 sh.gr.inR) ++ ([.E 64] : List Item) := by
  subst hκ
  rfl

/-! ## The unpacked reduction (shape B) -/

/-- **One unpacked layer of a `2^k`-segment reduction of `2^κ` rows** (one instance per row, no pack product):
`κ + k` eq-mode rounds (the `κ` instance coordinates and the `k` segment coordinates), the plain position rounds,
`t₀ t₁ t₂` and `β`. -/
def layerItemsU (sh : Shape) (κ k : ℕ) : List Item :=
  rep (κ + k) (rnd 2 sh.gr.eqR) ++ rep sh.posRounds (rnd 3 sh.gr.posR) ++ ([.E 3, .G sh.gr.beta] : List Item)

/-- **The unpacked reduction core of a `2^k`-segment Keccak GKR** over `2^κ` rows with `2^sb` sp-slots: the segment
and lane point (`k + 5` draws), `c_st`, `d` unpacked layers, the middle-state opening (`sb` slot rounds, `c_out`),
the input opening (`sb` slot rounds, no instance rounds; then 64 slices). -/
def keccakCoreU (sh : Shape) (g : SegShape) (sb κ : ℕ) : List Item :=
  ([.G (gStartK g), .D (g.k + 4), .E 1] : List Item) ++ rep g.d (layerItemsU sh κ g.k) ++
    rep sb (rnd 2 sh.gr.outR) ++ ([.E 1] : List Item) ++ rep sb (rnd 2 sh.gr.inR) ++ ([.E 64] : List Item)

/-- **Shape B's unpacked core in run form**: `G(3) D(6) E(1)`, 6 × [16 eq rounds (14 instance + 2 segment), 11
position rounds, `E(3) G(gr.beta)`], 7 slot rounds, `E(1)`, 7 input rounds, `E(64)`. -/
theorem keccakCoreU_gB (sh : Shape) (κ : ℕ) (hκ : κ = 14) :
    keccakCoreU sh gB sbB κ =
      ([.G 3, .D 6, .E 1] : List Item) ++
        rep 6 (rep 16 (rnd 2 sh.gr.eqR) ++ rep sh.posRounds (rnd 3 sh.gr.posR) ++
          ([.E 3, .G sh.gr.beta] : List Item)) ++
        rep 7 (rnd 2 sh.gr.outR) ++ ([.E 1] : List Item) ++ rep 7 (rnd 2 sh.gr.inR) ++ ([.E 64] : List Item) := by
  subst hκ
  rfl

end Lvm6
