import LvmParams
/-!
# The `C_main` layout of stage S2GM (lvm2 RFZ-T: the one shared definition)
Every module that needs where a fixed block of `C_main` sits, or `C_main`'s size `2^ν_main`, reads it here;
`docs/lvm2/tools/layout_lint.py` fails on a layout literal anywhere else. The prover's mirror is
`prover/src/lvm/layout.rs` (same generator). The theorems at the end tie these numbers to `LvmParams`
(`P20`, `P8`) and check each block's alignment and fit, so a re-freeze that moves one but not the other
fails here. Offsets are in `K` words.
**S2GM (lvm2 roll 11, M′: `C_rec` merged into `C_main`).** There is one commitment. `C_rec`'s old content is
`C_main`'s **stream block `S`** (`2^nuRec` words, aligned): column `c` at `S + c·2^recRowsLog` (`c < 17`: the `KS`
message lanes `M_l`, all `2^ksLog` rows, the rows from the split being the old `X` rows), `σ'` at
`S + 17·2^recRowsLog`. So `X` is no block of its own: `xOff = S + ksSplit`, column `l` at `+ l·2^recRowsLog`.
`KS`'s `Y` lanes 14–24 (`KSY2`, 11 lanes of `2^ksLog`) and the mini-bus's columns (`freeLo`) follow `σ'` inside `S`.
-/
namespace Lvm.CMain
/-- The stage these numbers are for. -/
def stage : String := "S2GM"
/-! ## `P20` (S2GM) -/
/-- `C_main` has `2^nu20` words at `P20`. -/
abbrev nu20 : Nat := 23
/-- The stream block `S` has `2^nuRec20` words at `P20` (M′: no `C_rec`; `S` holds its old content). -/
abbrev nuRec20 : Nat := 19
/-- the 4-lane digest-output cube (`D_l[i]`, lane `l` at `+ l·2^logN`):
`2^22` words at 0·2^20. -/
abbrev dOff20 : Nat := 0
/-- the typed committed region (roll 8, B1: `z`'s committed words, B1-K's layout `LvmTypedLayQ`):
`2^20` words at 4·2^20. -/
abbrev tOff20 : Nat := 4194304
/-- the `KS` block (`KS` slots: `in` 0–24, `mid` 25–49, `Y` lanes 0–13 at 50–63):
`2^19` words at 5·2^20. -/
abbrev ksOff20 : Nat := 5242880
/-- the stream block `S` (M′: the 17 `KS` message columns `M_l` at `+ l·2^14`, `σ'` at `+ 17·2^14`):
`2^19` words at 5,767,168. -/
abbrev sOff20 : Nat := 5767168
/-- the `X` rows (`KS` rows `≥ 7,680`'s messages): rows `7,680 … 8,191` of `S`'s columns, column `l` at
`+ l·2^14`, `2^9` rows: from 5,774,848. -/
abbrev xOff20 : Nat := 5774848
/-- `KS`'s `Y` lanes 14–24, lane `14 + c` at `+ c·2^ksLog` (inside `S`, after `σ'`):
11 lanes of `2^13` words at 6,053,888. -/
abbrev ksY2Off20 : Nat := 6053888
/-- The first word of the recursion tables' region (the mini-bus's columns, inside `S`). -/
abbrev freeLo20 : Nat := 6144000
/-! ### `P20`'s small shape (SH2-Z, CR-DES §1.4): the logical layout of a step with `n ≤ 2^18`
Logical word `w` is physical word `2·w` of the `2^nu20`-word commitment (odd words zero). Every block above `D`
is the big one's less `3·2^20`. -/
/-- The small shape's logical `C_main` has `2^nu20s` words. -/
abbrev nu20s : Nat := 22
/-- The small shape's `log n` bound: a step is small iff `n ≤ 2^smallLogN20`. -/
abbrev smallLogN20 : Nat := 18
/-- small shape, logical: the 4-lane digest-output cube (`D_l[i]`, lane `l` at `+ l·2^smallLogN20`):
`2^20` words at 0·2^18. -/
abbrev dOff20s : Nat := 0
/-- small shape, logical: the typed committed region: `2^20` words at 4·2^18. -/
abbrev tOff20s : Nat := 1048576
/-- small shape, logical: the `KS` block: `2^19` words at 8·2^18. -/
abbrev ksOff20s : Nat := 2097152
/-- small shape, logical: the stream block `S`: `2^19` words at 10·2^18. -/
abbrev sOff20s : Nat := 2621440
/-- small shape, logical: the `X` rows of `S`'s columns: from 2,629,120. -/
abbrev xOff20s : Nat := 2629120
/-- small shape, logical: `KS`'s `Y` lanes 14–24: at 2,908,160. -/
abbrev ksY2Off20s : Nat := 2908160
/-- small shape, logical: the first word of the recursion tables' region. -/
abbrev freeLo20s : Nat := 2998272
/-! ## `P8` (S2GM) -/
/-- `C_main` has `2^nu8` words at `P8`. -/
abbrev nu8 : Nat := 23
/-- The stream block `S` has `2^nuRec8` words at `P8`. -/
abbrev nuRec8 : Nat := 19
/-- the 4-lane digest-output cube: `2^11` words at 0·2^9. -/
abbrev dOff8 : Nat := 0
/-- the typed committed region: `2^20` words at 4,194,304. -/
abbrev tOff8 : Nat := 4194304
/-- the `KS` block: `2^20` words at 5,242,880. -/
abbrev ksOff8 : Nat := 5242880
/-- the stream block `S`: `2^19` words at 6,291,456. -/
abbrev sOff8 : Nat := 6291456
/-- the `X` rows (`KS` rows `≥ 15,360`'s messages) of `S`'s columns, column `l` at `+ l·2^14`, `2^10` rows:
from 6,306,816. -/
abbrev xOff8 : Nat := 6306816
/-- `KS`'s `Y` lanes 14–24 (inside `S`): 11 lanes of `2^14` words at 6,586,368. -/
abbrev ksY2Off8 : Nat := 6586368
/-- The first word of the recursion tables' region (inside `S`). -/
abbrev freeLo8 : Nat := 6766592
/-! ## `P20U` (stage `S2GU`, lvm2 U-TAPE; added by hand: `refreeze2.py` has no `S2GU` stage)
`KS` is merged into the tape: the `KS` block and `KSY2` are gone. The stream block `S` moves down to the old `KS`
block's place; above it the **`Y` block** (`2^18` words, 32 slots of `2^13`: `KS13`'s `Y` lane `l` at
`+ l·2^13`, `l < 25`), then the mini-bus's columns from `free_lo`, which must end by lane 46 (`46·2^17` words: the
root leaves carry 46 words, 368 B, 3 permutations). The small shape moves every block from `T` up by `3·2^20`, as
`S2GM`. -/
/-- `S2GU`'s stream block `S` (`2^19` words; the 17 message columns `M_l` at `+ l·2^14`, `σ'` at `+ 17·2^14`): at
`5·2^20`. -/
abbrev sOffU20 : Nat := 5242880
/-- `S2GU`'s `X` rows (`KS13` rows `≥ 7,680`'s messages) of `S`'s columns: from 5,250,560. -/
abbrev xOffU20 : Nat := 5250560
/-- `S2GU`'s `Y` block (`2^18` words, `Y` lane `l` at `+ l·2^13`, `l < 25`): at 5,767,168. -/
abbrev yOffU20 : Nat := 5767168
/-- `S2GU`'s first word of the recursion tables' region: after the `Y` block's 25 lanes. -/
abbrev freeLoU20 : Nat := 5971968
/-- `S2GU`'s end of the occupied words: 46 root-leaf lanes of `2^17` words. -/
abbrev occEndU20 : Nat := 6029312
/-- small shape, logical: `S2GU`'s stream block `S`. -/
abbrev sOffU20s : Nat := 2097152
/-- small shape, logical: `S2GU`'s `X` rows. -/
abbrev xOffU20s : Nat := 2104832
/-- small shape, logical: `S2GU`'s `Y` block. -/
abbrev yOffU20s : Nat := 2621440
/-- small shape, logical: `S2GU`'s first word of the recursion tables' region. -/
abbrev freeLoU20s : Nat := 2826240
/-- `P20U`, both shapes: `D` and `T` as `S2GM`; `S` aligned to `2^19` right after `T`, `X` at `S + 7,680` (aligned to
`2^9`), the `Y` block aligned to `2^18` right after `S`, `free_lo` after its 25 lanes and below the 46-lane end; the
small shape is the big one less `3·2^20` from `T` up, so both table regions start at the same offset mod `2^20`. -/
theorem factsU20 : tOff20 + 2 ^ 20 = sOffU20 ∧ sOffU20 % 2 ^ 19 = 0 ∧ xOffU20 = sOffU20 + 7680 ∧
    xOffU20 % 2 ^ 9 = 0 ∧ sOffU20 + 2 ^ 19 = yOffU20 ∧ yOffU20 % 2 ^ 18 = 0 ∧
    freeLoU20 = yOffU20 + 25 * 2 ^ 13 ∧ freeLoU20 ≤ occEndU20 ∧ occEndU20 = 46 * 2 ^ 17 ∧
    sOffU20 - sOffU20s = 3 * 2 ^ 20 ∧ xOffU20 - xOffU20s = 3 * 2 ^ 20 ∧ yOffU20 - yOffU20s = 3 * 2 ^ 20 ∧
    freeLoU20 - freeLoU20s = 3 * 2 ^ 20 ∧ tOff20 - tOff20s = 3 * 2 ^ 20 ∧
    tOff20s + 2 ^ 20 = sOffU20s ∧ freeLoU20s ≤ 2 ^ nu20s ∧
    freeLoU20 % 2 ^ 20 = freeLoU20s % 2 ^ 20 := by
  decide +kernel
/-- `P20 small shape`: every logical block aligned to its size, below the next one, inside the logical `C_main`;
the logical `C_main` is half the physical one; the two table regions start at the same offset mod `2^20` (so
table blocks of at most `2^20` words get the same alignment padding in both shapes). -/
theorem facts20s : dOff20s % 2 ^ 20 = 0 ∧ dOff20s + 2 ^ 20 ≤ tOff20s ∧
    tOff20s % 2 ^ 20 = 0 ∧ tOff20s + 2 ^ 20 ≤ ksOff20s ∧
    ksOff20s % 2 ^ 19 = 0 ∧ ksOff20s + 2 ^ 19 ≤ sOff20s ∧
    sOff20s % 2 ^ 19 = 0 ∧ xOff20s = sOff20s + 7680 ∧ xOff20s % 2 ^ 9 = 0 ∧
    sOff20s + 17 * 2 ^ 14 + 2 ^ 10 ≤ ksY2Off20s ∧ ksY2Off20s % 2 ^ 13 = 0 ∧
    ksY2Off20s + 11 * 2 ^ 13 ≤ freeLo20s ∧ freeLo20s ≤ sOff20s + 2 ^ 19 ∧
    sOff20s + 2 ^ 19 ≤ 2 ^ nu20s ∧
    nu20s + 1 = nu20 ∧
    freeLo20 % 2 ^ 20 = freeLo20s % 2 ^ 20 := by
  decide +kernel
/-- `P20`: `ν_main`, `ν_rec` (the stream block's variables) as in `LvmParams`; every block aligned to its size and
below the next one; `KSY2` and the tables' region inside `S`, after `σ'`. -/
theorem facts20 : P20.nuMain = nu20 ∧
    P20.nuRec = nuRec20 ∧
    dOff20 % 2 ^ 22 = 0 ∧ dOff20 + 2 ^ 22 ≤ tOff20 ∧
    tOff20 % 2 ^ 20 = 0 ∧ tOff20 + 2 ^ 20 ≤ ksOff20 ∧
    ksOff20 % 2 ^ 19 = 0 ∧ ksOff20 + 2 ^ 19 ≤ sOff20 ∧
    sOff20 % 2 ^ 19 = 0 ∧ xOff20 = sOff20 + 7680 ∧ xOff20 % 2 ^ 9 = 0 ∧
    sOff20 + 17 * 2 ^ 14 + 2 ^ 10 ≤ ksY2Off20 ∧ ksY2Off20 % 2 ^ 13 = 0 ∧
    ksY2Off20 + 11 * 2 ^ 13 ≤ freeLo20 ∧ freeLo20 ≤ sOff20 + 2 ^ 19 ∧
    sOff20 + 2 ^ 19 ≤ 2 ^ nu20 := by
  decide +kernel
/-- `P8`: the same checks (`KS14`: `KS` `2^20`, `X` from row 15,360 of `S`'s columns, `KSY2` lanes of `2^14`). -/
theorem facts8 : P8.nuMain = nu8 ∧
    P8.nuRec = nuRec8 ∧
    dOff8 % 2 ^ 11 = 0 ∧ dOff8 + 2 ^ 11 ≤ tOff8 ∧
    tOff8 % 2 ^ 20 = 0 ∧ tOff8 + 2 ^ 20 ≤ ksOff8 ∧
    ksOff8 % 2 ^ 20 = 0 ∧ ksOff8 + 2 ^ 20 ≤ sOff8 ∧
    sOff8 % 2 ^ 19 = 0 ∧ xOff8 = sOff8 + 15360 ∧ xOff8 % 2 ^ 10 = 0 ∧
    sOff8 + 17 * 2 ^ 14 + 2 ^ 10 ≤ ksY2Off8 ∧ ksY2Off8 % 2 ^ 14 = 0 ∧
    ksY2Off8 + 11 * 2 ^ 14 ≤ freeLo8 ∧ freeLo8 ≤ sOff8 + 2 ^ 19 ∧
    sOff8 + 2 ^ 19 ≤ 2 ^ nu8 := by
  decide +kernel
end Lvm.CMain
