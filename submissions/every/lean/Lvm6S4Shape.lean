-- New for M-s1 (S4, package WP1 of `directions/M-x2/DESIGN.md`); M-s3 folded its levels (`V.levs17`), core
-- (`V.s63coreMulti`) and shape (`P17`) into the originals. What is left: the level-0 row index at Mask24.
import Lvm6Place

/-!
# The S4 level-0 row index `rowIdx24` (M-s1, WP1)

S4 frees three of the stack's half-slots (21, 22, 23; `Lvm6.place17`), so the level-0 leaf carries 24 lanes
(192 B) instead of 27 (216 B). The levels, the core and the shape are now `V.levs17`, `V.s63coreMulti` and `P17`
themselves (M-s3). `Whir.rowIdx24` (the level-0 lane map at Mask24, the prover's `X2_LIVE24` order) replaces
`rowIdx` when the WHIR readers switch (package WP4).
-/

set_option autoImplicit false

namespace Lvm6.Whir

/-- **Level 0's lane map at Mask24**: a bijection `0..31 → 0..31` placing the 8 identically-zero half-slots
`{31, 23, 22, 21, 15, 13, 11, 9}` at the 8 leading padding indices `0..7` and the 24 live half-slots in descending
order `[30..24, 20..16, 14, 12, 10, 8, 7..0]` (the prover's `X2_LIVE24`) at indices `8..31` of
`List.replicate 8 0 ++ leaf24`. -/
@[inline] def rowIdx24 (s : ℕ) : ℕ :=
  if s < 8 then 31 - s
  else if s < 16 then
    if s % 2 = 0 then 23 - (s - 8) / 2
    else 7 - (s - 9) / 2
  else if s < 21 then 35 - s
  else if s < 24 then 24 - s
  else if s < 31 then 38 - s
  else if s = 31 then 0
  else s

theorem rowIdx24_lt {s : ℕ} (hs : s < 32) : rowIdx24 s < 32 := by
  unfold rowIdx24
  split_ifs <;> omega

/-- `rowIdx24` is a bijection of `0..31`, the zero half-slots land on `0..7`, the live ones in `X2_LIVE24`'s
order on `8..31`. -/
theorem rowIdx24_table :
    ((List.range 32).map rowIdx24).Perm (List.range 32) ∧
    [31, 23, 22, 21, 15, 13, 11, 9].map rowIdx24 = [0, 1, 2, 3, 4, 5, 6, 7] ∧
    [30, 29, 28, 27, 26, 25, 24, 20, 19, 18, 17, 16, 14, 12, 10, 8, 7, 6, 5, 4, 3, 2, 1, 0].map rowIdx24 =
      (List.range 24).map (· + 8) := by
  decide +kernel

end Lvm6.Whir

#print axioms Lvm6.Whir.rowIdx24_table
