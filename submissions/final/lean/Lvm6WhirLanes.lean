-- New for lvm6 (WP W1). The deployed reading of a level's commitment (FORMAT6 v2.2.1 §5 "Lanes",
-- "Level-0 leaf", "Level i ≥ 1 leaf"): the word of commitment `i` as lanes (level 0: the `K` word
-- `63 − s` of the verifier's 64-word row for slot `s`; levels `≥ 1`: lane `u` is the `E2` value of
-- words `2u, 2u+1`), the fold of an opened row by the rounds (`foldRowE`, the pointwise
-- `foldsQ`), and the verifier's values `valsE`/`fvE` with the read facts the ladder asks for
-- (`MidOK.hread`, `MidOK.hstab`, `FinOK.hread`). After leanVM `Whir/Sound/State.lean`
-- (`lanesOf`, `laneO`, `foldRow_eq`) @ fdb317982.
import Lvm6WhirCode

/-!
# Lanes of a commitment (W1)

* `laneVal z row s`: lane `s` of an opened row (`z = true` at level 0).
* `wordE z i cs`: **the word of commitment `i`** of the commitments `cs`, on `m` lane variables
  (lane index `bitsToNat u`, low bit first), position `p` read at `p mod 2^ht`.
* `foldRowE x j rs L`: the lanes `L` folded by `j` rounds at the point `x`; `foldsQ_eq_foldRowE`.
* `valsE`, `fvE`: the folded row at each queried position (minus the high part at a mid level);
  `hread_valsE`, `hread_fvE`, `wordE_append`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir Finset

/-- Bijection `0..31 → 0..31` placing the 5 identically-zero half-slots `{9, 11, 13, 15, 31}`
at the 5 leading padding indices `{0, 1, 2, 3, 4}` and the 27 live half-slots in descending order
`[30..16, 14, 12, 10, 8, 7..0]` at indices `{5..31}` of `List.replicate 5 0 ++ leaf27`. -/
@[inline] def rowIdx (s : ℕ) : ℕ :=
  if s < 18 then 63 - s
  else if s < 32 then
    if (31 - s) % 4 < 2 then 2 + 2 * ((31 - s) / 4) + (31 - s) % 4
    else 40 + 2 * ((31 - s) / 4) + ((31 - s) % 4 - 2)
  else if s < 62 then 71 - s
  else if s < 64 then 63 - s
  else s

theorem rowIdx_lt {s : ℕ} (hs : s < 64) : rowIdx s < 64 := by
  unfold rowIdx
  split_ifs <;> omega

/-- Control (positive): `rowIdx` permutes `0..63`. -/
theorem rowIdx_perm : ((List.range 64).map rowIdx).Perm (List.range 64) := by decide

/-- Control (positive): the 54 live quarter-slots land on `10..63`, in descending order. -/
theorem rowIdx_live :
    [61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38,
     37, 36, 35, 34, 33, 32, 29, 28, 25, 24, 21, 20, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5,
     4, 3, 2, 1, 0].map rowIdx = List.range' 10 54 := by decide

/-- Control (negative): the 10 masked quarter-slots land on the padding `0..9`, not on a live word. -/
theorem rowIdx_masked : [63, 62, 31, 30, 27, 26, 23, 22, 19, 18].map rowIdx = List.range 10 := by decide

/-- **Lane `s` of an opened row**: level 0 reads `K` word `rowIdx s` (packing the 10 zero quarter-slots
`{63, 62, 31, 30, 27, 26, 23, 22, 19, 18}` into indices `0..9` and the 54 live quarter-slots in descending
order into `10..63`), later levels the `E2` value of words `2s, 2s + 1` (low limb first). -/
noncomputable def laneVal (z : Bool) (row : List K) (s : ℕ) : E2 :=
  if z then algebraMap K E2 (row.getD (rowIdx s) 0) else ⟨row.getD (2 * s) 0, row.getD (2 * s + 1) 0⟩

/-- Control (negative): a masked quarter-slot reads the zero padding, whatever the 54 live words are. -/
theorem laneVal_masked (r : List K) : laneVal true (List.replicate 10 0 ++ r) 63 = 0 := by
  simp [laneVal, rowIdx]

/-- Control (positive): live quarter-slot `0` reads the last live word, `r[53]`. -/
theorem laneVal_live0 (r : List K) (hr : r.length = 54) :
    laneVal true (List.replicate 10 0 ++ r) 0 = algebraMap K E2 (r.getD 53 0) := by
  simp [laneVal, rowIdx, List.getD_eq_getElem?_getD, List.getElem?_append_right, hr]

/-- **The word of commitment `i`**, on `m` lane variables, `2^h` positions. -/
noncomputable def wordE (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) : Wd E2 (2 ^ h) m :=
  fun u p ↦ match cs[i]? with
    | some c => laneVal z (c.2.2 ((p : ℕ) % 2 ^ c.1)) (bitsToNat u)
    | none => 0

theorem wordE_append (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) (c : ℕ × ℕ × Word)
    (hl : cs.length = i + 1) : wordE z i m h (cs ++ [c]) = wordE z i m h cs := by
  funext u p
  simp only [wordE, List.getElem?_append_left (by omega : i < cs.length)]

/-- **The lanes folded by `j` rounds** at the point `x`. -/
def foldRowE {m : ℕ} (x : E2) : (j : ℕ) → List (Rnd E2) → ((Fin (m + j) → Bool) → E2) →
    ((Fin m → Bool) → E2)
  | 0, _, L => L
  | j + 1, rs, L => foldRowE x j rs.tail fun u ↦
      L (Fin.cons true u) + ((rs.headD default).α + (rs.headD default).β * x) * L (Fin.cons false u)

theorem foldsQ_eq_foldRowE {n m : ℕ} (dom : Fin n ↪ E2) :
    ∀ (j : ℕ) (rs : List (Rnd E2)) (Q : Wd E2 n (m + j)) (u : Fin m → Bool) (x : Fin n),
      foldsQ dom j rs Q u x = foldRowE (dom x) j rs (fun v ↦ Q v x) u
  | 0, _, _, _, _ => rfl
  | j + 1, rs, Q, u, x => foldsQ_eq_foldRowE dom j rs.tail _ u x

/-- The row of position `k` among the opened rows. -/
def rowAt {t : ℕ} (rows : List (List K)) (k : Fin t) : List K := rows.getD k []

/-- **The verifier's values at a mid level**: each opened row folded by the rounds, minus the high
part at its point. -/
noncomputable def valsE (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneVal z (rowAt rows k) (bitsToNat v)) lane0 - (highF κ ℓ hi).eval (domE h hh (ps k))

/-- **The verifier's values at the final level**: each opened row folded by the rounds. -/
noncomputable def fvE (z : Bool) (h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneVal z (rowAt rows k) (bitsToNat v)) lane0

/-- The opened rows are the committed rows at the positions. -/
theorem rowAt_of_answer {h₀ : List Ev} {i h t : ℕ} {ps : Fin t → Fin (2 ^ h)}
    {rows : List (List K)} (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows)
    (k : Fin t) : ∃ c, (commits h₀)[i]? = some c ∧ rowAt rows k = c.2.2 ((ps k : ℕ) % 2 ^ c.1) := by
  unfold answer at hans
  cases hc : (commits h₀)[i]? with
  | none => rw [hc] at hans; exact absurd hans (by simp)
  | some c =>
    rw [hc] at hans
    simp only [Option.map_some, Option.some.injEq] at hans
    refine ⟨c, rfl, ?_⟩
    rw [rowAt, ← hans]
    simp

/-- **`MidOK.hread`** for the deployed values. -/
theorem hread_valsE (z : Bool) (i h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows) (hi : List E2) :
    valsE z h ℓ κ hh rs hi ps rows = fun k ↦
      foldsQ (domE h hh) ℓ rs (wordE z i (0 + ℓ) h (commits h₀)) lane0 (ps k) -
        (highF κ ℓ hi).eval (domE h hh (ps k)) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := rowAt_of_answer hans k
  rw [valsE, foldsQ_eq_foldRowE, hrow]
  congr 2
  funext v
  simp only [wordE, hc]

/-- **`FinOK.hread`** for the deployed values. -/
theorem hread_fvE (z : Bool) (i h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows) :
    fvE z h ℓ hh rs ps rows = fun k ↦
      foldsQ (domE h hh) ℓ rs (wordE z i (0 + ℓ) h (commits h₀)) lane0 (ps k) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := rowAt_of_answer hans k
  rw [fvE, foldsQ_eq_foldRowE, hrow]
  congr 1
  funext v
  simp only [wordE, hc]

end Lvm6.Whir
