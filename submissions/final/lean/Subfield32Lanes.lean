-- New for lvm6 (WP W1). The deployed reading of a level's commitment (FORMAT6 v2.2.1 §5 "Lanes",
-- "Level-0 leaf", "Level i ≥ 1 leaf"): the word of commitment `i` as lanes (level 0: the `K` word
-- `63 − s` of the verifier's 64-word row for slot `s`; levels `≥ 1`: lane `u` is the `E2` value of
-- words `2u, 2u+1`), the fold of an opened row by the rounds (`foldRowE`, the pointwise
-- `foldsQ`), and the verifier's values `valsE`/`fvE` with the read facts the ladder asks for
-- (`MidOK.hread`, `MidOK.hstab`, `FinOK.hread`). After leanVM `Whir/Sound/State.lean`
-- (`lanesOf`, `laneO`, `foldRow_eq`) @ fdb317982.
import Subfield32Code
import Subfield32Low5

/-!
# Lanes of a commitment (W1)

* `laneVal z row s`: lane `s` of an opened row (`z = true` at level 0).
* `wordE z i cs`: **the word of commitment `i`** of the commitments `cs`, on `m` lane variables
  (lane index `bitsToNat u`, low bit first), position `p` read at `p mod 2^ht`.
* `foldRowE x j rs L`: the lanes `L` folded by `j` rounds at the point `x`; `foldsQ_eq_foldRowE`.
* `valsE`, `fvE`: the folded row at each queried position (minus the high part at a mid level);
  `hread_valsE`, `hread_fvE`, `wordE_append`.
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  Lvm6.Subfield32.Whir Finset

/-- Unpack `u32` lane `63 - s` (`< 2^32`) from `32` packed `u64` words of a level-0 leaf (`256 B` `2p` L0). -/
def lane32Bits (row : List K) (s : ℕ) : ℕ :=
  let k := 63 - s
  let w := (row.getD (k / 2) 0).toBitVec.toNat
  if k % 2 = 0 then w % 2 ^ 32 else (w / 2 ^ 32) % 2 ^ 32

theorem lane32Bits_lt (row : List K) (s : ℕ) : lane32Bits row s < 2 ^ 32 := by
  unfold lane32Bits
  dsimp only
  split_ifs <;> exact Nat.mod_lt _ (by norm_num)

/-- **Lane `s` of an opened row**: level 0 (`z = true`) unpacks packed `u32` lane `63 - s` directly into
`Subfield32.low ⊂ K ⊂ E2` via `Subfield32.point`; later levels (`z = false`) read `E2` from words `2s, 2s + 1`. -/
noncomputable def laneVal (z : Bool) (row : List K) (s : ℕ) : E2 :=
  if z then algebraMap K E2 (Lvm6.Subfield32.point (lane32Bits row s))
  else ⟨row.getD (2 * s) 0, row.getD (2 * s + 1) 0⟩

/-- **The word of commitment `i`**, on `m` lane variables, `2^h` positions. -/
noncomputable def wordE (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) : Wd E2 (2 ^ h) m :=
  fun u p ↦ match cs[i]? with
    | some c => laneVal z (c.2.2 ((p : ℕ) % 2 ^ c.1)) (bitsToNat u)
    | none => 0

/-- **Unconditional `Subfield32.low` membership at level 0**: every entry of `wordE true` lies in
`algebraMap K E2 '' Subfield32.low` for EVERY adversarial commitment `cs`. -/
theorem wordE_true_mem_low (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) (u : Fin m → Bool) (p : Fin (2 ^ h)) :
    ∃ a : K, a ∈ Lvm6.Subfield32.low ∧ wordE true i m h cs u p = algebraMap K E2 a := by
  unfold wordE
  cases cs[i]? with
  | none => exact ⟨0, Lvm6.Subfield32.low.zero_mem, by simp⟩
  | some c =>
    exact ⟨Lvm6.Subfield32.point (lane32Bits (c.2.2 ((p : ℕ) % 2 ^ c.1)) (bitsToNat u)),
      Lvm6.Subfield32.point_mem (lane32Bits_lt _ _), by simp [laneVal]⟩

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

/-! ## Parameterized `nLanes`-lane Subfield32 reading for 2-level `1-SP` (`92` lanes `368 B` / `160` lanes `640 B`) -/

/-- Unpack `u32` lane `nLanes - 1 - s` (`< 2^32`) from `⌈nLanes / 2⌉` packed `u64` words of a level-0 leaf
(`0` for padded lanes `s ≥ nLanes`). Supports `nLanes = 92` (`46 u64 = 368 B` `3p` L0) and `nLanes = 160`
(`80 u64 = 640 B` `5p` `Mask160` L0). -/
def lane32BitsN (nLanes : ℕ) (row : List K) (s : ℕ) : ℕ :=
  if s < nLanes then
    let k := nLanes - 1 - s
    let w := (row.getD (k / 2) 0).toBitVec.toNat
    if k % 2 = 0 then w % 2 ^ 32 else (w / 2 ^ 32) % 2 ^ 32
  else 0

theorem lane32BitsN_lt (nLanes : ℕ) (row : List K) (s : ℕ) : lane32BitsN nLanes row s < 2 ^ 32 := by
  unfold lane32BitsN
  by_cases h : s < nLanes
  · simp only [h, ↓reduceIte]
    split_ifs <;> exact Nat.mod_lt _ (by norm_num)
  · simp [h]

/-- Generalized lane reader for 2-level WHIR: level 0 (`z = true`) unpacks `nLanes` active `u32` lanes into
`Subfield32.low ⊂ K ⊂ E2` (padded lanes `≥ nLanes` read `0`); level 1 (`z = false`) reads `E2` pairs. -/
noncomputable def laneValN (nLanes : ℕ) (z : Bool) (row : List K) (s : ℕ) : E2 :=
  if z then algebraMap K E2 (Lvm6.Subfield32.point (lane32BitsN nLanes row s))
  else ⟨row.getD (2 * s) 0, row.getD (2 * s + 1) 0⟩

/-- Word of commitment `i` for parameterized active L0 lane count `nLanes`. -/
noncomputable def wordE2L (nLanes : ℕ) (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) : Wd E2 (2 ^ h) m :=
  fun u p ↦ match cs[i]? with
    | some c => laneValN nLanes z (c.2.2 ((p : ℕ) % 2 ^ c.1)) (bitsToNat u)
    | none => 0

/-- Unconditional `Subfield32.low` membership at level 0 for any `nLanes` (`92` or `160`). -/
theorem wordE2L_true_mem_low (nLanes i m h : ℕ) (cs : List (ℕ × ℕ × Word)) (u : Fin m → Bool) (p : Fin (2 ^ h)) :
    ∃ a : K, a ∈ Lvm6.Subfield32.low ∧ wordE2L nLanes true i m h cs u p = algebraMap K E2 a := by
  unfold wordE2L
  cases cs[i]? with
  | none => exact ⟨0, Lvm6.Subfield32.low.zero_mem, by simp⟩
  | some c =>
    exact ⟨Lvm6.Subfield32.point (lane32BitsN nLanes (c.2.2 ((p : ℕ) % 2 ^ c.1)) (bitsToNat u)),
      Lvm6.Subfield32.point_mem (lane32BitsN_lt _ _ _), by simp [laneValN]⟩

theorem wordE2L_append (nLanes : ℕ) (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) (c : ℕ × ℕ × Word)
    (hl : cs.length = i + 1) : wordE2L nLanes z i m h (cs ++ [c]) = wordE2L nLanes z i m h cs := by
  funext u p
  simp only [wordE2L, List.getElem?_append_left (by omega : i < cs.length)]

/-- Mid-level folded values for parameterized `nLanes`. -/
noncomputable def valsE2L (nLanes : ℕ) (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneValN nLanes z (rowAt rows k) (bitsToNat v)) lane0 - (highF κ ℓ hi).eval (domE h hh (ps k))

/-- Final-level folded values for parameterized `nLanes`. -/
noncomputable def fvE2L (nLanes : ℕ) (z : Bool) (h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneValN nLanes z (rowAt rows k) (bitsToNat v)) lane0

theorem hread_valsE2L (nLanes : ℕ) (z : Bool) (i h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows) (hi : List E2) :
    valsE2L nLanes z h ℓ κ hh rs hi ps rows = fun k ↦
      foldsQ (domE h hh) ℓ rs (wordE2L nLanes z i (0 + ℓ) h (commits h₀)) lane0 (ps k) -
        (highF κ ℓ hi).eval (domE h hh (ps k)) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := rowAt_of_answer hans k
  rw [valsE2L, foldsQ_eq_foldRowE, hrow]
  congr 2
  funext v
  simp only [wordE2L, hc]

theorem hread_fvE2L (nLanes : ℕ) (z : Bool) (i h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows) :
    fvE2L nLanes z h ℓ hh rs ps rows = fun k ↦
      foldsQ (domE h hh) ℓ rs (wordE2L nLanes z i (0 + ℓ) h (commits h₀)) lane0 (ps k) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := rowAt_of_answer hans k
  rw [fvE2L, foldsQ_eq_foldRowE, hrow]
  congr 1
  funext v
  simp only [wordE2L, hc]

end Lvm6.Subfield32.Deployed
