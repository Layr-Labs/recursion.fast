-- New for the H(0) position stage: the lanes at the `z` point, the stage's host family over its nine rounds (six
-- cubic `z` rounds on today's position family, three quadratic slot rounds), and the pivot's algebra.
import Lvm6KHSlot

/-!
# The H(0) stage's family and the pivot's algebra

* **Lanes.** `laneW w rz l` (the verifier's 25 lane weights at the `z` point `rz`) and `laneX T P s c rz l` (the
  prover's lane values); `FXF_lanes`: after the six `z` rounds today's position family is `laneSum`.
* **The host family** `FHF` over the stage's nine rounds: today's `FXF … 1` while at most six coordinates are bound,
  then `slotFam` of the slot tables `tabA`, `tabB` at the first six. `FHF_plain` (degree 3 over nine rounds),
  `FHF_slot_plain` (degree 2 on the three slot rounds after a `z` point), `FHF_rz`, `FHF_pivot`.
* **The pivot.** `pivotCoef`, `pivotW` (the dense next weights: position `z + 64l` carries `eq(r_z, z)·coef(l)`),
  `pivotValue` (`v + β(m₀ + β(m₁ + c₁))`), `pivotClaim`; **`pivot_sum`**: the next claim's sum on the states is
  `(m₀B₀ + m₁B₁) + β(A₀ + β(A₁ + c₁))` with `A_b`, `B_b` the slot tables' extensions at `ρ ++ [b]`.
-/

set_option autoImplicit false

namespace Lvm6.KH

open Finset
open Lvm.E2V
open LeanVM.Protocol.KeccakGkr (States stAt Lb)

local notation "kAlong" => LeanVM.Protocol.Verifier.keccakAlong

section

variable {F : Type} [Field F] [CharP F 2]

/-! ## The lanes at the `z` point -/

/-- **The lane weights** at the `z` point `rz` (what the verifier computes from the claim's weights). -/
def laneW (w rz : List F) (l : ℕ) : F := ∑ zz ∈ range 64, eqAtF rz zz * w.getD (zz + 64 * l) 0

/-- **The lane values** at the `z` point `rz`: the packs' states at `c`, lane `l`. -/
noncomputable def laneX (T : States) (P : ℕ) (s : F) (c rz : List F) (l : ℕ) : F :=
  ∑ zz ∈ range 64, eqAtF rz zz * ShatF T P s (zz + 64 * l) c

/-- A position sum at `rz ++ bits(u)` picks lane `u`. -/
theorem sum1600_lane {rz : List F} (hrz : rz.length = 6) {u : ℕ} (hu : u < 32) (f : ℕ → F) :
    ∑ j ∈ range 1600, eqAtF (rz ++ bitsF u 5) j * f j =
      if u < 25 then ∑ zz ∈ range 64, eqAtF rz zz * f (zz + 64 * u) else 0 := by
  rw [show (1600 : ℕ) = 64 * 25 from rfl, sum_range_mulW]
  have key : ∀ l ∈ range 25,
      ∑ zz ∈ range 64, eqAtF (rz ++ bitsF u 5) (zz + 64 * l) * f (zz + 64 * l) =
        if l = u then ∑ zz ∈ range 64, eqAtF rz zz * f (zz + 64 * u) else 0 := by
    intro l hl
    have hl' := mem_range.1 hl
    have e1 : ∀ zz ∈ range 64, eqAtF (rz ++ bitsF u 5) (zz + 64 * l) * f (zz + 64 * l) =
        (if l = u then 1 else 0) * (eqAtF rz zz * f (zz + 64 * l)) := by
      intro zz hzz
      have hzz' := mem_range.1 hzz
      have h1 : (zz + 64 * l) % 2 ^ 6 = zz := by rw [show (2 : ℕ) ^ 6 = 64 from rfl]; omega
      have h2 : (zz + 64 * l) / 2 ^ 6 = l := by rw [show (2 : ℕ) ^ 6 = 64 from rfl]; omega
      have hu5 : u < 2 ^ 5 := by rw [show (2 : ℕ) ^ 5 = 32 from rfl]; exact hu
      have hl5 : l < 2 ^ 5 := by rw [show (2 : ℕ) ^ 5 = 32 from rfl]; omega
      rw [eqAtF_append, eqAtF_mod rz (zz + 64 * l), hrz, h1, h2, eqAtF_bitsF_lt hu5 hl5]
      ring
    rw [sum_congr rfl e1, ← mul_sum]
    split_ifs with h
    · subst h; rw [one_mul]
    · rw [zero_mul]
  rw [sum_congr rfl key]
  simp [mem_range]

theorem WtF_lane (w : List F) {rz : List F} (hrz : rz.length = 6) (u : ℕ) (hu : u < 32) :
    WtF w (rz ++ bitsF u 5) = if u < 25 then laneW w rz u else 0 :=
  sum1600_lane hrz hu _

theorem kAlong_lane {zz : ℕ} (u k : ℕ) (hzz : zz < 64) :
    kAlong (zz + 64 * u) k = zz + 64 * laneAlong u k := by
  simp only [LeanVM.Protocol.Verifier.keccakAlong, laneAlong]
  omega

theorem TkF_lane (T : States) (P : ℕ) (s : F) (c : List F) (k : ℕ) {rz : List F} (hrz : rz.length = 6)
    (u : ℕ) (hu : u < 32) :
    TkF T P s c k (rz ++ bitsF u 5) = if u < 25 then laneX T P s c rz (laneAlong u k) else 0 := by
  rw [TkF, sum1600_lane hrz hu]
  split_ifs
  · exact sum_congr rfl fun zz hzz ↦ by rw [kAlong_lane u k (mem_range.1 hzz)]
  · rfl

/-- **After the six `z` rounds** today's position family is the lane sum. -/
theorem FXF_lanes (T : States) (P : ℕ) (s : F) (w c : List F) {rz : List F} (hrz : rz.length = 6) :
    FXF T P s w c 1 rz = laneSum (kappaAtF s) (laneW w rz) (laneX T P s c rz) := by
  rw [FXF, hrz, one_mul, show 11 - 6 = 5 from rfl, show (2 : ℕ) ^ 5 = 25 + 7 from rfl, sum_range_add]
  have hrest : ∑ x ∈ range 7, phiF T P s w c (rz ++ bitsF (25 + x) 5) = 0 :=
    sum_eq_zero fun x hx ↦ by
      have hx' := mem_range.1 hx
      rw [phiF, WtF_lane w hrz (25 + x) (by omega), if_neg (show ¬ (25 + x < 25) by omega), zero_mul]
  rw [hrest, add_zero, laneSum]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_range.1 hu
  rw [phiF, WtF_lane w hrz u (by omega), TkF_lane T P s c 0 hrz u (by omega),
    TkF_lane T P s c 1 hrz u (by omega), TkF_lane T P s c 2 hrz u (by omega)]
  simp only [if_pos hu']
  rw [laneAlong_zero hu']

/-! ## The host family of the stage -/

/-- The `A` table of the true lane values at `rz`. -/
noncomputable def tabA (T : States) (P : ℕ) (s : F) (c rz : List F) : ℕ → F := slotA (laneX T P s c rz)

/-- The `B` table of the true lane values at `rz` (weights `w`). -/
noncomputable def tabB (T : States) (P : ℕ) (s : F) (w c rz : List F) : ℕ → F :=
  slotB (kappaAtF s) (laneW w rz) (laneX T P s c rz)

/-- **The H(0) stage's host family** over its nine rounds: today's position family while at most six coordinates
are bound, then the slot family of the slot tables at the first six. -/
noncomputable def FHF (T : States) (P : ℕ) (s : F) (w c acc : List F) : F :=
  if acc.length ≤ 6 then FXF T P s w c 1 acc
  else slotFam (tabA T P s c (acc.take 6)) (tabB T P s w c (acc.take 6)) (acc.drop 6)

theorem FHF_nil (T : States) (P : ℕ) (s : F) (w c : List F) : FHF T P s w c [] = FXF T P s w c 1 [] :=
  if_pos (by simp)

/-- At a `z` point the position family is the full slot sum (the slot identity). -/
theorem FXF_slots (T : States) (P : ℕ) (s : F) (w c : List F) {rz : List F} (hrz : rz.length = 6) :
    FXF T P s w c 1 rz = slotFam (tabA T P s c rz) (tabB T P s w c rz) [] := by
  rw [FXF_lanes T P s w c hrz, slot_identity, slotFam_nil]
  rfl

/-- **After a `z` point** the stage's family is the slot family. -/
theorem FHF_rz (T : States) (P : ℕ) (s : F) (w c : List F) {rz : List F} (hrz : rz.length = 6)
    (acc : List F) : FHF T P s w c (rz ++ acc) = slotFam (tabA T P s c rz) (tabB T P s w c rz) acc := by
  by_cases h : acc = []
  · subst h
    rw [List.append_nil, FHF, if_pos (show rz.length ≤ 6 by omega), FXF_slots T P s w c hrz]
  · have h0 : acc.length ≠ 0 := fun h0 ↦ h (List.eq_nil_of_length_eq_zero h0)
    have hl : ¬ (rz ++ acc).length ≤ 6 := by rw [List.length_append, hrz]; omega
    rw [FHF, if_neg hl, List.take_left' hrz, List.drop_left' hrz]

/-- After the three slot challenges `ρ`: the two products of the pivot. -/
theorem FHF_pivot (T : States) (P : ℕ) (s : F) (w c : List F) {rz ρ : List F} (hrz : rz.length = 6)
    (hρ : ρ.length = 3) :
    FHF T P s w c (rz ++ ρ) =
      slotMle (ρ ++ [0]) (tabA T P s c rz) * slotMle (ρ ++ [0]) (tabB T P s w c rz) +
        slotMle (ρ ++ [1]) (tabA T P s c rz) * slotMle (ρ ++ [1]) (tabB T P s w c rz) := by
  rw [FHF_rz T P s w c hrz, slotFam_three _ _ hρ]

/-- **The stage's host family is plain of degree 3 over its nine rounds.** -/
theorem FHF_plain {β : Type} (P : ℕ) (s : F) (w : List F) (Tq : β → States) (c : List F) :
    PlainFamilyF (fun q acc ↦ FHF (Tq q) P s w c acc) 3 9 := by
  intro q acc hacc
  by_cases h6 : acc.length < 6
  · have hx : ∀ x, FHF (Tq q) P s w c (acc ++ [x]) = FXF (Tq q) P s w c 1 (acc ++ [x]) := fun x ↦
      if_pos (by rw [List.length_append, List.length_singleton]; omega)
    have h0 : FHF (Tq q) P s w c acc = FXF (Tq q) P s w c 1 acc := if_pos (by omega)
    obtain ⟨hd, hs⟩ := FXF_plainFamily P s w Tq c 1 q acc (by omega)
    refine ⟨hd.congr fun x ↦ (hx x).symm, ?_⟩
    show FHF (Tq q) P s w c acc = FHF (Tq q) P s w c (acc ++ [0]) + FHF (Tq q) P s w c (acc ++ [1])
    rw [h0, hx, hx]
    exact hs
  · obtain ⟨rz, a, rfl, hrz⟩ : ∃ rz a : List F, acc = rz ++ a ∧ rz.length = 6 :=
      ⟨acc.take 6, acc.drop 6, (List.take_append_drop 6 acc).symm, by
        rw [List.length_take]; omega⟩
    have ha : a.length < 4 := by rw [List.length_append, hrz] at hacc; omega
    have hx : ∀ x, FHF (Tq q) P s w c (rz ++ a ++ [x]) =
        slotFam (tabA (Tq q) P s c rz) (tabB (Tq q) P s w c rz) (a ++ [x]) := fun x ↦ by
      rw [List.append_assoc, FHF_rz (Tq q) P s w c hrz]
    obtain ⟨hd, hs⟩ := slotFam_plain (fun q ↦ tabA (Tq q) P s c rz) (fun q ↦ tabB (Tq q) P s w c rz) q a ha
    refine ⟨(hd.mono (by norm_num)).congr fun x ↦ (hx x).symm, ?_⟩
    show FHF (Tq q) P s w c (rz ++ a) =
      FHF (Tq q) P s w c (rz ++ a ++ [0]) + FHF (Tq q) P s w c (rz ++ a ++ [1])
    rw [FHF_rz (Tq q) P s w c hrz, hx, hx]
    exact hs

/-- **The three slot rounds after a `z` point are plain of degree 2.** -/
theorem FHF_slot_plain {β : Type} (P : ℕ) (s : F) (w : List F) (Tq : β → States) (c : List F)
    {rz : List F} (hrz : rz.length = 6) :
    PlainFamilyF (fun q acc ↦ FHF (Tq q) P s w c (rz ++ acc)) 2 3 := by
  intro q acc hacc
  obtain ⟨hd, hs⟩ := slotFam_plain (fun q ↦ tabA (Tq q) P s c rz) (fun q ↦ tabB (Tq q) P s w c rz) q acc
    (by omega)
  refine ⟨hd.congr fun x ↦ (FHF_rz (Tq q) P s w c hrz _).symm, ?_⟩
  show FHF (Tq q) P s w c (rz ++ acc) =
    FHF (Tq q) P s w c (rz ++ (acc ++ [0])) + FHF (Tq q) P s w c (rz ++ (acc ++ [1]))
  simp only [FHF_rz (Tq q) P s w c hrz]
  exact hs

/-- A slot round's polynomial has degree at most 2 inside the nine-round family (the rounds `6 ≤ h < 9`). -/
theorem FHF_slot_deg {β : Type} (P : ℕ) (s : F) (w : List F) (Tq : β → States) (c : List F) (q : β)
    (acc : List F) (h6 : 6 ≤ acc.length) (h9 : acc.length < 9) :
    PolyLEF 2 fun x ↦ FHF (Tq q) P s w c (acc ++ [x]) := by
  obtain ⟨rz, a, rfl, hrz⟩ : ∃ rz a : List F, acc = rz ++ a ∧ rz.length = 6 :=
    ⟨acc.take 6, acc.drop 6, (List.take_append_drop 6 acc).symm, by rw [List.length_take]; omega⟩
  have ha : a.length < 3 := by rw [List.length_append, hrz] at h9; omega
  exact ((FHF_slot_plain P s w Tq c hrz) q a ha).1.congr fun x ↦ by rw [List.append_assoc]

/-! ## The pivot -/

/-- **The pivot's lane coefficients**: `m₀·B̂₀ + m₁·B̂₁ + β·(Â₀ + β·Â₁)` (the linear parts), lane `l`. -/
def pivotCoef (κ : F) (W : ℕ → F) (ρ : List F) (m0 m1 beta : F) (l : ℕ) : F :=
  m0 * bCoef κ W (eqAtF (ρ ++ [0])) l + m1 * bCoef κ W (eqAtF (ρ ++ [1])) l +
    beta * (aCoef (eqAtF (ρ ++ [0])) l + beta * aCoef (eqAtF (ρ ++ [1])) l)

/-- **The dense next weights**: position `z + 64l` carries `eq(r_z, z) · coef(l)`. -/
def pivotW (κ : F) (W : ℕ → F) (rz ρ : List F) (m0 m1 beta : F) : List F :=
  (List.range 1600).map fun j ↦ eqAtF rz (j % 64) * pivotCoef κ W ρ m0 m1 beta (j / 64)

/-- **The next value**: `v + β (m₀ + β (m₁ + c₁))`, `c₁` slot 15's weight at `ρ ++ [1]`. -/
def pivotValue (ρ : List F) (v m0 m1 beta : F) : F := v + beta * (m0 + beta * (m1 + eqAtF (ρ ++ [1]) 15))

/-- **The pivot's next claim** (`instance_weights(s)` and the pack point as today). -/
def pivotClaim (w : List F) (s : F) (point rz ρ : List F) (v m0 m1 beta : F) : KClaim F :=
  ⟨pivotValue ρ v m0 m1 beta, instWeightsF s, point,
    linearTransposeF (pivotW (sumF (instWeightsF s)) (laneW w rz) rz ρ m0 m1 beta)⟩

theorem pivotW_getD (κ : F) (W : ℕ → F) (rz ρ : List F) (m0 m1 beta : F) {j : ℕ} (hj : j < 1600) :
    (pivotW κ W rz ρ m0 m1 beta).getD j 0 = eqAtF rz (j % 64) * pivotCoef κ W ρ m0 m1 beta (j / 64) := by
  rw [pivotW, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  simp only [Option.map_some, Option.getD_some]

/-- A dense claim's sum on the states (`batch_eqF` for any weights). -/
theorem claimSum_dense (T : States) (P : ℕ) (s : F) (c w' : List F) :
    claimSumF T P c (instWeightsF s) (linearTransposeF w') =
      ∑ j ∈ range 1600, w'.getD j 0 * ShatF T P s j c := by
  have step1 : ∑ j ∈ range 1600, w'.getD j 0 * ShatF T P s j c =
      ∑ z ∈ range (2 ^ (P + 1)), eqAtF c z * ∑ i ∈ range 16, (embPF i).eval s *
        ∑ j ∈ range 1600, w'.getD j 0 * bitF (Lb (stAt T P z i) j) := by
    simp only [ShatF, Shat0F, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [step1, claimSumF]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _) (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [transpose_bitsF, instWeightsF_getD s (Finset.mem_range.1 hi)]

/-- A lane-dense weight's sum is the lane coefficients against the lane values. -/
theorem dense_lanes (T : States) (P : ℕ) (s : F) (c rz : List F) (coef : ℕ → F) :
    ∑ j ∈ range 1600, eqAtF rz (j % 64) * coef (j / 64) * ShatF T P s j c =
      ∑ l ∈ range 25, coef l * laneX T P s c rz l := by
  rw [show (1600 : ℕ) = 64 * 25 from rfl, sum_range_mulW]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [laneX, mul_sum]
  refine sum_congr rfl fun zz hzz ↦ ?_
  have hzz' := mem_range.1 hzz
  rw [show (zz + 64 * l) % 64 = zz by omega, show (zz + 64 * l) / 64 = l by omega]
  ring

/-- **The pivot's next claim on the states**: `(m₀B₀ + m₁B₁) + β(A₀ + β(A₁ + c₁))`. -/
theorem pivot_sum (T : States) (P : ℕ) (s : F) (w c rz ρ : List F) (hρ : ρ.length = 3) (m0 m1 beta : F) :
    claimSumF T P c (instWeightsF s)
        (linearTransposeF (pivotW (sumF (instWeightsF s)) (laneW w rz) rz ρ m0 m1 beta)) =
      (m0 * slotMle (ρ ++ [0]) (tabB T P s w c rz) + m1 * slotMle (ρ ++ [1]) (tabB T P s w c rz)) +
        beta * (slotMle (ρ ++ [0]) (tabA T P s c rz) +
          beta * (slotMle (ρ ++ [1]) (tabA T P s c rz) + eqAtF (ρ ++ [1]) 15)) := by
  have h1 : ∑ j ∈ range 1600,
      (pivotW (sumF (instWeightsF s)) (laneW w rz) rz ρ m0 m1 beta).getD j 0 * ShatF T P s j c =
      ∑ j ∈ range 1600, eqAtF rz (j % 64) *
        pivotCoef (sumF (instWeightsF s)) (laneW w rz) ρ m0 m1 beta (j / 64) * ShatF T P s j c :=
    sum_congr rfl fun j hj ↦ by rw [pivotW_getD _ _ _ _ _ _ _ (mem_range.1 hj)]
  have hB : ∀ b : F, slotMle (ρ ++ [b]) (tabB T P s w c rz) =
      ∑ l ∈ range 25, bCoef (kappaAtF s) (laneW w rz) (eqAtF (ρ ++ [b])) l * laneX T P s c rz l :=
    fun b ↦ slotB_lin (kappaAtF s) (laneW w rz) (laneX T P s c rz) (eqAtF (ρ ++ [b]))
  have hA : ∀ b : F, slotMle (ρ ++ [b]) (tabA T P s c rz) =
      ∑ l ∈ range 25, aCoef (eqAtF (ρ ++ [b])) l * laneX T P s c rz l + eqAtF (ρ ++ [b]) 15 :=
    fun b ↦ slotA_lin (eqAtF (ρ ++ [b])) (laneX T P s c rz)
  have hc : ∀ x : F, x + eqAtF (ρ ++ [1]) 15 + eqAtF (ρ ++ [1]) 15 = x := fun x ↦ by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [claimSum_dense, h1, dense_lanes, kappa_eqF, hB, hB, hA, hA, eqAtF_slot15_zero hρ, add_zero, hc]
  simp only [pivotCoef, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] <;> ring

end

end Lvm6.KH
