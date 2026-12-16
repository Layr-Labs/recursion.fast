-- Shape B sponge phase (`A3b`: `M = 21` `K`-words / `M_32 = 22` `GF(2^32)`-words, `κ_s = 13`,
-- `7,168`-row `D = 4, S = 6` `080` 9-rd unpacked multi-segment GKR, `12`-rd `encode^T` `E(31)` input end,
-- asymmetric two-half link: Copy 0 `P17` split `3072`, Copy 1 `Pure-Leaf_16` split `2560`, `liftTower` bridge).
import Lvm6SpPhase
import Lvm6KsHHalf
import Lvm6Q2Place
import Lvm6KMultiSpongeB
import Lvm6LeafLink

set_option autoImplicit false

namespace Lvm6.SPB

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V Lvm6.K Lvm6.SP Lvm6.KsH Lvm6.Tower32
open Lvm.ASM (εS)
open Finset

/-! ## Placements (`M = 21` `K`-words) and the `7,168`-row relation -/

/-- Stream half-slot of child `t` (`23` for Copy 0 `P17`, `24` for Copy 1 `Pure-Leaf_16`, each `2^16` `K`-words). -/
def streamSlotB (t : ℕ) : ℕ := if t = 0 then 23 else 24

/-- `SP` (`150·2^13` `K`-words from `0`, active rows `x < 7168`). -/
def spOfB (q : Stack) (x : ℕ) : K := q x

/-- `Y`'s lane `l` at row `x` (sub-slot `150 + l` of `2^13` `K`-words, active rows `x < 7168`). -/
def yOfB (q : Stack) (l x : ℕ) : K := q (x + 2 ^ 13 * (150 + l))

/-- Child `t`'s stream word `17x + l` (half-slot `streamSlotB t` of `2^16` `K`-words). -/
def mOfB (q : Stack) (t x l : ℕ) : K := q (17 * x + l + 2 ^ 16 * streamSlotB t)

/-- `X(i, l)` (blocks `704 + l` of `2^11` `K`-words, from `22·2^16 = 704·2^11`).
Copy 0 uses `i ∈ [0, 1024)`; Copy 1 uses `i ∈ [1024, 1536)`. -/
def xOfB (q : Stack) (i l : ℕ) : K := q (i + 2 ^ 11 * (704 + l))

/-- Combined continuation rows of both halves: Copy 0 `contRows6` (`[1..3966]`) and
Copy 1 `contRowsLeaf + 4096` (`[4097..7086]`), all strictly `< 7168`. -/
def contRowsB : List ℕ := contRows6 ++ Lvm6.Leaf.Asm.contRowsLeaf.map (· + 2 ^ 12)

theorem contRowsLeaf_bounds : ∀ i ∈ Lvm6.Leaf.Asm.contRowsLeaf, 1 ≤ i ∧ i < 3072 := by
  intro i hi
  rw [Lvm6.Leaf.Asm.mem_contRowsLeaf] at hi
  omega

theorem contRowsLeaf_nodup : Lvm6.Leaf.Asm.contRowsLeaf.Nodup := by
  unfold Lvm6.Leaf.Asm.contRowsLeaf
  refine List.nodup_append.2 ⟨List.nodup_range' .., List.nodup_range' .., fun a ha b hb ↦ ?_⟩
  rw [List.mem_range'_1] at ha hb
  omega

theorem contRowsB_bounds7 : ∀ i ∈ contRowsB, 1 ≤ i ∧ i < 7168 := by
  intro i hi
  simp only [contRowsB, List.mem_append, List.mem_map] at hi
  rcases hi with h | ⟨r, hr, rfl⟩
  · have := contRows6_bounds i h; omega
  · have := contRowsLeaf_bounds r hr; omega

theorem contRowsB_bounds : ∀ i ∈ contRowsB, 1 ≤ i ∧ i < 2 ^ 13 :=
  fun i hi ↦ ⟨(contRowsB_bounds7 i hi).1, (contRowsB_bounds7 i hi).2.trans (by norm_num)⟩

theorem contRowsB_nodup : contRowsB.Nodup := by
  unfold contRowsB
  refine List.nodup_append.2 ⟨contRows6_nodup, contRowsLeaf_nodup.map fun a b h ↦ by simpa using h, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at hb
  obtain ⟨r, hr, rfl⟩ := hb
  have h1 := contRows6_bounds a ha
  have h2 := contRowsLeaf_bounds r hr
  omega

attribute [local irreducible] contRowsB

/-- Asymmetric two-half sponge message for row `i < 7168`, lane `l < 17`:
- Copy 0 (`i < 4096`, split `3072`): `mOfB q 0 i l` if `i < 3072`, else `xOfB q (i - 3072) l`.
- Copy 1 (`4096 ≤ i < 7168`, split `2560`): `mOfB q 1 (i - 4096) l` if `i - 4096 < 2560`,
  else `xOfB q (1024 + (i - 6656)) l`. -/
def msgB7 (q : Stack) (i l : ℕ) : K :=
  if i < 4096 then
    if i < 3072 then mOfB q 0 i l else xOfB q (i - 3072) l
  else
    if i - 4096 < 2560 then mOfB q 1 (i - 4096) l else xOfB q (1024 + (i - 6656)) l

/-- The `7,168`-row asymmetric two-half sponge link on the unpacked `K`-stack `q`. -/
def LinkRelB (q : Stack) : Prop :=
  ∀ i < 7168, ∀ l < 25,
    spOfB q (i + 2 ^ 13 * l) =
      (if i ∈ contRowsB then yOfB q l (i - 1) else 0) +
      (if l < 17 then msgB7 q i l else 0)

/-- **The sponge relation of a shape-B `GF(2^32)` stack `q32`** (`q = unpackStack32 q32`). -/
def SGoodB (q32 : Stack) : Prop :=
  KBB.RegionValidB 13 (spOfB (unpackStack32 q32)) ∧
    KBB.OutRel7 13 25 (spOfB (unpackStack32 q32)) (yOfB (unpackStack32 q32)) ∧
    LinkRelB (unpackStack32 q32)

/-! ## The zero-test link sum on `7,168` rows -/

/-- Copy-0 `X` row selector `eq([ρ_12], 0) · eq([ρ_11], 1) · eq([ρ_10], 1)` (`i ∈ [3072, 4096)`). -/
def selX0B {F : Type} [Field F] (ρ : List F) : F :=
  eqAtF [ρ.getD 12 0] 0 * (eqAtF [ρ.getD 11 0] 1 * eqAtF [ρ.getD 10 0] 1)

/-- Copy-1 `X` row selector `eq([ρ_12], 1) · eq([ρ_11], 1) · eq([ρ_10], 0) · eq([ρ_9], 1)` (`i ∈ [6656, 7168)`). -/
def selX1B {F : Type} [Field F] (ρ : List F) : F :=
  eqAtF [ρ.getD 12 0] 1 * (eqAtF [ρ.getD 11 0] 1 * (eqAtF [ρ.getD 10 0] 0 * eqAtF [ρ.getD 9 0] 1))

/-- The `7,168`-row link sum at `kc = ρ ‖ λ` (`|ρ| = 13`, `|λ| = 5`). -/
def LinkSumB7 (q : Stack) (kc : List E2) : Prop :=
  let ρ := kc.take 13
  let lam := kc.drop 13
  (∑ l ∈ range 25, eqAtF lam l * ∑ k ∈ range (2 ^ 13), scKF contRowsB ρ k * kF (yOfB q l k)) +
  (∑ l ∈ range 25, eqAtF lam l * KBB.stepMleK7 13 ρ (fun x ↦ spOfB q (x + 2 ^ 13 * l))) +
  (∑ l ∈ range 17, eqAtF lam l *
    (eqAtF [ρ.getD 12 0] 0 * ∑ x ∈ range 3072, eqAtF (ρ.take 12) x * kF (mOfB q 0 x l) +
     eqAtF [ρ.getD 12 0] 1 * ∑ x ∈ range 2560, eqAtF (ρ.take 12) x * kF (mOfB q 1 x l))) +
  selX0B ρ * (∑ l ∈ range 17, eqAtF lam l * stepMleF 11 (ρ.take 10 ++ [0]) (fun j ↦ xOfB q j l)) +
  selX1B ρ * (∑ l ∈ range 17, eqAtF lam l * stepMleF 11 (ρ.take 9 ++ [0, 1]) (fun j ↦ xOfB q j l)) = 0

/-- Per-cell link mismatch on `2^18` (`w = i + 2^13 * l`, active on `i < 7168`, `l < 25`). -/
def linkDeltaB7 (q : Stack) (w : ℕ) : E2 :=
  let i := w % 2 ^ 13
  let l := w / 2 ^ 13
  if i < 7168 ∧ l < 25 then
    kF (spOfB q (i + 2 ^ 13 * l)) +
      (if i ∈ contRowsB then kF (yOfB q l (i - 1)) else 0) +
      (if l < 17 then kF (msgB7 q i l) else 0)
  else 0

theorem linkRelB_of_zeroOn {q : Stack} (hz : ZeroOnF (linkDeltaB7 q) [] 18) : LinkRelB q := by
  rw [zeroOnF_nil] at hz
  intro i hi l hl
  have hlt : i + 2 ^ 13 * l < 2 ^ 18 := by omega
  have hw := hz (i + 2 ^ 13 * l) hlt
  have hmod : (i + 2 ^ 13 * l) % 2 ^ 13 = i := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (i + 2 ^ 13 * l) / 2 ^ 13 = l := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 13), Nat.div_eq_of_lt (by omega), zero_add]
  simp only [linkDeltaB7, hmod, hdiv, hi, hl, and_self, ↓reduceIte] at hw
  apply (algebraMap K E2).injective
  have heq : (kF (spOfB q (i + 2 ^ 13 * l)) : E2) =
      (if i ∈ contRowsB then (kF (yOfB q l (i - 1)) : E2) else 0) +
      (if l < 17 then (kF (msgB7 q i l) : E2) else 0) := by
    have h2 : ∀ a b : E2, a + b = 0 → a = b := fun a b h ↦ by
      have hself : b + b = 0 := CharTwo.add_self_eq_zero b
      linear_combination h - hself
    exact h2 _ _ (by linear_combination hw)
  have hite1 : (algebraMap K E2) (if i ∈ contRowsB then yOfB q l (i - 1) else 0) =
      if i ∈ contRowsB then (kF (yOfB q l (i - 1)) : E2) else 0 := by
    split_ifs <;> simp [kF]
  have hite2 : (algebraMap K E2) (if l < 17 then msgB7 q i l else 0) =
      if l < 17 then (kF (msgB7 q i l) : E2) else 0 := by
    split_ifs <;> simp [kF]
  rw [map_add, hite1, hite2]
  exact heq

private theorem eqAtF_split_bit (a : List E2) (n : ℕ) (ha : a.length = n + 1) (x : ℕ) (hx : x < 2 ^ (n + 1)) :
    eqAtF a x = eqAtF (a.take n) (x % 2 ^ n) * eqAtF [a.getD n 0] (x / 2 ^ n) := by
  have hsplit : a = a.take n ++ [a.getD n 0] := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    conv_lhs => rw [← List.take_append_drop n a]
    congr 1
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  conv_lhs => rw [hsplit]
  rw [eqAtF_append, eqAtF_mod (a.take n), List.length_take, Nat.min_eq_left (by omega)]

private theorem eqAtF_13_split (ρ : List E2) (hρ : ρ.length = 13) (i : ℕ) (hi : i < 2 ^ 13) :
    eqAtF ρ i = eqAtF (ρ.take 12) (i % 4096) * eqAtF [ρ.getD 12 0] (i / 4096) :=
  eqAtF_split_bit ρ 12 hρ i hi

private theorem eqAtF_13_x0 (ρ : List E2) (hρ : ρ.length = 13) (j : ℕ) (hj : j < 1024) :
    eqAtF ρ (3072 + j) = selX0B ρ * eqAtF (ρ.take 10 ++ [0]) j := by
  have h1 := eqAtF_13_split ρ hρ (3072 + j) (by omega)
  have h12 : (ρ.take 12).length = 12 := by simp [hρ]
  have h2 := eqAtF_split_bit (ρ.take 12) 11 h12 (3072 + j) (by omega)
  have h11 : ((ρ.take 12).take 11).length = 11 := by simp [h12]
  have h3 := eqAtF_split_bit ((ρ.take 12).take 11) 10 h11 (1024 + j) (by omega)
  have ht10 : ((ρ.take 12).take 11).take 10 = ρ.take 10 := by
    rw [List.take_take, List.take_take]; simp
  have hg11 : (ρ.take 12).getD 11 0 = ρ.getD 11 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take]
  have hg10 : ((ρ.take 12).take 11).getD 10 0 = ρ.getD 10 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take]
  have heqJ : eqAtF (ρ.take 10 ++ [0]) j = eqAtF (ρ.take 10) j := by
    rw [eqAtF_append, eqAtF_mod (ρ.take 10), List.length_take, Nat.min_eq_left (by omega),
      Nat.mod_eq_of_lt (show j < 2 ^ 10 by omega), Nat.div_eq_of_lt (show j < 2 ^ 10 by omega)]
    simp [eqAtF]
  rw [h1, show (3072 + j) % 4096 = 3072 + j by omega, show (3072 + j) / 4096 = 0 by omega,
    h2, show (3072 + j) % 2 ^ 11 = 1024 + j by omega, show (3072 + j) / 2 ^ 11 = 1 by omega,
    h3, show (1024 + j) % 2 ^ 10 = j by omega, show (1024 + j) / 2 ^ 10 = 1 by omega,
    ht10, hg11, hg10, heqJ, selX0B]
  ring

private theorem eqAtF_13_x1 (ρ : List E2) (hρ : ρ.length = 13) (j : ℕ) (hj : j < 512) :
    eqAtF ρ (6656 + j) = selX1B ρ * eqAtF (ρ.take 9 ++ [0, 1]) (1024 + j) := by
  have h1 := eqAtF_13_split ρ hρ (6656 + j) (by omega)
  have h12 : (ρ.take 12).length = 12 := by simp [hρ]
  have h2 := eqAtF_split_bit (ρ.take 12) 11 h12 (2560 + j) (by omega)
  have h11 : ((ρ.take 12).take 11).length = 11 := by simp [h12]
  have h3 := eqAtF_split_bit ((ρ.take 12).take 11) 10 h11 (512 + j) (by omega)
  have h10 : (((ρ.take 12).take 11).take 10).length = 10 := by simp [h11]
  have h4 := eqAtF_split_bit (((ρ.take 12).take 11).take 10) 9 h10 (512 + j) (by omega)
  have ht9 : (((ρ.take 12).take 11).take 10).take 9 = ρ.take 9 := by
    rw [List.take_take, List.take_take, List.take_take]; simp
  have hg11 : (ρ.take 12).getD 11 0 = ρ.getD 11 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take]
  have hg10 : ((ρ.take 12).take 11).getD 10 0 = ρ.getD 10 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take]
  have hg9 : (((ρ.take 12).take 11).take 10).getD 9 0 = ρ.getD 9 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take]
  have heqJ : eqAtF (ρ.take 9 ++ [0, 1]) (1024 + j) = eqAtF (ρ.take 9) j := by
    rw [eqAtF_append, eqAtF_mod (ρ.take 9), List.length_take, Nat.min_eq_left (by omega),
      show (1024 + j) % 2 ^ 9 = j by omega, show (1024 + j) / 2 ^ 9 = 2 by omega]
    simp [eqAtF]
  rw [h1, show (6656 + j) % 4096 = 2560 + j by omega, show (6656 + j) / 4096 = 1 by omega,
    h2, show (2560 + j) % 2 ^ 11 = 512 + j by omega, show (2560 + j) / 2 ^ 11 = 1 by omega,
    h3, show (512 + j) % 2 ^ 10 = 512 + j by omega, show (512 + j) / 2 ^ 10 = 0 by omega,
    h4, show (512 + j) % 2 ^ 9 = j by omega, show (512 + j) / 2 ^ 9 = 1 by omega,
    ht9, hg11, hg10, hg9, heqJ, selX1B]
  ring

private theorem sum_stepMleF_x0 (ρ : List E2) (hρ : ρ.length = 13) (f : ℕ → K) :
    stepMleF 11 (ρ.take 10 ++ [0]) f = ∑ j ∈ range 1024, eqAtF (ρ.take 10 ++ [0]) j * kF (f j) := by
  unfold stepMleF
  rw [show 2 ^ 11 = 1024 + 1024 by norm_num, Finset.sum_range_add]
  have hhi : ∑ j ∈ range 1024, eqAtF (ρ.take 10 ++ [0]) (1024 + j) * kF (f (1024 + j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [eqAtF_append, List.length_take, Nat.min_eq_left (by omega),
      show (1024 + j) / 2 ^ 10 = 1 by omega]
    simp [eqAtF]
  rw [hhi, add_zero]

private theorem sum_stepMleF_x1 (ρ : List E2) (hρ : ρ.length = 13) (f : ℕ → K) :
    stepMleF 11 (ρ.take 9 ++ [0, 1]) f = ∑ j ∈ range 512, eqAtF (ρ.take 9 ++ [0, 1]) (1024 + j) * kF (f (1024 + j)) := by
  unfold stepMleF
  rw [show 2 ^ 11 = 1024 + (512 + 512) by norm_num, Finset.sum_range_add, Finset.sum_range_add]
  have hlo : ∑ j ∈ range 1024, eqAtF (ρ.take 9 ++ [0, 1]) j * kF (f j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [eqAtF_append, List.length_take, Nat.min_eq_left (by omega)]
    have hd : j / 2 ^ 9 = 0 ∨ j / 2 ^ 9 = 1 := by omega
    rcases hd with h | h <;> rw [h] <;> simp [eqAtF, CharTwo.add_self_eq_zero]
  have hhi : ∑ j ∈ range 512, eqAtF (ρ.take 9 ++ [0, 1]) (1024 + (512 + j)) * kF (f (1024 + (512 + j))) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [eqAtF_append, List.length_take, Nat.min_eq_left (by omega),
      show (1024 + (512 + j)) / 2 ^ 9 = 3 by omega]
    simp [eqAtF]
  rw [hlo, hhi, zero_add, add_zero]

theorem foldTF_linkDeltaB7 {q : Stack} {kc : List E2} (hkc : kc.length = 18) :
    foldTF (linkDeltaB7 q) kc 0 =
      (∑ l ∈ range 25, eqAtF (kc.drop 13) l * ∑ k ∈ range (2 ^ 13), scKF contRowsB (kc.take 13) k * kF (yOfB q l k)) +
      (∑ l ∈ range 25, eqAtF (kc.drop 13) l * KBB.stepMleK7 13 (kc.take 13) (fun x ↦ spOfB q (x + 2 ^ 13 * l))) +
      (∑ l ∈ range 17, eqAtF (kc.drop 13) l *
        (eqAtF [(kc.take 13).getD 12 0] 0 * ∑ x ∈ range 3072, eqAtF ((kc.take 13).take 12) x * kF (mOfB q 0 x l) +
         eqAtF [(kc.take 13).getD 12 0] 1 * ∑ x ∈ range 2560, eqAtF ((kc.take 13).take 12) x * kF (mOfB q 1 x l))) +
      selX0B (kc.take 13) * (∑ l ∈ range 17, eqAtF (kc.drop 13) l * stepMleF 11 ((kc.take 13).take 10 ++ [0]) (fun j ↦ xOfB q j l)) +
      selX1B (kc.take 13) * (∑ l ∈ range 17, eqAtF (kc.drop 13) l * stepMleF 11 ((kc.take 13).take 9 ++ [0, 1]) (fun j ↦ xOfB q j l)) := by
  set ρ := kc.take 13
  set lam := kc.drop 13
  have hρ : ρ.length = 13 := by simp [ρ, hkc]
  have hsplit : kc = ρ ++ lam := (List.take_append_drop 13 kc).symm
  unfold foldTF
  rw [hkc, mul_zero]
  simp only [Nat.add_zero]
  rw [show (2 : ℕ) ^ 18 = 32 * 2 ^ 13 by norm_num, sum_range_mulK 32 (2 ^ 13)]
  have hterm : ∀ l ∈ range 32, ∑ i ∈ range (2 ^ 13), eqAtF kc (2 ^ 13 * l + i) * linkDeltaB7 q (2 ^ 13 * l + i) =
      if l < 25 then
        eqAtF lam l * ∑ i ∈ range 7168, eqAtF ρ i *
          (kF (spOfB q (i + 2 ^ 13 * l)) + (if i ∈ contRowsB then kF (yOfB q l (i - 1)) else 0) +
            (if l < 17 then kF (msgB7 q i l) else 0))
      else 0 := by
    intro l _
    by_cases hl : l < 25
    · rw [ite_eq_left hl]
      have hrng : range (2 ^ 13) = range (7168 + 1024) := rfl
      rw [hrng, Finset.sum_range_add]
      have hhi : ∑ i ∈ range 1024, eqAtF kc (2 ^ 13 * l + (7168 + i)) * linkDeltaB7 q (2 ^ 13 * l + (7168 + i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi' := Finset.mem_range.1 hi
        have hm : (2 ^ 13 * l + (7168 + i)) % 2 ^ 13 = 7168 + i := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [linkDeltaB7, hm, ite_eq_right (by omega), mul_zero]
      rw [hhi, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      have hm : (2 ^ 13 * l + i) % 2 ^ 13 = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hd : (2 ^ 13 * l + i) / 2 ^ 13 = l := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 13), Nat.div_eq_of_lt (by omega), zero_add]
      have heq : eqAtF kc (2 ^ 13 * l + i) = eqAtF ρ i * eqAtF lam l := by
        rw [hsplit, eqAtF_append, eqAtF_mod ρ, hρ, hm, hd]
      rw [heq, linkDeltaB7, hm, hd, ite_eq_left ⟨hi', hl⟩, mul_comm (eqAtF ρ i), mul_assoc]
    · rw [ite_eq_right hl]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      have hd : (2 ^ 13 * l + i) / 2 ^ 13 = l := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 13), Nat.div_eq_of_lt hi', zero_add]
      rw [linkDeltaB7, hd, ite_eq_right (by omega), mul_zero]
  rw [Finset.sum_congr rfl hterm, show (32 : ℕ) = 25 + 7 by norm_num, Finset.sum_range_add]
  have htail : ∑ x ∈ range 7,
      (if 25 + x < 25 then
        eqAtF lam (25 + x) * ∑ i ∈ range 7168, eqAtF ρ i *
          (kF (spOfB q (i + 2 ^ 13 * (25 + x))) + (if i ∈ contRowsB then kF (yOfB q (25 + x) (i - 1)) else 0) +
            (if 25 + x < 17 then kF (msgB7 q i (25 + x)) else 0))
      else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ ite_eq_right (by omega)
  rw [htail, add_zero]
  have h25 : ∀ l ∈ range 25,
      (if l < 25 then eqAtF lam l * ∑ i ∈ range 7168, eqAtF ρ i *
        (kF (spOfB q (i + 2 ^ 13 * l)) + (if i ∈ contRowsB then kF (yOfB q l (i - 1)) else 0) +
          (if l < 17 then kF (msgB7 q i l) else 0)) else 0) =
      eqAtF lam l * KBB.stepMleK7 13 ρ (fun x ↦ spOfB q (x + 2 ^ 13 * l)) +
      eqAtF lam l * (∑ k ∈ range (2 ^ 13), scKF contRowsB ρ k * kF (yOfB q l k)) +
      (if l < 17 then eqAtF lam l * ∑ i ∈ range 7168, eqAtF ρ i * kF (msgB7 q i l) else 0) := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    rw [if_pos hl']
    have hsum3 : ∑ i ∈ range 7168, eqAtF ρ i *
        (kF (spOfB q (i + 2 ^ 13 * l)) + (if i ∈ contRowsB then kF (yOfB q l (i - 1)) else 0) +
          (if l < 17 then kF (msgB7 q i l) else 0)) =
        KBB.stepMleK7 13 ρ (fun x ↦ spOfB q (x + 2 ^ 13 * l)) +
        (∑ i ∈ range 7168, eqAtF ρ i * if i ∈ contRowsB then kF (yOfB q l (i - 1)) else 0) +
        (if l < 17 then ∑ i ∈ range 7168, eqAtF ρ i * kF (msgB7 q i l) else 0) := by
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [mul_add, mul_add],
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl rfl) ?_
      split_ifs <;> simp
    have hy : ∑ i ∈ range 7168, eqAtF ρ i * (if i ∈ contRowsB then kF (yOfB q l (i - 1)) else 0) =
        ∑ k ∈ range (2 ^ 13), scKF contRowsB ρ k * kF (yOfB q l k) := by
      have hfull : ∑ i ∈ range (2 ^ 13), eqAtF ρ i * (if i ∈ contRowsB then kF (yOfB q l (i - 1)) else 0) =
          ∑ i ∈ range 7168, eqAtF ρ i * (if i ∈ contRowsB then kF (yOfB q l (i - 1)) else 0) := by
        rw [show (2 : ℕ) ^ 13 = 7168 + 1024 by norm_num, Finset.sum_range_add]
        have hz : ∑ i ∈ range 1024, eqAtF ρ (7168 + i) * (if 7168 + i ∈ contRowsB then kF (yOfB q l (7168 + i - 1)) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [if_neg (fun hm ↦ by have := (contRowsB_bounds7 _ hm).2; omega), mul_zero]
        rw [hz, add_zero]
      rw [← hfull]
      -- Use standard contRows shift identity (`scKF` = `if k + 1 ∈ contRowsB then eqAtF ρ (k + 1) else 0`)
      have hsc : ∀ k < 2 ^ 13, scKF contRowsB ρ k = if k + 1 ∈ contRowsB then eqAtF ρ (k + 1) else 0 := by
        intro k hk
        unfold scKF
        split_ifs with hm
        · rfl
        · rfl
      conv_rhs => rw [Finset.sum_congr rfl fun k hk ↦ by rw [hsc k (Finset.mem_range.1 hk)]]
      have h0 : (0 : ℕ) ∉ contRowsB := fun hm ↦ by have := (contRowsB_bounds7 0 hm).1; omega
      have hlast : (8191 + 1 : ℕ) ∉ contRowsB := fun hm ↦ by have := (contRowsB_bounds7 _ hm).2; omega
      have h213 : (2 : ℕ) ^ 13 = 8191 + 1 := rfl
      conv_lhs => rw [h213, Finset.sum_range_succ']
      conv_rhs => rw [h213, Finset.sum_range_succ]
      simp only [h0, hlast, ↓reduceIte, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [mul_comm]
    rw [hsum3, hy, mul_add, mul_add]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h25, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h17 : ∑ l ∈ range 25, (if l < 17 then eqAtF lam l * ∑ i ∈ range 7168, eqAtF ρ i * kF (msgB7 q i l) else 0) =
      ∑ l ∈ range 17, eqAtF lam l * ∑ i ∈ range 7168, eqAtF ρ i * kF (msgB7 q i l) := by
    rw [show (25 : ℕ) = 17 + 8 by norm_num, Finset.sum_range_add]
    have h0 : ∑ r ∈ range 8, (if 17 + r < 17 then eqAtF lam (17 + r) * ∑ i ∈ range 7168, eqAtF ρ i * kF (msgB7 q i (17 + r)) else (0 : E2)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ if_neg (by omega)
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun l hl ↦ if_pos (Finset.mem_range.1 hl)
  have hmsg : ∀ l ∈ range 17, ∑ i ∈ range 7168, eqAtF ρ i * kF (msgB7 q i l) =
      (eqAtF [ρ.getD 12 0] 0 * ∑ x ∈ range 3072, eqAtF (ρ.take 12) x * kF (mOfB q 0 x l) +
       eqAtF [ρ.getD 12 0] 1 * ∑ x ∈ range 2560, eqAtF (ρ.take 12) x * kF (mOfB q 1 x l)) +
      selX0B ρ * stepMleF 11 (ρ.take 10 ++ [0]) (fun j ↦ xOfB q j l) +
      selX1B ρ * stepMleF 11 (ρ.take 9 ++ [0, 1]) (fun j ↦ xOfB q j l) := by
    intro l _
    rw [show (7168 : ℕ) = (3072 + 1024) + (2560 + 512) by norm_num, Finset.sum_range_add,
      Finset.sum_range_add, Finset.sum_range_add]
    have hA : ∑ x ∈ range 3072, eqAtF ρ x * kF (msgB7 q x l) =
        eqAtF [ρ.getD 12 0] 0 * ∑ x ∈ range 3072, eqAtF (ρ.take 12) x * kF (mOfB q 0 x l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := Finset.mem_range.1 hx
      rw [msgB7, if_pos (by omega), if_pos hx', eqAtF_13_split ρ hρ x (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
      ring
    have hB : ∑ j ∈ range 1024, eqAtF ρ (3072 + j) * kF (msgB7 q (3072 + j) l) =
        selX0B ρ * stepMleF 11 (ρ.take 10 ++ [0]) (fun j ↦ xOfB q j l) := by
      rw [sum_stepMleF_x0 ρ hρ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      rw [msgB7, if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel_left, eqAtF_13_x0 ρ hρ j hj']
      ring
    have hC : ∑ x ∈ range 2560, eqAtF ρ (3072 + 1024 + x) * kF (msgB7 q (3072 + 1024 + x) l) =
        eqAtF [ρ.getD 12 0] 1 * ∑ x ∈ range 2560, eqAtF (ρ.take 12) x * kF (mOfB q 1 x l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := Finset.mem_range.1 hx
      have h4 : 3072 + 1024 + x = 4096 + x := by omega
      rw [h4, msgB7, if_neg (by omega), Nat.add_sub_cancel_left, if_pos hx',
        eqAtF_13_split ρ hρ (4096 + x) (by omega),
        show (4096 + x) % 4096 = x by omega, show (4096 + x) / 4096 = 1 by omega]
      ring
    have hD : ∑ j ∈ range 512, eqAtF ρ (3072 + 1024 + (2560 + j)) * kF (msgB7 q (3072 + 1024 + (2560 + j)) l) =
        selX1B ρ * stepMleF 11 (ρ.take 9 ++ [0, 1]) (fun j ↦ xOfB q j l) := by
      rw [sum_stepMleF_x1 ρ hρ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      have h6 : 3072 + 1024 + (2560 + j) = 6656 + j := by omega
      rw [h6, msgB7, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, eqAtF_13_x1 ρ hρ j hj']
      ring
    rw [hA, hB, hC, hD]
    ring
  have h17sum : ∑ l ∈ range 17, eqAtF lam l * ∑ i ∈ range 7168, eqAtF ρ i * kF (msgB7 q i l) =
      (∑ l ∈ range 17, eqAtF lam l *
        (eqAtF [ρ.getD 12 0] 0 * ∑ x ∈ range 3072, eqAtF (ρ.take 12) x * kF (mOfB q 0 x l) +
         eqAtF [ρ.getD 12 0] 1 * ∑ x ∈ range 2560, eqAtF (ρ.take 12) x * kF (mOfB q 1 x l))) +
      selX0B ρ * (∑ l ∈ range 17, eqAtF lam l * stepMleF 11 (ρ.take 10 ++ [0]) (fun j ↦ xOfB q j l)) +
      selX1B ρ * (∑ l ∈ range 17, eqAtF lam l * stepMleF 11 (ρ.take 9 ++ [0, 1]) (fun j ↦ xOfB q j l)) := by
    rw [Finset.sum_congr rfl fun l hl ↦ by rw [hmsg l hl, mul_add, mul_add],
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h17, h17sum]
  ring

/-! ## The program and its `M_32 = 22` `GF(2^32)` output -/

/-- Shape-B sponge phase output: `(spBot, spTop)` `KClaim` pair (for Direct-Frobenius opening)
and one `liftTower` claim (`cLinkB`) on `22` vars (`cOutB` eliminated by `MITM-TOP`). -/
structure TreeOut32 where
  spClaim : KClaim E2 × KClaim E2
  claims : List StackClaim6

def TreeOut32.Holds (M : ℕ) (o : TreeOut32) (q32 : Stack) : Prop :=
  KBB.ClaimTrueB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 13 (unpackStack32 q32)) 4) 13 o.spClaim.1 ∧
    KBB.ClaimTrueB (KBB.topStateOf 13 (unpackStack32 q32) (yOfB (unpackStack32 q32))) 13 o.spClaim.2 ∧
    ∀ c ∈ o.claims, c.Holds M q32

/-- Link `in` at `ρ` (`21` `K`-vars, `7,168` rows, `SP` lanes `0..24` on 8 bits). -/
def cInB (kc : List E2) : StackClaim6 :=
  (fun pt ↦ ∑ u ∈ range 7, ∑ l ∈ range 25,
      eqAtF ((kc.take 13).drop 10) u * eqAtF (kc.drop 13) l *
      eqPt (kc.take 10 ++ bitsF u 3 ++ bitsF l 8) pt, 0)

/-- Link `M` (`21` `K`-vars): Copy 0 (`x < 3072`, `h23`) + Copy 1 (`x < 2560`, `h24`). -/
def cMB (kc : List E2) : StackClaim6 :=
  (fun pt ↦
    (∑ i ∈ range 17 ×ˢ range 3072,
      eqAtF (kc.drop 13) i.1 * (eqAtF [(kc.take 13).getD 12 0] 0 * eqAtF ((kc.take 13).take 12) i.2) *
      eqPt (bitsF (17 * i.2 + i.1 + 2 ^ 16 * streamSlotB 0) 21) pt) +
    (∑ i ∈ range 17 ×ˢ range 2560,
      eqAtF (kc.drop 13) i.1 * (eqAtF [(kc.take 13).getD 12 0] 1 * eqAtF ((kc.take 13).take 12) i.2) *
      eqPt (bitsF (17 * i.2 + i.1 + 2 ^ 16 * streamSlotB 1) 21) pt), 0)

/-- Link `X` Copy 0 (`21` `K`-vars, `704 + l` on 10 bits, `X` bit 10 = 0). -/
def cXB0 (kc : List E2) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 17, eqAtF (kc.drop 13) l *
      eqPt ((kc.take 13).take 10 ++ [0] ++ bitsF (704 + l) 10) pt, 0)

/-- Link `X` Copy 1 (`21` `K`-vars, `704 + l` on 10 bits, `X` bits `9..10` = `0, 1`). -/
def cXB1 (kc : List E2) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 17, eqAtF (kc.drop 13) l *
      eqPt ((kc.take 13).take 9 ++ [0, 1] ++ bitsF (704 + l) 10) pt, 0)

/-- Link `Y` shifted (`21` `K`-vars, sub-slots `150 + l` on 8 bits). -/
def wYB (kc : List E2) (pt : List E2) : E2 :=
  ∑ i ∈ range (2 ^ 13) ×ˢ range 25, scKF contRowsB (kc.take 13) i.1 * eqAtF (kc.drop 13) i.2 *
    eqPt (bitsF i.1 13 ++ bitsF (150 + i.2) 8) pt

/-- **Claim 4 (`21` `K`-vars)**: the `7,168`-row asymmetric link zero test at `(ρ, λ)`. -/
def cLinkB (kc : List E2) : StackClaim6 :=
  (fun pt ↦ wYB kc pt + (cInB kc).1 pt + (cMB kc).1 pt +
      selX0B (kc.take 13) * (cXB0 kc).1 pt + selX1B (kc.take 13) * (cXB1 kc).1 pt, 0)

/-- **The shape-B sponge output (`M_32 = 22`)**: `(spBot, spTop)` `KClaim` pair
and the 1 link claim lifted from `21` `K`-vars to `22` `GF(2^32)`-vars via `liftTower`. -/
noncomputable def spSB (o : KBB.SpOutB) (kc : List E2) : TreeOut32 :=
  ⟨o, [liftTower (cLinkB kc)]⟩

/-- **The shape-B sponge body**: `D = 4, S = 6` `080` caller/core at `h = 13`, plus `18` link coords. -/
noncomputable def spongeBodyB : VerifierProgram TreeOut32 :=
  KBB.spCaller6Multi 13 >>= fun o ↦ ksLinkProgB 12 >>= fun kc ↦ pure (spSB o kc)

/-! ## The claims -/

theorem sum_val {m : ℕ} {ι : Type} (s : Finset ι) (a : ι → E2) (p : ι → List E2)
    (hp : ∀ i ∈ s, (p i).length = m) (q : Stack) :
    ∑ x : Fin (2 ^ m), (∑ i ∈ s, a i * eqPt (p i) (boolPt m x)) * algebraMap K E2 (q x) =
      ∑ i ∈ s, a i * stepMleK m (p i) q :=
  (sum_holds s a p hp (q := q)
    (v := ∑ x : Fin (2 ^ m), (∑ i ∈ s, a i * eqPt (p i) (boolPt m x)) * algebraMap K E2 (q x))
    (by unfold StackClaim6.Holds; rfl)).symm

private theorem stepMleK7_eq_sum7 (r : List E2) (hr : r.length = 13) (f : ℕ → K) :
    KBB.stepMleK7 13 r f = ∑ u ∈ range 7, eqAtF (r.drop 10) u *
      stepMleK 13 (r.take 10 ++ bitsF u 3) f := by
  have hr10 : (r.take 10).length = 10 := by simp [hr]
  have hlen : (r.take 10 ++ bitsF 0 3).length = 13 := by simp [hr10]
  unfold KBB.stepMleK7
  rw [show (7 * 2 ^ (13 - 3) : ℕ) = 7 * 1024 by norm_num, sum_range_mulK 7 1024]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  unfold stepMleK
  symm
  rw [show (2 : ℕ) ^ 13 = 8 * 1024 by norm_num, sum_range_mulK 8 1024, Finset.sum_eq_single u]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xLo hxLo ↦ ?_
    have hxLo' := Finset.mem_range.1 hxLo
    have hpt : eqAtF (r.take 10 ++ bitsF u 3) (1024 * u + xLo) = eqAtF (r.take 10) xLo := by
      rw [eqAtF_append, eqAtF_mod (r.take 10), hr10,
        show (1024 * u + xLo) % 2 ^ 10 = xLo by omega,
        show (1024 * u + xLo) / 2 ^ 10 = u by omega,
        eqAtF_bitsF_lt (by omega) (by omega)]
      simp
    have hreq : eqAtF r (1024 * u + xLo) = eqAtF (r.take 10) xLo * eqAtF (r.drop 10) u := by
      conv_lhs => rw [← List.take_append_drop 10 r]
      rw [eqAtF_append, eqAtF_mod (r.take 10), hr10,
        show (1024 * u + xLo) % 2 ^ 10 = xLo by omega,
        show (1024 * u + xLo) / 2 ^ 10 = u by omega]
    rw [hpt, hreq]
    unfold kF; ring
  · intro v hv hne
    have hv' := Finset.mem_range.1 hv
    refine Finset.sum_eq_zero fun xLo hxLo ↦ ?_
    have hxLo' := Finset.mem_range.1 hxLo
    have hpt : eqAtF (r.take 10 ++ bitsF u 3) (1024 * v + xLo) = 0 := by
      rw [eqAtF_append, hr10, show (1024 * v + xLo) / 2 ^ 10 = v by omega,
        eqAtF_bitsF_lt (by omega) (by omega), ite_eq_right hne, mul_zero]
    rw [hpt, zero_mul]
  · intro hnu; exact absurd (Finset.mem_range.2 (by omega)) hnu

/-- **The shape-B sponge claims on `M_32 = 22` give the `7,168`-row core's and asymmetric link's**. -/
theorem claims_of_holdsB {o : KBB.SpOutB} {kc : List E2}
    (hc : kc.length = 18) {q32 : Stack} (hH : (spSB o kc).Holds 22 q32) :
    LinkSumB7 (unpackStack32 q32) kc ∧
      KBB.SpongeClaimsB 13 25 q32 (yOfB (unpackStack32 q32)) o := by
  set q := unpackStack32 q32
  have hρ : (kc.take 13).length = 13 := by simp [hc]
  have hρ10 : (kc.take 10).length = 10 := by simp [hc]
  have hC : ∀ c ∈ (spSB o kc).claims, c.Holds 22 q32 := hH.2.2
  have hLink21 : (cLinkB kc).Holds 21 q :=
    (liftTower_holds_iff 21 (cLinkB kc) q32).mp (hC _ List.mem_cons_self)
  refine ⟨?_, hH.1, hH.2.1⟩
  · -- LinkSumB7 q kc
    unfold StackClaim6.Holds at hLink21
    simp only [cLinkB, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hLink21
    have eA := sum_val (m := 21) (range (2 ^ 13) ×ˢ range 25)
      (fun i ↦ scKF contRowsB (kc.take 13) i.1 * eqAtF (kc.drop 13) i.2)
      (fun i ↦ bitsF i.1 13 ++ bitsF (150 + i.2) 8) (fun i _ ↦ by simp) q
    have eB : ∑ x : Fin (2 ^ 21), (cInB kc).1 (boolPt 21 x) * algebraMap K E2 (q x) =
        ∑ l ∈ range 25, eqAtF (kc.drop 13) l * KBB.stepMleK7 13 (kc.take 13) (fun x ↦ spOfB q (x + 2 ^ 13 * l)) := by
      have h1 : ∀ pt, (cInB kc).1 pt = ∑ i ∈ range 7 ×ˢ range 25,
          (eqAtF ((kc.take 13).drop 10) i.1 * eqAtF (kc.drop 13) i.2) *
          eqPt (kc.take 10 ++ bitsF i.1 3 ++ bitsF i.2 8) pt := fun pt ↦ by
        simp only [cInB, Finset.sum_product]
      simp_rw [h1]
      rw [sum_val (m := 21) (range 7 ×ˢ range 25) _ _ (fun i _ ↦ by simp [hρ10]) q, Finset.sum_product,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [stepMleK7_eq_sum7 (kc.take 13) hρ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu' := Finset.mem_range.1 hu
      have ht10 : (kc.take 13).take 10 = kc.take 10 := by rw [List.take_take]; simp
      rw [blockN (m := 21) (by simp [hρ10] : (kc.take 10 ++ bitsF u 3).length = 13) rfl (by norm_num; omega), ht10]
      unfold spOfB; ring
    have eC : ∑ x : Fin (2 ^ 21), (cMB kc).1 (boolPt 21 x) * algebraMap K E2 (q x) =
        ∑ l ∈ range 17, eqAtF (kc.drop 13) l *
          (eqAtF [(kc.take 13).getD 12 0] 0 * ∑ x ∈ range 3072, eqAtF ((kc.take 13).take 12) x * kF (mOfB q 0 x l) +
           eqAtF [(kc.take 13).getD 12 0] 1 * ∑ x ∈ range 2560, eqAtF ((kc.take 13).take 12) x * kF (mOfB q 1 x l)) := by
      simp only [cMB, add_mul, Finset.sum_add_distrib]
      rw [sum_val (m := 21) (range 17 ×ˢ range 3072) _ _ (fun _ _ ↦ by simp) q,
        sum_val (m := 21) (range 17 ×ˢ range 2560) _ _ (fun _ _ ↦ by simp) q,
        Finset.sum_product, Finset.sum_product, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (Finset.sum_congr rfl fun x hx ↦ ?_)
      · have hx' := Finset.mem_range.1 hx
        rw [stepMleK_bits (show 17 * x + l + 2 ^ 16 * streamSlotB 0 < 2 ^ 21 by simp [streamSlotB]; omega)]
        unfold mOfB; ring
      · have hx' := Finset.mem_range.1 hx
        rw [stepMleK_bits (show 17 * x + l + 2 ^ 16 * streamSlotB 1 < 2 ^ 21 by simp [streamSlotB]; omega)]
        unfold mOfB; ring
    have eD0 : ∑ x : Fin (2 ^ 21), (cXB0 kc).1 (boolPt 21 x) * algebraMap K E2 (q x) =
        ∑ l ∈ range 17, eqAtF (kc.drop 13) l * stepMleF 11 ((kc.take 13).take 10 ++ [0]) (fun j ↦ xOfB q j l) := by
      simp only [cXB0]
      rw [sum_val (m := 21) (range 17) _ _ (fun _ _ ↦ by simp [hρ]) q]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [blockN (m := 21) (by simp [hρ]) rfl (by norm_num; omega), stepMleF_eq]; rfl
    have eD1 : ∑ x : Fin (2 ^ 21), (cXB1 kc).1 (boolPt 21 x) * algebraMap K E2 (q x) =
        ∑ l ∈ range 17, eqAtF (kc.drop 13) l * stepMleF 11 ((kc.take 13).take 9 ++ [0, 1]) (fun j ↦ xOfB q j l) := by
      simp only [cXB1]
      rw [sum_val (m := 21) (range 17) _ _ (fun _ _ ↦ by simp [hρ]) q]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [blockN (m := 21) (by simp [hρ]) rfl (by norm_num; omega), stepMleF_eq]; rfl
    have vA : ∑ i ∈ range (2 ^ 13) ×ˢ range 25, scKF contRowsB (kc.take 13) i.1 * eqAtF (kc.drop 13) i.2 *
        stepMleK 21 (bitsF i.1 13 ++ bitsF (150 + i.2) 8) q =
        ∑ l ∈ range 25, eqAtF (kc.drop 13) l *
          ∑ k ∈ range (2 ^ 13), scKF contRowsB (kc.take 13) k * kF (yOfB q l k) := by
      rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.1 hk
      rw [blockN (m := 21) (bitsF_length _ _) rfl (by norm_num; omega), stepMleK_bits hk']
      unfold yOfB; ring
    unfold LinkSumB7
    simp only [wYB] at hLink21
    linear_combination hLink21 - eA - eB - eC - selX0B (kc.take 13) * eD0 - selX1B (kc.take 13) * eD1 - vA

/-! ## The doom transfer -/

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- `7,168`-row asymmetric link zero-test specification (`e2Samples gC1 18`). -/
noncomputable def ksLinkSpecB7 (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1)
    (stk : β → Stack) (R : β → Prop) :
    Spec (ksLinkProgB 12) (Doomed C (fun q ↦ LinkRelB (stk q) ∧ R q))
      (fun kc hist ↦ kc.length = 18 ∧ Doomed C (fun q ↦ LinkSumB7 (stk q) kc ∧ R q) hist) εS 0 0 :=
  ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num) (fun q ↦ linkDeltaB7 (stk q)) R
      (n := 18) (m := 17) le_rfl errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦ ⟨linkRelB_of_zeroOn hz, hR⟩)
    (fun kc _ hp ↦ ⟨hp.1, Doomed.mono hp.2 fun q ⟨hsum, hR⟩ ↦ ⟨by
      intro y hy
      have hy0 : y = 0 := by rw [hp.1] at hy; omega
      subst hy0
      have hz := foldTF_linkDeltaB7 (q := stk q) hp.1
      rw [hsum] at hz
      exact hz, hR⟩⟩) le_rfl le_rfl le_rfl)

open Classical in
/-- **The shape-B sponge body**: `MITM-TOP` 3-layer Direct-Frobenius caller/core at `h = 13`, plus `18` link coords. -/
noncomputable def bodySpecB (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) :
    Spec spongeBodyB (Doomed C (fun q ↦ SGoodB (stk q) ∧ R q))
      (fun out hist ↦ KBB.SpongeShapeB 13 out.spClaim ∧ Doomed C (fun q ↦ out.Holds 22 (stk q) ∧ R q) hist) εS 0 0 :=
  ((KBB.spongeSpecMultiW hst hcard 12 25 (by norm_num) (by norm_num) le_rfl stk (fun q ↦ yOfB (unpackStack32 (stk q)))
      (fun q ↦ LinkRelB (unpackStack32 (stk q)) ∧ R q)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : KBB.SpongeShapeB 13 o then
    ((ksLinkSpecB7 hst hcard (fun q ↦ unpackStack32 (stk q))
        (fun q ↦ KBB.SpongeClaimsB 13 25 (stk q) (yOfB (unpackStack32 (stk q))) o ∧ R q)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl, hc, hR⟩ ↦ ⟨hc, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kc ↦
    (Spec.ret (Post := fun out hist ↦ KBB.SpongeShapeB 13 out.spClaim ∧ Doomed C (fun q ↦ out.Holds 22 (stk q) ∧ R q) hist)
        (spSB o kc)).mono
      (fun _ hd ↦ ⟨hs, Doomed.mono hd.2 fun q ⟨hH, hR⟩ ↦
        ⟨(claims_of_holdsB hd.1 hH).1, (claims_of_holdsB hd.1 hH).2, hR⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The schedule and no commitment -/

/-- `b1-link`: shape B's link items, the coordinates only (`ρ ‖ λ`, `G(1)` each). -/
def linkItemsB (hk : ℕ) : List Item := rep (hk + 5) [.G 1]

theorem ksLinkB_follows (L : List V.Lev) (hh : ℕ) :
    Follows (ksLinkProgB hh) (opsOf L (linkItemsB (hh + 1))) :=
  (QK.fq_e2Samples L _ 1 _).follows

/-- Shape B's sponge items: `D = 4, S = 6` `080` caller/core at `h = 13`, the link at `h = 13`. -/
theorem spongePart_P17B : spongePartB P17B = KBB.spItemsB 13 ++ linkItemsB 13 := by
  decide +kernel

/-- **The shape-B sponge body follows `spongePartB P17B`**. -/
theorem spongeBodyB_follows (L : List V.Lev) : Follows spongeBodyB (opsOf L (spongePartB P17B)) := by
  rw [spongePart_P17B, opsOf_append, ← List.append_nil (opsOf L (linkItemsB 13))]
  exact Follows.bind' (KBB.spCaller6Multi_follows L 13 (by norm_num)) fun _ ↦
    Follows.bind' (ksLinkB_follows L 12) fun _ ↦ rfl

/-- **The shape-B sponge body commits nothing.** -/
theorem spongeBodyB_noCommit : Stmt.noCommit spongeBodyB := by
  refine QK.nc_of_follows (spongeBodyB_follows []) ?_
  rw [spongePart_P17B]
  refine QK.ops_nocap [] _ (QK.allS_append ?_ ?_)
  · rw [KBB.spItemsB_eq]
    exact QK.allS_append (by simp [QK.AllS, QK.simpleB])
      (QK.allS_append (KBB.allS_mitmLayerB 13) (QK.allS_rep (KBB.allS_layerB 13) _))
  · rw [linkItemsB]
    exact QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _

end Lvm6.SPB
