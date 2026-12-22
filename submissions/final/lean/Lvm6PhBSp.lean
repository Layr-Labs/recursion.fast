-- Shape B sponge phase (Step-16 `1-SP`: `M_K = 20` `K`-words / `M_32 = 21` `GF(2^32)`-words, `κ_s = 12`,
-- `3,712`-row `29/32` `D = 4, S = 6` `080` 9-rd `MITM-TOP` unpacked multi-segment GKR,
-- `SP-NO-SEG0` virtual segment 0 eliminating `spLink` completely (`subTB.spLink = []`, `J₀ = 4`)).
import Lvm6KMultiSpongeB
import PackedBundle0178Part1
import PackedBundle0191
import PackedBundle0200

set_option autoImplicit false

namespace Lvm6.SPB

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open LeanVM.Protocol.KeccakGkr (inState lane_inState laneWord_inState sbit)
open Lvm.E2V Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Tower32
open Lvm.ASM (εS)
open Finset

/-! ## Placements (`M_K = 20` `K`-words / `M_32 = 21` `GF(2^32)` words) and `SP-NO-SEG0` -/

/-- Stream half-slot of child `t` (`29` for Copy 0 `Pure4`, `30` for Copy 1 `Leaf4`, each `2^15` `K`-words). -/
def streamSlotB (t : ℕ) : ℕ := if t = 0 then 29 else 30

/-- `Y`'s lane `l` at row `x` (slots `125 + l` of `2^12` `K`-words, active rows `x < 3712`). -/
def yOfB (q : Stack) (l x : ℕ) : K := q (x + 2 ^ 12 * (125 + l))

/-- Child `t`'s stream word `17x + l` (slot `streamSlotB t` of `2^15` `K`-words). -/
def mOfB (q : Stack) (t x l : ℕ) : K := q (17 * x + l + 2 ^ 15 * streamSlotB t)

/-- `X(j, l)` (blocks `992 + l` of `2^10` `K`-words, `j < 512` Copy 0 `Pure4`, `512 ≤ j < 1024` Copy 1 `Leaf4`). -/
def xOfB (q : Stack) (j l : ℕ) : K := q (j + 2 ^ 10 * (992 + l))

/-- Combined continuation rows on `[0, 3712)` for Step-16 `1-SP`:
* Copy 1 `Leaf4` stream: `[1, 1590)` (`1,589` rows),
* Copy 1 `Leaf4` WOTS key leaf: `[1996, 2027)` (`31` rows, linking `1995..2026`),
* Copy 0 `Pure4` stream: `[2049, 3211)` (`1,162` rows),
* Copy 0 `Pure4` WOTS key leaf: `[3660, 3691)` (`31` rows, linking `3659..3690`). -/
def contRowsB : List ℕ :=
  ((List.range 1589).map (· + 1)) ++
  ((List.range 31).map (1996 + ·)) ++
  ((List.range 1162).map (2049 + ·)) ++
  ((List.range 31).map (3660 + ·))

theorem contRowsB_bounds29 : ∀ i ∈ contRowsB, 1 ≤ i ∧ i < 3712 := by
  intro i hi
  simp only [contRowsB, List.mem_append, List.mem_map, List.mem_range] at hi
  rcases hi with ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;> omega

theorem contRowsB_bounds : ∀ i ∈ contRowsB, 1 ≤ i ∧ i < 2 ^ 12 :=
  fun i hi ↦ ⟨(contRowsB_bounds29 i hi).1, (contRowsB_bounds29 i hi).2.trans (by norm_num)⟩

theorem contRowsB_nodup : contRowsB.Nodup := by
  have h1 : ((List.range 1589).map (· + 1)).Nodup := List.nodup_range.map fun a b h ↦ by omega
  have h2 : ((List.range 31).map (1996 + ·)).Nodup := List.nodup_range.map fun a b h ↦ by omega
  have h3 : ((List.range 1162).map (2049 + ·)).Nodup := List.nodup_range.map fun a b h ↦ by omega
  have h4 : ((List.range 31).map (3660 + ·)).Nodup := List.nodup_range.map fun a b h ↦ by omega
  unfold contRowsB
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2 ⟨h1, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩
  · intro a ha b hb; simp only [List.mem_map, List.mem_range] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb; omega
  · intro a ha b hb; simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    obtain ⟨y, hy, rfl⟩ := hb
    rcases ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> omega
  · intro a ha b hb; simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    obtain ⟨y, hy, rfl⟩ := hb
    rcases ha with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩ <;> omega

attribute [local irreducible] contRowsB

/-- Exact `29/32` (`[0, 3712)`) sponge message for row `x < 3712`, lane `l < 17`:
* `[0, 1590)`: Copy 1 `Leaf4` `STREAM_1` (`mOfB q 1 x l`),
* `[1596, 2048)`: Copy 1 `Leaf4` `X_1` (`xOfB q (512 + (x - 1536)) l`),
* `[2048, 3211)`: Copy 0 `Pure4` `STREAM_0` (`mOfB q 0 (x - 2048) l`),
* `[3260, 3712)`: Copy 0 `Pure4` `X_0` (`xOfB q (x - 3200) l`),
* buffer rows: `0`. -/
def msgB29 (q : Stack) (x l : ℕ) : K :=
  if x < 1590 then mOfB q 1 x l
  else if 1596 ≤ x ∧ x < 2048 then xOfB q (512 + (x - 1536)) l
  else if 2048 ≤ x ∧ x < 3211 then mOfB q 0 (x - 2048) l
  else if 3260 ≤ x ∧ x < 3712 then xOfB q (x - 3200) l
  else 0

/-- **`SP-NO-SEG0` virtual Keccak input column (`colOfB q`)**:
* Segment `m = 0` (`idx / 2^12 < 25`): defined directly from `Y` continuation (`contRowsB`) XOR `msgB29`,
  eliminating committed `SP[0]` (`25` slots) and `spLink` (`subTB.spLink = []`) completely!
* Segments `m ∈ 1..5` (`25 ≤ idx / 2^12`): read directly from physical slots `0..124` (`s - 25`). -/
def colOfB (q : Stack) (idx : ℕ) : K :=
  let x := idx % 2 ^ 12
  let s := idx / 2 ^ 12
  if s < 25 then
    (if x ∈ contRowsB then yOfB q s (x - 1) else 0) + (if s < 17 then msgB29 q x s else 0)
  else
    q (x + 2 ^ 12 * (s - 25))

/-- **The sponge relation of a Step-16 `1-SP` `GF(2^32)` stack `q32`** (`q = unpackStack32 q32`):
`RegionValidB 12 (colOfB q)` and `OutRel29 12 25 (colOfB q) (yOfB q)` (with `LinkRel` baked into `colOfB`). -/
def SGoodB (q32 : Stack) : Prop :=
  KBB.RegionValidB 12 (colOfB (unpackStack32 q32)) ∧
    KBB.OutRel29 12 25 (colOfB (unpackStack32 q32)) (yOfB (unpackStack32 q32))

/-! ## `spTop` Direct-Frobenius soundness (`slotOff = 0`, `h = 12`, `SP-NO-SEG0`) -/

theorem topStateOf_colOfB_eq (q : Stack) {m x j : ℕ} (hm : m < 6) (hx : x < 2 ^ 12) (hj : j < 1600) :
    topStateOf 12 (colOfB q) (yOfB q) m x j = spStateOff 0 12 q m x j := by
  unfold topStateOf spStateOff
  split_ifs with hm5
  · rw [sbit, lane_inState 12 _ (m + 1) x (by omega)]
    have hd : (x + 2 ^ 12 * (25 * (m + 1) + j / 64)) / 2 ^ 12 = 25 * (m + 1) + j / 64 := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 12), Nat.div_eq_of_lt hx, zero_add]
    have hmod : (x + 2 ^ 12 * (25 * (m + 1) + j / 64)) % 2 ^ 12 = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    simp only [colOfB, hd, hmod, show ¬ (25 * (m + 1) + j / 64 < 25) by omega, ↓reduceIte,
      show 25 * (m + 1) + j / 64 - 25 = 0 + 25 * m + j / 64 by omega]
    rfl
  · have hm5' : m = 5 := by omega
    subst hm5'
    simp only [yOfB, show 0 + 25 * 5 + j / 64 = 125 + j / 64 by omega]

/-- **`spTop` Direct-Frobenius soundness (`slotOff = 0`, `h = 12`, `M_32 = 21`)**. -/
theorem spFrobWtB_top_sum (q32 : Stack) (claim : KClaim E2) (hshape : ClaimShapeB 12 claim)
    (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), spFrobWtB 0 12 claim k (boolPt 21 idx) * ofK2 (q32 idx)) =
    claimSumB (topStateOf 12 (colOfB (unpackStack32 q32)) (yOfB (unpackStack32 q32))) 12
      claim.point claim.weights := by
  rw [spFrobWtB_sum_off 0 12 (by decide) (by decide) q32 claim hshape hlow]
  refine claimSumB_congr 12 (fun m x j hm hx hj ↦ ?_) _ _
  exact (topStateOf_colOfB_eq (unpackStack32 q32) hm (by omega) hj).symm

/-! ## `spBot` Direct-Frobenius weight & soundness (`SP-NO-SEG0`, 6 multiaffine components on `M_32 = 21`) -/

/-- Conjugate-`k` `encodeTW` lane weight for lane `l < 25`, limb `c < 2`. -/
noncomputable def encK (wtK : List E2) (l c : ℕ) : E2 :=
  ∑ b : Fin 32, tau32E2 b * encodeTW (fun z ↦ wtK.getD (64 * l + z) 0) c b.1

/-- Component 1 (`m ∈ 1..5` -> physical slots `0..124`, `u < 29`). -/
noncomputable def spBotWtHi5 (claim : KClaim E2) (k : Fin 32) (pt : List E2) : E2 :=
  let ptK := claim.point.map (invFrobE2 k.1)
  let wtK := claim.weights.map (invFrobE2 k.1)
  ∑ c ∈ range 2, ∑ u ∈ range 29, ∑ m ∈ range 5, ∑ l ∈ range 25,
    (eqAtF ((ptK.take 12).drop 7) u * eqAtF (ptK.drop 12) (m + 1) * encK wtK l c) *
    eqPt (bitsF c 1 ++ ptK.take 7 ++ bitsF u 5 ++ bitsF (25 * m + l) 8) pt

/-- Component 2 (`m = 0`, `Y` continuation at physical slots `125..149`). -/
noncomputable def spBotWtYCont (claim : KClaim E2) (k : Fin 32) (pt : List E2) : E2 :=
  let ptK := claim.point.map (invFrobE2 k.1)
  let wtK := claim.weights.map (invFrobE2 k.1)
  ∑ c ∈ range 2, ∑ k' ∈ range (2 ^ 12), ∑ l ∈ range 25,
    (eqAtF (ptK.drop 12) 0 * scKF contRowsB (ptK.take 12) k' * encK wtK l c) *
    eqPt (bitsF c 1 ++ bitsF k' 12 ++ bitsF (125 + l) 8) pt

/-- Component 3 (`m = 0`, Copy 1 `Leaf4` `STREAM_1` at `30 * 2^15`, rows `[0, 1590)`). -/
noncomputable def spBotWtStream1 (claim : KClaim E2) (k : Fin 32) (pt : List E2) : E2 :=
  let ptK := claim.point.map (invFrobE2 k.1)
  let wtK := claim.weights.map (invFrobE2 k.1)
  ∑ c ∈ range 2, ∑ x ∈ range 1590, ∑ l ∈ range 17,
    (eqAtF (ptK.drop 12) 0 * eqAtF (ptK.take 12) x * encK wtK l c) *
    eqPt (bitsF c 1 ++ bitsF (17 * x + l) 15 ++ bitsF 30 5) pt

/-- Component 4 (`m = 0`, Copy 0 `Pure4` `STREAM_0` at `29 * 2^15`, rows `[2048, 3211)`). -/
noncomputable def spBotWtStream0 (claim : KClaim E2) (k : Fin 32) (pt : List E2) : E2 :=
  let ptK := claim.point.map (invFrobE2 k.1)
  let wtK := claim.weights.map (invFrobE2 k.1)
  ∑ c ∈ range 2, ∑ x ∈ range 1163, ∑ l ∈ range 17,
    (eqAtF (ptK.drop 12) 0 * eqAtF (ptK.take 12) (2048 + x) * encK wtK l c) *
    eqPt (bitsF c 1 ++ bitsF (17 * x + l) 15 ++ bitsF 29 5) pt

/-- Components 5 & 6 (`m = 0`, `X_1` at `baseChunk = 12, copyBit = 1` and `X_0` at `baseChunk = 25, copyBit = 0`). -/
noncomputable def spBotWtX (baseChunk copyBit : ℕ) (claim : KClaim E2) (k : Fin 32) (pt : List E2) : E2 :=
  let ptK := claim.point.map (invFrobE2 k.1)
  let wtK := claim.weights.map (invFrobE2 k.1)
  ∑ c ∈ range 2, ∑ j' ∈ range 512, ∑ l ∈ range 17,
    (if 60 ≤ j' then eqAtF (ptK.drop 12) 0 * eqAtF (ptK.take 12) (128 * baseChunk + j') * encK wtK l c else 0) *
    eqPt (bitsF c 1 ++ bitsF (j' + 512 * copyBit) 10 ++ bitsF (992 + l) 10) pt

/-- **Full `SP-NO-SEG0` `spBot` Direct-Frobenius weight on `M_32 = 21` variables** (`k : Fin 32`). -/
noncomputable def spFrobWtB_bot (claim : KClaim E2) (k : Fin 32) (pt : List E2) : E2 :=
  spBotWtHi5 claim k pt + spBotWtYCont claim k pt +
    spBotWtStream1 claim k pt + spBotWtStream0 claim k pt +
    spBotWtX 12 1 claim k pt + spBotWtX 25 0 claim k pt

theorem isMA_spFrobWtB_bot (claim : KClaim E2) (k : Fin 32) : IsMA 21 (spFrobWtB_bot claim k) := by
  have hma_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → List E2 → E2),
      (∀ i ∈ s, IsMA 21 (f i)) → IsMA 21 (fun pt ↦ ∑ i ∈ s, f i pt) := fun s f hf ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using isMA_const (0 : E2) 21
    | insert a s ha ih =>
      have : (fun pt ↦ ∑ i ∈ insert a s, f i pt) = fun pt ↦ f a pt + ∑ i ∈ s, f i pt :=
        funext fun pt ↦ Finset.sum_insert ha
      rw [this]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have h1 : IsMA 21 (spBotWtHi5 claim k) :=
    hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦
      (isMA_eqPt _ 21).smul _
  have h2 : IsMA 21 (spBotWtYCont claim k) :=
    hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ (isMA_eqPt _ 21).smul _
  have h3 : IsMA 21 (spBotWtStream1 claim k) :=
    hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ (isMA_eqPt _ 21).smul _
  have h4 : IsMA 21 (spBotWtStream0 claim k) :=
    hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ (isMA_eqPt _ 21).smul _
  have h5 : IsMA 21 (spBotWtX 12 1 claim k) :=
    hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ (isMA_eqPt _ 21).smul _
  have h6 : IsMA 21 (spBotWtX 25 0 claim k) :=
    hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ (isMA_eqPt _ 21).smul _
  exact ((((h1.add h2).add h3).add h4).add h5).add h6

/-! ### Soundness of the 6 `spBot` Direct-Frobenius components -/

private theorem eqPt_bits3_boolPt {a b c d₁ d₂ d₃ : ℕ} (hd : d₁ + d₂ + d₃ = 21)
    (ha : a < 2 ^ d₁) (hb : b < 2 ^ d₂) (hc : c < 2 ^ d₃) {idx : ℕ} (hidx : idx < 2 ^ 21) :
    eqPt (bitsF a d₁ ++ bitsF b d₂ ++ bitsF c d₃) (boolPt 21 idx) =
      if idx = a + 2 ^ d₁ * b + 2 ^ (d₁ + d₂) * c then 1 else 0 := by
  have hlen : ((bitsF a d₁ ++ bitsF b d₂ ++ bitsF c d₃) : List E2).length = 21 := by
    simp only [List.length_append, bitsF_length, hd]
  rw [show (21 : ℕ) = ((bitsF a d₁ ++ bitsF b d₂ ++ bitsF c d₃) : List E2).length from hlen.symm, eqPt_boolPt]
  have h12 : ((bitsF a d₁ ++ bitsF b d₂) : List E2).length = d₁ + d₂ := by
    simp only [List.length_append, bitsF_length]
  rw [eqAtF_append, h12, eqAtF_mod ((bitsF a d₁ ++ bitsF b d₂) : List E2), h12,
    eqAtF_append, bitsF_length, eqAtF_mod (bitsF a d₁ : List E2), bitsF_length]
  have hdiv3 : idx / 2 ^ (d₁ + d₂) < 2 ^ d₃ := by
    have : 2 ^ 21 = 2 ^ (d₁ + d₂) * 2 ^ d₃ := by rw [← pow_add, hd]
    rw [this] at hidx
    exact Nat.div_lt_of_lt_mul hidx
  have hdiv2 : (idx % 2 ^ (d₁ + d₂)) / 2 ^ d₁ < 2 ^ d₂ := by
    have hlt : idx % 2 ^ (d₁ + d₂) < 2 ^ d₁ * 2 ^ d₂ := by rw [← pow_add]; exact Nat.mod_lt _ (by positivity)
    exact Nat.div_lt_of_lt_mul hlt
  have hmod1 : (idx % 2 ^ (d₁ + d₂)) % 2 ^ d₁ < 2 ^ d₁ := Nat.mod_lt _ (by positivity)
  rw [eqAtF_bitsF_lt ha hmod1, eqAtF_bitsF_lt hb hdiv2, eqAtF_bitsF_lt hc hdiv3]
  have hrec : idx = (idx % 2 ^ (d₁ + d₂)) % 2 ^ d₁ + 2 ^ d₁ * ((idx % 2 ^ (d₁ + d₂)) / 2 ^ d₁) +
      2 ^ (d₁ + d₂) * (idx / 2 ^ (d₁ + d₂)) := by
    have hA := Nat.div_add_mod idx (2 ^ (d₁ + d₂))
    have hB := Nat.div_add_mod (idx % 2 ^ (d₁ + d₂)) (2 ^ d₁)
    linarith
  have hlt12 : a + 2 ^ d₁ * b < 2 ^ (d₁ + d₂) := by
    rw [pow_add]
    have : a + 2 ^ d₁ * b < 2 ^ d₁ * (b + 1) := by nlinarith
    have : 2 ^ d₁ * (b + 1) ≤ 2 ^ d₁ * 2 ^ d₂ := Nat.mul_le_mul_left _ hb
    omega
  by_cases heq : idx = a + 2 ^ d₁ * b + 2 ^ (d₁ + d₂) * c
  · have hm12 : idx % 2 ^ (d₁ + d₂) = a + 2 ^ d₁ * b := by
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt12]
    have hc' : idx / 2 ^ (d₁ + d₂) = c := by
      rw [heq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt12, zero_add]
    have hb' : (idx % 2 ^ (d₁ + d₂)) / 2 ^ d₁ = b := by
      rw [hm12, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
    have ha' : (idx % 2 ^ (d₁ + d₂)) % 2 ^ d₁ = a := by
      rw [hm12, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    rw [ite_eq_left heq, ite_eq_left ha', ite_eq_left hb', ite_eq_left hc']
    ring
  · rw [ite_eq_right heq]
    by_cases h1 : (idx % 2 ^ (d₁ + d₂)) % 2 ^ d₁ = a
    · by_cases h2 : (idx % 2 ^ (d₁ + d₂)) / 2 ^ d₁ = b
      · by_cases h3 : idx / 2 ^ (d₁ + d₂) = c
        · exact absurd (by rw [hrec, h1, h2, h3]) heq
        · rw [ite_eq_right h3, mul_zero]
      · rw [ite_eq_right h2, mul_zero, zero_mul]
    · rw [ite_eq_right h1, zero_mul, zero_mul]

private theorem encK_eq_invFrob (claim : KClaim E2) (k : Fin 32) (l c : ℕ) (coeff : E2) :
    invFrobE2 k.1 coeff * encK (claim.weights.map (invFrobE2 k.1)) l c =
      ∑ b : Fin 32, tau32E2 b *
        invFrobE2 k.1 (encodeTW (fun z ↦ coeff * claim.weights.getD (64 * l + z) 0) c b.1) := by
  unfold encK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [invFrobE2_encodeTW]
  have hwt : (fun z ↦ invFrobE2 k.1 (coeff * claim.weights.getD (64 * l + z) 0)) =
      fun z ↦ invFrobE2 k.1 coeff * (claim.weights.map (invFrobE2 k.1)).getD (64 * l + z) 0 := by
    funext z
    rw [invFrobE2_mul]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases claim.weights[64 * l + z]? <;> simp [invFrobE2_zero]
  rw [hwt]
  unfold encodeTW
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> ring

private theorem frob32_single_word (q32 : Stack) (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low)
    (claim : KClaim E2) (w₀ l : ℕ) (hw₀ : w₀ < 2 ^ 20) (coeff : E2) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21),
        (∑ c ∈ range 2, invFrobE2 k.1 coeff * encK (claim.weights.map (invFrobE2 k.1)) l c *
          (if idx.1 = 2 * w₀ + c then 1 else 0)) * ofK2 (q32 idx)) =
    coeff * ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
      bitF ((unpackStack32 q32 w₀).toBitVec.getLsbD z) := by
  let A : ℕ → ℕ → E2 := fun w z ↦ if w = w₀ then coeff * claim.weights.getD (64 * l + z) 0 else 0
  have hL := frob32_encodeTW_sum 20 q32 hlow A
  have hpt : ∀ (k : Fin 32) (idx : Fin (2 ^ 21)),
      (∑ c ∈ range 2, invFrobE2 k.1 coeff * encK (claim.weights.map (invFrobE2 k.1)) l c *
        (if idx.1 = 2 * w₀ + c then 1 else 0)) =
      ∑ b : Fin 32, tau32E2 b * invFrobE2 k.1 (encodeTW (A (idx.1 / 2)) (idx.1 % 2) b.1) := by
    intro k idx
    by_cases hw : idx.1 / 2 = w₀
    · have hidx : idx.1 = 2 * w₀ + idx.1 % 2 := by omega
      rw [Finset.sum_eq_single (idx.1 % 2)]
      · rw [if_pos hidx, mul_one, encK_eq_invFrob]
        refine Finset.sum_congr rfl fun b _ ↦ congrArg (tau32E2 b * invFrobE2 k.1 ·) ?_
        unfold encodeTW; refine Finset.sum_congr rfl fun z _ ↦ ?_; split_ifs <;> simp [A, hw]
      · intro c hc hne; rw [if_neg (by omega), mul_zero]
      · intro hna; exact absurd (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) hna
    · rw [Finset.sum_eq_zero fun c hc ↦ by
        have := Finset.mem_range.1 hc; rw [if_neg (by omega), mul_zero]]
      symm
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have h0 : encodeTW (A (idx.1 / 2)) (idx.1 % 2) b.1 = 0 := by
        unfold encodeTW; refine Finset.sum_eq_zero fun z _ ↦ ?_; split_ifs <;> simp [A, hw]
      rw [h0, invFrobE2_zero, mul_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ congrArg (frobE2 k.1) (Finset.sum_congr rfl fun idx _ ↦ by rw [hpt k idx]), hL]
  rw [Finset.sum_eq_single w₀]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ by simp [A, mul_assoc]
  · intro w _ hne; exact Finset.sum_eq_zero fun z _ ↦ by simp [A, hne]
  · intro hna; exact absurd (Finset.mem_range.2 hw₀) hna

private theorem frob32_linear_sum {ι : Type} (s : Finset ι) (f : ι → Fin 32 → Fin (2 ^ 21) → E2) (q32 : Stack) :
    ∑ k : Fin 32, frobE2 k.1 (∑ idx : Fin (2 ^ 21), (∑ i ∈ s, f i k idx) * ofK2 (q32 idx)) =
      ∑ i ∈ s, ∑ k : Fin 32, frobE2 k.1 (∑ idx : Fin (2 ^ 21), f i k idx * ofK2 (q32 idx)) := by
  have h1 : ∀ k : Fin 32, frobE2 k.1 (∑ idx : Fin (2 ^ 21), (∑ i ∈ s, f i k idx) * ofK2 (q32 idx)) =
      ∑ i ∈ s, frobE2 k.1 (∑ idx : Fin (2 ^ 21), f i k idx * ofK2 (q32 idx)) := fun k ↦ by
    rw [← frobE2_sum]
    refine congrArg (frobE2 k.1) ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_comm]

private theorem frob32_add_wt (f g : Fin 32 → Fin (2 ^ 21) → E2) (q32 : Stack) :
    ∑ k : Fin 32, frobE2 k.1 (∑ idx : Fin (2 ^ 21), (f k idx + g k idx) * ofK2 (q32 idx)) =
      (∑ k : Fin 32, frobE2 k.1 (∑ idx : Fin (2 ^ 21), f k idx * ofK2 (q32 idx))) +
      (∑ k : Fin 32, frobE2 k.1 (∑ idx : Fin (2 ^ 21), g k idx * ofK2 (q32 idx))) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← frobE2_add, ← Finset.sum_add_distrib]
  refine congrArg (frobE2 k.1) (Finset.sum_congr rfl fun idx _ ↦ by ring)

private theorem bitF_add_word (a b : K) (z : ℕ) :
    (bitF ((a + b).toBitVec.getLsbD z) : E2) =
      bitF (a.toBitVec.getLsbD z) + bitF (b.toBitVec.getLsbD z) := by
  have hbv : (a + b).toBitVec.getLsbD z = (a.toBitVec.getLsbD z ^^ b.toBitVec.getLsbD z) := by
    show (BF64.ofBitVec (a.toBitVec ^^^ b.toBitVec)).toBitVec.getLsbD z = _
    rw [BF64.toBitVec_ofBitVec, BitVec.getLsbD_xor]
  rw [hbv, bitF_xor]

private theorem spBotWtHi5_sum (q32 : Stack) (claim : KClaim E2) (hshape : ClaimShapeB 12 claim)
    (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), spBotWtHi5 claim k (boolPt 21 idx) * ofK2 (q32 idx)) =
    ∑ m ∈ range 5, eqAtF (claim.point.drop 12) (m + 1) *
      ∑ x ∈ range 3712, eqAtF (claim.point.take 12) x *
        ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((unpackStack32 q32 (x + 2 ^ 12 * (25 * m + l))).toBitVec.getLsbD z) := by
  have h3712 : (3712 : ℕ) = 29 * 128 := rfl
  have htake : claim.point.take 7 = (claim.point.take 12).take 7 := by rw [List.take_take]; rfl
  have h7 : (claim.point.take 7).length = 7 := by simp [hshape.1]
  have hrew : ∀ (k : Fin 32) (idx : Fin (2 ^ 21)),
      spBotWtHi5 claim k (boolPt 21 idx) =
        ∑ m ∈ range 5, ∑ u ∈ range 29, ∑ xLo ∈ range 128, ∑ l ∈ range 25, ∑ c ∈ range 2,
          invFrobE2 k.1 (eqAtF (claim.point.drop 12) (m + 1) * eqAtF (claim.point.take 12) (128 * u + xLo)) *
            encK (claim.weights.map (invFrobE2 k.1)) l c *
            (if idx.1 = 2 * (128 * u + xLo + 2 ^ 12 * (25 * m + l)) + c then 1 else 0) := by
    intro k idx
    unfold spBotWtHi5
    dsimp only
    have hLoK : ((claim.point.map (invFrobE2 k.1)).take 7).length = 7 := by simp [hshape.1]
    have hsp : ∀ c ∈ range 2, ∀ u ∈ range 29, ∀ m ∈ range 5, ∀ l ∈ range 25,
        eqPt (bitsF c 1 ++ (claim.point.map (invFrobE2 k.1)).take 7 ++ bitsF u 5 ++ bitsF (25 * m + l) 8)
          (boolPt 21 idx.1) =
        ∑ xLo ∈ range 128,
          eqAtF ((claim.point.map (invFrobE2 k.1)).take 7) xLo *
            (if idx.1 = 2 * (128 * u + xLo + 2 ^ 12 * (25 * m + l)) + c then 1 else 0) := by
      intro c hc u hu m hm l hl
      have hc' := Finset.mem_range.1 hc; have hu' := Finset.mem_range.1 hu
      have hm' := Finset.mem_range.1 hm; have hl' := Finset.mem_range.1 hl
      rw [eqPt_spFrob29_boolPt 12 (by decide) _ hLoK c u (25 * m + l) hc' (by omega) (by omega) idx.1 idx.2]
      have h128 : (2 : ℕ) ^ (12 - 5) = 128 := rfl
      rw [h128]
      by_cases hact : idx.1 % 2 = c ∧ ((idx.1 / 2) % 2 ^ 12) / 128 = u ∧ (idx.1 / 2) / 2 ^ 12 = 25 * m + l
      · rw [ite_eq_left hact]
        set xLo₀ := ((idx.1 / 2) % 2 ^ 12) % 128
        rw [Finset.sum_eq_single xLo₀]
        · rw [ite_eq_left (by omega), mul_one]
        · intro xLo hxLo hne; have := Finset.mem_range.1 hxLo; rw [ite_eq_right (by omega), mul_zero]
        · intro hna; exact absurd (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) hna
      · rw [ite_eq_right hact]
        symm; refine Finset.sum_eq_zero fun xLo hxLo ↦ ?_
        have := Finset.mem_range.1 hxLo
        rw [ite_eq_right (by omega), mul_zero]
    rw [Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun u hu ↦
      Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ by
        rw [hsp c hc u hu m hm l hl, Finset.mul_sum]]
    -- Reorder sums `(c, u, m, l, xLo)` -> `(m, u, xLo, l, c)`
    rw [Finset.sum_comm] -- u, c
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm] -- m, c
    rw [Finset.sum_comm] -- m, u
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    have hm' := Finset.mem_range.1 hm; have hu' := Finset.mem_range.1 hu
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm] -- xLo, l
    rw [Finset.sum_comm] -- xLo, c
    refine Finset.sum_congr rfl fun xLo hxLo ↦ ?_
    have hxLo' := Finset.mem_range.1 hxLo
    rw [Finset.sum_comm] -- l, c
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have heqX : eqAtF (claim.point.take 12) (128 * u + xLo) =
        eqAtF (claim.point.take 7) xLo * eqAtF ((claim.point.take 12).drop 7) u := by
      conv_lhs => rw [← List.take_append_drop 7 (claim.point.take 12), ← htake]
      rw [eqAtF_append, h7, eqAtF_mod (claim.point.take 7), h7,
        show 128 * u + xLo = xLo + 2 ^ 7 * u by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega : xLo < 2 ^ 7), zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : xLo < 2 ^ 7)]
    rw [heqX, invFrobE2_mul, invFrobE2_mul, invFrobE2_eqAtF, invFrobE2_eqAtF, invFrobE2_eqAtF,
      ← List.map_take, ← List.map_drop, ← List.map_take, ← List.map_drop]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ congrArg (frobE2 k.1)
    (Finset.sum_congr rfl fun idx _ ↦ by rw [hrew k idx])]
  rw [frob32_linear_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [frob32_linear_sum, h3712, sum_range_mulK 29 128, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [frob32_linear_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xLo hxLo ↦ ?_
  have hxLo' := Finset.mem_range.1 hxLo
  rw [frob32_linear_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [frob32_single_word q32 hlow claim (128 * u + xLo + 2 ^ 12 * (25 * m + l)) l (by omega)]
  ring

private theorem spBotWtYCont_sum (q32 : Stack) (claim : KClaim E2) (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), spBotWtYCont claim k (boolPt 21 idx) * ofK2 (q32 idx)) =
    eqAtF (claim.point.drop 12) 0 *
      ∑ x ∈ range 3712, eqAtF (claim.point.take 12) x *
        ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((if x ∈ contRowsB then yOfB (unpackStack32 q32) l (x - 1) else 0).toBitVec.getLsbD z) := by
  have hrew : ∀ (k : Fin 32) (idx : Fin (2 ^ 21)),
      spBotWtYCont claim k (boolPt 21 idx) =
        ∑ k' ∈ range (2 ^ 12), ∑ l ∈ range 25, ∑ c ∈ range 2,
          invFrobE2 k.1 (eqAtF (claim.point.drop 12) 0 * scKF contRowsB (claim.point.take 12) k') *
            encK (claim.weights.map (invFrobE2 k.1)) l c *
            (if idx.1 = 2 * (k' + 2 ^ 12 * (125 + l)) + c then 1 else 0) := by
    intro k idx
    unfold spBotWtYCont
    dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hk'' := Finset.mem_range.1 hk'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun c hc ↦ ?_
    have hl' := Finset.mem_range.1 hl; have hc' := Finset.mem_range.1 hc
    rw [eqPt_bits3_boolPt (d₁ := 1) (d₂ := 12) (d₃ := 8) rfl hc' hk'' (by omega) idx.2,
      show c + 2 ^ 1 * k' + 2 ^ (1 + 12) * (125 + l) = 2 * (k' + 2 ^ 12 * (125 + l)) + c by ring,
      invFrobE2_mul, invFrobE2_eqAtF, List.map_drop]
    have hsc : invFrobE2 k.1 (scKF contRowsB (claim.point.take 12) k') =
        scKF contRowsB ((claim.point.map (invFrobE2 k.1)).take 12) k' := by
      unfold scKF; split_ifs
      · rw [invFrobE2_eqAtF, List.map_take]
      · exact invFrobE2_zero k.1
    rw [hsc]
  rw [Finset.sum_congr rfl fun k _ ↦ congrArg (frobE2 k.1)
    (Finset.sum_congr rfl fun idx _ ↦ by rw [hrew k idx])]
  rw [frob32_linear_sum]
  have hinner : ∀ k' ∈ range (2 ^ 12),
      ∑ k : Fin 32, frobE2 k.1 (∑ idx : Fin (2 ^ 21),
        (∑ l ∈ range 25, ∑ c ∈ range 2,
          invFrobE2 k.1 (eqAtF (claim.point.drop 12) 0 * scKF contRowsB (claim.point.take 12) k') *
            encK (claim.weights.map (invFrobE2 k.1)) l c *
            (if idx.1 = 2 * (k' + 2 ^ 12 * (125 + l)) + c then 1 else 0)) * ofK2 (q32 idx)) =
      eqAtF (claim.point.drop 12) 0 * (scKF contRowsB (claim.point.take 12) k' *
        ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((yOfB (unpackStack32 q32) l k').toBitVec.getLsbD z)) := by
    intro k' hk'
    have hk'' := Finset.mem_range.1 hk'
    rw [frob32_linear_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [frob32_single_word q32 hlow claim (k' + 2 ^ 12 * (125 + l)) l (by omega)]
    unfold yOfB; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  refine congrArg (eqAtF (claim.point.drop 12) 0 * ·) ?_
  -- Reindex `k' ∈ range (2^12)` (`k' + 1 ∈ contRowsB`) <-> `x ∈ range 3712` (`x ∈ contRowsB`)
  have hfull : ∑ x ∈ range (2 ^ 12), eqAtF (claim.point.take 12) x *
        ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((if x ∈ contRowsB then yOfB (unpackStack32 q32) l (x - 1) else 0).toBitVec.getLsbD z) =
      ∑ x ∈ range 3712, eqAtF (claim.point.take 12) x *
        ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((if x ∈ contRowsB then yOfB (unpackStack32 q32) l (x - 1) else 0).toBitVec.getLsbD z) := by
    rw [show (2 : ℕ) ^ 12 = 3712 + 384 by norm_num, Finset.sum_range_add]
    have hhi : ∑ x ∈ range 384, eqAtF (claim.point.take 12) (3712 + x) *
        ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((if 3712 + x ∈ contRowsB then yOfB (unpackStack32 q32) l (3712 + x - 1) else 0).toBitVec.getLsbD z) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun z _ ↦ by
          rw [ite_eq_right (fun hm ↦ by have := (contRowsB_bounds29 _ hm).2; omega)]
          have hb0 : (0 : K).toBitVec.getLsbD z = false := by
            show (BF64.ofBitVec 0).toBitVec.getLsbD z = false
            rw [BF64.toBitVec_ofBitVec]; simp
          rw [hb0]; simp [bitF], mul_zero]
    rw [hhi, add_zero]
  rw [← hfull]
  have h0 : (0 : ℕ) ∉ contRowsB := fun hm ↦ by have := (contRowsB_bounds29 0 hm).1; omega
  have hlast : (4095 + 1 : ℕ) ∉ contRowsB := fun hm ↦ by have := (contRowsB_bounds29 _ hm).2; omega
  have h212 : (2 : ℕ) ^ 12 = 4095 + 1 := rfl
  conv_lhs => rw [h212, Finset.sum_range_succ]
  conv_rhs => rw [h212, Finset.sum_range_succ']
  simp only [scKF, h0, hlast, ↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel]
  have hz0 : ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
      bitF ((0 : K).toBitVec.getLsbD z) = (0 : E2) := by
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
    have hb0 : (0 : K).toBitVec.getLsbD z = false := by
      show (BF64.ofBitVec 0).toBitVec.getLsbD z = false
      rw [BF64.toBitVec_ofBitVec]; simp
    rw [hb0]; simp [bitF]
  rw [hz0, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  split_ifs
  · rfl
  · rw [hz0, mul_zero, zero_mul]

private theorem spBotWtStream1_sum (q32 : Stack) (claim : KClaim E2)
    (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), spBotWtStream1 claim k (boolPt 21 idx) * ofK2 (q32 idx)) =
    eqAtF (claim.point.drop 12) 0 *
      ∑ x ∈ range 1590, eqAtF (claim.point.take 12) x *
        ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((mOfB (unpackStack32 q32) 1 x l).toBitVec.getLsbD z) := by
  have hrew : ∀ (k : Fin 32) (idx : Fin (2 ^ 21)),
      spBotWtStream1 claim k (boolPt 21 idx) =
        ∑ x ∈ range 1590, ∑ l ∈ range 17, ∑ c ∈ range 2,
          invFrobE2 k.1 (eqAtF (claim.point.drop 12) 0 * eqAtF (claim.point.take 12) x) *
            encK (claim.weights.map (invFrobE2 k.1)) l c *
            (if idx.1 = 2 * (17 * x + l + 2 ^ 15 * 30) + c then 1 else 0) := by
    intro k idx
    unfold spBotWtStream1; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun c hc ↦ ?_
    have hl' := Finset.mem_range.1 hl; have hc' := Finset.mem_range.1 hc
    rw [eqPt_bits3_boolPt (d₁ := 1) (d₂ := 15) (d₃ := 5) rfl hc' (by omega) (by decide) idx.2,
      show c + 2 ^ 1 * (17 * x + l) + 2 ^ (1 + 15) * 30 = 2 * (17 * x + l + 2 ^ 15 * 30) + c by ring,
      invFrobE2_mul, invFrobE2_eqAtF, invFrobE2_eqAtF, List.map_drop, List.map_take]
  rw [Finset.sum_congr rfl fun k _ ↦ congrArg (frobE2 k.1)
    (Finset.sum_congr rfl fun idx _ ↦ by rw [hrew k idx]), frob32_linear_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  rw [frob32_linear_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [frob32_single_word q32 hlow claim (17 * x + l + 2 ^ 15 * 30) l (by omega)]
  unfold mOfB streamSlotB; simp [mul_assoc]

private theorem spBotWtStream0_sum (q32 : Stack) (claim : KClaim E2)
    (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), spBotWtStream0 claim k (boolPt 21 idx) * ofK2 (q32 idx)) =
    eqAtF (claim.point.drop 12) 0 *
      ∑ x ∈ range 1163, eqAtF (claim.point.take 12) (2048 + x) *
        ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((mOfB (unpackStack32 q32) 0 x l).toBitVec.getLsbD z) := by
  have hrew : ∀ (k : Fin 32) (idx : Fin (2 ^ 21)),
      spBotWtStream0 claim k (boolPt 21 idx) =
        ∑ x ∈ range 1163, ∑ l ∈ range 17, ∑ c ∈ range 2,
          invFrobE2 k.1 (eqAtF (claim.point.drop 12) 0 * eqAtF (claim.point.take 12) (2048 + x)) *
            encK (claim.weights.map (invFrobE2 k.1)) l c *
            (if idx.1 = 2 * (17 * x + l + 2 ^ 15 * 29) + c then 1 else 0) := by
    intro k idx
    unfold spBotWtStream0; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun c hc ↦ ?_
    have hl' := Finset.mem_range.1 hl; have hc' := Finset.mem_range.1 hc
    rw [eqPt_bits3_boolPt (d₁ := 1) (d₂ := 15) (d₃ := 5) rfl hc' (by omega) (by decide) idx.2,
      show c + 2 ^ 1 * (17 * x + l) + 2 ^ (1 + 15) * 29 = 2 * (17 * x + l + 2 ^ 15 * 29) + c by ring,
      invFrobE2_mul, invFrobE2_eqAtF, invFrobE2_eqAtF, List.map_drop, List.map_take]
  rw [Finset.sum_congr rfl fun k _ ↦ congrArg (frobE2 k.1)
    (Finset.sum_congr rfl fun idx _ ↦ by rw [hrew k idx]), frob32_linear_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  rw [frob32_linear_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [frob32_single_word q32 hlow claim (17 * x + l + 2 ^ 15 * 29) l (by omega)]
  unfold mOfB streamSlotB; simp [mul_assoc]

private theorem spBotWtX_sum (baseChunk copyBit : ℕ) (hcb : copyBit < 2) (q32 : Stack) (claim : KClaim E2)
    (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), spBotWtX baseChunk copyBit claim k (boolPt 21 idx) * ofK2 (q32 idx)) =
    eqAtF (claim.point.drop 12) 0 *
      ∑ j' ∈ range 512, (if 60 ≤ j' then eqAtF (claim.point.take 12) (128 * baseChunk + j') *
        ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((xOfB (unpackStack32 q32) (j' + 512 * copyBit) l).toBitVec.getLsbD z) else 0) := by
  have hrew : ∀ (k : Fin 32) (idx : Fin (2 ^ 21)),
      spBotWtX baseChunk copyBit claim k (boolPt 21 idx) =
        ∑ j' ∈ range 512, ∑ l ∈ range 17, ∑ c ∈ range 2,
          invFrobE2 k.1 (if 60 ≤ j' then eqAtF (claim.point.drop 12) 0 * eqAtF (claim.point.take 12) (128 * baseChunk + j') else 0) *
            encK (claim.weights.map (invFrobE2 k.1)) l c *
            (if idx.1 = 2 * (j' + 512 * copyBit + 2 ^ 10 * (992 + l)) + c then 1 else 0) := by
    intro k idx
    unfold spBotWtX; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    have hj'' := Finset.mem_range.1 hj'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun c hc ↦ ?_
    have hl' := Finset.mem_range.1 hl; have hc' := Finset.mem_range.1 hc
    rw [eqPt_bits3_boolPt (d₁ := 1) (d₂ := 10) (d₃ := 10) rfl hc' (by omega) (by omega) idx.2,
      show c + 2 ^ 1 * (j' + 512 * copyBit) + 2 ^ (1 + 10) * (992 + l) =
        2 * (j' + 512 * copyBit + 2 ^ 10 * (992 + l)) + c by ring]
    by_cases h60 : 60 ≤ j'
    · simp only [h60, ↓reduceIte, invFrobE2_mul, invFrobE2_eqAtF, ← List.map_drop, ← List.map_take]
    · simp [h60, invFrobE2_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ congrArg (frobE2 k.1)
    (Finset.sum_congr rfl fun idx _ ↦ by rw [hrew k idx]), frob32_linear_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' hj' ↦ ?_
  have hj'' := Finset.mem_range.1 hj'
  rw [frob32_linear_sum]
  by_cases h60 : 60 ≤ j'
  · simp only [h60, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    have h1 := frob32_single_word q32 hlow claim (j' + 512 * copyBit + 2 ^ 10 * (992 + l)) l (by omega)
      (eqAtF (claim.point.drop 12) 0 * eqAtF (claim.point.take 12) (128 * baseChunk + j'))
    rw [h1]; unfold xOfB; ring
  · simp only [h60, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [invFrobE2_zero, frobE2_zero]

/-- **Exact `SP-NO-SEG0` `spBot` Direct-Frobenius soundness on `M_32 = 21`**:
the Frobenius trace of the 32 conjugate `spFrobWtB_bot` evaluations equals
`claimSumB (statesOfB (inState 12 (colOfB (unpackStack32 q32))) 4) 12 claim.point claim.weights`! -/
theorem spFrobWtB_bot_sum (q32 : Stack) (claim : KClaim E2) (hshape : ClaimShapeB 12 claim)
    (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), spFrobWtB_bot claim k (boolPt 21 idx) * ofK2 (q32 idx)) =
    claimSumB (statesOfB (inState 12 (colOfB (unpackStack32 q32))) 4) 12 claim.point claim.weights := by
  set q := unpackStack32 q32
  unfold spFrobWtB_bot
  rw [frob32_add_wt, frob32_add_wt, frob32_add_wt, frob32_add_wt, frob32_add_wt,
    spBotWtHi5_sum q32 claim hshape hlow,
    spBotWtYCont_sum q32 claim hlow,
    spBotWtStream1_sum q32 claim hlow,
    spBotWtStream0_sum q32 claim hlow,
    spBotWtX_sum 12 1 (by decide) q32 claim hlow,
    spBotWtX_sum 25 0 (by decide) q32 claim hlow]
  -- Expand RHS `claimSumB` into `m = 0` + `m ∈ 1..5` on `x < 3712`
  have ha : (claim.point.take 12).length = 12 := by simp [hshape.1]
  have hRHS : claimSumB (statesOfB (inState 12 (colOfB q)) 4) 12 claim.point claim.weights =
      (eqAtF (claim.point.drop 12) 0 *
        ∑ x ∈ range 3712, eqAtF (claim.point.take 12) x *
          ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((colOfB q (x + 2 ^ 12 * l)).toBitVec.getLsbD z)) +
      ∑ m ∈ range 5, eqAtF (claim.point.drop 12) (m + 1) *
        ∑ x ∈ range 3712, eqAtF (claim.point.take 12) x *
          ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((q (x + 2 ^ 12 * (25 * m + l))).toBitVec.getLsbD z) := by
    rw [claimSumB, show (2 : ℕ) ^ (12 + 3) = 8 * 2 ^ 12 by norm_num, sum_range_mulK 8 (2 ^ 12),
      show (8 : ℕ) = 6 + 2 from rfl, Finset.sum_range_add]
    have hzm : ∑ m ∈ range 2, ∑ x ∈ range (2 ^ 12),
        (if activeZB 12 (2 ^ 12 * (6 + m) + x) then
          eqAtF claim.point (2 ^ 12 * (6 + m) + x) *
            ∑ j ∈ range 1600, claim.weights.getD j 0 *
              bitF (statesOfB (inState 12 (colOfB q)) 4 ((2 ^ 12 * (6 + m) + x) / 2 ^ 12)
                ((2 ^ 12 * (6 + m) + x) % 2 ^ 12) j)
        else 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun x hx ↦ by
        have hx' := Finset.mem_range.1 hx
        have hd : (2 ^ 12 * (6 + m) + x) / 2 ^ 12 = 6 + m := by
          rw [Nat.mul_add_div (Nat.two_pow_pos 12), Nat.div_eq_of_lt hx', add_zero]
        exact if_neg (fun hc ↦ by have := hc.1; omega)
    rw [hzm, add_zero]
    have hseg : ∀ m ∈ range 6,
        ∑ x ∈ range (2 ^ 12),
          (if activeZB 12 (2 ^ 12 * m + x) then
            eqAtF claim.point (2 ^ 12 * m + x) *
              ∑ j ∈ range 1600, claim.weights.getD j 0 *
                bitF (statesOfB (inState 12 (colOfB q)) 4 ((2 ^ 12 * m + x) / 2 ^ 12)
                  ((2 ^ 12 * m + x) % 2 ^ 12) j)
          else 0) =
        eqAtF (claim.point.drop 12) m *
          ∑ x ∈ range 3712, eqAtF (claim.point.take 12) x *
            ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
              bitF ((colOfB q (x + 2 ^ 12 * (25 * m + l))).toBitVec.getLsbD z) := by
      intro m hm
      have hm' := Finset.mem_range.1 hm
      rw [show range (2 ^ 12) = range (3712 + 384) from rfl, Finset.sum_range_add]
      have hhi : ∑ x ∈ range 384,
          (if activeZB 12 (2 ^ 12 * m + (3712 + x)) then
            eqAtF claim.point (2 ^ 12 * m + (3712 + x)) *
              ∑ j ∈ range 1600, claim.weights.getD j 0 *
                bitF (statesOfB (inState 12 (colOfB q)) 4 ((2 ^ 12 * m + (3712 + x)) / 2 ^ 12)
                  ((2 ^ 12 * m + (3712 + x)) % 2 ^ 12) j)
          else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx' := Finset.mem_range.1 hx
          have hmod : (2 ^ 12 * m + (3712 + x)) % 2 ^ 12 = 3712 + x := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          exact if_neg (fun hc ↦ by have := hc.2; omega)
      rw [hhi, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := Finset.mem_range.1 hx
      have hd : (2 ^ 12 * m + x) / 2 ^ 12 = m := by
        rw [Nat.mul_add_div (Nat.two_pow_pos 12), Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : (2 ^ 12 * m + x) % 2 ^ 12 = x := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [if_pos ⟨by omega, by omega⟩, hd, hmod]
      conv_lhs => rw [← List.take_append_drop 12 claim.point]
      rw [eqAtF_append, ha, hd, eqAtF_mod (claim.point.take 12), ha, hmod,
        show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulK 25 64]
      have hst : ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF (statesOfB (inState 12 (colOfB q)) 4 m x (64 * l + z)) =
          ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((colOfB q (x + 2 ^ 12 * (25 * m + l))).toBitVec.getLsbD z) :=
        Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun z hz ↦ by
          have hl' := Finset.mem_range.1 hl; have hz' := Finset.mem_range.1 hz
          rw [statesB_4 12 (colOfB q) m x (by omega),
            show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]
      rw [hst]; ring
    rw [Finset.sum_congr rfl hseg, show (6 : ℕ) = 5 + 1 from rfl, Finset.sum_range_succ']
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m _ ↦ congrArg _ (Finset.sum_congr rfl fun x hx ↦
      congrArg _ (Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun z _ ↦ ?_)))
    · simp only [Nat.mul_zero, Nat.zero_add]
    · have hx' := Finset.mem_range.1 hx; have hl' := Finset.mem_range.1 hl
      have hd : (x + 2 ^ 12 * (25 * (m + 1) + l)) / 2 ^ 12 = 25 * (m + 1) + l := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 12), Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : (x + 2 ^ 12 * (25 * (m + 1) + l)) % 2 ^ 12 = x := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp only [colOfB, hd, hmod, show ¬ (25 * (m + 1) + l < 25) by omega, ↓reduceIte,
        show 25 * (m + 1) + l - 25 = 25 * m + l by omega]
  rw [hRHS]
  -- Split `m = 0` `colOfB` into `yCont` + `msgB29` via `bitF_add_word`, then split `3712` into the 4 disjoint ranges!
  have hm0 : eqAtF (claim.point.drop 12) 0 *
        ∑ x ∈ range 3712, eqAtF (claim.point.take 12) x *
          ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((colOfB q (x + 2 ^ 12 * l)).toBitVec.getLsbD z) =
      (eqAtF (claim.point.drop 12) 0 *
        ∑ x ∈ range 3712, eqAtF (claim.point.take 12) x *
          ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((if x ∈ contRowsB then yOfB q l (x - 1) else 0).toBitVec.getLsbD z)) +
      (eqAtF (claim.point.drop 12) 0 *
        ∑ x ∈ range 1590, eqAtF (claim.point.take 12) x *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((mOfB q 1 x l).toBitVec.getLsbD z)) +
      (eqAtF (claim.point.drop 12) 0 *
        ∑ x ∈ range 1163, eqAtF (claim.point.take 12) (2048 + x) *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((mOfB q 0 x l).toBitVec.getLsbD z)) +
      (eqAtF (claim.point.drop 12) 0 *
        ∑ j' ∈ range 512, (if 60 ≤ j' then eqAtF (claim.point.take 12) (128 * 12 + j') *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((xOfB q (j' + 512 * 1) l).toBitVec.getLsbD z) else 0)) +
      (eqAtF (claim.point.drop 12) 0 *
        ∑ j' ∈ range 512, (if 60 ≤ j' then eqAtF (claim.point.take 12) (128 * 25 + j') *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((xOfB q (j' + 512 * 0) l).toBitVec.getLsbD z) else 0)) := by
    have hsplit_add : ∑ x ∈ range 3712, eqAtF (claim.point.take 12) x *
          ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((colOfB q (x + 2 ^ 12 * l)).toBitVec.getLsbD z) =
        (∑ x ∈ range 3712, eqAtF (claim.point.take 12) x *
          ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((if x ∈ contRowsB then yOfB q l (x - 1) else 0).toBitVec.getLsbD z)) +
        (∑ x ∈ range 3712, eqAtF (claim.point.take 12) x *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((msgB29 q x l).toBitVec.getLsbD z)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := Finset.mem_range.1 hx
      rw [← mul_add]
      refine congrArg (eqAtF (claim.point.take 12) x * ·) ?_
      have hl25 : ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((colOfB q (x + 2 ^ 12 * l)).toBitVec.getLsbD z) =
          (∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((if x ∈ contRowsB then yOfB q l (x - 1) else 0).toBitVec.getLsbD z)) +
          (∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((if l < 17 then msgB29 q x l else 0).toBitVec.getLsbD z)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl' := Finset.mem_range.1 hl
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hd : (x + 2 ^ 12 * l) / 2 ^ 12 = l := by
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 12), Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : (x + 2 ^ 12 * l) % 2 ^ 12 = x := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp only [colOfB, hd, hmod, hl', ↓reduceIte, bitF_add_word, mul_add]
      rw [hl25]
      refine congrArg (_ + ·) ?_
      rw [show (25 : ℕ) = 17 + 8 from rfl, Finset.sum_range_add]
      have hz8 : ∑ r ∈ range 8, ∑ z ∈ range 64, claim.weights.getD (64 * (17 + r) + z) 0 *
          bitF ((if 17 + r < 17 then msgB29 q x (17 + r) else 0).toBitVec.getLsbD z) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun z _ ↦ by
          rw [if_neg (by omega)]
          have hb0 : (0 : K).toBitVec.getLsbD z = false := by
            show (BF64.ofBitVec 0).toBitVec.getLsbD z = false
            rw [BF64.toBitVec_ofBitVec]; simp
          rw [hb0]; simp [bitF]
      rw [hz8, add_zero]
      exact Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun z _ ↦ by rw [if_pos (Finset.mem_range.1 hl)]
    have hmsg3712 : ∑ x ∈ range 3712, eqAtF (claim.point.take 12) x *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((msgB29 q x l).toBitVec.getLsbD z) =
        (∑ x ∈ range 1590, eqAtF (claim.point.take 12) x *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((mOfB q 1 x l).toBitVec.getLsbD z)) +
        (∑ x ∈ range 1163, eqAtF (claim.point.take 12) (2048 + x) *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((mOfB q 0 x l).toBitVec.getLsbD z)) +
        (∑ j' ∈ range 512, (if 60 ≤ j' then eqAtF (claim.point.take 12) (128 * 12 + j') *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((xOfB q (j' + 512 * 1) l).toBitVec.getLsbD z) else 0)) +
        (∑ j' ∈ range 512, (if 60 ≤ j' then eqAtF (claim.point.take 12) (128 * 25 + j') *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((xOfB q (j' + 512 * 0) l).toBitVec.getLsbD z) else 0)) := by
      have hzZero : ∀ z, (bitF ((0 : K).toBitVec.getLsbD z) : E2) = 0 := fun z ↦ by
        have hb0 : (0 : K).toBitVec.getLsbD z = false := by
          show (BF64.ofBitVec 0).toBitVec.getLsbD z = false
          rw [BF64.toBitVec_ofBitVec]; simp
        rw [hb0]; rfl
      rw [show range 3712 = range ((((1590 + 6) + 452) + (1163 + 49)) + 452) from rfl,
        Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
        Finset.sum_range_add, Finset.sum_range_add]
      have hA : ∑ x ∈ range 1590, eqAtF (claim.point.take 12) x *
            ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
              bitF ((msgB29 q x l).toBitVec.getLsbD z) =
          ∑ x ∈ range 1590, eqAtF (claim.point.take 12) x *
            ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
              bitF ((mOfB q 1 x l).toBitVec.getLsbD z) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have := Finset.mem_range.1 hx; simp [msgB29, this]
      have hB0 : ∑ x ∈ range 6, eqAtF (claim.point.take 12) (1590 + x) *
            ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
              bitF ((msgB29 q (1590 + x) l).toBitVec.getLsbD z) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have := Finset.mem_range.1 hx
          rw [Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun z _ ↦ by
            simp [msgB29, show ¬ (1590 + x < 1590) by omega, show ¬ (1596 ≤ 1590 + x) by omega,
              show ¬ (2048 ≤ 1590 + x) by omega, show ¬ (3260 ≤ 1590 + x) by omega, hzZero], mul_zero]
      have hC0 : ∑ x ∈ range 49, eqAtF (claim.point.take 12) (1590 + 6 + 452 + (1163 + x)) *
            ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
              bitF ((msgB29 q (1590 + 6 + 452 + (1163 + x)) l).toBitVec.getLsbD z) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have := Finset.mem_range.1 hx
          rw [Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun z _ ↦ by
            simp [msgB29, show ¬ (1590 + 6 + 452 + (1163 + x) < 1590) by omega,
              show ¬ (1590 + 6 + 452 + (1163 + x) < 2048) by omega,
              show ¬ (1590 + 6 + 452 + (1163 + x) < 3211) by omega,
              show ¬ (3260 ≤ 1590 + 6 + 452 + (1163 + x)) by omega, hzZero], mul_zero]
      have hS0 : ∑ x ∈ range 1163, eqAtF (claim.point.take 12) (1590 + 6 + 452 + x) *
            ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
              bitF ((msgB29 q (1590 + 6 + 452 + x) l).toBitVec.getLsbD z) =
          ∑ x ∈ range 1163, eqAtF (claim.point.take 12) (2048 + x) *
            ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
              bitF ((mOfB q 0 x l).toBitVec.getLsbD z) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hx' := Finset.mem_range.1 hx
          rw [show 1590 + 6 + 452 + x = 2048 + x by omega]
          simp only [msgB29, show ¬ (2048 + x < 1590) by omega, show ¬ (2048 + x < 2048) by omega,
            show 2048 ≤ 2048 + x by omega, show 2048 + x < 3211 by omega, and_self, and_false,
            ↓reduceIte, show 2048 + x - 2048 = x by omega]
      have hX1 : ∑ x ∈ range 452, eqAtF (claim.point.take 12) (1590 + 6 + x) *
            ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
              bitF ((msgB29 q (1590 + 6 + x) l).toBitVec.getLsbD z) =
          ∑ j' ∈ range 512, (if 60 ≤ j' then eqAtF (claim.point.take 12) (128 * 12 + j') *
            ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
              bitF ((xOfB q (j' + 512 * 1) l).toBitVec.getLsbD z) else 0) := by
        symm
        rw [show (512 : ℕ) = 60 + 452 from rfl, Finset.sum_range_add]
        have hz60 : ∑ j' ∈ range 60, (if 60 ≤ j' then eqAtF (claim.point.take 12) (128 * 12 + j') *
            ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
              bitF ((xOfB q (j' + 512 * 1) l).toBitVec.getLsbD z) else 0) = 0 :=
          Finset.sum_eq_zero fun j' hj' ↦ ite_eq_right (by have := Finset.mem_range.1 hj'; omega)
        rw [hz60, zero_add]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx' := Finset.mem_range.1 hx
        rw [ite_eq_left (by omega), show 128 * 12 + (60 + x) = 1590 + 6 + x by omega]
        refine congrArg (eqAtF (claim.point.take 12) (1590 + 6 + x) * ·)
          (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_)
        rw [msgB29, ite_eq_right (by omega), ite_eq_left (by omega),
          show 512 + (1590 + 6 + x - 1536) = 60 + x + 512 * 1 by omega]
      have hX0 : ∑ x ∈ range 452, eqAtF (claim.point.take 12) (1590 + 6 + 452 + (1163 + 49) + x) *
            ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
              bitF ((msgB29 q (1590 + 6 + 452 + (1163 + 49) + x) l).toBitVec.getLsbD z) =
          ∑ j' ∈ range 512, (if 60 ≤ j' then eqAtF (claim.point.take 12) (128 * 25 + j') *
            ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
              bitF ((xOfB q (j' + 512 * 0) l).toBitVec.getLsbD z) else 0) := by
        symm
        rw [show (512 : ℕ) = 60 + 452 from rfl, Finset.sum_range_add]
        have hz60 : ∑ j' ∈ range 60, (if 60 ≤ j' then eqAtF (claim.point.take 12) (128 * 25 + j') *
            ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
              bitF ((xOfB q (j' + 512 * 0) l).toBitVec.getLsbD z) else 0) = 0 :=
          Finset.sum_eq_zero fun j' hj' ↦ ite_eq_right (by have := Finset.mem_range.1 hj'; omega)
        rw [hz60, zero_add]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx' := Finset.mem_range.1 hx
        rw [ite_eq_left (by omega), show 128 * 25 + (60 + x) = 1590 + 6 + 452 + (1163 + 49) + x by omega]
        refine congrArg (eqAtF (claim.point.take 12) (1590 + 6 + 452 + (1163 + 49) + x) * ·)
          (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_)
        rw [msgB29, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega), show 1590 + 6 + 452 + (1163 + 49) + x - 3200 = 60 + x + 512 * 0 by omega]
      rw [hA, hB0, hC0, hS0, hX1, hX0]
      ring
    rw [hsplit_add, hmsg3712]
    ring
  rw [hm0]
  ring

/-! ## The Step-16 `1-SP` sponge body (`SP-NO-SEG0`: zero `spLink`!) and `DoomSpec` -/

/-- Shape-B sponge phase output (`SP-NO-SEG0`): just `(spBot, spTop)` — zero `spLink` claims! -/
abbrev TreeOut32 : Type := SpOutB

/-- **The sponge body of Step-16 `1-SP`** (`MITM-TOP` 3-layer Direct-Frobenius at `h = 12`, zero `spLink`!). -/
def spongeBodyB : VerifierProgram TreeOut32 := KBB.spCaller6Multi 12

theorem spongeBodyB_follows (L : List V.Lev) :
    Lvm6.Follows spongeBodyB (Lvm6.opsOf L (KBB.spItemsB 12)) :=
  KBB.spCaller6Multi_follows L 12 (by decide)

theorem spongeBodyB_noCommit : Lvm6.Stmt.noCommit spongeBodyB :=
  KBB.spCaller6Multi_noCommit 12 (by decide)

/-- **Sponge phase doom spec at Step-16 `1-SP` (`M_32 = 21`, `h = 12`, `SP-NO-SEG0`)**:
from doom of `SGoodB ∧ R` to doom of `SpongeClaimsB 12 25 (colOfB q) (yOfB q) out ∧ R`. -/
noncomputable def spongeDoomB {β : Type} [Finite β] (C : List Ev → Set β)
    (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1)
    (stk : β → Stack) (R : β → Prop) :
    Spec spongeBodyB
      (Doomed C fun q ↦ SGoodB (stk q) ∧ R q)
      (fun out hh ↦ SpongeShapeB 12 out ∧
        Doomed C (fun q ↦ SpongeClaimsB 12 25 (colOfB (unpackStack32 (stk q)))
          (yOfB (unpackStack32 (stk q))) out ∧ R q) hh) εS 0 0 :=
  ((KBB.spongeSpecMulti 12 25 (by decide) (by decide) (by decide) C hst hcard
    (fun q ↦ colOfB (unpackStack32 (stk q))) (fun q ↦ yOfB (unpackStack32 (stk q))) R).some).mono
    (fun _ hD ↦ Doomed.mono hD fun _ ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.SPB
