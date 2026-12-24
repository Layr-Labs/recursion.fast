import Lvm6KMultiLayerB
import PackedBundle0204
import Lvm6TowerBridge
import Lvm6Q2Factor
import PackedBundle0178Part1
import Lvm6KMultiShapeB
import Lvm6PhBTyCheck

section BroadLvm6KMultiSpongeB
-- Unpacked multi-segment (D = 4, S = 6, slotBits = 8, packBits = 0, 29/32 active rows) Keccak sponge batch
-- (`spCaller6Multi`) with `MITM-TOP` 2-round top layer + 2 standard `080` layers (`3` layers total) and
-- Direct-Frobenius opening (`spFrobWtB slotOff` + `frob32_encodeTW_sum` for `SP-NO-SEG0`),
-- plus its schedule `Follows` and `Stmt.noCommit` proofs. Purely Shape-B-local.





set_option autoImplicit false

namespace Lvm6.KBB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Lb thetaB colB rhoPiSrc rhoPiSrc_lt chiB iotaB roundB
  laneWord inState lane_inState laneWord_inState roundsFrom sbit sbit_lane sbit_round keccakAlong_lt)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK Lvm6.Ring Lvm6.Ring32 Lvm6.Tower32
open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Generic `GF(2^32)` Direct-Frobenius `encodeTW` master theorem -/

theorem invFrobE2_encodeTW (k : ℕ) (W : ℕ → E2) (c b : ℕ) :
    invFrobE2 k (encodeTW W c b) = encodeTW (fun z ↦ invFrobE2 k (W z)) c b := by
  unfold encodeTW
  rw [invFrobE2_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs
  · rfl
  · exact invFrobE2_zero k

/-- **Master Direct-Frobenius `encodeTW` identity**: for any `K`-word bit-weight table `A : ℕ → ℕ → E2`
on `w < 2^n`, the 32-conjugate Frobenius trace of the `encodeTW` weights on `q32 : Fin (2^(n+1))`
equals `∑_{w < 2^n} ∑_{z < 64} A w z · bitF ((unpackStack32 q32 w).toBitVec.getLsbD z)`! -/
theorem frob32_encodeTW_sum (n : ℕ) (q32 : ℕ → K)
    (hlow : ∀ idx < 2 ^ (n + 1), q32 idx ∈ Lvm6.Subfield32.low)
    (A : ℕ → ℕ → E2) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ (n + 1)),
        (∑ b : Fin 32, tau32E2 b * invFrobE2 k.1 (encodeTW (A (idx.1 / 2)) (idx.1 % 2) b.1)) *
          ofK2 (q32 idx)) =
    ∑ w ∈ range (2 ^ n), ∑ z ∈ range 64, A w z * bitF ((unpackStack32 q32 w).toBitVec.getLsbD z) := by
  let W : Fin 32 → ℕ → E2 := fun b idx ↦ encodeTW (A (idx / 2)) (idx % 2) b.1
  rw [← sum_bitOf32_eq_frob32 (n + 1) q32 (fun x ↦ hlow x.1 x.2) W]
  rw [Fin.sum_univ_eq_sum_range (fun idx ↦ ∑ b : Fin 32, W b idx * bitOf32 (q32 idx) b),
    pow_succ, sum_range_mulK (2 ^ n) 2]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw' := Finset.mem_range.1 hw
  have hlt0 : 2 * w < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have hlt1 : 2 * w + 1 < 2 ^ (n + 1) := by rw [pow_succ]; omega
  unfold unpackStack32
  rw [sum_bitF_unpack_eq_encodeTW (A w) (hlow _ hlt0) (hlow _ hlt1)]
  refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hc' := Finset.mem_range.1 hc
  dsimp only [W]
  rw [show (2 * w + c) / 2 = w by omega, show (2 * w + c) % 2 = c by omega]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> simp

theorem statesB_4 (h : ℕ) (col : ℕ → K) (m x : ℕ) {j : ℕ} (hj : j < 1600) :
    statesOfB (inState h col) 4 m x j =
      (col (x + 2 ^ h * (25 * m + j / 64))).toBitVec.getLsbD (j % 64) := by
  show sbit (inState h col m x) j = _
  rw [sbit, lane_inState _ _ _ _ (by omega)]
  rfl

/-! ## Direct-Frobenius sponge stack weight (`spFrobWtB slotOff`, 29/32 active rows `u < 29`) -/

/-- Raw unpacked bit state at slot offset `slotOff` (`0` for `spTop` under `SP-NO-SEG0`). -/
def spStateOff (slotOff h : ℕ) (col : ℕ → K) : States :=
  fun m x j ↦ (col (x + 2 ^ h * (slotOff + 25 * m + j / 64))).toBitVec.getLsbD (j % 64)

/-- Top committed state across all 6 segments: `inState (m+1)` for `m < 5`, and `Y` at `m = 5`. -/
def topStateOf (h : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K) : States :=
  fun m x j ↦
    if m < 5 then sbit (inState h col (m + 1) x) j
    else (Y (j / 64) x).toBitVec.getLsbD (j % 64)

/-- Direct-Frobenius conjugate `k : Fin 32` stack weight on `M_32 = h + 9` (`21` at `h = 12`) vars at slot offset
`slotOff` (`29/32` active rows `u < 29`, `6` segments `m < 6`, `25` lanes `l < 25`, `2` limbs `c < 2`). -/
noncomputable def spFrobWtB (slotOff h : ℕ) (claim : KClaim E2) (k : Fin 32) (pt : List E2) : E2 :=
  let ptK := claim.point.map (invFrobE2 k.1)
  let wtK := claim.weights.map (invFrobE2 k.1)
  ∑ c ∈ range 2, ∑ u ∈ range 29, ∑ m ∈ range 6, ∑ l ∈ range 25,
    (eqAtF ((ptK.take h).drop (h - 5)) u * eqAtF (ptK.drop h) m *
      ∑ b : Fin 32, tau32E2 b * encodeTW (fun z ↦ wtK.getD (64 * l + z) 0) c b.1) *
    eqPt (bitsF c 1 ++ ptK.take (h - 5) ++ bitsF u 5 ++ bitsF (slotOff + 25 * m + l) 8) pt

theorem eqPt_spFrob29_boolPt (h : ℕ) (hh : 5 ≤ h) (ptLo : List E2) (hLo : ptLo.length = h - 5)
    (c u o : ℕ) (hc : c < 2) (hu : u < 32) (ho : o < 256) (idx : ℕ) (hidx : idx < 2 ^ (h + 9)) :
    eqPt (bitsF c 1 ++ ptLo ++ bitsF u 5 ++ bitsF o 8) (boolPt (h + 9) idx) =
      if idx % 2 = c ∧ ((idx / 2) % 2 ^ h) / 2 ^ (h - 5) = u ∧ (idx / 2) / 2 ^ h = o then
        eqAtF ptLo (((idx / 2) % 2 ^ h) % 2 ^ (h - 5))
      else 0 := by
  have hpow : 2 ^ h = 32 * 2 ^ (h - 5) := two_pow_eq_32_mul hh
  have hlen : (bitsF c 1 ++ ptLo ++ bitsF u 5 ++ bitsF o 8).length = h + 9 := by
    simp [hLo]; omega
  rw [show h + 9 = (bitsF c 1 ++ ptLo ++ bitsF u 5 ++ bitsF o 8).length from hlen.symm, eqPt_boolPt]
  have hc1 : (bitsF c 1 : List E2).length = 1 := bitsF_length c 1
  have h1 : (bitsF c 1 ++ ptLo ++ bitsF u 5).length = h + 1 := by simp [hLo]; omega
  have h2 : (bitsF c 1 ++ ptLo).length = h - 4 := by simp [hLo]; omega
  rw [eqAtF_append, h1, eqAtF_mod (bitsF c 1 ++ ptLo ++ bitsF u 5), h1,
    eqAtF_append, h2, eqAtF_mod (bitsF c 1 ++ ptLo), h2,
    eqAtF_append, hc1, eqAtF_mod (bitsF c 1), hc1]
  have hd0 : idx / 2 ^ (h + 1) = (idx / 2) / 2 ^ h := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
  have hm0 : idx % 2 ^ (h + 1) = 2 * ((idx / 2) % 2 ^ h) + idx % 2 := by
    have hdiv := Nat.div_add_mod idx 2
    have hdiv2 := Nat.div_add_mod (idx / 2) (2 ^ h)
    have hlt := Nat.mod_lt (idx / 2) (Nat.two_pow_pos h)
    have hEq : idx = (2 * 2 ^ h) * ((idx / 2) / 2 ^ h) + (2 * ((idx / 2) % 2 ^ h) + idx % 2) := by
      conv_lhs => rw [← hdiv, ← hdiv2]
      ring
    conv_lhs => rw [pow_succ', hEq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h2e : 2 ^ (h - 4) = 2 * 2 ^ (h - 5) := by
    rw [← pow_succ']; congr 1; omega
  have hd1 : (idx % 2 ^ (h + 1)) / 2 ^ (h - 4) = ((idx / 2) % 2 ^ h) / 2 ^ (h - 5) := by
    rw [hm0, h2e, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by norm_num),
      show idx % 2 / 2 = 0 by omega, add_zero]
  have hm1 : (idx % 2 ^ (h + 1)) % 2 ^ (h - 4) = 2 * (((idx / 2) % 2 ^ h) % 2 ^ (h - 5)) + idx % 2 := by
    have hdiv := Nat.div_add_mod ((idx / 2) % 2 ^ h) (2 ^ (h - 5))
    have hlt := Nat.mod_lt ((idx / 2) % 2 ^ h) (Nat.two_pow_pos (h - 5))
    rw [hm0, h2e]
    have hEq : 2 * ((idx / 2) % 2 ^ h) + idx % 2 =
        (2 * 2 ^ (h - 5)) * (((idx / 2) % 2 ^ h) / 2 ^ (h - 5)) +
        (2 * (((idx / 2) % 2 ^ h) % 2 ^ (h - 5)) + idx % 2) := by
      conv_lhs => rw [← hdiv]
      ring
    rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hd2 : ((idx % 2 ^ (h + 1)) % 2 ^ (h - 4)) / 2 ^ 1 = ((idx / 2) % 2 ^ h) % 2 ^ (h - 5) := by
    rw [hm1, pow_one, Nat.mul_add_div (by norm_num), show idx % 2 / 2 = 0 by omega, add_zero]
  have hm2 : ((idx % 2 ^ (h + 1)) % 2 ^ (h - 4)) % 2 ^ 1 = idx % 2 := by
    rw [hm1, pow_one, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have ho_lt : (idx / 2) / 2 ^ h < 2 ^ 8 := by
    rw [← hd0]
    have : 2 ^ (h + 9) = 2 ^ (h + 1) * 2 ^ 8 := by rw [← pow_add]
    rw [this] at hidx
    exact Nat.div_lt_of_lt_mul hidx
  have hu_lt : ((idx / 2) % 2 ^ h) / 2 ^ (h - 5) < 2 ^ 5 := by
    have hmod : (idx / 2) % 2 ^ h < 2 ^ (h - 5) * 2 ^ 5 :=
      (Nat.mod_lt (idx / 2) (Nat.two_pow_pos h)).trans_eq (by rw [hpow, show (32 : ℕ) = 2 ^ 5 from rfl, mul_comm])
    exact Nat.div_lt_of_lt_mul hmod
  rw [hd0, hd1, hd2, hm2,
    eqAtF_bitsF_lt (by omega : c < 2 ^ 1) (by omega : idx % 2 < 2 ^ 1),
    eqAtF_bitsF_lt (by omega : u < 2 ^ 5) hu_lt,
    eqAtF_bitsF_lt (by omega : o < 2 ^ 8) ho_lt]
  split_ifs <;> simp_all

/-- **Exact Direct-Frobenius sponge soundness identity (29/32 rows)** at arbitrary slot offset `slotOff` (`slotOff + 150 ≤ 256`). -/
theorem spFrobWtB_sum_off (slotOff h : ℕ) (hh : 5 ≤ h) (hoff : slotOff + 150 ≤ 256)
    (q32 : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    (hlow : ∀ idx < 2 ^ (h + 9), q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ (h + 9)), spFrobWtB slotOff h claim k (boolPt (h + 9) idx) * ofK2 (q32 idx)) =
    claimSumB (spStateOff slotOff h (unpackStack32 q32)) h claim.point claim.weights := by
  have hpow : 2 ^ h = 32 * 2 ^ (h - 5) := two_pow_eq_32_mul hh
  have h29 : 2 ^ h = 29 * 2 ^ (h - 5) + 3 * 2 ^ (h - 5) := two_pow_eq_29_add hh
  have ha : (claim.point.take h).length = h := by simp [hshape.1]
  have haLo : (claim.point.take (h - 5)).length = h - 5 := by simp [hshape.1]; omega
  have htake : claim.point.take (h - 5) = (claim.point.take h).take (h - 5) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  let A : ℕ → ℕ → E2 := fun w z ↦
    let x := w % 2 ^ h
    let o := w / 2 ^ h
    if x < 29 * 2 ^ (h - 5) ∧ slotOff ≤ o ∧ o < slotOff + 150 then
      eqAtF (claim.point.take h) x * eqAtF (claim.point.drop h) ((o - slotOff) / 25) *
        claim.weights.getD (64 * ((o - slotOff) % 25) + z) 0
    else 0
  have hwt : ∀ (k : Fin 32) (idx : Fin (2 ^ (h + 9))),
      spFrobWtB slotOff h claim k (boolPt (h + 9) idx) =
        ∑ b : Fin 32, tau32E2 b * invFrobE2 k.1 (encodeTW (A (idx.1 / 2)) (idx.1 % 2) b.1) := by
    intro k idx
    unfold spFrobWtB
    dsimp only
    set c₀ := idx.1 % 2
    set w₀ := idx.1 / 2
    set x₀ := w₀ % 2 ^ h
    set xLo₀ := x₀ % 2 ^ (h - 5)
    set xHi₀ := x₀ / 2 ^ (h - 5)
    set o₀ := w₀ / 2 ^ h
    have hLoK : ((claim.point.map (invFrobE2 k.1)).take (h - 5)).length = h - 5 := by
      simp [hshape.1]; omega
    have hsp : ∀ c ∈ range 2, ∀ u ∈ range 29, ∀ m ∈ range 6, ∀ l ∈ range 25,
        eqPt (bitsF c 1 ++ (claim.point.map (invFrobE2 k.1)).take (h - 5) ++ bitsF u 5 ++ bitsF (slotOff + 25 * m + l) 8)
          (boolPt (h + 9) idx.1) =
        if c₀ = c ∧ xHi₀ = u ∧ o₀ = slotOff + 25 * m + l then
          eqAtF ((claim.point.map (invFrobE2 k.1)).take (h - 5)) xLo₀
        else 0 := fun c hc u hu m hm l hl ↦
      eqPt_spFrob29_boolPt h hh _ hLoK c u (slotOff + 25 * m + l) (Finset.mem_range.1 hc)
        (by have := Finset.mem_range.1 hu; omega)
        (by have := Finset.mem_range.1 hm; have := Finset.mem_range.1 hl; omega)
        idx.1 idx.2
    have hrew : ∑ c ∈ range 2, ∑ u ∈ range 29, ∑ m ∈ range 6, ∑ l ∈ range 25,
          (eqAtF (((claim.point.map (invFrobE2 k.1)).take h).drop (h - 5)) u *
            eqAtF ((claim.point.map (invFrobE2 k.1)).drop h) m *
            ∑ b : Fin 32, tau32E2 b * encodeTW (fun z ↦ (claim.weights.map (invFrobE2 k.1)).getD (64 * l + z) 0) c b.1) *
          eqPt (bitsF c 1 ++ (claim.point.map (invFrobE2 k.1)).take (h - 5) ++ bitsF u 5 ++ bitsF (slotOff + 25 * m + l) 8)
            (boolPt (h + 9) idx.1) =
        if xHi₀ < 29 ∧ slotOff ≤ o₀ ∧ o₀ < slotOff + 150 then
          (eqAtF (((claim.point.map (invFrobE2 k.1)).take h).drop (h - 5)) xHi₀ *
            eqAtF ((claim.point.map (invFrobE2 k.1)).drop h) ((o₀ - slotOff) / 25) *
            ∑ b : Fin 32, tau32E2 b *
              encodeTW (fun z ↦ (claim.weights.map (invFrobE2 k.1)).getD (64 * ((o₀ - slotOff) % 25) + z) 0) c₀ b.1) *
          eqAtF ((claim.point.map (invFrobE2 k.1)).take (h - 5)) xLo₀
        else 0 := by
      rw [Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun u hu ↦
        Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ by rw [hsp c hc u hu m hm l hl]]
      split_ifs with hact
      · rw [Finset.sum_eq_single c₀]
        · rw [Finset.sum_eq_single xHi₀]
          · rw [Finset.sum_eq_single ((o₀ - slotOff) / 25)]
            · rw [Finset.sum_eq_single ((o₀ - slotOff) % 25)]
              · rw [ite_eq_left ⟨rfl, rfl, by omega⟩]
              · intro l hl hne; rw [ite_eq_right (fun h3 ↦ hne (by have := Finset.mem_range.1 hl; omega)), mul_zero]
              · intro hna; exact absurd (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) hna
            · intro m hm hne
              refine Finset.sum_eq_zero fun l hl ↦ ?_
              rw [ite_eq_right (fun h3 ↦ hne (by have := Finset.mem_range.1 hl; omega)), mul_zero]
            · intro hna; exact absurd (Finset.mem_range.2 (by omega)) hna
          · intro u _ hne
            refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
            rw [ite_eq_right (fun h3 ↦ hne h3.2.1.symm), mul_zero]
          · intro hna; exact absurd (Finset.mem_range.2 hact.1) hna
        · intro c _ hne
          refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
          rw [ite_eq_right (fun h3 ↦ hne h3.1.symm), mul_zero]
        · intro hna; exact absurd (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) hna
      · refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun u hu ↦
          Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun l hl ↦ ?_
        have hu' := Finset.mem_range.1 hu
        have hm' := Finset.mem_range.1 hm
        have hl' := Finset.mem_range.1 hl
        rw [ite_eq_right (fun h3 ↦ hact ⟨by omega, by omega, by omega⟩), mul_zero]
    rw [hrew]
    have hxIff : xHi₀ < 29 ↔ x₀ < 29 * 2 ^ (h - 5) := by
      dsimp only [xHi₀]
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (h - 5))]
    have heqX : eqAtF (claim.point.take h) x₀ =
        eqAtF (claim.point.take (h - 5)) xLo₀ * eqAtF ((claim.point.take h).drop (h - 5)) xHi₀ := by
      conv_lhs => rw [← List.take_append_drop (h - 5) (claim.point.take h), ← htake]
      rw [eqAtF_append, haLo, eqAtF_mod (claim.point.take (h - 5)), haLo]
    split_ifs with hact
    · have hactA : x₀ < 29 * 2 ^ (h - 5) ∧ slotOff ≤ o₀ ∧ o₀ < slotOff + 150 := ⟨hxIff.1 hact.1, hact.2⟩
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [invFrobE2_encodeTW]
      have hA : (fun z ↦ invFrobE2 k.1 (A w₀ z)) = fun z ↦
          invFrobE2 k.1 (eqAtF (claim.point.take (h - 5)) xLo₀) *
          invFrobE2 k.1 (eqAtF ((claim.point.take h).drop (h - 5)) xHi₀) *
          invFrobE2 k.1 (eqAtF (claim.point.drop h) ((o₀ - slotOff) / 25)) *
          (claim.weights.map (invFrobE2 k.1)).getD (64 * ((o₀ - slotOff) % 25) + z) 0 := by
        funext z
        dsimp only [A]
        rw [if_pos hactA, heqX, invFrobE2_mul, invFrobE2_mul, invFrobE2_mul]
        have hgd : (claim.weights.map (invFrobE2 k.1)).getD (64 * ((o₀ - slotOff) % 25) + z) 0 =
            invFrobE2 k.1 (claim.weights.getD (64 * ((o₀ - slotOff) % 25) + z) 0) := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases claim.weights[64 * ((o₀ - slotOff) % 25) + z]? <;> simp [invFrobE2_zero]
        rw [hgd]
      rw [hA]
      simp only [encodeTW, Finset.mul_sum, Finset.sum_mul, mul_assoc, invFrobE2_eqAtF, List.map_take, List.map_drop]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> ring
    · have hna : ¬ (x₀ < 29 * 2 ^ (h - 5) ∧ slotOff ≤ o₀ ∧ o₀ < slotOff + 150) := fun h3 ↦ hact ⟨hxIff.2 h3.1, h3.2⟩
      symm
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hA0 : encodeTW (A w₀) c₀ b.1 = 0 := by
        unfold encodeTW
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        split_ifs
        · dsimp only [A]; exact if_neg hna
        · rfl
      rw [hA0, invFrobE2_zero, mul_zero]
  have hL := frob32_encodeTW_sum (h + 8) q32 hlow A
  rw [Finset.sum_congr rfl fun k _ ↦ congrArg (frobE2 k.1)
    (Finset.sum_congr rfl fun idx _ ↦ by rw [hwt k idx]), hL]
  rw [show 2 ^ (h + 8) = 256 * 2 ^ h by rw [pow_add]; ring, sum_range_mulK 256 (2 ^ h)]
  have hoTerm : ∀ o ∈ range 256,
      ∑ x ∈ range (2 ^ h), ∑ z ∈ range 64, A (2 ^ h * o + x) z *
        bitF ((unpackStack32 q32 (2 ^ h * o + x)).toBitVec.getLsbD z) =
      if slotOff ≤ o ∧ o < slotOff + 150 then
        eqAtF (claim.point.drop h) ((o - slotOff) / 25) *
          ∑ x ∈ range (29 * 2 ^ (h - 5)), eqAtF (claim.point.take h) x *
            ∑ z ∈ range 64, claim.weights.getD (64 * ((o - slotOff) % 25) + z) 0 *
              bitF ((unpackStack32 q32 (x + 2 ^ h * o)).toBitVec.getLsbD z)
      else 0 := by
    intro o _
    rw [show range (2 ^ h) = range (29 * 2 ^ (h - 5) + 3 * 2 ^ (h - 5)) from congrArg range h29,
      Finset.sum_range_add]
    have hhi : ∑ x ∈ range (3 * 2 ^ (h - 5)), ∑ z ∈ range 64,
        A (2 ^ h * o + (29 * 2 ^ (h - 5) + x)) z *
          bitF ((unpackStack32 q32 (2 ^ h * o + (29 * 2 ^ (h - 5) + x))).toBitVec.getLsbD z) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun z _ ↦ ?_
      have hx' := Finset.mem_range.1 hx
      have hm : (2 ^ h * o + (29 * 2 ^ (h - 5) + x)) % 2 ^ h = 29 * 2 ^ (h - 5) + x := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      dsimp only [A]
      rw [hm, if_neg (by omega), zero_mul]
    rw [hhi, add_zero]
    split_ifs with hact
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := Finset.mem_range.1 hx
      have hxlt : x < 2 ^ h := by omega
      have hm : (2 ^ h * o + x) % 2 ^ h = x := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hxlt]
      have hd : (2 ^ h * o + x) / 2 ^ h = o := by
        rw [Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt hxlt, add_zero]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [A]
      rw [hm, hd, if_pos ⟨hx', hact⟩, Nat.add_comm (2 ^ h * o) x]
      ring
    · refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun z _ ↦ ?_
      have hx' := Finset.mem_range.1 hx
      have hxlt : x < 2 ^ h := by omega
      have hd : (2 ^ h * o + x) / 2 ^ h = o := by
        rw [Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt hxlt, add_zero]
      dsimp only [A]
      rw [hd, if_neg (fun h3 ↦ hact h3.2), zero_mul]
  rw [Finset.sum_congr rfl hoTerm,
    show (256 : ℕ) = slotOff + (150 + (256 - (slotOff + 150))) by omega,
    Finset.sum_range_add, Finset.sum_range_add]
  have hzPre : ∑ o ∈ range slotOff,
      (if slotOff ≤ o ∧ o < slotOff + 150 then
        eqAtF (claim.point.drop h) ((o - slotOff) / 25) *
          ∑ x ∈ range (29 * 2 ^ (h - 5)), eqAtF (claim.point.take h) x *
            ∑ z ∈ range 64, claim.weights.getD (64 * ((o - slotOff) % 25) + z) 0 *
              bitF ((unpackStack32 q32 (x + 2 ^ h * o)).toBitVec.getLsbD z)
      else 0) = 0 :=
    Finset.sum_eq_zero fun o ho ↦ by have := Finset.mem_range.1 ho; rw [if_neg (by omega)]
  have hzPost : ∑ o ∈ range (256 - (slotOff + 150)),
      (if slotOff ≤ slotOff + (150 + o) ∧ slotOff + (150 + o) < slotOff + 150 then
        eqAtF (claim.point.drop h) ((slotOff + (150 + o) - slotOff) / 25) *
          ∑ x ∈ range (29 * 2 ^ (h - 5)), eqAtF (claim.point.take h) x *
            ∑ z ∈ range 64, claim.weights.getD (64 * ((slotOff + (150 + o) - slotOff) % 25) + z) 0 *
              bitF ((unpackStack32 q32 (x + 2 ^ h * (slotOff + (150 + o)))).toBitVec.getLsbD z)
      else 0) = 0 :=
    Finset.sum_eq_zero fun o _ ↦ by rw [ite_eq_right (by omega)]
  rw [hzPre, hzPost, zero_add, add_zero, show (150 : ℕ) = 6 * 25 from rfl, sum_range_mulK 6 25]
  rw [claimSumB, show 2 ^ (h + 3) = 8 * 2 ^ h by rw [pow_add]; ring,
    sum_range_mulK 8 (2 ^ h), show (8 : ℕ) = 6 + 2 from rfl, Finset.sum_range_add]
  have hzeroM : ∑ m ∈ range 2, ∑ x ∈ range (2 ^ h),
      (if activeZB h (2 ^ h * (6 + m) + x) then
        eqAtF claim.point (2 ^ h * (6 + m) + x) *
          ∑ j ∈ range 1600, claim.weights.getD j 0 *
            bitF (spStateOff slotOff h (unpackStack32 q32)
              ((2 ^ h * (6 + m) + x) / 2 ^ h) ((2 ^ h * (6 + m) + x) % 2 ^ h) j)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hd : (2 ^ h * (6 + m) + x) / 2 ^ h = 6 + m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
    exact if_neg (fun hc ↦ by have := hc.1; omega)
  rw [hzeroM, add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have hsplitM : ∑ x ∈ range (2 ^ h),
      (if activeZB h (2 ^ h * m + x) then
        eqAtF claim.point (2 ^ h * m + x) *
          ∑ j ∈ range 1600, claim.weights.getD j 0 *
            bitF (spStateOff slotOff h (unpackStack32 q32)
              ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
      else 0) =
      (∑ x ∈ range (29 * 2 ^ (h - 5)),
        if activeZB h (2 ^ h * m + x) then
          eqAtF claim.point (2 ^ h * m + x) *
            ∑ j ∈ range 1600, claim.weights.getD j 0 *
              bitF (spStateOff slotOff h (unpackStack32 q32)
                ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
        else 0) +
      (∑ x ∈ range (3 * 2 ^ (h - 5)),
        if activeZB h (2 ^ h * m + (29 * 2 ^ (h - 5) + x)) then
          eqAtF claim.point (2 ^ h * m + (29 * 2 ^ (h - 5) + x)) *
            ∑ j ∈ range 1600, claim.weights.getD j 0 *
              bitF (spStateOff slotOff h (unpackStack32 q32)
                ((2 ^ h * m + (29 * 2 ^ (h - 5) + x)) / 2 ^ h)
                ((2 ^ h * m + (29 * 2 ^ (h - 5) + x)) % 2 ^ h) j)
        else 0) :=
    (congrArg (fun n ↦ ∑ x ∈ range n,
      if activeZB h (2 ^ h * m + x) then
        eqAtF claim.point (2 ^ h * m + x) *
          ∑ j ∈ range 1600, claim.weights.getD j 0 *
            bitF (spStateOff slotOff h (unpackStack32 q32)
              ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
      else 0) h29).trans (Finset.sum_range_add _ _ _)
  rw [hsplitM]
  have hhiM : ∑ x ∈ range (3 * 2 ^ (h - 5)),
      (if activeZB h (2 ^ h * m + (29 * 2 ^ (h - 5) + x)) then
        eqAtF claim.point (2 ^ h * m + (29 * 2 ^ (h - 5) + x)) *
          ∑ j ∈ range 1600, claim.weights.getD j 0 *
            bitF (spStateOff slotOff h (unpackStack32 q32)
              ((2 ^ h * m + (29 * 2 ^ (h - 5) + x)) / 2 ^ h)
              ((2 ^ h * m + (29 * 2 ^ (h - 5) + x)) % 2 ^ h) j)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hmod : (2 ^ h * m + (29 * 2 ^ (h - 5) + x)) % 2 ^ h = 29 * 2 ^ (h - 5) + x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact if_neg (fun hc ↦ by have := hc.2; omega)
  rw [hhiM, add_zero]
  have hR : ∀ x ∈ range (29 * 2 ^ (h - 5)),
      (if activeZB h (2 ^ h * m + x) then
        eqAtF claim.point (2 ^ h * m + x) *
          ∑ j ∈ range 1600, claim.weights.getD j 0 *
            bitF (spStateOff slotOff h (unpackStack32 q32)
              ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
      else 0) =
      eqAtF (claim.point.drop h) m * (eqAtF (claim.point.take h) x *
        ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((unpackStack32 q32 (x + 2 ^ h * (slotOff + 25 * m + l))).toBitVec.getLsbD z)) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hxlt : x < 2 ^ h := by omega
    have hd : (2 ^ h * m + x) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hxlt, zero_add]
    have hmod : (2 ^ h * m + x) % 2 ^ h = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxlt]
    rw [if_pos (show activeZB h (2 ^ h * m + x) from ⟨by omega, by omega⟩), hd, hmod]
    conv_lhs => rw [← List.take_append_drop h claim.point]
    rw [eqAtF_append, ha, hd, eqAtF_mod (claim.point.take h), ha, hmod,
      show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulK 25 64]
    have h1600 : ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF (spStateOff slotOff h (unpackStack32 q32) m x (64 * l + z)) =
        ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((unpackStack32 q32 (x + 2 ^ h * (slotOff + 25 * m + l))).toBitVec.getLsbD z) :=
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z hz ↦ by
        have hz' := Finset.mem_range.1 hz
        simp only [spStateOff, show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]
    rw [h1600]; ring
  symm
  rw [Finset.sum_congr rfl hR]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [ite_eq_left (by omega : slotOff ≤ slotOff + (25 * m + l) ∧ slotOff + (25 * m + l) < slotOff + 150),
    show (slotOff + (25 * m + l) - slotOff) / 25 = m by omega,
    show (slotOff + (25 * m + l) - slotOff) % 25 = l by omega]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Nat.add_assoc slotOff (25 * m) l]

/-! ## `MITM-TOP` unpacked multi-segment sponge program (`3` layers, single `(h+15)`-coord start, Direct-Frobenius) -/

/-- Shape-B sponge caller output: `(spBot, spTop)` depth-4 & top-state `KClaim`s. -/
abbrev SpOutB : Type := KClaim E2 × KClaim E2

/-- The caller draws `h + 15` coords `r = rxm(h+3) ++ rzy(9) ++ rc(3)` in ONE group (`G(6) D(h+14)`),
then runs `layersMitmMulti h rxm rzy rc` (`mitmTopLayer` + 2 standard `080` layers). -/
def spCaller6Multi (h : ℕ) : VerifierProgram SpOutB :=
  gPoint gMitmStartB (h + 14) >>= fun r ↦
  layersMitmMulti h (r.take (h + 3)) ((r.drop (h + 3)).take 9) (r.drop (h + 12))

/-! ## The single `(h + 15)`-bit `MITM-TOP` zero test (`mitmDeltaB`) -/

section MitmCallerB

private theorem Lb_congr {f g : ℕ → Bool} (hfg : ∀ j < 1600, f j = g j) (j : ℕ) :
    Lb f j = Lb g j := by
  have hcol : ∀ x < 5, ∀ z < 64, colB f x z = colB g x z := fun x hx z hz ↦ by
    unfold colB
    rw [hfg _ (by omega), hfg _ (by omega), hfg _ (by omega), hfg _ (by omega), hfg _ (by omega)]
  unfold Lb thetaB
  rw [hfg _ rhoPiSrc_lt,
    hcol _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)),
    hcol _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))]

private theorem keccakState_eq_of_sbit {a b : KeccakState} (h : ∀ j < 1600, sbit a j = sbit b j) :
    a = b := by
  refine Vector.ext fun l hl ↦ ?_
  rw [← LeanVM.Protocol.KeccakGkr.lane_eq _ hl, ← LeanVM.Protocol.KeccakGkr.lane_eq _ hl]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have := h (64 * l + z) (by omega)
  rwa [sbit_lane a l hz, sbit_lane b l hz] at this

private theorem laneWord_eq_of_bits {a : KeccakState} {w : K} {l : ℕ} (hl : l < 25)
    (h : ∀ z < 64, sbit a (64 * l + z) = w.toBitVec.getLsbD z) :
    w = laneWord a l := by
  unfold laneWord
  show K.ofLane w.lane = K.ofLane (Keccak.lane a l)
  refine congrArg K.ofLane (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun z hz ↦ ?_))
  have := h z hz
  rw [sbit_lane a l hz] at this
  exact this.symm

/-- Single `(h + 15)`-bit `MITM-TOP` mismatch table (`rxm: h+3`, `rzy: 9`, `rc: 3`). -/
def mitmDeltaB (h : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K) (w : ℕ) : E2 :=
  let z := w % 2 ^ (h + 3)
  let u := (w / 2 ^ (h + 3)) % 2 ^ 9
  let cx := w / 2 ^ (h + 12)
  if activeZB h z ∧ u < 320 ∧ cx < 5 then
    let m := z / 2 ^ h
    let x := z % 2 ^ h
    let j := 64 * (cx + 5 * (u / 64)) + u % 64
    bitF (Lb (afterRoundB (statesOfB (inState h col) 2) 1 m x) j) +
      bitF (chiInvB (topXorRc (topStateOf h col Y) m x) j)
  else 0

theorem valid_of_mitmDeltaB_zero (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K) (hh : 5 ≤ h) (hnt : nt ≤ 25)
    (hz : ZeroOnF (mitmDeltaB h col Y) [] (h + 15)) :
    RegionValidB h col ∧ OutRel29 h nt col Y := by
  rw [zeroOnF_nil] at hz
  have h29lt : 29 * 2 ^ (h - 5) < 2 ^ h := by
    have h32 := two_pow_eq_32_mul hh
    have hpos := Nat.two_pow_pos (h - 5); omega
  have hbitEq : ∀ m < 6, ∀ x < 29 * 2 ^ (h - 5), ∀ j < 1600,
      Lb (afterRoundB (statesOfB (inState h col) 2) 1 m x) j =
        chiInvB (topXorRc (topStateOf h col Y) m x) j := by
    intro m hm x hx j hj
    set z := 2 ^ h * m + x
    set u := 64 * (j / 64 / 5) + j % 64
    set cx := j / 64 % 5
    have hzlt : z < 2 ^ (h + 3) := by dsimp only [z]; rw [pow_add]; nlinarith [Nat.two_pow_pos h]
    have hult : u < 320 := by omega
    have hu9 : u < 2 ^ 9 := by omega
    have hcx : cx < 5 := Nat.mod_lt _ (by norm_num)
    set w := z + 2 ^ (h + 3) * (u + 2 ^ 9 * cx)
    have hwlt : w < 2 ^ (h + 15) := by
      dsimp only [w]
      have h1 : 2 ^ (h + 15) = 2 ^ (h + 3) * (2 ^ 9 * 8) := by
        rw [show h + 15 = (h + 3) + (9 + 3) by omega, pow_add, pow_add]; norm_num
      rw [h1]
      have : u + 2 ^ 9 * cx < 2 ^ 9 * 8 := by nlinarith
      nlinarith [Nat.two_pow_pos (h + 3)]
    have hzw : w % 2 ^ (h + 3) = z := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzlt]
    have huw : (w / 2 ^ (h + 3)) % 2 ^ 9 = u := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos (h + 3)), Nat.div_eq_of_lt hzlt, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu9]
    have hcxw : w / 2 ^ (h + 12) = cx := by
      rw [show h + 12 = (h + 3) + 9 by omega, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos (h + 3)), Nat.div_eq_of_lt hzlt, zero_add,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos 9), Nat.div_eq_of_lt hu9, zero_add]
    have hmEq : z / 2 ^ h = m := by
      rw [Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt (by omega : x < 2 ^ h), add_zero]
    have hxEq : z % 2 ^ h = x := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : x < 2 ^ h)]
    have hjEq : 64 * (cx + 5 * (u / 64)) + u % 64 = j := by omega
    have hw0 := hz w hwlt
    simp only [mitmDeltaB, hzw, huw, hcxw, activeZB, hmEq, hxEq, hm, hx, hult, hcx, and_self,
      ↓reduceIte, hjEq] at hw0
    have heq := addF_eq_zero_iff.1 hw0
    cases h1 : Lb (afterRoundB (statesOfB (inState h col) 2) 1 m x) j <;>
      cases h2 : chiInvB (topXorRc (topStateOf h col Y) m x) j <;>
      simp [h1, h2, bitF] at heq ⊢
  have houtEq : ∀ m < 6, ∀ x < 29 * 2 ^ (h - 5), ∀ j < 1600,
      sbit (roundsFrom (4 * m) 4 (inState h col m x)) j = topStateOf h col Y m x j := by
    intro m hm x hx j hj
    have hchi : chiB (Lb (afterRoundB (statesOfB (inState h col) 2) 1 m x)) j =
        chiB (chiInvB (topXorRc (topStateOf h col Y) m x)) j := by
      unfold chiB
      rw [hbitEq m hm x hx j hj, hbitEq m hm x hx _ (keccakAlong_lt 1 hj), hbitEq m hm x hx _ (keccakAlong_lt 2 hj)]
    rw [chiB_chiInvB] at hchi
    have hL1 : ∀ j' < 1600, Lb (afterRoundB (statesOfB (inState h col) 2) 1 m x) j' =
        Lb (statesOfB (inState h col) 1 m x) j' := fun j' _ ↦
      Lb_congr (fun k hk ↦ (statesOfB_round (inState h col) (by omega) m x k hm hk).symm) j'
    have hchi1 : chiB (Lb (statesOfB (inState h col) 1 m x)) j = topXorRc (topStateOf h col Y) m x j := by
      rw [← hchi]; unfold chiB
      rw [hL1 j hj, hL1 _ (keccakAlong_lt 1 hj), hL1 _ (keccakAlong_lt 2 hj)]
    have h0 : sbit (roundsFrom (4 * m) 4 (inState h col m x)) j =
        afterRoundB (statesOfB (inState h col) 1) 0 m x j :=
      statesOfB_round (inState h col) (d := 0) (by omega) m x j hm hj
    rw [h0, afterRoundB, roundB, hchi1, topXorRc]
    cases topStateOf h col Y m x j <;> cases iotaB (layerRCB 0 m) j <;> decide
  have hv : RegionValidB h col := by
    intro m hm x hx
    apply keccakState_eq_of_sbit
    intro j hj
    have h1 := houtEq m (by omega) x hx j hj
    simp only [topStateOf, hm, ↓reduceIte] at h1
    exact h1.symm
  refine ⟨hv, fun l hl x hx ↦ ?_⟩
  rw [← RegionValidB_out hv hx]
  apply laneWord_eq_of_bits (by omega : l < 25)
  intro z hz
  have h1 := houtEq 5 (by norm_num) x hx (64 * l + z) (by omega)
  simp only [topStateOf, show ¬ (5 : ℕ) < 5 by omega, ↓reduceIte,
    show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega] at h1
  exact h1

private theorem mitm_fwd_term (w : List E2) (T : ℕ → Bool) (rc : UInt64) :
    ∑ j ∈ range 1600, w.getD j 0 * bitF (Lb (roundB rc T) j) =
      iotaWF rc (linearTransposeF w) +
        ∑ j ∈ range 1600, (linearTransposeF w).getD j 0 * bitF (chiB (Lb T) j) := by
  rw [transpose_bitsF]
  have har : ∀ j ∈ range 1600, (linearTransposeF w).getD j 0 * bitF (roundB rc T j) =
      (linearTransposeF w).getD j 0 * bitF (iotaB rc j) +
        (linearTransposeF w).getD j 0 * bitF (chiB (Lb T) j) := fun j _ ↦ by
    rw [roundB, bitF_xor, mul_add, add_comm]
  rw [Finset.sum_congr rfl har, Finset.sum_add_distrib, ← sum_iotaBF]

theorem foldTF_mitmDeltaB (h : ℕ) (hh : 5 ≤ h) (col : ℕ → K) (Y : ℕ → ℕ → K)
    {r : List E2} (hr : r.length = h + 15) :
    let rxm := r.take (h + 3)
    let rzy := (r.drop (h + 3)).take 9
    let rc := r.drop (h + 12)
    let wFwd := linearTransposeF (mitmOutWt rzy rc)
    foldTF (mitmDeltaB h col Y) r 0 =
      iotaSB h 1 ⟨0, [], rxm, wFwd⟩ +
        FPMitm (statesOfB (inState h col) 2) (topXorRc (topStateOf h col Y)) h wFwd rzy rc rxm [] := by
  dsimp only
  set rxm := r.take (h + 3)
  set rzy := (r.drop (h + 3)).take 9
  set rc := r.drop (h + 12)
  set wFwd := linearTransposeF (mitmOutWt rzy rc) with hwFwd
  have hrxm : rxm.length = h + 3 := by simp [rxm, hr]
  have hrzy : rzy.length = 9 := by simp [rzy, hr]
  have hsplit : r = rxm ++ (rzy ++ rc) := by
    simp only [rxm, rzy, rc]
    rw [show r.drop (h + 12) = (r.drop (h + 3)).drop 9 by rw [List.drop_drop, show h + 3 + 9 = h + 12 by omega],
      List.take_append_drop, List.take_append_drop]
  unfold foldTF
  rw [hr, mul_zero]
  simp only [Nat.add_zero]
  rw [show 2 ^ (h + 15) = (8 * 512) * 2 ^ (h + 3) by
        rw [show h + 15 = (h + 3) + 12 by omega, pow_add]; ring,
    sum_range_mulK (8 * 512) (2 ^ (h + 3)), Finset.sum_comm]
  have hinner : ∀ z ∈ range (2 ^ (h + 3)),
      ∑ v ∈ range (8 * 512), eqAtF r (2 ^ (h + 3) * v + z) * mitmDeltaB h col Y (2 ^ (h + 3) * v + z) =
      if activeZB h z then
        eqAtF rxm z * (
          iotaWF (layerRCB 1 (z / 2 ^ h)) wFwd +
          (∑ j ∈ range 1600, wFwd.getD j 0 * bitF (chiB (Lb (statesOfB (inState h col) 2 (z / 2 ^ h) (z % 2 ^ h))) j)) +
          (∑ j ∈ range 1600, (mitmOutWt rzy rc).getD j 0 * bitF (chiInvB (topXorRc (topStateOf h col Y) (z / 2 ^ h) (z % 2 ^ h)) j)))
      else 0 := by
    intro z hz
    have hz' := Finset.mem_range.1 hz
    rw [sum_range_mulK 8 512]
    split_ifs with hact
    · rw [show (8 : ℕ) = 5 + 3 from rfl, Finset.sum_range_add]
      have hcxHi : ∑ k ∈ range 3, ∑ u ∈ range 512,
          eqAtF r (2 ^ (h + 3) * (512 * (5 + k) + u) + z) *
            mitmDeltaB h col Y (2 ^ (h + 3) * (512 * (5 + k) + u) + z) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun u hu ↦ ?_
        have hu' := Finset.mem_range.1 hu
        have hcx : (2 ^ (h + 3) * (512 * (5 + k) + u) + z) / 2 ^ (h + 12) = 5 + k := by
          rw [show 2 ^ (h + 12) = 2 ^ (h + 3) * 2 ^ 9 by rw [← pow_add], ← Nat.div_div_eq_div_mul,
            Nat.mul_add_div (Nat.two_pow_pos (h + 3)), Nat.div_eq_of_lt hz', add_zero,
            show (2 : ℕ) ^ 9 = 512 from rfl, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hu', add_zero]
        rw [mitmDeltaB, hcx, if_neg (by omega), mul_zero]
      rw [hcxHi, add_zero]
      have h5 : ∀ cx ∈ range 5, ∑ u ∈ range 512,
          eqAtF r (2 ^ (h + 3) * (512 * cx + u) + z) *
            mitmDeltaB h col Y (2 ^ (h + 3) * (512 * cx + u) + z) =
          eqAtF rxm z * ∑ u ∈ range 320,
            (mitmOutWt rzy rc).getD (64 * (cx + 5 * (u / 64)) + u % 64) 0 *
              (bitF (Lb (afterRoundB (statesOfB (inState h col) 2) 1 (z / 2 ^ h) (z % 2 ^ h)) (64 * (cx + 5 * (u / 64)) + u % 64)) +
               bitF (chiInvB (topXorRc (topStateOf h col Y) (z / 2 ^ h) (z % 2 ^ h)) (64 * (cx + 5 * (u / 64)) + u % 64))) := by
        intro cx hcx
        have hcx' := Finset.mem_range.1 hcx
        rw [show (512 : ℕ) = 320 + 192 from rfl, Finset.sum_range_add]
        have huHi : ∑ k ∈ range 192,
            eqAtF r (2 ^ (h + 3) * (512 * cx + (320 + k)) + z) *
              mitmDeltaB h col Y (2 ^ (h + 3) * (512 * cx + (320 + k)) + z) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk' := Finset.mem_range.1 hk
          have huw : ((2 ^ (h + 3) * (512 * cx + (320 + k)) + z) / 2 ^ (h + 3)) % 2 ^ 9 = 320 + k := by
            rw [Nat.mul_add_div (Nat.two_pow_pos (h + 3)), Nat.div_eq_of_lt hz', add_zero,
              show (2 : ℕ) ^ 9 = 512 from rfl, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [mitmDeltaB, huw, if_neg (by omega), mul_zero]
        rw [huHi, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu' := Finset.mem_range.1 hu
        have hzw : (2 ^ (h + 3) * (512 * cx + u) + z) % 2 ^ (h + 3) = z := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hz']
        have hdv : (2 ^ (h + 3) * (512 * cx + u) + z) / 2 ^ (h + 3) = 512 * cx + u := by
          rw [Nat.mul_add_div (Nat.two_pow_pos (h + 3)), Nat.div_eq_of_lt hz', add_zero]
        have huw : ((2 ^ (h + 3) * (512 * cx + u) + z) / 2 ^ (h + 3)) % 2 ^ 9 = u := by
          rw [hdv, show (2 : ℕ) ^ 9 = 512 from rfl, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hcxw : (2 ^ (h + 3) * (512 * cx + u) + z) / 2 ^ (h + 12) = cx := by
          rw [show 2 ^ (h + 12) = 2 ^ (h + 3) * 2 ^ 9 by rw [← pow_add], ← Nat.div_div_eq_div_mul, hdv,
            show (2 : ℕ) ^ 9 = 512 from rfl, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt (by omega), add_zero]
        have heqR : eqAtF r (2 ^ (h + 3) * (512 * cx + u) + z) = eqAtF rxm z * (eqAtF rzy u * eqAtF rc cx) := by
          conv_lhs => rw [hsplit]
          rw [eqAtF_append, hrxm, eqAtF_mod rxm, hrxm, hzw, hdv,
            eqAtF_append, hrzy, eqAtF_mod rzy, hrzy,
            show (2 : ℕ) ^ 9 = 512 from rfl, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
            Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt (by omega), add_zero]
        have hjlt : 64 * (cx + 5 * (u / 64)) + u % 64 < 1600 := by omega
        have hmwt : (mitmOutWt rzy rc).getD (64 * (cx + 5 * (u / 64)) + u % 64) 0 = eqAtF rzy u * eqAtF rc cx := by
          rw [mitmOutWt_getD rzy rc hjlt,
            show (64 * (cx + 5 * (u / 64)) + u % 64) / 64 = cx + 5 * (u / 64) by omega,
            show (64 * (cx + 5 * (u / 64)) + u % 64) % 64 = u % 64 by omega,
            show (cx + 5 * (u / 64)) / 5 = u / 64 by omega,
            show (cx + 5 * (u / 64)) % 5 = cx by omega,
            show 64 * (u / 64) + u % 64 = u by omega]
        rw [mitmDeltaB, hzw, huw, hcxw, if_pos ⟨hact, hu', hcx'⟩, heqR, hmwt, mul_assoc]
      rw [Finset.sum_congr rfl h5, ← Finset.mul_sum]
      refine congrArg (HMul.hMul _) ?_
      have h1600 : ∑ cx ∈ range 5, ∑ u ∈ range 320,
            (mitmOutWt rzy rc).getD (64 * (cx + 5 * (u / 64)) + u % 64) 0 *
              (bitF (Lb (afterRoundB (statesOfB (inState h col) 2) 1 (z / 2 ^ h) (z % 2 ^ h)) (64 * (cx + 5 * (u / 64)) + u % 64)) +
               bitF (chiInvB (topXorRc (topStateOf h col Y) (z / 2 ^ h) (z % 2 ^ h)) (64 * (cx + 5 * (u / 64)) + u % 64))) =
          ∑ j ∈ range 1600, (mitmOutWt rzy rc).getD j 0 *
            (bitF (Lb (afterRoundB (statesOfB (inState h col) 2) 1 (z / 2 ^ h) (z % 2 ^ h)) j) +
             bitF (chiInvB (topXorRc (topStateOf h col Y) (z / 2 ^ h) (z % 2 ^ h)) j)) := by
        symm
        rw [show (1600 : ℕ) = 25 * 64 from rfl, sum_range_mulK 25 64,
          show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5,
          show (320 : ℕ) = 5 * 64 from rfl]
        conv_rhs => arg 2; ext cx; rw [sum_range_mulK 5 64]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hy' := Finset.mem_range.1 hy
        rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cx _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
        have hb' := Finset.mem_range.1 hb
        simp only [show (64 * y + b) / 64 = y by omega, show (64 * y + b) % 64 = b by omega, Nat.add_comm cx (5 * y)]
      rw [h1600]
      simp only [mul_add, Finset.sum_add_distrib]
      rw [hwFwd]
      generalize mitmOutWt rzy rc = w0
      have harg : afterRoundB (statesOfB (inState h col) 2) 1 (z / 2 ^ h) (z % 2 ^ h) =
          roundB (layerRCB 1 (z / 2 ^ h)) (statesOfB (inState h col) 2 (z / 2 ^ h) (z % 2 ^ h)) := rfl
      rw [harg, mitm_fwd_term]
    · refine Finset.sum_eq_zero fun cx _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      have hzw : (2 ^ (h + 3) * (512 * cx + u) + z) % 2 ^ (h + 3) = z := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hz']
      rw [mitmDeltaB, hzw, if_neg (fun h3 ↦ hact h3.1), mul_zero]
  rw [Finset.sum_congr rfl hinner, FPMitm_nil, iota_eqSB h 1 ⟨0, [], rxm, wFwd⟩ hrxm,
    ← sum_segmentB hh hrxm (fun m ↦ iotaWF (layerRCB 1 m) wFwd), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs
  · ring
  · simp

theorem mitmDeltaB_zeroOn (h : ℕ) (hh : 5 ≤ h) (col : ℕ → K) (Y : ℕ → ℕ → K)
    {r : List E2} (hr : r.length = h + 15)
    (heq : iotaSB h 1 ⟨0, [], r.take (h + 3), linearTransposeF (mitmOutWt ((r.drop (h + 3)).take 9) (r.drop (h + 12)))⟩ =
      FPMitm (statesOfB (inState h col) 2) (topXorRc (topStateOf h col Y)) h
        (linearTransposeF (mitmOutWt ((r.drop (h + 3)).take 9) (r.drop (h + 12))))
        ((r.drop (h + 3)).take 9) (r.drop (h + 12)) (r.take (h + 3)) []) :
    ZeroOnF (mitmDeltaB h col Y) r (h + 15) := by
  intro y hy
  have hy0 : y = 0 := by rw [hr, Nat.sub_self, pow_zero] at hy; omega
  subst hy0
  rw [foldTF_mitmDeltaB h hh col Y hr, heq, CharTwo.add_self_eq_zero]

end MitmCallerB

/-! ## Doom-calculus specs (`spongeSpecMultiW`, `spongeSpecMulti`) -/

/-- Claims left by `spCaller6Multi h` on an arbitrary input column `col` (including `SP-NO-SEG0` `colOfB`) and `Y`:
depth-4 `spBot` + top-state `spTop`. -/
def SpongeClaimsB (h _nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K) (out : SpOutB) : Prop :=
  ClaimTrueB (statesOfB (inState h col) 4) h out.1 ∧
    ClaimTrueB (topStateOf h col Y) h out.2

/-- Lengths of `spCaller6Multi h`'s output (`ClaimShapeB h spBot ∧ ClaimShapeB h spTop`). -/
def SpongeShapeB (h : ℕ) (out : SpOutB) : Prop :=
  ClaimShapeB h out.1 ∧ ClaimShapeB h out.2

variable {β : Type} {C : List Ev → Set β} [Finite β]

abbrev SpPostB (h nt : ℕ) (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) (out : SpOutB)
    (hist : List Ev) : Prop :=
  SpongeShapeB h out ∧ Doomed C (fun q ↦ SpongeClaimsB h nt (col q) (Y q) out ∧ R q) hist

private theorem mitmStart_err {h : ℕ} (hle : h + 15 ≤ 50) :
    (2 : ℝ≥0∞)⁻¹ ^ gMitmStartB * ((h + 14 + 1 : ℕ) * errG 0 1) + 0 ≤ εS := by
  have h1 : (2 : ℝ≥0∞)⁻¹ ^ gMitmStartB * ((h + 14 + 1 : ℕ) * errG 0 1) + 0 ≤
      (2 : ℝ≥0∞)⁻¹ ^ gMitmStartB * ((50 : ℕ) * errG 0 1) + 0 := by
    gcongr
  exact h1.trans (grp_le (c := 50) (g := gMitmStartB) (by unfold grpEps epsS gMitmStartB; norm_num))

open Classical in
noncomputable def spongeSpecMultiW (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (m nt : ℕ)
    (hm5 : 5 ≤ m + 1) (hmLe : m + 1 + 15 ≤ 50) (hnt : nt ≤ 25)
    (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) :
    Spec (spCaller6Multi (m + 1))
      (Doomed C (fun q ↦ RegionValidB (m + 1) (col q) ∧ OutRel29 (m + 1) nt (col q) (Y q) ∧ R q))
      (SpPostB (C := C) (m + 1) nt col Y R) εS 0 0 :=
  let δ := fun q ↦ mitmDeltaB (m + 1) (col q) (Y q)
  ((gPointSpec (T := 0) hst hcard (g := gMitmStartB) (by norm_num) (m + 1 + 14)
      (ZeroAliveF δ R (m + 1 + 15)) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ R (m + 1 + 15) acc q hq)
      εS_lt_one (mitmStart_err hmLe)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦
      ⟨(valid_of_mitmDeltaB_zero (m + 1) nt (col q) (Y q) hm5 hnt hz).1,
        (valid_of_mitmDeltaB_zero (m + 1) nt (col q) (Y q) hm5 hnt hz).2, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr : r.length = m + 1 + 15 then
    (layersMitmSpec hst hcard R (fun q ↦ inState (m + 1) (col q))
        (fun q ↦ topStateOf (m + 1) (col q) (Y q))
        (m + 1) hm5 (r.take (m + 1 + 3)) ((r.drop (m + 1 + 3)).take 9) (r.drop (m + 1 + 12))
        (by simp [hr]) (by simp [hr])).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨heq, hR⟩ ↦
        ⟨by omega, mitmDeltaB_zeroOn (m + 1) hm5 (col q) (Y q) hr heq, hR⟩)
      (fun p _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, Doomed.mono hp.2.2 fun q ⟨⟨h1, h2⟩, hR⟩ ↦ ⟨h1, h2, hR⟩⟩)
      le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ h' ↦ h') le_rfl zero_le le_rfl

/-- Unpacked multi-segment `MITM-TOP` Direct-Frobenius sponge caller spec (`5 ≤ h ≤ 35, nt ≤ 25`, 29/32 rows). -/
theorem spongeSpecMulti (h nt : ℕ) (hh : 5 ≤ h) (hle : h + 15 ≤ 50) (hnt : nt ≤ 25)
    {β : Type} [Finite β] (C : List Ev → Set β) (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1)
    (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) :
    Nonempty (Spec (spCaller6Multi h)
      (Doomed C (fun q ↦ RegionValidB h (col q) ∧ OutRel29 h nt (col q) (Y q) ∧ R q))
      (SpPostB (C := C) h nt col Y R) εS 0 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  exact ⟨spongeSpecMultiW hst hcard m nt (by omega) hle hnt col Y R⟩

/-! ## Schedule `Follows` and `Stmt.noCommit` (`MITM-TOP`, 3 layers, Direct-Frobenius) -/

/-- `MITM-TOP` top 2-round layer items (`κ + 3` deg-3 equality `rnd 3 2` + `9` deg-4 plain `rnd 4 3` + `E(9), G(3)`). -/
def mitmLayerItemsB (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 3 2) ++ rep 9 (rnd 4 3) ++ [.E 9, .G 3]

/-- Standard `080` layers 2–3 items (`κ + 3` `rnd 2 2` + `9` `rnd 3 2` + `E(4), G(3)`). -/
def layerItemsB (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 3 2) ++ [.E 4, .G 3]

/-- `MITM-TOP` sponge core items: `mitmLayerItemsB` + 2 standard `layerItemsB`. -/
def coreItemsB (κ : ℕ) : List Item :=
  mitmLayerItemsB κ ++ rep 2 (layerItemsB κ)

/-- `MITM-TOP` sponge caller + core items (`G(6), D(h+14)` + 3-layer core). -/
def spItemsB (h : ℕ) : List Item :=
  [.G 6, .D (h + 14)] ++ coreItemsB h

theorem mitmLayerItemsB_eq (κ : ℕ) : mitmLayerItemsB κ =
    rep (κ + 3) (rnd 3 2) ++ (rep 9 (rnd 4 3) ++ ([.E 9] ++ [.G 3])) := by
  simp only [mitmLayerItemsB, List.append_assoc, List.cons_append, List.nil_append]

theorem layerItemsB_eq (κ : ℕ) : layerItemsB κ =
    rep (κ + 3) (rnd 2 2) ++ (rep 9 (rnd 3 2) ++ ([.E 4] ++ [.G 3])) := by
  simp only [layerItemsB, List.append_assoc, List.cons_append, List.nil_append]

theorem spItemsB_eq (h : ℕ) : spItemsB h =
    [.G 6, .D (h + 14)] ++ (mitmLayerItemsB h ++ rep 2 (layerItemsB h)) := by
  simp only [spItemsB, coreItemsB, List.append_assoc, List.cons_append, List.nil_append]

section FollowB

variable (L : List V.Lev)

theorem fq_eqSumcheck (g g' count : ℕ) (hc : 1 ≤ count) : ∀ (rs : List E2) (claim : E2),
    FollowsQ (fun res : List E2 × E2 ↦ res.1.length = rs.length) (sumcheckE2 g claim count (rs.map some))
      (opsOf L (rep rs.length (rnd (count - 1) g')))
  | [], _ => ⟨rfl, rfl⟩
  | r :: rs, claim => by
    rw [List.length_cons, show rep (rs.length + 1) (rnd (count - 1) g') =
        [.E (count - 1)] ++ ([.G g'] ++ rep rs.length (rnd (count - 1) g')) from rfl,
      opsOf_append, opsOf_append]
    refine FollowsQ.bind (?_ : FollowsQ (fun _ ↦ True) (roundPolyE2 count claim (some r)) _) fun _ _ ↦
      FollowsQ.bind (fq_e2Sample L g g') fun _ _ ↦
      (fq_eqSumcheck g g' count hc rs _).bind_ret fun _ h ↦ by simp [h]
    unfold roundPolyE2
    exact (fq_e2Reads L (count - 1)).bind_ret fun _ _ ↦ trivial

theorem fq_layerTailBW (h : ℕ) (W : ℕ → E2) (pt : List E2) (hpt : pt.length = h + 3) (lv : List E2 × E2) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = h + 3) (layerTailBW W pt lv)
      (opsOf L [.E 4] ++ opsOf L [.G 3]) := by
  unfold layerTailBW
  exact FollowsQ.bind (fq_e2Reads L 4) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    (fq_e2Sample L _ 3).bind_ret fun _ _ ↦ hpt

theorem fq_mitmTailB (h : ℕ) (Wfwd Wbwd : ℕ → E2) (pt : List E2) (hpt : pt.length = h + 3) (lv : List E2 × E2) :
    FollowsQ (fun p : KClaim E2 × KClaim E2 ↦ p.1.point.length = h + 3 ∧ p.2.point.length = h + 3)
      (mitmTailB h Wfwd Wbwd pt lv) (opsOf L [.E 9] ++ opsOf L [.G 3]) := by
  unfold mitmTailB
  exact FollowsQ.bind (fq_e2Reads L 9) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    (fq_e2Sample L _ 3).bind_ret fun _ _ ↦ ⟨hpt, hpt⟩

theorem fq_mitmTopLayer (h : ℕ) (rxm rzy rc : List E2) (hrxm : rxm.length = h + 3) :
    FollowsQ (fun p : KClaim E2 × KClaim E2 ↦ p.1.point.length = h + 3 ∧ p.2.point.length = h + 3)
      (mitmTopLayer h rxm rzy rc) (opsOf L (mitmLayerItemsB h)) := by
  rw [mitmLayerItemsB_eq]
  simp only [opsOf_append]
  unfold mitmTopLayer
  refine FollowsQ.bind ((fq_eqSumcheck L _ 2 4 (by norm_num) rxm _).congr (by rw [hrxm])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 3 5 (by norm_num) 9 _) fun lv _ ↦ ?_
  exact fq_mitmTailB L h _ _ vp.1 (by simp [hvp, hrxm]) lv

theorem fq_layer6Multi (h step : ℕ) (cl : KClaim E2) (hpt : cl.point.length = h + 3) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = h + 3) (layer6Multi h step cl)
      (opsOf L (layerItemsB h)) := by
  rw [layerItemsB_eq]
  simp only [opsOf_append]
  unfold layer6Multi
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 9 _) fun lv _ ↦ ?_
  exact fq_layerTailBW L h (fun x ↦ Wt9F cl.weights x lv.1) vp.2 (by simp [hvp, hpt]) lv

theorem fq_layersMitmMulti (h : ℕ) (rxm rzy rc : List E2) (hrxm : rxm.length = h + 3) :
    FollowsQ (fun _ : KClaim E2 × KClaim E2 ↦ True) (layersMitmMulti h rxm rzy rc)
      (opsOf L (mitmLayerItemsB h ++ rep 2 (layerItemsB h))) := by
  unfold layersMitmMulti
  have hrep : rep 2 (layerItemsB h) = layerItemsB h ++ layerItemsB h := by
    simp [rep, List.append_nil]
  rw [hrep, opsOf_append, opsOf_append]
  refine FollowsQ.bind (fq_mitmTopLayer L h rxm rzy rc hrxm) fun p hp ↦ ?_
  refine FollowsQ.bind (fq_layer6Multi L h 2 p.1 hp.1) fun c3 hc3 ↦ ?_
  exact (fq_layer6Multi L h 3 c3 hc3).bind_ret fun _ _ ↦ trivial

/-- `MITM-TOP` sponge caller + core follows `spItemsB h`. -/
theorem spCaller6Multi_follows (h : ℕ) (_hh : 5 ≤ h) :
    Follows (spCaller6Multi h) (opsOf L (spItemsB h)) := by
  refine FollowsQ.follows (Q := fun _ ↦ True) ?_
  rw [spItemsB_eq]
  simp only [opsOf_append]
  unfold spCaller6Multi
  refine FollowsQ.bind (fq_gPoint L _ 6 (h + 14)) fun r hr ↦ ?_
  rw [← opsOf_append]
  exact fq_layersMitmMulti L h (r.take (h + 3)) ((r.drop (h + 3)).take 9) (r.drop (h + 12))
    (by rw [List.length_take, hr]; omega)

theorem allS_mitmLayerB (κ : ℕ) : AllS (mitmLayerItemsB κ) := by
  rw [mitmLayerItemsB_eq]
  exact allS_append (allS_rep (allS_rnd 3 2) _)
    (allS_append (allS_rep (allS_rnd 4 3) _) (by simp [AllS, simpleB]))

theorem allS_layerB (κ : ℕ) : AllS (layerItemsB κ) := by
  rw [layerItemsB_eq]
  exact allS_append (allS_rep (allS_rnd 2 2) _)
    (allS_append (allS_rep (allS_rnd 3 2) _) (by simp [AllS, simpleB]))

theorem allS_coreB (κ : ℕ) : AllS (coreItemsB κ) :=
  allS_append (allS_mitmLayerB κ) (allS_rep (allS_layerB κ) _)

/-- `MITM-TOP` sponge caller + core commits nothing. -/
theorem spCaller6Multi_noCommit (h : ℕ) (hh : 5 ≤ h) : Stmt.noCommit (spCaller6Multi h) := by
  refine nc_of_follows (spCaller6Multi_follows [] h hh) (ops_nocap [] _ ?_)
  rw [spItemsB_eq]
  exact allS_append (by simp [AllS, simpleB]) (allS_append (allS_mitmLayerB h) (allS_rep (allS_layerB h) _))

end FollowB

end Lvm6.KBB
end BroadLvm6KMultiSpongeB

section BroadLvm6PhBSp
-- Shape B sponge phase (Step-16 `1-SP`: `M_K = 20` `K`-words / `M_32 = 21` `GF(2^32)`-words, `κ_s = 12`,
-- `3,712`-row `29/32` `D = 4, S = 6` `080` 9-rd `MITM-TOP` unpacked multi-segment GKR,
-- `SP-NO-SEG0` virtual segment 0 eliminating `spLink` completely (`subTB.spLink = []`, `J₀ = 4`)).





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


/-- Continue the joint trace and the public key's multi-block leaf hash. -/
def contRowsB : List ℕ :=
  (List.range 2751).map (· + 1) ++ (List.range 31).map (3152 + ·)

theorem mem_contRowsB (i : ℕ) :
    i ∈ contRowsB ↔ (0 < i ∧ i < 2752) ∨ (3151 < i ∧ i < 3183) := by
  simp only [contRowsB, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> omega
  · rintro (h|h)
    · exact Or.inl ⟨i-1, by omega, by omega⟩
    · exact Or.inr ⟨i-3152, by omega, by omega⟩

theorem contRowsB_bounds29 : ∀ i ∈ contRowsB, 1 ≤ i ∧ i < 3712 := by
  intro i hi
  rw [mem_contRowsB] at hi
  omega

theorem contRowsB_bounds : ∀ i ∈ contRowsB, 1 ≤ i ∧ i < 2 ^ 12 :=
  fun i hi ↦ ⟨(contRowsB_bounds29 i hi).1, (contRowsB_bounds29 i hi).2.trans (by norm_num)⟩

theorem contRowsB_nodup : contRowsB.Nodup := by
  unfold contRowsB
  refine List.nodup_append.2 ⟨List.nodup_range.map (fun a b h ↦ by omega),
    List.nodup_range.map (fun a b h ↦ by omega), ?_⟩
  intro a ha b hb
  simp only [List.mem_map, List.mem_range] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  omega

attribute [local irreducible] contRowsB

/-- Concatenation drops the second stream's first byte. The final padding
    words are the already constrained last two pad words of the first stream. -/
def streamWord (q : Stack) (i : ℕ) : K :=
  if i < 19758 then q (29 * 2^15 + i)
  else if i < 46782 then
    let j := 30 * 2^15 + (i - 19758)
    K.ofLane ((K.lane (q j) >>> 8) ^^^ (K.lane (q (j + 1)) <<< 56))
  else if i < 46784 then q (29 * 2^15 + (i - 27013))
  else 0

def msgB29 (q : Stack) (r l : ℕ) : K :=
  if r < 2752 then streamWord q (17*r+l)
  else if r < 3200 then xOfB q (60 + (r-2752)) l
  else if r < 3202 then xOfB q (1019 + (r-3200)) l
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


/-- A contiguous window of the shared WOTS and statement input rows. -/
noncomputable def spBotWtX (row src n : ℕ) (claim : KClaim E2) (k : Fin 32) (pt : List E2) : E2 :=
  let ptK := claim.point.map (invFrobE2 k.1)
  let wtK := claim.weights.map (invFrobE2 k.1)
  ∑ c ∈ range 2, ∑ j ∈ range n, ∑ l ∈ range 17,
    (eqAtF (ptK.drop 12) 0 * eqAtF (ptK.take 12) (row + j) * encK wtK l c) *
    eqPt (bitsF c 1 ++ bitsF (src + j) 10 ++ bitsF (992 + l) 10) pt

private theorem spBotWtX_sum (row src n : ℕ) (hsrc : src + n ≤ 1024) (q32 : Stack) (claim : KClaim E2)
    (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), spBotWtX row src n claim k (boolPt 21 idx) * ofK2 (q32 idx)) =
    eqAtF (claim.point.drop 12) 0 *
      ∑ j ∈ range n, eqAtF (claim.point.take 12) (row + j) *
        ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((xOfB (unpackStack32 q32) (src + j) l).toBitVec.getLsbD z) := by
  have hrew : ∀ (k : Fin 32) (idx : Fin (2 ^ 21)),
      spBotWtX row src n claim k (boolPt 21 idx) =
        ∑ j ∈ range n, ∑ l ∈ range 17, ∑ c ∈ range 2,
          invFrobE2 k.1 (eqAtF (claim.point.drop 12) 0 * eqAtF (claim.point.take 12) (row + j)) *
            encK (claim.weights.map (invFrobE2 k.1)) l c *
            (if idx.1 = 2 * (src + j + 2 ^ 10 * (992 + l)) + c then 1 else 0) := by
    intro k idx
    unfold spBotWtX; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun c hc ↦ ?_
    have hl' := Finset.mem_range.1 hl; have hc' := Finset.mem_range.1 hc
    rw [eqPt_bits3_boolPt (d₁ := 1) (d₂ := 10) (d₃ := 10) rfl hc' (by omega) (by omega) idx.2,
      show c + 2 ^ 1 * (src + j) + 2 ^ (1 + 10) * (992 + l) =
        2 * (src + j + 2 ^ 10 * (992 + l)) + c by ring,
      invFrobE2_mul, invFrobE2_eqAtF, invFrobE2_eqAtF, List.map_drop, List.map_take]
  rw [Finset.sum_congr rfl fun k _ ↦ congrArg (frobE2 k.1)
    (Finset.sum_congr rfl fun idx _ ↦ by rw [hrew k idx]), frob32_linear_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [frob32_linear_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [frob32_single_word q32 hlow claim (src + j + 2 ^ 10 * (992 + l)) l (by omega)]
  unfold xOfB; ring


/-- Weights of a single source lane for the cross-word byte shift.
    Source bits 8..63 fill positions 0..55 and the next word supplies 56..63. -/
def streamProj (weights : List E2) (l : ℕ) (next : Bool) : List E2 :=
  (List.range 64).map fun z =>
    if next then (if z < 8 then weights.getD (64*l + (56+z)) 0 else 0)
    else (if 8 ≤ z then weights.getD (64*l + (z-8)) 0 else 0)

noncomputable def streamLane (weights : List E2) (l w : ℕ) (coeff : E2)
    (k : Fin 32) (pt : List E2) : E2 :=
  ∑ c ∈ range 2, invFrobE2 k.1 coeff * encK (weights.map (invFrobE2 k.1)) l c *
    eqPt (bitsF c 1 ++ bitsF w 20) pt

noncomputable def streamTerm (weights : List E2) (l i : ℕ) (coeff : E2)
    (k : Fin 32) (pt : List E2) : E2 :=
  if i < 19758 then streamLane weights l (29*2^15+i) coeff k pt
  else if i < 46782 then
    let j := 30*2^15+(i-19758)
    streamLane (streamProj weights l false) 0 j coeff k pt +
      streamLane (streamProj weights l true) 0 (j+1) coeff k pt
  else streamLane weights l (29*2^15+(i-27013)) coeff k pt

noncomputable def spBotWtStream (claim : KClaim E2) (k : Fin 32) (pt : List E2) : E2 :=
  ∑ x ∈ range 2752, ∑ l ∈ range 17, streamTerm claim.weights l (17*x+l)
    (eqAtF (claim.point.drop 12) 0 * eqAtF (claim.point.take 12) x) k pt

theorem isMA_spBotWtStream (claim : KClaim E2) (k : Fin 32) :
    IsMA 21 (spBotWtStream claim k) := by
  have sm (n : ℕ) (f : ℕ → List E2 → E2) (h : ∀ i, IsMA 21 (f i)) :
      IsMA 21 (fun p => ∑ i ∈ range n, f i p) := by
    induction n with
    | zero => simpa using isMA_const (0 : E2) 21
    | succ n ih => simpa only [Finset.sum_range_succ] using ih.add (h n)
  have lane (ws : List E2) (l w : ℕ) (c : E2) : IsMA 21 (streamLane ws l w c k) :=
    sm 2 _ fun _ => (isMA_eqPt _ 21).smul _
  have term (ws : List E2) (l i : ℕ) (c : E2) : IsMA 21 (streamTerm ws l i c k) := by
    unfold streamTerm
    split_ifs
    · exact lane ..
    · exact (lane ..).add (lane ..)
    · exact lane ..
  exact sm 2752 _ fun _ => sm 17 _ fun _ => term ..



noncomputable def spFrobWtB_bot (claim : KClaim E2) (k : Fin 32) (pt : List E2) : E2 :=
  spBotWtHi5 claim k pt + spBotWtYCont claim k pt + spBotWtStream claim k pt +
    spBotWtX 2752 60 448 claim k pt + spBotWtX 3200 1019 2 claim k pt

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

  have hx (r s n : ℕ) : IsMA 21 (spBotWtX r s n claim k) :=
    hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ hma_sum _ _ fun _ _ ↦ (isMA_eqPt _ 21).smul _
  exact (((h1.add h2).add (isMA_spBotWtStream claim k)).add (hx 2752 60 448)).add (hx 3200 1019 2)

private theorem streamLane_sum (q32 : Stack) (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low)
    (weights : List E2) (w l : ℕ) (hw : w < 2^20) (coeff : E2) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), streamLane weights l w coeff k (boolPt 21 idx) * ofK2 (q32 idx)) =
    coeff * ∑ z ∈ range 64, weights.getD (64*l+z) 0 *
      bitF ((unpackStack32 q32 w).toBitVec.getLsbD z) := by
  rw [← Lvm6.SPB.frob32_single_word q32 hlow ⟨0,[],[],weights⟩ w l hw coeff]
  refine Finset.sum_congr rfl fun k _ => congrArg (frobE2 k.1)
    (Finset.sum_congr rfl fun idx _ => congrArg (· * ofK2 (q32 idx)) ?_)
  refine Finset.sum_congr rfl fun c hc => ?_
  have eq := Lvm6.SPB.eqPt_bits3_boolPt (d₁ := 1) (d₂ := 20) (d₃ := 0)
    rfl (Finset.mem_range.mp hc) hw (by decide : 0 < 2^0) idx.2
  simp only [show (bitsF 0 0 : List E2) = [] from rfl, List.append_nil, mul_zero, add_zero,
    show c + 2^1*w = 2*w+c by omega] at eq
  rw [eq]

private theorem joined_bit (a b : K) (z : ℕ) (hz : z < 64) :
    (K.ofLane ((K.lane a >>> 8) ^^^ (K.lane b <<< 56))).toBitVec.getLsbD z =
      if z < 56 then a.toBitVec.getLsbD (8+z) else b.toBitVec.getLsbD (z-56) := by
  change ((a.toBitVec >>> (8 : ℕ)) ^^^ (b.toBitVec <<< (56 : ℕ))).getLsbD z = _
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  split
  · simp only [show z < 56 by omega,decide_true,Bool.not_true,Bool.and_false,Bool.false_and,Bool.xor_false]
  · simp only [show ¬ z < 56 by omega,decide_false,Bool.not_false,hz,decide_true,Bool.true_and,
      BitVec.getLsbD_of_ge _ (8+z) (by omega : 64 ≤ 8+z),Bool.false_xor]

private theorem proj_get (ws : List E2) (l : ℕ) (next : Bool) (z : ℕ) (hz : z < 64) :
    (streamProj ws l next).getD z 0 =
      if next then (if z < 8 then ws.getD (64*l + (56+z)) 0 else 0)
      else (if 8 ≤ z then ws.getD (64*l + (z-8)) 0 else 0) := by
  simp [streamProj,List.getD_eq_getElem?_getD,hz]

private theorem joined_dot (ws : List E2) (l : ℕ) (a b : K) :
    (∑ z ∈ range 64, (streamProj ws l false).getD z 0 * bitF (a.toBitVec.getLsbD z)) +
    (∑ z ∈ range 64, (streamProj ws l true).getD z 0 * bitF (b.toBitVec.getLsbD z)) =
    ∑ z ∈ range 64, ws.getD (64*l+z) 0 *
      bitF ((K.ofLane ((K.lane a >>> 8) ^^^ (K.lane b <<< 56))).toBitVec.getLsbD z) := by
  conv => lhs; rw [show range 64 = range (8+56) from rfl,Finset.sum_range_add,Finset.sum_range_add]
  conv => rhs; rw [show range 64 = range (56+8) from rfl]
  rw [Finset.sum_range_add]
  have first : (∑ z ∈ range 8, (streamProj ws l false).getD z 0 * bitF (a.toBitVec.getLsbD z)) = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    have := Finset.mem_range.mp hz
    rw [proj_get _ _ _ _ (by omega),ite_eq_right (by decide),ite_eq_right (by omega),zero_mul]
  have last : (∑ z ∈ range 56, (streamProj ws l true).getD (8+z) 0 *
      bitF (b.toBitVec.getLsbD (8+z))) = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    have := Finset.mem_range.mp hz
    rw [proj_get _ _ _ _ (by omega),ite_eq_left rfl,ite_eq_right (by omega),zero_mul]
  rw [first,last,zero_add,add_zero]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun z hz => ?_
    have h := Finset.mem_range.mp hz
    rw [proj_get _ _ _ _ (by omega),ite_eq_right (by decide),ite_eq_left (by omega),
      Nat.add_sub_cancel_left,joined_bit _ _ _ (by omega),ite_eq_left h]
  · refine Finset.sum_congr rfl fun z hz => ?_
    have h := Finset.mem_range.mp hz
    rw [proj_get _ _ _ _ (by omega),ite_eq_left rfl,ite_eq_left h,
      joined_bit _ _ _ (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]

private theorem streamTerm_sum (q32 : Stack) (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low)
    (weights : List E2) (l i : ℕ) (hi : i < 46784) (coeff : E2) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), streamTerm weights l i coeff k (boolPt 21 idx) * ofK2 (q32 idx)) =
    coeff * ∑ z ∈ range 64, weights.getD (64*l+z) 0 *
      bitF ((streamWord (unpackStack32 q32) i).toBitVec.getLsbD z) := by
  by_cases a : i < 19758
  · simp only [streamTerm, streamWord, ite_eq_left a]
    exact streamLane_sum q32 hlow weights _ _ (by omega) _
  by_cases b : i < 46782
  · simp only [streamTerm,streamWord,ite_eq_right a,ite_eq_left b]
    rw [Lvm6.SPB.frob32_add_wt,streamLane_sum q32 hlow _ _ _ (by omega),
      streamLane_sum q32 hlow _ _ _ (by omega),← mul_add]
    simp only [mul_zero,zero_mul,zero_add]
    rw [joined_dot]
  · simp only [streamTerm,streamWord,ite_eq_right a,ite_eq_right b,ite_eq_left hi]
    exact streamLane_sum q32 hlow weights _ _ (by omega) _

theorem spBotWtStream_sum (q32 : Stack) (claim : KClaim E2)
    (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), spBotWtStream claim k (boolPt 21 idx) * ofK2 (q32 idx)) =
    eqAtF (claim.point.drop 12) 0 *
      ∑ x ∈ range 2752, eqAtF (claim.point.take 12) x *
        ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((streamWord (unpackStack32 q32) (17*x+l)).toBitVec.getLsbD z) := by
  unfold spBotWtStream
  rw [Lvm6.SPB.frob32_linear_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.mp hx
  rw [Lvm6.SPB.frob32_linear_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  rw [streamTerm_sum q32 hlow _ _ _ (by omega),mul_assoc]


theorem spFrobWtB_bot_sum (q32 : Stack) (claim : KClaim E2) (hshape : ClaimShapeB 12 claim)
    (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), spFrobWtB_bot claim k (boolPt 21 idx) * ofK2 (q32 idx)) =
    claimSumB (statesOfB (inState 12 (colOfB (unpackStack32 q32))) 4) 12 claim.point claim.weights := by
  set q := unpackStack32 q32
  unfold spFrobWtB_bot

  rw [frob32_add_wt, frob32_add_wt, frob32_add_wt, frob32_add_wt,
    spBotWtHi5_sum q32 claim hshape hlow,
    spBotWtYCont_sum q32 claim hlow,
    spBotWtStream_sum q32 claim hlow,
    spBotWtX_sum 2752 60 448 (by decide) q32 claim hlow,
    spBotWtX_sum 3200 1019 2 (by decide) q32 claim hlow]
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
  -- Split `m = 0` `colOfB` into `yCont` + `msgB29` via `bitF_add_word`, then split `3712` into the active input windows.
  have hm0 : eqAtF (claim.point.drop 12) 0 *
        ∑ x ∈ range 3712, eqAtF (claim.point.take 12) x *
          ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((colOfB q (x + 2 ^ 12 * l)).toBitVec.getLsbD z) =
      (eqAtF (claim.point.drop 12) 0 *
        ∑ x ∈ range 3712, eqAtF (claim.point.take 12) x *
          ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((if x ∈ contRowsB then yOfB q l (x - 1) else 0).toBitVec.getLsbD z)) +

      (eqAtF (claim.point.drop 12) 0 *
        ∑ x ∈ range 2752, eqAtF (claim.point.take 12) x *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((streamWord q (17*x+l)).toBitVec.getLsbD z)) +
            (eqAtF (claim.point.drop 12) 0 *
        ∑ x ∈ range 448, eqAtF (claim.point.take 12) (2752 + x) *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((xOfB q (60 + x) l).toBitVec.getLsbD z)) +
            (eqAtF (claim.point.drop 12) 0 *
        ∑ x ∈ range 2, eqAtF (claim.point.take 12) (3200 + x) *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((xOfB q (1019 + x) l).toBitVec.getLsbD z)) := by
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

      (∑ x ∈ range 2752, eqAtF (claim.point.take 12) x *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((streamWord q (17*x+l)).toBitVec.getLsbD z)) +
            (∑ x ∈ range 448, eqAtF (claim.point.take 12) (2752 + x) *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((xOfB q (60 + x) l).toBitVec.getLsbD z)) +
            (∑ x ∈ range 2, eqAtF (claim.point.take 12) (3200 + x) *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((xOfB q (1019 + x) l).toBitVec.getLsbD z)) := by
      rw [show (3712 : ℕ) = 3202 + 510 from rfl, Finset.sum_range_add,
          show (3202 : ℕ) = 3200 + 2 from rfl, Finset.sum_range_add,
          show (3200 : ℕ) = 2752 + 448 from rfl, Finset.sum_range_add]
      have pad : ∑ x ∈ range 510, eqAtF (claim.point.take 12) (3202 + x) *
          ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
            bitF ((msgB29 q (3202 + x) l).toBitVec.getLsbD z) = 0 := by
        apply Finset.sum_eq_zero
        intro x _

        have hb0 (z : ℕ) : (0 : K).toBitVec.getLsbD z = false := by
          show (BF64.ofBitVec 0).toBitVec.getLsbD z = false
          rw [BF64.toBitVec_ofBitVec]; simp
        have no (l : ℕ) : msgB29 q (3202 + x) l = 0 := by
          rw [msgB29, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp only [no, hb0, bitF, Bool.false_eq_true, if_false, mul_zero, Finset.sum_const_zero]
      rw [show (3200 : ℕ) + 2 = 3202 by rfl, pad, add_zero]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      all_goals
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have h := Finset.mem_range.mp hx
        refine congrArg (_ * ·) (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_)
      · rw [msgB29, if_pos h]
      · rw [msgB29, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
      · rw [msgB29, if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show 2752 + 448 + x - 3200 = x by omega]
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
end BroadLvm6PhBSp
