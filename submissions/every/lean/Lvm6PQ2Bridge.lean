/-
  Stage 2D (`EV-HPQ2`): Algebraic bridge connecting `Lvm6QCPQ2` / `Lvm6QCPQ2Alg`
  (computable / circuit formulas `whatK`, `novelK`, `xPrimeE`, `wModNE`, `gEAtE`, `tauE2`,
  `unpackB32K`, `pq2FinOK`) to `HPQ2Core` / `HPQ2Rep` / `HPQ2BLD` / `HPQ2VS`
  (`WhB`, `novelB`, `novel9`, `Xp`, `WpolE`, `GE`, `qwD`, `pvD`, `RespD`, `V2 bFmt`).

  Used by BOTH:
  * `Lvm6VTwPQ2` (fast `FE2`/`FK` twin `fWhirPQ2B` of `whirPPQ2`), and
  * `Lvm6NodeTailO` (proving `pq2FinHar` implies `innerD` + `termPQ (V2 bFmt)` returns `true`).
-/
import HPQ2VS
import Lvm6QCPQ2

attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Lvm6.Whir.PQ2Bridge

open Polynomial Finset LeanVM.Parameters Lvm Lvm.E2V
open Lvm6.Subfield32.Whir Lvm6.PQFields
open Lvm6.Whir Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1
open Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ.BLD.Scan Lvm6.Whir.PQ.Inner17
open Lvm6.QC.PQ2

/-! ## 1. Domain points & `bFmt` coordinate bridge (from certified `dropin_2e/Hook.lean`) -/

private theorem one_and_mod (n : ℕ) : (1 &&& n) = n % 2 := by
  rw [Nat.and_comm, Nat.and_one_is_mod]

private theorem domRootsFK_len : domRootsFK.length = 9 := rfl
private theorem xPrimeRootsFK_len : xPrimeRootsFK.length = 5 := rfl

private theorem toBF64_list_sum : ∀ l : List FK, FK.toBF64 l.sum = (l.map FK.toBF64).sum
  | [] => FK.toBF64_zero
  | a :: l => by rw [List.sum_cons, FK.toBF64_add, toBF64_list_sum l, List.map_cons, List.sum_cons]

private theorem list_sum_getD {α : Type*} [AddCommMonoid α] :
    ∀ (l : List α), l.sum = ∑ i ∈ range l.length, l.getD i 0
  | [] => by simp
  | a :: l => by
    rw [List.sum_cons, List.length_cons, sum_range_succ', List.getD_cons_zero,
      list_sum_getD l, add_comm]
    rfl

theorem basisVec_eq_b32Basis {z : ℕ} (hz : z < 17) :
    basisVec z = FK.toBF64 (b32Basis.getD z 0) := by
  have hc : Lvm6.Subfield32.encode (2 ^ z) = Lvm6.Subfield32.coordinates[z]! :=
    Lvm6.Subfield32.coordinates_exact ⟨z, by omega⟩
  have hnat : Lvm6.Subfield32.coordinates[z]! = (b32Basis.getD z 0).val.toNat := by
    interval_cases z <;> decide
  rw [basisVec, Lvm6.Subfield32.point, hc, hnat]
  simp only [FK.toBF64, K.ofBits, UInt64.toNat]
  congr 1
  simp

theorem point_eq_pointB32 {p : ℕ} (hp : p < 2 ^ 17) :
    Lvm6.Subfield32.point p = pointB32 17 p := by
  rw [ofBits_eq_sum hp, pointB32]
  refine sum_congr rfl fun z hz ↦ ?_
  split_ifs
  · exact basisVec_eq_b32Basis (mem_range.1 hz)
  · rfl

theorem point_eq_pointB32_5 {p : ℕ} (hp : p < 32) :
    Lvm6.Subfield32.point p = FK.toBF64 (pointB32FK 5 p) := by
  have hp17 : p < 2 ^ 17 := by omega
  rw [point_eq_pointB32 hp17, pointB32, pointB32FK, toBF64_list_sum, List.map_map]
  have hsum : (∑ z ∈ range 17, if p.testBit z then FK.toBF64 (b32Basis.getD z 0) else 0) =
      ∑ z ∈ range 5, if p.testBit z then FK.toBF64 (b32Basis.getD z 0) else 0 := by
    symm
    refine sum_subset (Finset.range_mono (by omega)) fun z _ hnot ↦ ?_
    have hz5 : 5 ≤ z := by simp at hnot; exact hnot
    have htb : p.testBit z = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show p < 2 ^ 5 from hp) (Nat.pow_le_pow_right (by decide) hz5))
    simp [htb]
  rw [hsum]
  simp only [Function.comp_def, apply_ite FK.toBF64, FK.toBF64_zero,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, zero_add, add_zero]

theorem bFmt_coord0_eq_tau (e : E2) :
    ((bFmt.coord 0 e : B32) : E2) = algebraMap K E2 (tauE2 e) :=
  (bFmt_coord_unpack e).1

/-! ## 2. `eqKernelF` = `eqAt` & `wTil` = `Φ` for `MA 13` -/

theorem eqKernelF_length (r : List E2) : (eqKernelF r).length = 2 ^ r.length := by
  induction r using List.reverseRecOn with
  | nil => rfl
  | append_singleton r a ih =>
    simp only [eqKernelF, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [List.length_append, List.length_map, List.length_map, ih, List.length_append,
      List.length_singleton, pow_succ, mul_two]

theorem eqKernelF_getD_eq_eqAt (r : List E2) :
    ∀ b < 2 ^ r.length, (eqKernelF r).getD b 0 = eqAt r b := by
  induction r using List.reverseRecOn with
  | nil =>
    intro b hb
    obtain rfl : b = 0 := by simpa using hb
    simp [eqKernelF, eqAt]
  | append_singleton r a ih =>
    intro b hb
    set L := eqKernelF r
    have hLlen : L.length = 2 ^ r.length := eqKernelF_length r
    have heq : eqKernelF (r ++ [a]) = L.map (· * (1 + a)) ++ L.map (· * a) := by
      simp [eqKernelF, L]
    rw [heq]
    have hlen : (r ++ [a]).length = r.length + 1 := by simp
    have heqAt : eqAt (r ++ [a]) b =
        eqAt r b * (if b.testBit r.length then a else 1 + a) := by
      rw [eqAt, hlen, prod_range_succ]
      congr 1
      · refine prod_congr rfl fun i hi ↦ ?_
        have hi' : i < r.length := mem_range.1 hi
        rw [List.getD_append _ _ _ _ hi']
      · rw [List.getD_append_right _ _ _ _ (le_refl _)]
        simp
    rw [heqAt]
    by_cases hlt : b < 2 ^ r.length
    · have htb : b.testBit r.length = false := Nat.testBit_lt_two_pow hlt
      rw [List.getD_append _ _ _ _ (by rw [List.length_map, hLlen]; exact hlt),
        List.getD_eq_getElem _ _ (by rw [List.length_map, hLlen]; exact hlt),
        List.getElem_map, ← List.getD_eq_getElem L 0 (by rw [hLlen]; exact hlt),
        ih b hlt, htb, if_neg Bool.false_ne_true]
    · have hge : 2 ^ r.length ≤ b := Nat.le_of_not_lt hlt
      set b' := b - 2 ^ r.length
      have hb' : b' < 2 ^ r.length := by rw [hlen, pow_succ] at hb; omega
      have hbe : b = b' + 2 ^ r.length := by omega
      have htb : b.testBit r.length = true := by
        rw [hbe, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hb', zero_add]
        rfl
      have htb_lo : ∀ i < r.length, b.testBit i = b'.testBit i := fun i hi ↦ by
        have hdiv : 2 ^ r.length = 2 ^ i * 2 ^ (r.length - i) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hi)]
        have h2 : 2 ∣ 2 ^ (r.length - i) := dvd_pow_self 2 (by omega)
        rw [hbe, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          hdiv, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
        obtain ⟨k, hk⟩ := h2
        rw [hk, one_and_mod, one_and_mod, Nat.add_mul_mod_self_left]
      have heqAt' : eqAt r b = eqAt r b' := by
        unfold eqAt
        refine prod_congr rfl fun i hi ↦ ?_
        rw [htb_lo i (mem_range.1 hi)]
      rw [List.getD_append_right _ _ _ _ (by rw [List.length_map, hLlen]; exact hge),
        List.length_map, hLlen,
        List.getD_eq_getElem _ _ (by rw [List.length_map, hLlen]; exact hb'),
        List.getElem_map, ← List.getD_eq_getElem L 0 (by rw [hLlen]; exact hb'),
        ih b' hb', heqAt', htb, if_pos rfl]

/-- Multilinear evaluation identity for `wTil`: for any `MA n Φ` and `r.length = n`,
`∑_{b < 2^n} eqAt r b * Φ(bitsE n b) = Φ r`. -/
theorem wTil_gen : ∀ (n : ℕ) (Φ : List E2 → E2), Whir.MA n Φ → ∀ (r : List E2), r.length = n →
    ∑ b ∈ range (2 ^ n), eqAt r b * Φ ((List.range n).map fun i ↦ if b.testBit i then 1 else 0) = Φ r
  | 0, Φ, _, [], _ => by simp [eqAt]
  | 0, _, _, _ :: _, h => by simp at h
  | _ + 1, _, _, [], h => by simp at h
  | n + 1, Φ, hMA, x :: xs, hl => by
    have hxl : xs.length = n := by simpa using hl
    rw [pow_succ, mul_comm, sum_range_two_mul]
    have hstep : ∀ b ∈ range (2 ^ n),
        eqAt (x :: xs) (2 * b) * Φ ((List.range (n + 1)).map fun i ↦ if (2 * b).testBit i then 1 else 0) +
        eqAt (x :: xs) (2 * b + 1) * Φ ((List.range (n + 1)).map fun i ↦ if (2 * b + 1).testBit i then 1 else 0) =
        eqAt xs b * Φ (x :: (List.range n).map fun i ↦ if b.testBit i then 1 else 0) := fun b _ ↦ by
      have h0 : eqAt (x :: xs) (2 * b) = (1 + x) * eqAt xs b := by
        rw [eqAt_cons, show (2 * b).testBit 0 = false by simp [Nat.testBit_zero],
          show 2 * b / 2 = b by omega]
        simp
      have h1 : eqAt (x :: xs) (2 * b + 1) = x * eqAt xs b := by
        rw [eqAt_cons, show (2 * b + 1).testBit 0 = true by simp [Nat.testBit_zero],
          show (2 * b + 1) / 2 = b by omega]
        simp
      have hb0 : ((List.range (n + 1)).map fun i ↦ if (2 * b).testBit i then (1 : E2) else 0) =
          0 :: (List.range n).map fun i ↦ if b.testBit i then 1 else 0 := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons (by simp [Nat.testBit_zero]) (List.map_congr_left fun i _ ↦ ?_)
        simp [Function.comp_def, Nat.testBit_succ, show 2 * b / 2 = b by omega]
      have hb1 : ((List.range (n + 1)).map fun i ↦ if (2 * b + 1).testBit i then (1 : E2) else 0) =
          1 :: (List.range n).map fun i ↦ if b.testBit i then 1 else 0 := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons (by simp [Nat.testBit_zero]) (List.map_congr_left fun i _ ↦ ?_)
        simp [Function.comp_def, Nat.testBit_succ, show (2 * b + 1) / 2 = b by omega]
      rw [h0, h1, hb0, hb1, hMA.1 x _, CharTwo.sub_eq_add]
      ring
    rw [sum_congr rfl hstep]
    exact wTil_gen n (fun ys ↦ Φ (x :: ys)) (hMA.2 x) xs hxl

theorem wTil_of_MA {Φ : List E2 → E2} (hMA : Whir.MA 13 Φ) {r : List E2} (hr : r.length = 13) :
    wTil Φ r = Φ r :=
  wTil_gen 13 Φ hMA r hr

/-! ## 3. `whatK` = `whE` and `novelK` = `novE` -/

/-- `vanishingAt k a` computed in `FK` via `domRootsFK`. -/
def vanFK : ℕ → FK → FK
  | 0, w => w
  | k + 1, w => FK.sq (vanFK k w) + domRootsFK.getD k 0 * vanFK k w

private def fkStep (r v : ℕ) : ℕ := FK.sqN v ^^^ FK.mulN r v

private theorem vanFK_step {k : ℕ} {a : FK} {v w : ℕ}
    (hv : (vanFK k a).val.toNat = v)
    (hw : fkStep (domRootsFK.getD k 0).val.toNat v = w) :
    (vanFK (k + 1) a).val.toNat = w := by
  rw [vanFK, FK.add_toNat, FK.sq_toNat, FK.mul_toNat, hv]; exact hw

private theorem domRootsFK_exact :
    ∀ k < 9, domRootsFK.getD k 0 = vanFK k (b32Basis.getD k 0) := by
  intro k hk
  rw [FK.eq_iff_toNat]
  interval_cases k
  · decide +kernel
  · symm
    have h0 : (vanFK 0 (b32Basis.getD 1 0)).val.toNat = 0xb8c446ceee050a0a := rfl
    have h1 : (vanFK 1 (b32Basis.getD 1 0)).val.toNat = 0x5d57376e5f9a7d08 := vanFK_step h0 (by decide +kernel)
    exact h1
  · symm
    have h0 : (vanFK 0 (b32Basis.getD 2 0)).val.toNat = 0xe59371a0b19f7702 := rfl
    have h1 : (vanFK 1 (b32Basis.getD 2 0)).val.toNat = 0xbd3feb836397db47 := vanFK_step h0 (by decide +kernel)
    have h2 : (vanFK 2 (b32Basis.getD 2 0)).val.toNat = 0x5de204c693f45760 := vanFK_step h1 (by decide +kernel)
    exact h2
  · symm
    have h0 : (vanFK 0 (b32Basis.getD 3 0)).val.toNat = 0x5c79d7311f0ac950 := rfl
    have h1 : (vanFK 1 (b32Basis.getD 3 0)).val.toNat = 0xf15d16a9258caf50 := vanFK_step h0 (by decide +kernel)
    have h2 : (vanFK 2 (b32Basis.getD 3 0)).val.toNat = 0xa90de0788016d92c := vanFK_step h1 (by decide +kernel)
    have h3 : (vanFK 3 (b32Basis.getD 3 0)).val.toNat = 0xee05d455856c58a6 := vanFK_step h2 (by decide +kernel)
    exact h3
  · symm
    have h0 : (vanFK 0 (b32Basis.getD 4 0)).val.toNat = 0x58ac9a23d208ac45 := rfl
    have h1 : (vanFK 1 (b32Basis.getD 4 0)).val.toNat = 0xa46e31154bf4d038 := vanFK_step h0 (by decide +kernel)
    have h2 : (vanFK 2 (b32Basis.getD 4 0)).val.toNat = 0xf663737ac1d3203f := vanFK_step h1 (by decide +kernel)
    have h3 : (vanFK 3 (b32Basis.getD 4 0)).val.toNat = 0xf56352c56faff9ec := vanFK_step h2 (by decide +kernel)
    have h4 : (vanFK 4 (b32Basis.getD 4 0)).val.toNat = 0x42ce19e1636efc4a := vanFK_step h3 (by decide +kernel)
    exact h4
  · symm
    have h0 : (vanFK 0 (b32Basis.getD 5 0)).val.toNat = 0x507db9592f84844d := rfl
    have h1 : (vanFK 1 (b32Basis.getD 5 0)).val.toNat = 0xff293924de4e39dc := vanFK_step h0 (by decide +kernel)
    have h2 : (vanFK 2 (b32Basis.getD 5 0)).val.toNat = 0x52fa384615feed71 := vanFK_step h1 (by decide +kernel)
    have h3 : (vanFK 3 (b32Basis.getD 5 0)).val.toNat = 0x1eb3866c92b3d38 := vanFK_step h2 (by decide +kernel)
    have h4 : (vanFK 4 (b32Basis.getD 5 0)).val.toNat = 0xfb7ac9438c6e583a := vanFK_step h3 (by decide +kernel)
    have h5 : (vanFK 5 (b32Basis.getD 5 0)).val.toNat = 0x11b3831d0c9aed88 := vanFK_step h4 (by decide +kernel)
    exact h5
  · symm
    have h0 : (vanFK 0 (b32Basis.getD 6 0)).val.toNat = 0xad24c1983a866600 := rfl
    have h1 : (vanFK 1 (b32Basis.getD 6 0)).val.toNat = 0x30bec3b5e8fbb9a := vanFK_step h0 (by decide +kernel)
    have h2 : (vanFK 2 (b32Basis.getD 6 0)).val.toNat = 0xa18cc9ab9b73f3a7 := vanFK_step h1 (by decide +kernel)
    have h3 : (vanFK 3 (b32Basis.getD 6 0)).val.toNat = 0xa7e82e7a5d2f88df := vanFK_step h2 (by decide +kernel)
    have h4 : (vanFK 4 (b32Basis.getD 6 0)).val.toNat = 0x134980bb089eaf77 := vanFK_step h3 (by decide +kernel)
    have h5 : (vanFK 5 (b32Basis.getD 6 0)).val.toNat = 0x12414838aa8fc8b := vanFK_step h4 (by decide +kernel)
    have h6 : (vanFK 6 (b32Basis.getD 6 0)).val.toNat = 0xaf271db45482960b := vanFK_step h5 (by decide +kernel)
    exact h6
  · symm
    have h0 : (vanFK 0 (b32Basis.getD 7 0)).val.toNat = 0x5e15840fbae936c3 := rfl
    have h1 : (vanFK 1 (b32Basis.getD 7 0)).val.toNat = 0xb74dcae37e4d61da := vanFK_step h0 (by decide +kernel)
    have h2 : (vanFK 2 (b32Basis.getD 7 0)).val.toNat = 0x19f86fc61f39e7b1 := vanFK_step h1 (by decide +kernel)
    have h3 : (vanFK 3 (b32Basis.getD 7 0)).val.toNat = 0xb55b87afc780ff37 := vanFK_step h2 (by decide +kernel)
    have h4 : (vanFK 4 (b32Basis.getD 7 0)).val.toNat = 0x572ebc131f40f785 := vanFK_step h3 (by decide +kernel)
    have h5 : (vanFK 5 (b32Basis.getD 7 0)).val.toNat = 0xe1798ad866210163 := vanFK_step h4 (by decide +kernel)
    have h6 : (vanFK 6 (b32Basis.getD 7 0)).val.toNat = 0x41210ab5e9c1ae04 := vanFK_step h5 (by decide +kernel)
    have h7 : (vanFK 7 (b32Basis.getD 7 0)).val.toNat = 0x55fcb900a94fe5a9 := vanFK_step h6 (by decide +kernel)
    exact h7
  · symm
    have h0 : (vanFK 0 (b32Basis.getD 8 0)).val.toNat = 0xfcc2ab3699fc7c7d := rfl
    have h1 : (vanFK 1 (b32Basis.getD 8 0)).val.toNat = 0xbdf48e0c261b1fb1 := vanFK_step h0 (by decide +kernel)
    have h2 : (vanFK 2 (b32Basis.getD 8 0)).val.toNat = 0xbf62c920d73b48b7 := vanFK_step h1 (by decide +kernel)
    have h3 : (vanFK 3 (b32Basis.getD 8 0)).val.toNat = 0xb08657916209a6a7 := vanFK_step h2 (by decide +kernel)
    have h4 : (vanFK 4 (b32Basis.getD 8 0)).val.toNat = 0xf358f2953e5e9aa7 := vanFK_step h3 (by decide +kernel)
    have h5 : (vanFK 5 (b32Basis.getD 8 0)).val.toNat = 0x48bc94289d4c2fd4 := vanFK_step h4 (by decide +kernel)
    have h6 : (vanFK 6 (b32Basis.getD 8 0)).val.toNat = 0xfabb1e45af95845b := vanFK_step h5 (by decide +kernel)
    have h7 : (vanFK 7 (b32Basis.getD 8 0)).val.toNat = 0x7d7331de1e829d6 := vanFK_step h6 (by decide +kernel)
    have h8 : (vanFK 8 (b32Basis.getD 8 0)).val.toNat = 0xae0c95525252101b := vanFK_step h7 (by decide +kernel)
    exact h8

theorem vanFK_eq_vanishingAt :
    ∀ k ≤ 9, ∀ a : FK, FK.toBF64 (vanFK k a) = vanishingAt k (FK.toBF64 a)
  | 0, _, a => by simp [vanFK, vanishingAt]
  | k + 1, hk, a => by
    have ih := vanFK_eq_vanishingAt k (by omega) a
    have hr := domRootsFK_exact k (by omega)
    have hbas : vanishingAt k (basisVec k) = FK.toBF64 (domRootsFK.getD k 0) := by
      rw [basisVec_eq_b32Basis (by omega), hr, vanFK_eq_vanishingAt k (by omega)]
    rw [vanFK, FK.toBF64_add, toBF64_sq, FK.toBF64_mul, ih, vanishingAt_succ, hbas]

theorem domRoots_eq_vanishing {k : ℕ} (hk : k < 9) :
    FK.toBF64 (domRootsFK.getD k 0) = vanishingAt k (basisVec k) := by
  rw [basisVec_eq_b32Basis (by omega), domRootsFK_exact k hk, vanFK_eq_vanishingAt k (by omega)]

theorem ph_eq_vanishingAt (k : ℕ) (a : K) :
    ph k (algebraMap K E2 a) = algebraMap K E2 (vanishingAt k a) := by
  rw [ph, vanishingAt, map_prod]
  refine prod_congr rfl fun v _ ↦ ?_
  rw [map_add, uK]

theorem whE_eq_normVanishingAt (k : ℕ) (a : K) :
    whE k (algebraMap K E2 a) = algebraMap K E2 (normVanishingAt k a) := by
  rw [whE, normVanishingAt, uK, ← basisVec, ph_eq_vanishingAt, ph_eq_vanishingAt,
    div_eq_mul_inv, map_mul, map_inv₀, mul_comm]

private theorem whatK_drop (rs : List K) (hlen : rs.length = 9)
    (hget : ∀ k < 9, rs.getD k 0 = vanishingAt k (basisVec k)) :
    ∀ (m : ℕ) (i : ℕ), i + m ≤ 9 → ∀ (a : K),
      whatK (rs.drop i) (vanishingAt i a) m =
        (List.range m).map fun j ↦ normVanishingAt (i + j) a := by
  intro m
  induction m with
  | zero => intro _ _ _; simp [whatK]
  | succ m ih =>
    intro i him a
    have hi9 : i < 9 := by omega
    have hdrop : rs.drop i = rs.getD i 0 :: rs.drop (i + 1) := by
      have hiL : i < rs.length := by omega
      rw [List.drop_eq_getElem_cons hiL, ← List.getD_eq_getElem rs 0 hiL]
    rw [hdrop, whatK, hget i hi9]
    have hnext : vanishingAt i a * vanishingAt i a + vanishingAt i (basisVec i) * vanishingAt i a =
        vanishingAt (i + 1) a := by
      rw [vanishingAt_succ, sq]
    rw [hnext, ih (i + 1) (by omega) a, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ (List.map_congr_left fun j _ ↦ ?_)
    · rw [Nat.add_zero, normVanishingAt, mul_comm]
    · simp only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 j]

theorem whatK_eq_normVanishingAt {n : ℕ} (hn : n ≤ 9) (a : K) :
    whatK (domRootsFK.map FK.toBF64) a n = (List.range n).map fun k ↦ normVanishingAt k a := by
  have hlen : (domRootsFK.map FK.toBF64).length = 9 := by rw [List.length_map, domRootsFK_len]
  have hget : ∀ k < 9, (domRootsFK.map FK.toBF64).getD k 0 = vanishingAt k (basisVec k) := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hk), List.getElem_map,
      ← List.getD_eq_getElem domRootsFK 0 (by rw [domRootsFK_len]; exact hk), domRoots_eq_vanishing hk]
  have h0 : vanishingAt 0 a = a := by simp [vanishingAt]
  have h := whatK_drop (domRootsFK.map FK.toBF64) hlen hget n 0 (by omega) a
  simpa only [List.drop_zero, h0, Nat.zero_add] using h

theorem whatK_getD_eq_whE {n k : ℕ} (hn : n ≤ 9) (hk : k < n) (a : K) :
    algebraMap K E2 ((whatK (domRootsFK.map FK.toBF64) a n).getD k 0) =
      whE k (algebraMap K E2 a) := by
  rw [whatK_eq_normVanishingAt hn, List.getD_eq_getElem _ _ (by simp; exact hk),
    List.getElem_map, List.getElem_range, whE_eq_normVanishingAt]

/-- `whatKFKGo` agrees with `whatK`. -/
theorem whatKFKGo_eq_whatK :
    ∀ (n : ℕ) (rs ris : List FK) (w : FK),
      n ≤ rs.length → rs.length = ris.length → (∀ p ∈ rs.zip ris, p.1 * p.2 = 1) →
      (whatKFKGo rs ris w n).map FK.toBF64 = whatK (rs.map FK.toBF64) (FK.toBF64 w) n
  | 0, _, _, _, _, _, _ => by simp [whatKFKGo, whatK]
  | _ + 1, [], _, _, hn, _, _ => absurd hn (by simp)
  | _ + 1, _ :: _, [], _, _, hl, _ => absurd hl (by simp)
  | n + 1, r :: rs, ri :: ris, w, hn, hl, hinv => by
    have h1 : FK.toBF64 ri = (FK.toBF64 r)⁻¹ := by
      have hm := congrArg FK.toBF64 (hinv (r, ri) (by simp))
      rw [FK.toBF64_mul, FK.toBF64_one] at hm
      exact (inv_eq_of_mul_eq_one_right hm).symm
    simp only [whatKFKGo, List.map_cons, whatK, FK.toBF64_mul, h1]
    congr 1
    simpa only [FK.toBF64_add, toBF64_sq, sq, FK.toBF64_mul] using
      whatKFKGo_eq_whatK n rs ris (FK.sq w + r * w) (by simpa using hn) (by simpa using hl)
        (fun p hp ↦ hinv p (List.mem_cons_of_mem _ hp))

/-- Length and entries of `novelKGo` / `novelK`. -/
private theorem novelKGo_spec :
    ∀ (vs b : List K) (k : ℕ), b.length = 2 ^ k →
      (novelKGo b vs).length = 2 ^ (k + vs.length) ∧
      ∀ c < 2 ^ (k + vs.length),
        (novelKGo b vs).getD c 0 =
          b.getD (c % 2 ^ k) 0 * ∏ i ∈ range vs.length, if c.testBit (k + i) then vs.getD i 0 else 1
  | [], b, k, hb => by
    refine ⟨by simpa [novelKGo] using hb, fun c hc ↦ ?_⟩
    simp only [novelKGo, List.length_nil, range_zero, prod_empty, mul_one]
    rw [Nat.mod_eq_of_lt (by simpa using hc)]
  | v :: vs, b, k, hb => by
    have hb2 : (b ++ b.map (· * v)).length = 2 ^ (k + 1) := by
      rw [List.length_append, List.length_map, hb, pow_succ, mul_two]
    obtain ⟨hlen, hget⟩ := novelKGo_spec vs (b ++ b.map (· * v)) (k + 1) hb2
    have hpow : k + 1 + vs.length = k + (v :: vs).length := by simp; omega
    refine ⟨by simpa [novelKGo, hpow] using hlen, fun c hc ↦ ?_⟩
    rw [novelKGo, hget c (by rwa [hpow]), List.length_cons, prod_range_succ']
    have hmod : c % 2 ^ (k + 1) = c % 2 ^ k + (if c.testBit k then 2 ^ k else 0) := by
      have hdiv : c % 2 ^ (k + 1) / 2 ^ k = if c.testBit k then 1 else 0 := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, one_and_mod, pow_succ,
          Nat.mod_mul_right_div_self]
        split_ifs with h
        · have : c / 2 ^ k % 2 = 1 := by simpa using h
          exact this
        · have : c / 2 ^ k % 2 = 0 := by
            have hlt : c / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
            have hne : c / 2 ^ k % 2 ≠ 1 := by simpa using h
            omega
          exact this
      have hrem : (c % 2 ^ (k + 1)) % 2 ^ k = c % 2 ^ k := by
        rw [pow_succ, Nat.mod_mul_right_mod]
      have hdm := (Nat.div_add_mod (c % 2 ^ (k + 1)) (2 ^ k)).symm
      rw [hdiv, hrem] at hdm
      split_ifs at hdm ⊢ <;> omega
    have hmod_lt : c % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hstep : (b ++ b.map (· * v)).getD (c % 2 ^ (k + 1)) 0 =
        b.getD (c % 2 ^ k) 0 * (if c.testBit k then v else 1) := by
      rw [hmod]
      split_ifs
      · rw [List.getD_append_right _ _ _ _ (by rw [hb]; omega), hb, Nat.add_sub_cancel,
          List.getD_eq_getElem _ _ (by rw [List.length_map, hb]; exact hmod_lt),
          List.getElem_map, ← List.getD_eq_getElem b 0 (by rw [hb]; exact hmod_lt)]
      · rw [Nat.add_zero, List.getD_append _ _ _ _ (by rw [hb]; exact hmod_lt), mul_one]
    rw [hstep, Nat.add_zero, List.getD_cons_zero]
    have hprod : (∏ x ∈ range vs.length, if c.testBit (k + 1 + x) then vs.getD x 0 else 1) =
        ∏ x ∈ range vs.length, if c.testBit (k + (x + 1)) then (v :: vs).getD (x + 1) 0 else 1 := by
      refine prod_congr rfl fun x _ ↦ ?_
      simp [Nat.add_assoc, Nat.add_comm 1 x]
    rw [hprod]
    ring

theorem novelK_length (what : List K) : (novelK what).length = 2 ^ what.length := by
  simpa [novelK] using (novelKGo_spec what [1] 0 rfl).1

theorem novelK_getD (what : List K) {c : ℕ} (hc : c < 2 ^ what.length) :
    (novelK what).getD c 0 = ∏ i ∈ range what.length, if c.testBit i then what.getD i 0 else 1 := by
  have h := (novelKGo_spec what [1] 0 rfl).2 c (by simpa using hc)
  simpa only [novelK, Nat.zero_add, pow_zero, Nat.mod_one, List.getD_cons_zero, one_mul] using h

theorem novelK_eq_novE {n c : ℕ} (hn : n ≤ 9) (hc : c < 2 ^ n) (a : K) :
    algebraMap K E2 ((novelK (whatK (domRootsFK.map FK.toBF64) a n)).getD c 0) =
      novE n c (algebraMap K E2 a) := by
  have hlen : (whatK (domRootsFK.map FK.toBF64) a n).length = n := by
    rw [whatK_eq_normVanishingAt hn, List.length_map, List.length_range]
  rw [novelK_getD _ (by rw [hlen]; exact hc), hlen, novE, map_prod]
  refine prod_congr rfl fun i hi ↦ ?_
  split_ifs
  · exact whatK_getD_eq_whE hn (mem_range.1 hi) a
  · simp

theorem novelK_eq_novE4 {u : ℕ} (hu : u < 16) (a : K) :
    algebraMap K E2 ((novelK (whatK (domRootsFK.map FK.toBF64) a 9)).getD u 0) =
      novE 4 u (algebraMap K E2 a) := by
  rw [novelK_eq_novE le_rfl (by omega) a, novE, novE]
  symm
  refine prod_subset (Finset.range_mono (by omega)) fun i hi hnot ↦ ?_
  have hi4 : 4 ≤ i := by rw [mem_range] at hnot; omega
  have htb : u.testBit i = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (show u < 2 ^ 4 from hu) (Nat.pow_le_pow_right (by decide) hi4))
  rw [htb]; rfl

/-! ## 4. `xPrimeE` = `CNPD.Xp` -/

/-- `∏_{v < 2^k} (y + spanPt k v)` over `E2`. -/
private noncomputable def spanProdE (k : ℕ) (y : E2) : E2 :=
  ∏ v ∈ range (2 ^ k), (y + algebraMap K E2 (spanPt k v))

private theorem spanPt_add_two_pow {k v : ℕ} (hv : v < 2 ^ k) :
    spanPt (k + 1) (v + 2 ^ k) = spanPt k v + gam' k := by
  rw [spanPt, sum_range_succ]
  have htb_k : (v + 2 ^ k).testBit k = true := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hv, zero_add]; rfl
  rw [if_pos htb_k]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j < k := mem_range.1 hj
  have hdiv : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hj')]
  have h2 : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
  have htb : (v + 2 ^ k).testBit j = v.testBit j := by
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      hdiv, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
    obtain ⟨m, hm⟩ := h2
    rw [hm, one_and_mod, one_and_mod, Nat.add_mul_mod_self_left]
  rw [htb]

private theorem spanPt_lt {k v : ℕ} (hv : v < 2 ^ k) : spanPt (k + 1) v = spanPt k v := by
  rw [spanPt, sum_range_succ, Nat.testBit_lt_two_pow hv]
  simp [spanPt]

private theorem spanProdE_add (k : ℕ) (a b : E2) :
    spanProdE k (a + b) = spanProdE k a + spanProdE k b := by
  induction k generalizing a b with
  | zero => simp [spanProdE, spanPt]
  | succ k ih =>
    have hsplit : ∀ y : E2, spanProdE (k + 1) y =
        spanProdE k y * spanProdE k (y + algebraMap K E2 (gam' k)) := fun y ↦ by
      rw [spanProdE, pow_succ, mul_two, prod_range_add, spanProdE, spanProdE]
      congr 1
      · refine prod_congr rfl fun v hv ↦ by rw [spanPt_lt (mem_range.1 hv)]
      · refine prod_congr rfl fun v hv ↦ by
          rw [add_comm (2 ^ k) v, spanPt_add_two_pow (mem_range.1 hv), map_add]; ring
    rw [hsplit (a + b), hsplit a, hsplit b, ih a b,
      show a + b + algebraMap K E2 (gam' k) = a + (b + algebraMap K E2 (gam' k)) by ring,
      ih a (b + algebraMap K E2 (gam' k)), ih b (algebraMap K E2 (gam' k)),
      ih a (algebraMap K E2 (gam' k))]
    have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
    linear_combination (spanProdE k a * spanProdE k b) * h2

private theorem spanProdE_succ (k : ℕ) (y : E2) :
    spanProdE (k + 1) y =
      spanProdE k y * spanProdE k y +
        spanProdE k (algebraMap K E2 (gam' k)) * spanProdE k y := by
  have hsplit : spanProdE (k + 1) y =
      spanProdE k y * spanProdE k (y + algebraMap K E2 (gam' k)) := by
    rw [spanProdE, pow_succ, mul_two, prod_range_add, spanProdE, spanProdE]
    congr 1
    · refine prod_congr rfl fun v hv ↦ by rw [spanPt_lt (mem_range.1 hv)]
    · refine prod_congr rfl fun v hv ↦ by
        rw [add_comm (2 ^ k) v, spanPt_add_two_pow (mem_range.1 hv), map_add]; ring
  rw [hsplit, spanProdE_add]
  ring

private def gam'FK (j : ℕ) : FK :=
  vanFK 4 (b32Basis.getD (4 + j) 0) * domRootsInvFK.getD 4 0

private def gam'LitN : List ℕ := [
  0x0000000000000001, 0xb80f2341ab89cefc, 0xb09b9a72fc3d7553, 0x52a10363fbcd32d5, 0x5c9712c056866c69
]

private def xpFK : ℕ → FK → FK
  | 0, w => w
  | k + 1, w => FK.sq (xpFK k w) + xPrimeRootsFK.getD k 0 * xpFK k w

private theorem xpFK_step {k : ℕ} {a : FK} {v w : ℕ}
    (hv : (xpFK k a).val.toNat = v)
    (hw : fkStep (xPrimeRootsFK.getD k 0).val.toNat v = w) :
    (xpFK (k + 1) a).val.toNat = w := by
  rw [xpFK, FK.add_toNat, FK.sq_toNat, FK.mul_toNat, hv]; exact hw

private theorem gam'FK_toNat_lit : ∀ j < 5, (gam'FK j).val.toNat = gam'LitN.getD j 0 := by
  intro j hj
  unfold gam'FK
  rw [FK.mul_toNat]
  interval_cases j
  · have h0 : (vanFK 0 (b32Basis.getD (4 + 0) 0)).val.toNat = 0x58ac9a23d208ac45 := rfl
    have h1 : (vanFK 1 (b32Basis.getD (4 + 0) 0)).val.toNat = 0xa46e31154bf4d038 := vanFK_step h0 (by decide +kernel)
    have h2 : (vanFK 2 (b32Basis.getD (4 + 0) 0)).val.toNat = 0xf663737ac1d3203f := vanFK_step h1 (by decide +kernel)
    have h3 : (vanFK 3 (b32Basis.getD (4 + 0) 0)).val.toNat = 0xf56352c56faff9ec := vanFK_step h2 (by decide +kernel)
    have h4 : (vanFK 4 (b32Basis.getD (4 + 0) 0)).val.toNat = 0x42ce19e1636efc4a := vanFK_step h3 (by decide +kernel)
    rw [h4]; decide +kernel
  · have h0 : (vanFK 0 (b32Basis.getD (4 + 1) 0)).val.toNat = 0x507db9592f84844d := rfl
    have h1 : (vanFK 1 (b32Basis.getD (4 + 1) 0)).val.toNat = 0xff293924de4e39dc := vanFK_step h0 (by decide +kernel)
    have h2 : (vanFK 2 (b32Basis.getD (4 + 1) 0)).val.toNat = 0x52fa384615feed71 := vanFK_step h1 (by decide +kernel)
    have h3 : (vanFK 3 (b32Basis.getD (4 + 1) 0)).val.toNat = 0x1eb3866c92b3d38 := vanFK_step h2 (by decide +kernel)
    have h4 : (vanFK 4 (b32Basis.getD (4 + 1) 0)).val.toNat = 0xfb7ac9438c6e583a := vanFK_step h3 (by decide +kernel)
    rw [h4]; decide +kernel
  · have h0 : (vanFK 0 (b32Basis.getD (4 + 2) 0)).val.toNat = 0xad24c1983a866600 := rfl
    have h1 : (vanFK 1 (b32Basis.getD (4 + 2) 0)).val.toNat = 0x30bec3b5e8fbb9a := vanFK_step h0 (by decide +kernel)
    have h2 : (vanFK 2 (b32Basis.getD (4 + 2) 0)).val.toNat = 0xa18cc9ab9b73f3a7 := vanFK_step h1 (by decide +kernel)
    have h3 : (vanFK 3 (b32Basis.getD (4 + 2) 0)).val.toNat = 0xa7e82e7a5d2f88df := vanFK_step h2 (by decide +kernel)
    have h4 : (vanFK 4 (b32Basis.getD (4 + 2) 0)).val.toNat = 0x134980bb089eaf77 := vanFK_step h3 (by decide +kernel)
    rw [h4]; decide +kernel
  · have h0 : (vanFK 0 (b32Basis.getD (4 + 3) 0)).val.toNat = 0x5e15840fbae936c3 := rfl
    have h1 : (vanFK 1 (b32Basis.getD (4 + 3) 0)).val.toNat = 0xb74dcae37e4d61da := vanFK_step h0 (by decide +kernel)
    have h2 : (vanFK 2 (b32Basis.getD (4 + 3) 0)).val.toNat = 0x19f86fc61f39e7b1 := vanFK_step h1 (by decide +kernel)
    have h3 : (vanFK 3 (b32Basis.getD (4 + 3) 0)).val.toNat = 0xb55b87afc780ff37 := vanFK_step h2 (by decide +kernel)
    have h4 : (vanFK 4 (b32Basis.getD (4 + 3) 0)).val.toNat = 0x572ebc131f40f785 := vanFK_step h3 (by decide +kernel)
    rw [h4]; decide +kernel
  · have h0 : (vanFK 0 (b32Basis.getD (4 + 4) 0)).val.toNat = 0xfcc2ab3699fc7c7d := rfl
    have h1 : (vanFK 1 (b32Basis.getD (4 + 4) 0)).val.toNat = 0xbdf48e0c261b1fb1 := vanFK_step h0 (by decide +kernel)
    have h2 : (vanFK 2 (b32Basis.getD (4 + 4) 0)).val.toNat = 0xbf62c920d73b48b7 := vanFK_step h1 (by decide +kernel)
    have h3 : (vanFK 3 (b32Basis.getD (4 + 4) 0)).val.toNat = 0xb08657916209a6a7 := vanFK_step h2 (by decide +kernel)
    have h4 : (vanFK 4 (b32Basis.getD (4 + 4) 0)).val.toNat = 0xf358f2953e5e9aa7 := vanFK_step h3 (by decide +kernel)
    rw [h4]; decide +kernel

private theorem xPrimeRootsFK_exact :
    ∀ k < 5, xPrimeRootsFK.getD k 0 = xpFK k (gam'FK k) := by
  intro k hk
  rw [FK.eq_iff_toNat]
  have hg := gam'FK_toNat_lit k hk
  interval_cases k
  · symm; exact hg
  · symm
    have h0 : (xpFK 0 (gam'FK 1)).val.toNat = 0xb80f2341ab89cefc := hg
    have h1 : (xpFK 1 (gam'FK 1)).val.toNat = 0x4d8a640797ab2bed := xpFK_step h0 (by decide +kernel)
    exact h1
  · symm
    have h0 : (xpFK 0 (gam'FK 2)).val.toNat = 0xb09b9a72fc3d7553 := hg
    have h1 : (xpFK 1 (gam'FK 2)).val.toNat = 0x52cd42923481a360 := xpFK_step h0 (by decide +kernel)
    have h2 : (xpFK 2 (gam'FK 2)).val.toNat = 0x1f4c63f904b3fca9 := xpFK_step h1 (by decide +kernel)
    exact h2
  · symm
    have h0 : (xpFK 0 (gam'FK 3)).val.toNat = 0x52a10363fbcd32d5 := hg
    have h1 : (xpFK 1 (gam'FK 3)).val.toNat = 0xac8eff29febfbfa8 := xpFK_step h0 (by decide +kernel)
    have h2 : (xpFK 2 (gam'FK 3)).val.toNat = 0xab621573b95ef9e8 := xpFK_step h1 (by decide +kernel)
    have h3 : (xpFK 3 (gam'FK 3)).val.toNat = 0x2085cd1ad8cec38 := xpFK_step h2 (by decide +kernel)
    exact h3
  · symm
    have h0 : (xpFK 0 (gam'FK 4)).val.toNat = 0x5c9712c056866c69 := hg
    have h1 : (xpFK 1 (gam'FK 4)).val.toNat = 0xe1f5881359bd0833 := xpFK_step h0 (by decide +kernel)
    have h2 : (xpFK 2 (gam'FK 4)).val.toNat = 0xf946b727243990d9 := xpFK_step h1 (by decide +kernel)
    have h3 : (xpFK 3 (gam'FK 4)).val.toNat = 0x118648c0a01c6091 := xpFK_step h2 (by decide +kernel)
    have h4 : (xpFK 4 (gam'FK 4)).val.toNat = 0xe844aa530829c148 := xpFK_step h3 (by decide +kernel)
    exact h4

private theorem gam'FK_eq {j : ℕ} (hj : j < 5) : FK.toBF64 (gam'FK j) = gam' j := by
  unfold gam'FK gam' normVanishingAt
  have hinv4 : FK.toBF64 (domRootsInvFK.getD 4 0) = (FK.toBF64 (domRootsFK.getD 4 0))⁻¹ := by
    have hmul4 : domRootsFK.getD 4 0 * domRootsInvFK.getD 4 0 = 1 := by
      rw [FK.eq_iff_toNat, FK.mul_toNat]; decide +kernel
    have hm := congrArg FK.toBF64 hmul4
    rw [FK.toBF64_mul, FK.toBF64_one] at hm
    exact (inv_eq_of_mul_eq_one_right hm).symm
  rw [FK.toBF64_mul, vanFK_eq_vanishingAt 4 (by omega), ← basisVec_eq_b32Basis (by omega),
    hinv4, domRoots_eq_vanishing (by omega), mul_comm]

private theorem xpFK_eq_spanProdE :
    ∀ k ≤ 5, ∀ a : FK, algebraMap K E2 (FK.toBF64 (xpFK k a)) = spanProdE k (algebraMap K E2 (FK.toBF64 a))
  | 0, _, a => by simp [xpFK, spanProdE, spanPt]
  | k + 1, hk, a => by
    have ih := xpFK_eq_spanProdE k (by omega) a
    have hr : algebraMap K E2 (FK.toBF64 (xPrimeRootsFK.getD k 0)) =
        spanProdE k (algebraMap K E2 (gam' k)) := by
      rw [xPrimeRootsFK_exact k (by omega), xpFK_eq_spanProdE k (by omega), gam'FK_eq (by omega)]
    rw [xpFK, FK.toBF64_add, toBF64_sq, FK.toBF64_mul, map_add, map_pow, map_mul, ih, hr,
      spanProdE_succ, sq]

private theorem xPrimeRoots_eq_denom {k : ℕ} (hk : k < 5) :
    algebraMap K E2 (FK.toBF64 (xPrimeRootsFK.getD k 0)) =
      algebraMap K E2 (∏ v ∈ range (2 ^ k), (gam' k + spanPt k v)) := by
  rw [xPrimeRootsFK_exact k hk, xpFK_eq_spanProdE k (by omega), gam'FK_eq hk, spanProdE, map_prod]
  refine prod_congr rfl fun v _ ↦ by rw [map_add]

private theorem whatE_drop (rs : List K) (hlen : rs.length = 5)
    (hget : ∀ k < 5, algebraMap K E2 (rs.getD k 0) = algebraMap K E2 (∏ v ∈ range (2 ^ k), (gam' k + spanPt k v))) :
    ∀ (m i : ℕ), i + m ≤ 5 → ∀ (y : E2),
      whatE (rs.drop i) (spanProdE i y) m =
        (List.range m).map fun j ↦ Pk (i + j) y := by
  intro m
  induction m with
  | zero => intro _ _ _; simp [whatE]
  | succ m ih =>
    intro i him y
    have hi5 : i < 5 := by omega
    have hdrop : rs.drop i = rs.getD i 0 :: rs.drop (i + 1) := by
      have hiL : i < rs.length := by omega
      rw [List.drop_eq_getElem_cons hiL, ← List.getD_eq_getElem rs 0 hiL]
    rw [hdrop, whatE]
    have hden := hget i hi5
    have hinv : algebraMap K E2 (rs.getD i 0)⁻¹ =
        (algebraMap K E2 (∏ v ∈ range (2 ^ i), (gam' i + spanPt i v)))⁻¹ := by
      rw [map_inv₀, hden]
    have hnext : spanProdE i y * spanProdE i y +
        algebraMap K E2 (rs.getD i 0) * spanProdE i y =
        spanProdE (i + 1) y := by
      have hprod_eq : algebraMap K E2 (∏ v ∈ range (2 ^ i), (gam' i + spanPt i v)) =
          spanProdE i (algebraMap K E2 (gam' i)) := by
        rw [spanProdE, map_prod]; exact prod_congr rfl fun v _ ↦ by rw [map_add]
      rw [spanProdE_succ, hden, hprod_eq]
    rw [hnext, ih (i + 1) (by omega) y, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ (List.map_congr_left fun j _ ↦ ?_)
    · rw [Nat.add_zero, hinv, ← div_eq_mul_inv, spanProdE, Pk]
    · simp only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 j]

private theorem novelEGo_spec :
    ∀ (vs b : List E2) (k : ℕ), b.length = 2 ^ k →
      (novelEGo b vs).length = 2 ^ (k + vs.length) ∧
      ∀ c < 2 ^ (k + vs.length),
        (novelEGo b vs).getD c 0 =
          b.getD (c % 2 ^ k) 0 * ∏ i ∈ range vs.length, if c.testBit (k + i) then vs.getD i 0 else 1
  | [], b, k, hb => by
    refine ⟨by simpa [novelEGo] using hb, fun c hc ↦ ?_⟩
    simp only [novelEGo, List.length_nil, range_zero, prod_empty, mul_one]
    rw [Nat.mod_eq_of_lt (by simpa using hc)]
  | v :: vs, b, k, hb => by
    have hb2 : (b ++ b.map (· * v)).length = 2 ^ (k + 1) := by
      rw [List.length_append, List.length_map, hb, pow_succ, mul_two]
    obtain ⟨hlen, hget⟩ := novelEGo_spec vs (b ++ b.map (· * v)) (k + 1) hb2
    have hpow : k + 1 + vs.length = k + (v :: vs).length := by simp; omega
    refine ⟨by simpa [novelEGo, hpow] using hlen, fun c hc ↦ ?_⟩
    rw [novelEGo, hget c (by rwa [hpow]), List.length_cons, prod_range_succ']
    have hmod : c % 2 ^ (k + 1) = c % 2 ^ k + (if c.testBit k then 2 ^ k else 0) := by
      have hdiv : c % 2 ^ (k + 1) / 2 ^ k = if c.testBit k then 1 else 0 := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, one_and_mod, pow_succ,
          Nat.mod_mul_right_div_self]
        split_ifs with h
        · exact by simpa using h
        · have hlt : c / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
          have hne : c / 2 ^ k % 2 ≠ 1 := by simpa using h
          omega
      have hrem : (c % 2 ^ (k + 1)) % 2 ^ k = c % 2 ^ k := by
        rw [pow_succ, Nat.mod_mul_right_mod]
      have hdm := (Nat.div_add_mod (c % 2 ^ (k + 1)) (2 ^ k)).symm
      rw [hdiv, hrem] at hdm
      split_ifs at hdm ⊢ <;> omega
    have hmod_lt : c % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hstep : (b ++ b.map (· * v)).getD (c % 2 ^ (k + 1)) 0 =
        b.getD (c % 2 ^ k) 0 * (if c.testBit k then v else 1) := by
      rw [hmod]
      split_ifs
      · rw [List.getD_append_right _ _ _ _ (by rw [hb]; omega), hb, Nat.add_sub_cancel,
          List.getD_eq_getElem _ _ (by rw [List.length_map, hb]; exact hmod_lt),
          List.getElem_map, ← List.getD_eq_getElem b 0 (by rw [hb]; exact hmod_lt)]
      · rw [Nat.add_zero, List.getD_append _ _ _ _ (by rw [hb]; exact hmod_lt), mul_one]
    rw [hstep, Nat.add_zero, List.getD_cons_zero]
    have hprod : (∏ x ∈ range vs.length, if c.testBit (k + 1 + x) then vs.getD x 0 else 1) =
        ∏ x ∈ range vs.length, if c.testBit (k + (x + 1)) then (v :: vs).getD (x + 1) 0 else 1 := by
      refine prod_congr rfl fun x _ ↦ ?_
      simp [Nat.add_assoc, Nat.add_comm 1 x]
    rw [hprod]
    ring

theorem xPrimeE_eq_Xp {c : ℕ} (hc : c < 32) (ζ : E2) :
    (xPrimeE ζ).getD c 0 = CNPD.Xp c ζ := by
  have hw : whatE (xPrimeRootsFK.map FK.toBF64) ζ 5 = (List.range 5).map fun k ↦ Pk k ζ := by
    have hlen5 : (xPrimeRootsFK.map FK.toBF64).length = 5 := by rw [List.length_map, xPrimeRootsFK_len]
    have hget5 : ∀ k < 5, algebraMap K E2 ((xPrimeRootsFK.map FK.toBF64).getD k 0) =
        algebraMap K E2 (∏ v ∈ range (2 ^ k), (gam' k + spanPt k v)) := fun k hk => by
      rw [List.getD_eq_getElem _ _ (by rw [hlen5]; exact hk), List.getElem_map,
        ← List.getD_eq_getElem xPrimeRootsFK 0 (by rw [xPrimeRootsFK_len]; exact hk), xPrimeRoots_eq_denom hk]
    have h0 : spanProdE 0 ζ = ζ := by simp [spanProdE, spanPt]
    have hd := whatE_drop (xPrimeRootsFK.map FK.toBF64) hlen5 hget5 5 0 le_rfl ζ
    simpa only [List.drop_zero, h0, Nat.zero_add] using hd
  rw [xPrimeE, hw, Lvm6.QC.PQ2.novelE]
  have h := (novelEGo_spec ((List.range 5).map fun k ↦ Pk k ζ) [1] 0 rfl).2 c (by simpa using hc)
  rw [h, CNPD.Xp]
  simp only [List.length_map, List.length_range, pow_zero, Nat.mod_one, List.getD_cons_zero, one_mul,
    Nat.zero_add]
  refine prod_congr rfl fun k hk ↦ ?_
  split_ifs
  · rw [List.getD_eq_getElem _ _ (by simp; exact mem_range.1 hk), List.getElem_map, List.getElem_range]
  · rfl

/-! ## 5. `wModNE` = `WpolE` via 5-layer additive NTT + degree-`< 32` Lagrange uniqueness -/

/-- `nttFwdE` length preservation. -/
theorem nttFwdE_length : ∀ (d layer blk : ℕ) (l : List E2), l.length = 2 ^ d →
    (nttFwdE d layer blk l).length = 2 ^ d
  | 0, _, _, l, hl => hl
  | d + 1, layer, blk, l, hl => by
    rw [nttFwdE, List.length_append, pow_succ, mul_two]
    have hlo : (l.take (2 ^ d)).length = 2 ^ d := by rw [List.length_take, hl, pow_succ]; omega
    have hhi : (l.drop (2 ^ d)).length = 2 ^ d := by rw [List.length_drop, hl, pow_succ]; omega
    have hlo' : (List.zipWith (fun a b => a + algebraMap K E2 (FK.toBF64 (ntt5TwFK layer blk)) * b)
        (l.take (2 ^ d)) (l.drop (2 ^ d))).length = 2 ^ d := by
      rw [List.length_zipWith, hlo, hhi, min_self]
    have hhi' : (List.zipWith (fun u b => u + b)
        (List.zipWith (fun a b => a + algebraMap K E2 (FK.toBF64 (ntt5TwFK layer blk)) * b)
          (l.take (2 ^ d)) (l.drop (2 ^ d))) (l.drop (2 ^ d))).length = 2 ^ d := by
      rw [List.length_zipWith, hlo', hhi, min_self]
    rw [nttFwdE_length d _ _ _ hlo', nttFwdE_length d _ _ _ hhi']

/-- `nttInvE` length preservation. -/
theorem nttInvE_length : ∀ (d layer blk : ℕ) (l : List E2), l.length = 2 ^ d →
    (nttInvE d layer blk l).length = 2 ^ d
  | 0, _, _, l, hl => hl
  | d + 1, layer, blk, l, hl => by
    rw [nttInvE, List.length_append, pow_succ, mul_two]
    have hlo : (nttInvE d (layer + 1) (2 * blk) (l.take (2 ^ d))).length = 2 ^ d :=
      nttInvE_length d _ _ _ (by rw [List.length_take, hl, pow_succ]; omega)
    have hhi : (nttInvE d (layer + 1) (2 * blk + 1) (l.drop (2 ^ d))).length = 2 ^ d :=
      nttInvE_length d _ _ _ (by rw [List.length_drop, hl, pow_succ]; omega)
    have hhi' : (List.zipWith (fun a b => a + b)
        (nttInvE d (layer + 1) (2 * blk) (l.take (2 ^ d)))
        (nttInvE d (layer + 1) (2 * blk + 1) (l.drop (2 ^ d)))).length = 2 ^ d := by
      rw [List.length_zipWith, hlo, hhi, min_self]
    have hlo' : (List.zipWith (fun a b => a + algebraMap K E2 (FK.toBF64 (ntt5TwFK layer blk)) * b)
        (nttInvE d (layer + 1) (2 * blk) (l.take (2 ^ d)))
        (List.zipWith (fun a b => a + b)
          (nttInvE d (layer + 1) (2 * blk) (l.take (2 ^ d)))
          (nttInvE d (layer + 1) (2 * blk + 1) (l.drop (2 ^ d))))).length = 2 ^ d := by
      rw [List.length_zipWith, hlo, hhi', min_self]
    rw [hlo', hhi']

/-- `nttFwdE` is a left inverse of `nttInvE` in char 2. -/
theorem nttFwdE_nttInvE : ∀ (d layer blk : ℕ) (l : List E2), l.length = 2 ^ d →
    nttFwdE d layer blk (nttInvE d layer blk l) = l
  | 0, _, _, l, _ => rfl
  | d + 1, layer, blk, l, hl => by
    set half := 2 ^ d
    set t := algebraMap K E2 (FK.toBF64 (ntt5TwFK layer blk))
    set lo1 := nttInvE d (layer + 1) (2 * blk) (l.take half)
    set hi1 := nttInvE d (layer + 1) (2 * blk + 1) (l.drop half)
    have hlo1 : lo1.length = half := nttInvE_length d _ _ _ (by rw [List.length_take, hl, pow_succ]; omega)
    have hhi1 : hi1.length = half := nttInvE_length d _ _ _ (by rw [List.length_drop, hl, pow_succ]; omega)
    set hi' := List.zipWith (fun a b => a + b) lo1 hi1
    set lo' := List.zipWith (fun a b => a + t * b) lo1 hi'
    have hhi' : hi'.length = half := by rw [List.length_zipWith, hlo1, hhi1, min_self]
    have hlo' : lo'.length = half := by rw [List.length_zipWith, hlo1, hhi', min_self]
    rw [nttInvE, nttFwdE]
    change nttFwdE d (layer + 1) (2 * blk)
        (List.zipWith (fun a b => a + t * b) ((lo' ++ hi').take half) ((lo' ++ hi').drop half)) ++
      nttFwdE d (layer + 1) (2 * blk + 1)
        (List.zipWith (fun u b => u + b)
          (List.zipWith (fun a b => a + t * b) ((lo' ++ hi').take half) ((lo' ++ hi').drop half))
          ((lo' ++ hi').drop half)) = l
    rw [List.take_left' hlo', List.drop_left' hlo']
    have hrec1 : List.zipWith (fun a b => a + t * b) lo' hi' = lo1 := by
      refine List.ext_getElem (by rw [List.length_zipWith, hlo', hhi', min_self, hlo1]) fun i hi1' hi2' ↦ ?_
      simp only [lo', List.getElem_zipWith]
      rw [add_assoc, add_self_E2, add_zero]
    have hrec2 : List.zipWith (fun u b => u + b) lo1 hi' = hi1 := by
      refine List.ext_getElem (by rw [List.length_zipWith, hlo1, hhi', min_self, hhi1]) fun i hi1' hi2' ↦ ?_
      simp only [hi', List.getElem_zipWith]
      rw [← add_assoc, add_self_E2, zero_add]
    rw [hrec1, hrec2,
      nttFwdE_nttInvE d (layer + 1) (2 * blk) (l.take half) (by rw [List.length_take, hl, pow_succ]; omega),
      nttFwdE_nttInvE d (layer + 1) (2 * blk + 1) (l.drop half) (by rw [List.length_drop, hl, pow_succ]; omega),
      List.take_append_drop]

private theorem ntt5TwFK_eq {layer blk : ℕ} (hl : layer < 5) :
    algebraMap K E2 (FK.toBF64 (ntt5TwFK layer blk)) =
      whE (4 - layer) (uK (blk * 2 ^ (5 - layer) % 32)) := by
  unfold ntt5TwFK
  set i := 4 - layer
  have hi5 : i < 5 := by omega
  have hmap := whatKFKGo_eq_whatK (i + 1) domRootsFK domRootsInvFK
    (pointB32FK 5 (blk * 2 ^ (5 - layer))) (by rw [domRootsFK_len]; omega) rfl domRoots_inv_ok
  have hlen : (whatKFKGo domRootsFK domRootsInvFK (pointB32FK 5 (blk * 2 ^ (5 - layer))) (i + 1)).length = i + 1 := by
    have := congrArg List.length hmap
    rw [List.length_map, whatK_eq_normVanishingAt (by omega), List.length_map, List.length_range] at this
    exact this
  have hget : FK.toBF64 ((whatKFKGo domRootsFK domRootsInvFK (pointB32FK 5 (blk * 2 ^ (5 - layer))) (i + 1)).getD i 0) =
      (whatK (domRootsFK.map FK.toBF64) (FK.toBF64 (pointB32FK 5 (blk * 2 ^ (5 - layer)))) (i + 1)).getD i 0 := by
    rw [← hmap, List.getD_eq_getElem _ (0 : K) (by rw [List.length_map, hlen]; omega), List.getElem_map,
      ← List.getD_eq_getElem _ (0 : FK) (by rw [hlen]; omega)]
  have hpt : FK.toBF64 (pointB32FK 5 (blk * 2 ^ (5 - layer))) =
      Lvm6.Subfield32.point (blk * 2 ^ (5 - layer) % 32) := by
    rw [point_eq_pointB32_5 (Nat.mod_lt _ (by norm_num))]
    congr 1
    unfold pointB32FK
    have hmod : ∀ z ∈ List.range 5, (blk * 2 ^ (5 - layer)).testBit z = (blk * 2 ^ (5 - layer) % 32).testBit z := by
      intro z hz
      have hz5 : z < 5 := List.mem_range.mp hz
      rw [show (32 : ℕ) = 2 ^ 5 from rfl, Nat.testBit_mod_two_pow]
      simp [hz5]
    congr 1
    exact List.map_congr_left fun z hz => by rw [hmod z hz]
  rw [hget, hpt, whatK_getD_eq_whE (by omega) (by omega), uK]

private theorem whE_uK_xor {i a b : ℕ} :
    whE i (uK (a ^^^ b)) = whE i (uK a) + whE i (uK b) := by
  rw [uK, uK, uK, Lvm6.Subfield32.point_xor, map_add, whE_eq_normVanishingAt, whE_eq_normVanishingAt,
    ← map_add, whE_eq_normVanishingAt, normVanishingAt_add, map_add]

private theorem whE_uK_lt {i r : ℕ} (hr : r < 2 ^ i) : whE i (uK r) = 0 := by
  rw [uK, whE_eq_normVanishingAt, normVanishingAt,
    (vanishingAt_eq_zero_iff i (Lvm6.Subfield32.point r)).mpr
      (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩),
    zero_mul, map_zero]

private theorem whE_uK_two_pow {i : ℕ} (hi : i < 64) : whE i (uK (2 ^ i)) = 1 := by
  rw [uK, whE_eq_normVanishingAt, ← basisVec, normVanishingAt_basisVec hi, map_one]

private theorem add_two_pow_mul_eq_xor {d a b : ℕ} (hb : b < 2 ^ d) : a * 2 ^ d + b = (a * 2 ^ d) ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_xor, Nat.testBit_two_pow_mul]
  by_cases hi : d ≤ i
  · simp [hi, Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))]
  · simp [hi]

/-- Direct algebraic induction: `nttFwdE d (5 - d) blk cs` evaluates `Σ_{j < 2^d} cs[j] * novE d j`
on the coset `uK (blk * 2^d + r)` for all `r < 2^d` (assuming `(blk + 1) * 2^d ≤ 32`). -/
private theorem nttFwdE_eval_gen : ∀ (d blk : ℕ) (cs : List E2),
    d ≤ 5 → (blk + 1) * 2 ^ d ≤ 32 → cs.length = 2 ^ d →
    ∀ r < 2 ^ d,
      (nttFwdE d (5 - d) blk cs).getD r 0 =
        ∑ j ∈ range (2 ^ d), cs.getD j 0 * novE d j (uK (blk * 2 ^ d + r))
  | 0, blk, cs, _, _, hlen, r, hr => by
    obtain rfl : r = 0 := by simpa using hr
    simp [nttFwdE, novE]
  | d + 1, blk, cs, hd, hblk, hlen, r, hr => by
    set half := 2 ^ d
    set layer := 5 - (d + 1)
    have hlayer : layer < 5 := by omega
    have h4l : 4 - layer = d := by omega
    have h5l : 5 - layer = d + 1 := by omega
    have hl1 : layer + 1 = 5 - d := by omega
    have hmod : blk * 2 ^ (5 - layer) % 32 = blk * 2 ^ (d + 1) := by
      rw [h5l, Nat.mod_eq_of_lt]
      have : blk * 2 ^ (d + 1) < (blk + 1) * 2 ^ (d + 1) := by
        rw [add_mul, one_mul]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
      omega
    set t := algebraMap K E2 (FK.toBF64 (ntt5TwFK layer blk))
    have ht : t = whE d (uK (blk * 2 ^ (d + 1))) := by
      rw [show t = algebraMap K E2 (FK.toBF64 (ntt5TwFK layer blk)) from rfl,
        ntt5TwFK_eq hlayer, h4l, hmod]
    set lo := cs.take half
    set hi := cs.drop half
    have hlo_len : lo.length = half := by rw [List.length_take, hlen, pow_succ]; omega
    have hhi_len : hi.length = half := by rw [List.length_drop, hlen, pow_succ]; omega
    set lo' := List.zipWith (fun a b => a + t * b) lo hi
    set hi' := List.zipWith (fun u b => u + b) lo' hi
    have hlo'_len : lo'.length = half := by rw [List.length_zipWith, hlo_len, hhi_len, min_self]
    have hhi'_len : hi'.length = half := by rw [List.length_zipWith, hlo'_len, hhi_len, min_self]
    have hntt_lo : (nttFwdE d (layer + 1) (2 * blk) lo').length = half :=
      nttFwdE_length d _ _ _ hlo'_len
    have hrhs : ∀ y : E2,
        (∑ j ∈ range (2 ^ (d + 1)), cs.getD j 0 * novE (d + 1) j y) =
        ∑ j ∈ range half, (lo.getD j 0 + whE d y * hi.getD j 0) * novE d j y := fun y ↦ by
      rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjh : j < half := mem_range.1 hj
      have hlo_j : lo.getD j 0 = cs.getD j 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [hlo_len]; exact hjh), List.getElem_take,
          ← List.getD_eq_getElem cs 0 (by rw [hlen, pow_succ]; omega)]
      have hhi_j : hi.getD j 0 = cs.getD (half + j) 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [hhi_len]; exact hjh), List.getElem_drop,
          ← List.getD_eq_getElem cs 0 (by rw [hlen, pow_succ]; omega)]
      have hnov0 : novE (d + 1) j y = novE d j y := by
        rw [novE, prod_range_succ, Nat.testBit_lt_two_pow hjh]; simp [novE]
      have hnov1 : novE (d + 1) (half + j) y = whE d y * novE d j y := by
        rw [novE, prod_range_succ, mul_comm]
        have htb_d : (half + j).testBit d = true := by
          have hdiv1 : (half + j) / 2 ^ d = 1 := by
            rw [show half = 2 ^ d from rfl, add_comm, Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hjh, zero_add]
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1]; rfl
        rw [if_pos htb_d]
        congr 1
        refine prod_congr rfl fun i hi ↦ ?_
        have hid : i < d := mem_range.1 hi
        have hdiv : half = 2 ^ i * 2 ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hid)]
        have h2 : 2 ∣ 2 ^ (d - i) := dvd_pow_self 2 (by omega)
        have htb : (half + j).testBit i = j.testBit i := by
          rw [add_comm, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            hdiv, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
          obtain ⟨m, hm⟩ := h2
          rw [hm, one_and_mod, one_and_mod, Nat.add_mul_mod_self_left]
        rw [htb]
      rw [hlo_j, hhi_j, hnov0, hnov1]
      ring
    rw [nttFwdE]
    change (nttFwdE d (layer + 1) (2 * blk) lo' ++ nttFwdE d (layer + 1) (2 * blk + 1) hi').getD r 0 = _
    rw [hrhs]
    by_cases hlt : r < half
    · rw [List.getD_append _ _ _ _ (by rw [hntt_lo]; exact hlt), hl1,
        nttFwdE_eval_gen d (2 * blk) lo' (by omega) (by { have hle : (2 * blk + 1) * 2 ^ d ≤ (blk + 1) * 2 ^ (d + 1) := by { rw [pow_succ]; nlinarith [Nat.two_pow_pos d] }; omega }) hlo'_len r hlt]
      have hidx : 2 * blk * 2 ^ d + r = blk * 2 ^ (d + 1) + r := by rw [pow_succ]; ring
      have hwh : whE d (uK (blk * 2 ^ (d + 1) + r)) = t := by
        have hxr : blk * 2 ^ (d + 1) + r = (blk * 2 ^ (d + 1)) ^^^ r := by
          have : blk * 2 ^ (d + 1) = (2 * blk) * 2 ^ d := by rw [pow_succ]; ring
          rw [this]; exact add_two_pow_mul_eq_xor hlt
        rw [hxr, whE_uK_xor, whE_uK_lt hlt, add_zero, ht]
      rw [hidx, hwh]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjh : j < half := mem_range.1 hj
      rw [List.getD_eq_getElem _ _ (by rw [hlo'_len]; exact hjh), List.getElem_zipWith,
        ← List.getD_eq_getElem lo 0 (by rw [hlo_len]; exact hjh),
        ← List.getD_eq_getElem hi 0 (by rw [hhi_len]; exact hjh)]
    · have hge : half ≤ r := Nat.le_of_not_lt hlt
      set r' := r - half
      have hr' : r' < half := by rw [pow_succ] at hr; omega
      rw [List.getD_append_right _ _ _ _ (by rw [hntt_lo]; exact hge), hntt_lo, hl1,
        nttFwdE_eval_gen d (2 * blk + 1) hi' (by omega) (by { have heq : (2 * blk + 1 + 1) * 2 ^ d = (blk + 1) * 2 ^ (d + 1) := by { rw [pow_succ]; ring }; omega }) hhi'_len r' hr']
      have hidx : (2 * blk + 1) * 2 ^ d + r' = blk * 2 ^ (d + 1) + r := by
        have h2 : (2 * blk + 1) * 2 ^ d = blk * 2 ^ (d + 1) + half := by rw [pow_succ]; ring
        omega
      have hwh : whE d (uK (blk * 2 ^ (d + 1) + r)) = t + 1 := by
        have h1 : blk * 2 ^ (d + 1) + r = (2 * blk + 1) * 2 ^ d + r' := hidx.symm
        have h2 : (2 * blk + 1) * 2 ^ d + r' = ((2 * blk + 1) * 2 ^ d) ^^^ r' :=
          add_two_pow_mul_eq_xor hr'
        have h3 : (2 * blk + 1) * 2 ^ d = (blk * 2 ^ (d + 1)) ^^^ (2 ^ d) := by
          have : (2 * blk + 1) * 2 ^ d = blk * 2 ^ (d + 1) + 2 ^ d := by rw [pow_succ]; ring
          rw [this]; exact add_two_pow_mul_eq_xor (by rw [pow_succ]; have := Nat.two_pow_pos d; omega)
        rw [h1, h2, h3, whE_uK_xor, whE_uK_xor, whE_uK_lt hr', add_zero, whE_uK_two_pow (by omega), ht]
      rw [hidx, hwh]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjh : j < half := mem_range.1 hj
      rw [List.getD_eq_getElem _ _ (by rw [hhi'_len]; exact hjh), List.getElem_zipWith,
        List.getElem_zipWith,
        ← List.getD_eq_getElem lo 0 (by rw [hlo_len]; exact hjh),
        ← List.getD_eq_getElem hi 0 (by rw [hhi_len]; exact hjh)]
      ring

/-- Every entry `p < 32` of `nttFwdE 5 0 0 cs` evaluates `Σ_{j<32} cs_j · novel9 j` at `uK p`. -/
theorem nttFwdE_eval (cs : List E2) (hlen : cs.length = 32) {p : ℕ} (hp : p < 32) :
    (nttFwdE 5 0 0 cs).getD p 0 =
      ∑ j ∈ range 32, cs.getD j 0 * ((novel9 j).map (algebraMap B32 E2)).eval (uK p) := by
  have h := nttFwdE_eval_gen 5 0 cs le_rfl (by decide) hlen p hp
  have h5 : (5 : ℕ) - 5 = 0 := rfl
  have h32 : (2 : ℕ) ^ 5 = 32 := rfl
  rw [h5, h32, Nat.zero_mul, Nat.zero_add] at h
  rw [h]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj32 : j < 32 := mem_range.1 hj
  rw [novel9_eval, novE, novE]
  refine congrArg (cs.getD j 0 * ·) ?_
  refine prod_subset (Finset.range_mono (by omega)) fun i _ hnot ↦ ?_
  have hi5 : 5 ≤ i := by rw [mem_range] at hnot; omega
  have htb : j.testBit i = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (show j < 2 ^ 5 from hj32) (Nat.pow_le_pow_right (by decide) hi5))
  rw [htb]; rfl

/-- Padding a 16-element list with 16 zeros gives `nttFwdE 4 1 0 a ++ nttFwdE 4 1 1 a`. -/
private theorem nttFwdE_pad16 (a : List E2) (ha : a.length = 16) :
    nttFwdE 4 1 0 a ++ nttFwdE 4 1 1 a = nttFwdE 5 0 0 (a ++ List.replicate 16 0) := by
  conv_rhs => rw [nttFwdE]
  have htake : (a ++ List.replicate 16 0).take 16 = a := List.take_left' ha
  have hdrop : (a ++ List.replicate 16 0).drop 16 = List.replicate 16 0 := List.drop_left' ha
  have hlo : List.zipWith (fun x y => x + algebraMap K E2 (FK.toBF64 (ntt5TwFK 0 0)) * y)
      a (List.replicate 16 0) = a := by
    refine List.ext_getElem (by simp [ha]) fun i hi1 hi2 ↦ by
      rw [List.getElem_zipWith, List.getElem_replicate, mul_zero, add_zero]
  have hhi : List.zipWith (fun u b => u + b) a (List.replicate 16 0) = a := by
    refine List.ext_getElem (by simp [ha]) fun i hi1 hi2 ↦ by
      rw [List.getElem_zipWith, List.getElem_replicate, add_zero]
  rw [show (2 ^ 4 : ℕ) = 16 from rfl, htake, hdrop, hlo, hhi]

private theorem novel9_eq_novelB {u : ℕ} (hu : u < 16) : novel9 u = novelB u := by
  rw [novel9, novelB]
  symm
  refine prod_subset (Finset.range_mono (by omega)) fun i _ hnot ↦ ?_
  have hi4 : 4 ≤ i := by rw [mem_range] at hnot; omega
  have htb : u.testBit i = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (show u < 2 ^ 4 from hu) (Nat.pow_le_pow_right (by decide) hi4))
  rw [htb]; rfl

private theorem novel9_16_add {u : ℕ} (hu : u < 16) : novel9 (16 + u) = WhB 4 * novelB u := by
  rw [novel9, novelB]
  have h5 : (∏ i ∈ range 9, if (16 + u).testBit i then WhB i else 1) =
      ∏ i ∈ range 5, if (16 + u).testBit i then WhB i else 1 := by
    symm
    refine prod_subset (Finset.range_mono (by omega)) fun i _ hnot ↦ ?_
    have hi5 : 5 ≤ i := by rw [mem_range] at hnot; omega
    have htb : (16 + u).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 16 + u < 2 ^ 5) (Nat.pow_le_pow_right (by decide) hi5))
    rw [htb]; rfl
  rw [h5, prod_range_succ, mul_comm]
  have htb4 : (16 + u).testBit 4 = true := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show (16 + u) / 2 ^ 4 = 1 by omega]; rfl
  rw [if_pos htb4]
  refine congrArg (WhB 4 * ·) ?_
  refine prod_congr rfl fun i hi ↦ ?_
  have hi4 : i < 4 := mem_range.1 hi
  have hdiv : (16 : ℕ) = 2 ^ i * 2 ^ (4 - i) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hi4)]; rfl
  have h2 : 2 ∣ 2 ^ (4 - i) := dvd_pow_self 2 (by omega)
  have htb : (16 + u).testBit i = u.testBit i := by
    rw [add_comm, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      hdiv, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
    obtain ⟨m, hm⟩ := h2
    rw [hm, one_and_mod, one_and_mod, Nat.add_mul_mod_self_left]
  rw [htb]

/-- **Main NTT equivalence**: `wModNE` computes the exact `novelB` coefficients of `WpolE bo γ`. -/
theorem wModNE_eval_eq_WpolE (bo : OutD) (γ : Fin (95 + 1) → E2) (V : List E2)
    (hVlen : V.length = 16) (hV : ∀ j < 16, V.getD j 0 = bo.V.getD j 0) (x : K) :
    (List.zipWith (fun e k => e * algebraMap K E2 k)
      (wModNE (List.ofFn fun j : Fin 16 => γ ⟨80 + j.val, by omega⟩) V bo.ζ)
      ((novelK (whatK (domRootsFK.map FK.toBF64) x 9)).take 16)).sum =
    (WpolE bo γ).eval (algebraMap K E2 x) := by
  set g0 := List.ofFn fun j : Fin 16 => γ ⟨80 + j.val, by omega⟩
  have hg0 : g0.length = 16 := by simp [g0]
  set g32 := nttFwdE 4 1 0 g0 ++ nttFwdE 4 1 1 g0
  set v32 := nttFwdE 4 1 0 V ++ nttFwdE 4 1 1 V
  set prod := List.zipWith (· * ·) g32 v32
  set dd := nttInvE 5 0 0 prod
  have hg32_eq : g32 = nttFwdE 5 0 0 (g0 ++ List.replicate 16 0) := nttFwdE_pad16 g0 hg0
  have hv32_eq : v32 = nttFwdE 5 0 0 (V ++ List.replicate 16 0) := nttFwdE_pad16 V hVlen
  have hg32_len : g32.length = 32 := by
    rw [hg32_eq]; exact nttFwdE_length 5 0 0 _ (by simp [hg0])
  have hv32_len : v32.length = 32 := by
    rw [hv32_eq]; exact nttFwdE_length 5 0 0 _ (by simp [hVlen])
  have hprod_len : prod.length = 32 := by rw [List.length_zipWith, hg32_len, hv32_len, min_self]
  have hdd_len : dd.length = 32 := nttInvE_length 5 0 0 prod hprod_len
  -- Define Q = Σ_{c<32} dd[c] * novel9 c, prove Q = gam0 γ * VpolE bo via 32 distinct points uK p
  set Q : E2[X] := ∑ c ∈ range 32, C (dd.getD c 0) * (novel9 c).map (algebraMap B32 E2)
  have hQdeg : Q.natDegree < 32 := by
    have hle : Q.natDegree ≤ 31 := natDegree_sum_le_of_forall_le _ _ fun c hc ↦
      (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ((natDegree_novel9_le (by simp at hc; omega)).trans (by simp at hc; omega)))
    omega
  have hPdeg : (gam0 γ * VpolE bo).natDegree < 32 := natDegree_P γ bo
  have hQ_eq : Q = gam0 γ * VpolE bo := by
    by_contra hne
    have hsub_ne : Q - gam0 γ * VpolE bo ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (Q - gam0 γ * VpolE bo).natDegree < 32 := by
      exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hQdeg hPdeg)
    have hroots : (Finset.image uK (range 32)).val ⊆ (Q - gam0 γ * VpolE bo).roots := by
      intro y hy
      rw [Finset.mem_val, Finset.mem_image] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      have hp32 : p < 32 := mem_range.1 hp
      rw [mem_roots hsub_ne, IsRoot.def, eval_sub, sub_eq_zero]
      have hQev : Q.eval (uK p) = (nttFwdE 5 0 0 dd).getD p 0 := by
        rw [nttFwdE_eval dd hdd_len hp32, eval_finsetSum]
        refine sum_congr rfl fun c _ ↦ by rw [eval_mul, eval_C]
      have hfwd : nttFwdE 5 0 0 dd = prod := nttFwdE_nttInvE 5 0 0 prod hprod_len
      have hgEv : g32.getD p 0 = (gam0 γ).eval (uK p) := by
        rw [hg32_eq, nttFwdE_eval _ (by simp [hg0]) hp32, gam0, eval_finsetSum]
        have hsplit : (∑ j ∈ range 32, (g0 ++ List.replicate 16 0).getD j 0 *
            ((novel9 j).map (algebraMap B32 E2)).eval (uK p)) =
            ∑ j ∈ range 16, g0.getD j 0 * ((novelB j).map (algebraMap B32 E2)).eval (uK p) := by
          rw [show (32 : ℕ) = 16 + 16 from rfl, sum_range_add]
          have hhi0 : (∑ x ∈ range 16, (g0 ++ List.replicate 16 0).getD (16 + x) 0 *
              ((novel9 (16 + x)).map (algebraMap B32 E2)).eval (uK p)) = 0 := by
            refine sum_eq_zero fun x hx ↦ ?_
            rw [List.getD_append_right _ _ _ _ (by rw [hg0]; omega), hg0, Nat.add_sub_cancel_left,
              List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact mem_range.1 hx),
              List.getElem_replicate, zero_mul]
          rw [hhi0, add_zero]
          refine sum_congr rfl fun j hj ↦ ?_
          rw [List.getD_append _ _ _ _ (by rw [hg0]; exact mem_range.1 hj), novel9_eq_novelB (mem_range.1 hj)]
        rw [hsplit, Finset.sum_fin_eq_sum_range]
        refine sum_congr rfl fun j hj ↦ ?_
        have hj16 : j < 16 := mem_range.1 hj
        rw [dif_pos hj16, eval_mul, eval_C]
        refine congrArg (· * ((novelB j).map (algebraMap B32 E2)).eval (uK p)) ?_
        rw [List.getD_eq_getElem _ _ (by rw [hg0]; exact hj16)]
        simp only [g0, List.getElem_ofFn]
      have hvEv : v32.getD p 0 = (VpolE bo).eval (uK p) := by
        rw [hv32_eq, nttFwdE_eval _ (by simp [hVlen]) hp32, VpolE, eval_finsetSum]
        have hsplit : (∑ j ∈ range 32, (V ++ List.replicate 16 0).getD j 0 *
            ((novel9 j).map (algebraMap B32 E2)).eval (uK p)) =
            ∑ j ∈ range 16, V.getD j 0 * ((novelB j).map (algebraMap B32 E2)).eval (uK p) := by
          rw [show (32 : ℕ) = 16 + 16 from rfl, sum_range_add]
          have hhi0 : (∑ x ∈ range 16, (V ++ List.replicate 16 0).getD (16 + x) 0 *
              ((novel9 (16 + x)).map (algebraMap B32 E2)).eval (uK p)) = 0 := by
            refine sum_eq_zero fun x hx ↦ ?_
            rw [List.getD_append_right _ _ _ _ (by rw [hVlen]; omega), hVlen, Nat.add_sub_cancel_left,
              List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact mem_range.1 hx),
              List.getElem_replicate, zero_mul]
          rw [hhi0, add_zero]
          refine sum_congr rfl fun j hj ↦ ?_
          rw [List.getD_append _ _ _ _ (by rw [hVlen]; exact mem_range.1 hj), novel9_eq_novelB (mem_range.1 hj)]
        rw [hsplit, Fin.sum_univ_eq_sum_range (fun j => (C (bo.V.getD j 0) * (novelB j).map (algebraMap B32 E2)).eval (uK p)) 16]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [eval_mul, eval_C, hV j (mem_range.1 hj)]
      rw [hQev, hfwd, eval_mul, ← hgEv, ← hvEv]
      rw [List.getD_eq_getElem _ _ (by rw [hprod_len]; exact hp32), List.getElem_zipWith,
        ← List.getD_eq_getElem g32 0 (by rw [hg32_len]; exact hp32),
        ← List.getD_eq_getElem v32 0 (by rw [hv32_len]; exact hp32)]
    have hinj : Set.InjOn uK (range 32) := fun a ha b hb hab ↦
      Lvm6.Subfield32.point_injOn_N (by omega : 5 ≤ 64)
        (mem_range.1 ha) (mem_range.1 hb) ((algebraMap K E2).injective hab)
    have hcard : 32 ≤ (Q - gam0 γ * VpolE bo).roots.card := by
      have h1 : (Finset.image uK (range 32)).card = 32 := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      -- use nodup of Finset.val
      have h3 : (Finset.image uK (range 32)).val ≤ (Q - gam0 γ * VpolE bo).roots :=
        (Multiset.le_iff_subset (Finset.nodup _)).mpr hroots
      have h4 := Multiset.card_le_card h3
      rw [Finset.card_def] at h1
      omega
    have hle := card_roots' (Q - gam0 γ * VpolE bo)
    omega
  -- Reduce Q mod Nz (zeta' bo) = C cE * (WhB 4 + C bo.ζ)
  set Wres : E2[X] := ∑ u ∈ range 16, C (dd.getD u 0 + bo.ζ * dd.getD (16 + u) 0) *
      (novelB u).map (algebraMap B32 E2)
  have hWdeg : Wres.degree < (Nz (zeta' bo)).degree := by
    rw [degree_eq_natDegree (Nz_monic _).ne_zero, natDegree_Nz]
    have hle : Wres.natDegree ≤ 15 := natDegree_sum_le_of_forall_le _ _ fun u hu ↦
      (natDegree_C_mul_le _ _).trans ((natDegree_novelB_map (mem_range.1 hu)).le.trans (by simp at hu; omega))
    exact (degree_le_of_natDegree_le hle).trans_lt (by exact_mod_cast (by norm_num : 15 < 16))
  have hdvd : Nz (zeta' bo) ∣ Q - Wres := by
    have hQsplit : Q = (∑ u ∈ range 16, C (dd.getD u 0) * (novelB u).map (algebraMap B32 E2)) +
        (WhB 4).map (algebraMap B32 E2) *
          (∑ u ∈ range 16, C (dd.getD (16 + u) 0) * (novelB u).map (algebraMap B32 E2)) := by
      dsimp only [Q]
      rw [show (32 : ℕ) = 16 + 16 from rfl, sum_range_add, mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine sum_congr rfl fun u hu ↦ by rw [novel9_eq_novelB (mem_range.1 hu)]
      · refine sum_congr rfl fun u hu ↦ by
          rw [novel9_16_add (mem_range.1 hu), Polynomial.map_mul]; ring
    have hsub : Q - Wres = ((WhB 4).map (algebraMap B32 E2) + C bo.ζ) *
        (∑ u ∈ range 16, C (dd.getD (16 + u) 0) * (novelB u).map (algebraMap B32 E2)) := by
      have hWsplit : Wres = (∑ u ∈ range 16, C (dd.getD u 0) * (novelB u).map (algebraMap B32 E2)) +
          C bo.ζ * (∑ u ∈ range 16, C (dd.getD (16 + u) 0) * (novelB u).map (algebraMap B32 E2)) := by
        dsimp only [Wres]
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun u _ ↦ by rw [map_add, map_mul]; ring
      rw [hQsplit, hWsplit, add_mul]
      have h2 : (2 : E2[X]) = 0 := by rw [← C_ofNat, show (2 : E2) = 0 from CharTwo.two_eq_zero, map_zero]
      linear_combination -(C bo.ζ * ∑ u ∈ range 16, C (dd.getD (16 + u) 0) * (novelB u).map (algebraMap B32 E2)) * h2
    have hNz : (WhB 4).map (algebraMap B32 E2) + C bo.ζ = C cE⁻¹ * Nz (zeta' bo) := by
      rw [Nz, zeta', WhB, W4B, Polynomial.map_mul, map_C, map_inv₀]
      have hc : algebraMap B32 E2 (cB 4) = cE := rfl
      rw [hc, CharTwo.sub_eq_add, mul_add, map_mul, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ cE_ne_zero, map_one, one_mul]
    rw [hsub, hNz]
    exact ⟨C cE⁻¹ * ∑ u ∈ range 16, C (dd.getD (16 + u) 0) * (novelB u).map (algebraMap B32 E2), by ring⟩
  have hmod : WpolE bo γ = Wres := by
    rw [WpolE, ← hQ_eq, modByMonic_congr (Nz_monic _) hdvd, (modByMonic_eq_self_iff (Nz_monic _)).2 hWdeg]
  rw [hmod, eval_finsetSum]
  have hwEq : wModNE g0 V bo.ζ = List.zipWith (fun lo hi => lo + bo.ζ * hi) (dd.take 16) (dd.drop 16) := rfl
  have hwLen : (wModNE g0 V bo.ζ).length = 16 := by
    rw [hwEq, List.length_zipWith, List.length_take, List.length_drop, hdd_len]; omega
  have hnovLen : ((novelK (whatK (domRootsFK.map FK.toBF64) x 9)).take 16).length = 16 := by
    rw [List.length_take, novelK_length, whatK_eq_normVanishingAt le_rfl, List.length_map, List.length_range]
    omega
  rw [list_sum_getD, List.length_zipWith, hwLen, hnovLen, min_self]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu16 : u < 16 := mem_range.1 hu
  rw [List.getD_eq_getElem _ 0 (by rw [List.length_zipWith, hwLen, hnovLen, min_self]; exact hu16),
    List.getElem_zipWith, eval_mul, eval_C, novelB_eval, ← novelK_eq_novE4 hu16 x]
  refine congrArg₂ (· * ·) ?_ ?_
  · simp only [hwEq, List.getElem_zipWith, List.getElem_take, List.getElem_drop]
    rw [← List.getD_eq_getElem dd 0 (by rw [hdd_len]; omega),
      ← List.getD_eq_getElem dd 0 (by rw [hdd_len]; omega)]
  · rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by
      rw [novelK_length, whatK_eq_normVanishingAt le_rfl, List.length_map, List.length_range]; omega)]

/-! ## 6. Full L2 query equivalence: `gEAtE` = `GE`, `RespD`, and `termCheck_iff_gEAtE` -/

private theorem laneN_eq_bitsToNat (u : Fin 4 → Bool) : laneN u = Lvm6.Subfield32.Whir.bitsToNat u := by
  unfold laneN Lvm6.Subfield32.Whir.bitsToNat
  refine sum_congr rfl fun i _ ↦ by cases u i <;> simp

private theorem polyEvalF_eq_SE (G : (Fin (0 + 4) → Bool) → E2) (α : E2) :
    polyEvalF ((List.range 16).map fun s => G (fun i => s.testBit i)) α = SE G α := by
  have hhorner : ∀ (l : List E2), polyEvalF l α = ∑ i ∈ range l.length, l.getD i 0 * α ^ i := by
    intro l
    induction l with
    | nil => simp [polyEvalF]
    | cons a l ih =>
      rw [polyEvalF, List.foldr_cons, ← polyEvalF, ih, List.length_cons, sum_range_succ',
        List.getD_cons_zero, pow_zero, mul_one, Finset.sum_mul]
      refine congrArg (· + a) ?_
      refine sum_congr rfl fun i _ ↦ ?_
      rw [List.getD_cons_succ, pow_succ]; ring
  rw [hhorner, List.length_map, List.length_range, SE]
  have hbij : ∑ u : Fin 4 → Bool, α ^ laneN u * G u =
      ∑ s ∈ range 16, G (fun i => s.testBit i) * α ^ s := by
    refine Finset.sum_bij (fun (u : Fin 4 → Bool) _ => laneN u) ?_ ?_ ?_ ?_
    · intro u _
      rw [mem_range, laneN_eq_bitsToNat]; exact Lvm6.Subfield32.Whir.bitsToNat_lt u
    · intro u1 _ u2 _ h
      rw [laneN_eq_bitsToNat, laneN_eq_bitsToNat] at h
      funext i
      rw [← testBit_bitsToNat u1 i, h, testBit_bitsToNat u2 i]
    · intro s hs
      refine ⟨fun i => s.testBit i, mem_univ _, ?_⟩
      rw [laneN_eq_bitsToNat, bitsToNat_testBit (show s < 2 ^ 4 from mem_range.1 hs)]
    · intro u _
      have hfun : (fun i : Fin 4 => (laneN u).testBit i) = u := by
        funext i; rw [laneN_eq_bitsToNat, testBit_bitsToNat]
      rw [hfun, mul_comm]
  rw [hbij]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact mem_range.1 hs), List.getElem_map, List.getElem_range]

private theorem lr_eq_LrE (bo : OutD) (hrs : 4 ≤ bo.rs.length) (G : (Fin (0 + 4) → Bool) → E2) :
    (List.zipWith (· * ·) ((List.range 16).map fun s => G (fun i => s.testBit i))
      (eqKernelF (bo.rs.take 4))).sum = LrE bFmt bo G := by
  rw [LrE_eq_lanes]
  have heqLen : (eqKernelF (bo.rs.take 4)).length = 16 := by
    rw [eqKernelF_length, List.length_take, Nat.min_eq_left hrs]; rfl
  rw [list_sum_getD, List.length_zipWith, List.length_map, List.length_range,
    heqLen, min_self]
  symm
  refine Finset.sum_bij (fun (u : Fin 4 → Bool) _ => laneN u) ?_ ?_ ?_ ?_
  · intro u _
    rw [mem_range, laneN_eq_bitsToNat]; exact Lvm6.Subfield32.Whir.bitsToNat_lt u
  · intro u1 _ u2 _ h
    rw [laneN_eq_bitsToNat, laneN_eq_bitsToNat] at h
    funext i
    rw [← testBit_bitsToNat u1 i, h, testBit_bitsToNat u2 i]
  · intro s hs
    refine ⟨fun i => s.testBit i, mem_univ _, ?_⟩
    rw [laneN_eq_bitsToNat, bitsToNat_testBit (show s < 2 ^ 4 from mem_range.1 hs)]
  · intro u _
    have hlt : laneN u < 16 := by rw [laneN_eq_bitsToNat]; exact Lvm6.Subfield32.Whir.bitsToNat_lt u
    have hfun : (fun i : Fin 4 => (laneN u).testBit i) = u := by
      funext i; rw [laneN_eq_bitsToNat, testBit_bitsToNat]
    rw [List.getD_eq_getElem _ 0 (by rw [List.length_zipWith, List.length_map, List.length_range, heqLen, min_self]; exact hlt),
      List.getElem_zipWith, List.getElem_map, List.getElem_range, hfun,
      ← List.getD_eq_getElem (eqKernelF (bo.rs.take 4)) 0 (by rw [heqLen]; exact hlt),
      eqKernelF_getD_eq_eqAt _ _ (by rw [List.length_take, Nat.min_eq_left hrs]; exact hlt),
      mul_comm]

/-- **`gEAtE` equals `HPQ2BLD.GE bFmt`** at every domain point `x < 2^17`. -/
theorem gEAtE_eq_GE (G : (Fin (0 + 4) → Bool) → E2) (s : Fin (159 + 1) → E2) (v : List E2)
    (bo : OutD) (γ : Fin (95 + 1) → E2) (V : List E2) (x : Fin (2 ^ 17))
    (hsmp : smpOKD s = true) (hrs : 4 ≤ bo.rs.length)
    (hVlen : V.length = 16) (hV : ∀ j < 16, V.getD j 0 = bo.V.getD j 0) :
    let xq := pointB32 17 x
    let wh := whatK (domRootsFK.map FK.toBF64) xq 9
    let nov := novelK wh
    let nov4 := nov.take 16
    let g0 := List.ofFn fun j : Fin 16 => γ ⟨80 + j.val, by omega⟩
    let gammaT := List.ofFn fun j : Fin 80 => γ ⟨j.val, by omega⟩
    let s_xi := List.ofFn fun j : Fin 80 => s ⟨2 * j.val, by omega⟩
    let s_alpha := List.ofFn fun j : Fin 80 => s ⟨2 * j.val + 1, by omega⟩
    let lanes := (List.range 16).map fun u => G (fun i => u.testBit i)
    let g0x := (List.zipWith (fun e k => e * algebraMap K E2 k) g0 nov4).sum
    let wx := (List.zipWith (fun e k => e * algebraMap K E2 k) (wModNE g0 V bo.ζ) nov4).sum
    gEAtE lanes xq (wh.getD 4 0) v s_alpha s_xi gammaT (eqKernelF (bo.rs.take 4)) g0x wx bo.ζ =
      GE bFmt G s v bo γ (algebraMap K E2 (Lvm6.Subfield32.point x)) := by
  dsimp only
  rw [GE, gEAtE, gEAtEN, ← point_eq_pointB32 x.isLt]
  set xK := Lvm6.Subfield32.point x
  set xE := algebraMap K E2 xK
  have hsmp' : ∀ l : Fin 80, (s (ixi l)).im ≠ 0 := by
    unfold smpOKD at hsmp; exact of_decide_eq_true hsmp
  refine congrArg₂ (· + ·) ?_ ?_
  · -- Sample sum: 80 terms
    rw [list_sum_getD, List.length_map, List.length_range, Finset.sum_fin_eq_sum_range]
    refine sum_congr rfl fun t ht ↦ ?_
    have ht80 : t < 80 := mem_range.1 ht
    rw [dif_pos ht80, List.getD_eq_getElem _ 0 (by rw [List.length_map, List.length_range]; exact ht80)]
    simp only [List.getElem_map, List.getElem_range]
    have hgt : (List.ofFn fun j : Fin 80 => γ ⟨j.val, by omega⟩).getD t 0 = γ ⟨t, by omega⟩ := by
      rw [List.getD_eq_getElem _ 0 (by rw [List.length_ofFn]; exact ht80), List.getElem_ofFn]
    have hxi : (List.ofFn fun j : Fin 80 => s ⟨2 * j.val, by omega⟩).getD t 0 = xiC s ⟨t, ht80⟩ := by
      rw [xiC, if_pos (hsmp' ⟨t, ht80⟩), List.getD_eq_getElem _ 0 (by rw [List.length_ofFn]; exact ht80), List.getElem_ofFn]; rfl
    have hal : (List.ofFn fun j : Fin 80 => s ⟨2 * j.val + 1, by omega⟩).getD t 0 = alC s ⟨t, ht80⟩ := by
      rw [alC, List.getD_eq_getElem _ 0 (by rw [List.length_ofFn]; exact ht80), List.getElem_ofFn]; rfl
    rw [hgt, hxi, hal, polyEvalF_eq_SE, div_eq_mul_inv, add_comm (v.getD t 0)]
  · -- Fold term: (g0x * lr + wx) / NhatE
    rw [div_eq_mul_inv, lr_eq_LrE bo hrs G, nhat_eval, ← whatK_getD_eq_whE le_rfl (by omega : 4 < 9) xK,
      wModNE_eval_eq_WpolE bo γ V hVlen hV xK]
    refine congrArg (fun z => (z * LrE bFmt bo G + (WpolE bo γ).eval xE) * _) ?_
    -- Show g0x = (gam0 γ).eval xE
    rw [gam0_eval, list_sum_getD]
    have hnovLen : ((novelK (whatK (domRootsFK.map FK.toBF64) xK 9)).take 16).length = 16 := by
      rw [List.length_take, novelK_length, whatK_eq_normVanishingAt le_rfl, List.length_map, List.length_range]; omega
    rw [List.length_zipWith, List.length_ofFn, hnovLen, min_self, Finset.sum_fin_eq_sum_range]
    refine sum_congr rfl fun u hu ↦ ?_
    have hu16 : u < 16 := mem_range.1 hu
    rw [dif_pos hu16,
      List.getD_eq_getElem _ 0 (by rw [List.length_zipWith, List.length_ofFn, hnovLen, min_self]; exact hu16),
      List.getElem_zipWith, List.getElem_ofFn, List.getElem_take,
      ← List.getD_eq_getElem _ 0 (by
        rw [novelK_length, whatK_eq_normVanishingAt le_rfl, List.length_map, List.length_range]; omega),
      novelK_eq_novE4 hu16 xK]

/-- Pure-forward `unpackB32K` length and entries match `b32At`. -/
private theorem unpackB32K_length : ∀ (rv : List K), (unpackB32K rv).length = 2 * rv.length
  | [] => rfl
  | _ :: rv => by simp [unpackB32K, unpackB32K_length rv]; omega

private theorem unpackHi_eq_unpackHiK (w : K) : unpackHi w = unpackHiK w := rfl
private theorem unpackLo_eq_unpackLoK (w : K) : unpackLo w = unpackLoK w := rfl

private theorem unpackB32K_getD : ∀ (rv : List K) (c : ℕ), c < 2 * rv.length →
    algebraMap K E2 ((unpackB32K rv).getD c 0) = ((b32At rv c : B32) : E2)
  | [], c, hc => absurd hc (by simp)
  | w :: rv, 0, _ => by
    rw [unpackB32K, List.getD_cons_zero, b32At, if_pos rfl]
    exact congrArg (algebraMap K E2) (unpackLo_eq_unpackLoK w)
  | w :: rv, 1, _ => by
    rw [unpackB32K, List.getD_cons_succ, List.getD_cons_zero, b32At, if_neg (by decide)]
    exact congrArg (algebraMap K E2) (unpackHi_eq_unpackHiK w)
  | w :: rv, c + 2, hc => by
    have ih := unpackB32K_getD rv c (by simp at hc; omega)
    rw [unpackB32K, List.getD_cons_succ, List.getD_cons_succ, ih]
    have hdiv : (w :: rv).getD ((c + 2) / 2) 0 = rv.getD (c / 2) 0 := by
      rw [show (c + 2) / 2 = c / 2 + 1 by omega, List.getD_cons_succ]
    by_cases hm : c % 2 = 0
    · have hm2 : (c + 2) % 2 = 0 := by omega
      simp only [b32At, if_pos hm, if_pos hm2, hdiv]
    · have hm2 : (c + 2) % 2 ≠ 0 := by omega
      simp only [b32At, if_neg hm, if_neg hm2, hdiv]

/-- **`RespD rv` evaluation** matches `unpackB32K` dot `novelK` when `respOKD rv = true` and `rv.length = 256`. -/
theorem RespD_eval_eq (rv : List K) (hlen : rv.length = 256) (hok : respOKD rv = true) (x : K) :
    (RespD rv).eval (algebraMap K E2 x) =
      algebraMap K E2 ((List.zipWith (· * ·) (unpackB32K rv)
        (novelK (whatK (domRootsFK.map FK.toBF64) x 9))).sum) := by
  have huLen : (unpackB32K rv).length = 512 := by rw [unpackB32K_length, hlen]
  have hnovLen : (novelK (whatK (domRootsFK.map FK.toBF64) x 9)).length = 512 := by
    rw [novelK_length, whatK_eq_normVanishingAt le_rfl, List.length_map, List.length_range]; rfl
  have h511 : (unpackB32K rv).getD 511 0 = 0 := by
    have h := unpackB32K_getD rv 511 (by omega)
    have hok' : unpackHiK (rv.getD 255 0) = 0 := of_decide_eq_true (by simpa [respOKD] using hok)
    have hb : ((b32At rv 511 : B32) : E2) = 0 := by
      rw [b32At, if_neg (by decide)]
      show algebraMap K E2 (unpackHiK (rv.getD 255 0)) = 0
      rw [hok', map_zero]
    rw [hb] at h
    exact (algebraMap K E2).injective (by simpa using h)
  rw [resp_eval, map_list_sum, list_sum_getD, List.length_map, List.length_zipWith,
    huLen, hnovLen, min_self]
  conv_rhs => rw [show (512 : ℕ) = 511 + 1 from rfl, sum_range_succ]
  have hlast : ((List.zipWith (· * ·) (unpackB32K rv)
      (novelK (whatK (domRootsFK.map FK.toBF64) x 9))).map (algebraMap K E2)).getD 511 0 = 0 := by
    rw [List.getD_eq_getElem _ 0 (by rw [List.length_map, List.length_zipWith, huLen, hnovLen, min_self]; omega), List.getElem_map,
      List.getElem_zipWith, ← List.getD_eq_getElem (unpackB32K rv) 0 (by omega), h511, zero_mul, map_zero]
  rw [hlast, add_zero]
  refine sum_congr rfl fun c hc ↦ ?_
  have hc511 : c < 511 := mem_range.1 hc
  rw [List.getD_eq_getElem _ 0 (by rw [List.length_map, List.length_zipWith, huLen, hnovLen, min_self]; omega), List.getElem_map,
    List.getElem_zipWith, map_mul,
    ← List.getD_eq_getElem (unpackB32K rv) 0 (by omega),
    ← List.getD_eq_getElem (novelK _) 0 (by omega),
    unpackB32K_getD rv c (by omega), novelK_eq_novE le_rfl (by omega) x]

/-- **Crown-jewel L2 query check equivalence** (shared by `Lvm6VTwPQ2` and `Lvm6NodeTailO`):
under `smpOKD s`, `admD bo`, `4 ≤ bo.rs.length`, `respOKD rv`, `rv.length = 256`,
`V2`'s `pvD = RespD.eval` holds at query `q` iff `tauE2 (gEAtE ...) = gp`. -/
theorem termCheck_iff_gEAtE (s : Fin (159 + 1) → E2) (v : List E2) (bo : OutD)
    (γ : Fin (95 + 1) → E2) (V : List E2) (rv : List K) (ps : Fin 17 → Fin (2 ^ 17))
    (rows : List (List K)) (q : Fin 17)
    (hsmp : smpOKD s = true) (hadm : admD bo) (hrs : 4 ≤ bo.rs.length)
    (hVlen : V.length = 16) (hV : ∀ j < 16, V.getD j 0 = bo.V.getD j 0)
    (hrvLen : rv.length = 256) (hrvOk : respOKD rv = true) :
    let xq := pointB32 17 (ps q)
    let wh := whatK (domRootsFK.map FK.toBF64) xq 9
    let nov := novelK wh
    let nov4 := nov.take 16
    let g0 := List.ofFn fun j : Fin 16 => γ ⟨80 + j.val, by omega⟩
    let gammaT := List.ofFn fun j : Fin 80 => γ ⟨j.val, by omega⟩
    let s_xi := List.ofFn fun j : Fin 80 => s ⟨2 * j.val, by omega⟩
    let s_alpha := List.ofFn fun j : Fin 80 => s ⟨2 * j.val + 1, by omega⟩
    let lanes := (List.range 16).map fun u => Whir.laneVal false (Whir.rowAt rows q) u
    let g0x := (List.zipWith (fun e k => e * algebraMap K E2 k) g0 nov4).sum
    let wx := (List.zipWith (fun e k => e * algebraMap K E2 k) (wModNE g0 V bo.ζ) nov4).sum
    let gp := (List.zipWith (· * ·) (unpackB32K rv) nov).sum
    (pvD bFmt s v bo γ ps rows q = (RespD rv).eval ((N2 bFmt).dom (ps q))) ↔
      tauE2 (gEAtE lanes xq (wh.getD 4 0) v s_alpha s_xi gammaT (eqKernelF (bo.rs.take 4)) g0x wx bo.ζ) = gp := by
  dsimp only
  set G : (Fin (0 + 4) → Bool) → E2 :=
    fun u => Whir.laneVal false (Whir.rowAt rows q) (bitsToNat u)
  have hlanes : ((List.range 16).map fun u => Whir.laneVal false (Whir.rowAt rows q) u) =
      ((List.range 16).map fun u => G (fun i => u.testBit i)) := by
    refine List.map_congr_left fun u hu ↦ ?_
    simp only [G, bitsToNat_testBit (show u < 2 ^ 4 from List.mem_range.mp hu)]
  have hGE : (fun u : Fin (0 + 4) → Bool => Whir.laneVal false (Whir.rowAt rows q) (LeanVM.Protocol.Whir.bitsToNat u)) = G := rfl
  rw [hlanes, pvD, qwClosed _ s v bo γ (ps q) hadm, bFmt_coord0_eq_tau, hGE,
    show (N2 bFmt).dom (ps q) = algebraMap K E2 (Lvm6.Subfield32.point (ps q)) from rfl,
    ← gEAtE_eq_GE G s v bo γ V (ps q) hsmp hrs hVlen hV,
    point_eq_pointB32 (ps q).isLt, RespD_eval_eq rv hrvLen hrvOk (pointB32 17 (ps q))]
  exact ⟨fun h => (algebraMap K E2).injective h, fun h => congrArg (algebraMap K E2) h⟩

end Lvm6.Whir.PQ2Bridge

end
