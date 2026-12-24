-- Fast computable twins of the Step-16 `1-SP` sponge body (`M_32 = 21`, `h = 12`, `29/32` `3,712` rows,
-- `D = 4, S = 6` `080` `MITM-TOP` 3-layer GKR, `SP-NO-SEG0` zero `spLink`):
-- `fSpongeBodyB`, `eqMask29`, `spFrobWtBF`, `xChunkFactor`, and `O(1)` 6-component `spFrobWtB_botF`.
import PackedBundle0212
import Lvm6PhBSp
import Lvm6KMultiTwB

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.VBMulti Lvm6.Tower32
open Finset

/-! ## Fast sponge body (`SP-NO-SEG0`: zero `spLink`!) -/

/-- Shape-B sponge phase output in the word field: `(spBot, spTop)` `KClaimF` pair. -/
abbrev PhF32 : Type := KClaimF × KClaimF

def PhF32.dec (p : PhF32) : SPB.TreeOut32 := (p.1.dec, p.2.dec)

/-- **Fast `SPB.spongeBodyB`**: `MITM-TOP` 3-layer Direct-Frobenius caller/core at `h = 12` (zero `spLink`). -/
def fSpongeBodyB : VF PhF32 := VBMulti.fSpCaller6Multi 12

theorem tw_spongeBodyB : TwinF PhF32.dec SPB.spongeBodyB fSpongeBodyB :=
  VBMulti.tw_spCaller6Multi 12

/-! ## `eqMask29`, `eqPt_appendB`, and `encKF` -/

/-- 29-of-32 5-bit row selector `Σ_{u < 29} eq(r5, u)·eq(x5, u)` (`3,712 = 29 * 128` active rows). -/
def eqMask29 {F : Type} [Field F] (r5 x5 : List F) : F :=
  ∑ u ∈ range 29, eqAtF r5 u * eqAtF x5 u

theorem toE2_eqMask29 (r5 x5 : List FE2) :
    FE2.toE2 (eqMask29 r5 x5) = eqMask29 (r5.map FE2.toE2) (x5.map FE2.toE2) := by
  unfold eqMask29
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_eqAtF, map_eqAtF]

/-- `eqPt` of a concatenation (any lengths). -/
theorem eqPt_appendB : ∀ (a b x : List E2),
    eqPt (a ++ b) x = eqPt a (x.take a.length) * eqPt b (x.drop a.length)
  | [], b, x => by simp [eqPt]
  | _ :: _, _, [] => by simp [eqPt]
  | a0 :: a, b, x0 :: x => by
    rw [List.cons_append, C44.eqPt_cons', eqPt_appendB a b x, List.length_cons, List.take_succ_cons,
      List.drop_succ_cons, C44.eqPt_cons', mul_assoc]

/-- Fast `FE2` twin of `SPB.encK`. -/
def encKF (wtK : List FE2) (l c : ℕ) : FE2 :=
  ∑ b : Fin 32, tau32FE2 b * encodeTW (fun z ↦ wtK.getD (64 * l + z) 0) c b.1

theorem toE2_encKF (wtK : List FE2) (l c : ℕ) :
    FE2.toE2 (encKF wtK l c) = SPB.encK (wtK.map FE2.toE2) l c := by
  unfold encKF SPB.encK
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, coe_tE, toE2_tau32FE2]
  congr 1
  unfold encodeTW
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · rw [coe_tE, toE2_getD]
  · rw [map_zero]

/-! ## Fast `spTop` weight (`spFrobWtB 0 12`) -/

/-- Closed-form `spFrobWtB slotOff 12` factored into `(X[0], X[1..1+nLo], X[1+nLo..6+nLo], X[6+nLo..])`. -/
theorem spFrobWtB_fst (slotOff : ℕ) (claim : KClaim E2) (k : Fin 32) (pt : List E2) :
    KBB.spFrobWtB slotOff 12 claim k pt =
      let ptK := claim.point.map (invFrobE2 k.1)
      let wtK := claim.weights.map (invFrobE2 k.1)
      let ptLo := ptK.take 7
      let nLo := ptLo.length
      eqPt ptLo ((pt.drop 1).take nLo) *
        eqMask29 ((ptK.take 12).drop 7) ((pt.drop (1 + nLo)).take 5) *
        ∑ c ∈ range 2, eqPt (bitsF c 1) (pt.take 1) *
          ∑ m ∈ range 6, eqAtF (ptK.drop 12) m *
            ∑ l ∈ range 25, eqPt (bitsF (slotOff + 25 * m + l) 8) (pt.drop (6 + nLo)) *
              SPB.encK wtK l c := by
  unfold KBB.spFrobWtB eqMask29 SPB.encK
  dsimp only
  set ptK := claim.point.map (invFrobE2 k.1)
  set wtK := claim.weights.map (invFrobE2 k.1)
  set ptLo := ptK.take 7
  set nLo := ptLo.length
  have hterm : ∀ c u m l,
      eqPt (bitsF c 1 ++ ptLo ++ bitsF u 5 ++ bitsF (slotOff + 25 * m + l) 8) pt =
        eqPt ptLo ((pt.drop 1).take nLo) * eqAtF ((pt.drop (1 + nLo)).take 5) u *
          eqPt (bitsF c 1) (pt.take 1) * eqPt (bitsF (slotOff + 25 * m + l) 8) (pt.drop (6 + nLo)) := by
    intro c u m l
    have h1 : (bitsF c 1 ++ ptLo ++ bitsF u 5).length = 6 + nLo := by simp [nLo]; omega
    have h2 : (bitsF c 1 ++ ptLo).length = 1 + nLo := by simp [nLo]
    rw [eqPt_appendB, eqPt_appendB, eqPt_appendB, h1, h2, bitsF_length]
    simp only [List.take_take, List.drop_take, Nat.min_eq_left (by omega : 1 ≤ 1 + nLo),
      Nat.min_eq_left (by omega : 1 + nLo ≤ 6 + nLo), min_self,
      show 1 + nLo - 1 = nLo by omega, show 6 + nLo - (1 + nLo) = 5 by omega, C44.eqPt_bitsF']
    ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (12 - 5 : ℕ) = 7 from rfl, hterm c u m l]
  ring

/-- Computable `FE2` Direct-Frobenius weight of `KClaimF` at `slotOff`, `h = 12`, conjugate `k : Fin 32`. -/
def spFrobWtBF (slotOff : ℕ) (claim : KClaimF) (k : Fin 32) (pt : List FE2) : FE2 :=
  let ptK := claim.point.map (invFrobFE2 k.1)
  let wtK := claim.weights.toList.map (invFrobFE2 k.1)
  let ptLo := ptK.take 7
  let nLo := ptLo.length
  eqPtF ptLo ((pt.drop 1).take nLo) *
    eqMask29 ((ptK.take 12).drop 7) ((pt.drop (1 + nLo)).take 5) *
    ∑ c ∈ range 2, eqPtF (bitsF c 1) (pt.take 1) *
      ∑ m ∈ range 6, eqAtF (ptK.drop 12) m *
        ∑ l ∈ range 25, eqPtF (bitsF (slotOff + 25 * m + l) 8) (pt.drop (6 + nLo)) *
          encKF wtK l c

theorem toE2_spFrobWtBF (slotOff : ℕ) (claim : KClaimF) (k : Fin 32) (pt : List E2) :
    FE2.toE2 (spFrobWtBF slotOff claim k (pt.map FE2.ofE2)) = KBB.spFrobWtB slotOff 12 claim.dec k pt := by
  rw [spFrobWtB_fst slotOff claim.dec k pt]
  unfold spFrobWtBF
  dsimp only
  have hptK : (claim.point.map (invFrobFE2 k.1)).map FE2.toE2 = claim.dec.point.map (invFrobE2 k.1) := by
    simp only [KClaimF.dec, List.map_map]
    exact List.map_congr_left fun x _ => toE2_invFrobFE2 k.1 x
  have hwtK : (claim.weights.toList.map (invFrobFE2 k.1)).map FE2.toE2 = claim.dec.weights.map (invFrobE2 k.1) := by
    simp only [KClaimF.dec, List.map_map]
    exact List.map_congr_left fun x _ => toE2_invFrobFE2 k.1 x
  simp only [toE2_mul', toE2_eqPtF, toE2_eqMask29, List.map_take, List.map_drop, hptK, map_toE2_ofE2,
    List.length_take, List.length_map, KClaimF.dec]
  refine congrArg₂ (· * ·) rfl ?_
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, coe_tE, toE2_eqPtF, show (bitsF c 1 : List FE2).map FE2.toE2 = bitsF c 1 from by
    simpa only [← coe_tE] using map_bitsF tE c 1, List.map_take, map_toE2_ofE2]
  refine congrArg₂ (· * ·) rfl ?_
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, coe_tE, toE2_eqAtF, List.map_drop, hptK]
  refine congrArg₂ (· * ·) rfl ?_
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, coe_tE, toE2_eqPtF, show (bitsF (slotOff + 25 * m + l) 8 : List FE2).map FE2.toE2 =
    bitsF (slotOff + 25 * m + l) 8 from by simpa only [← coe_tE] using map_bitsF tE _ 8,
    List.map_drop, map_toE2_ofE2, toE2_encKF, hwtK]
  simp only [KClaimF.dec, List.length_map]

/-! ## Fast `O(1)` 6-component `SP-NO-SEG0` `spBot` weight (`spFrobWtB_botF`) -/

/-- `O(1)` 5-term dyadic evaluator for `∑_{j' ∈ [60, 512)} eq(r12, 128*baseChunk + j') * eq(y9, j')`. -/
def xChunkFactor {F : Type} [Field F] (r12 y9 : List F) (baseChunk : ℕ) : F :=
  if r12.length = 12 ∧ y9.length = 9 then
    KBB.eqPtPoly (r12.take 2) (y9.take 2) * eqAtF (r12.drop 2) (32 * baseChunk + 15) * eqAtF (y9.drop 2) 15 +
    KBB.eqPtPoly (r12.take 6) (y9.take 6) * eqAtF (r12.drop 6) (2 * baseChunk + 1) * eqAtF (y9.drop 6) 1 +
    KBB.eqPtPoly (r12.take 7) (y9.take 7) * (
      eqAtF (r12.drop 7) (baseChunk + 1) * eqAtF (y9.drop 7) 1 +
      eqAtF (r12.drop 7) (baseChunk + 2) * eqAtF (y9.drop 7) 2 +
      eqAtF (r12.drop 7) (baseChunk + 3) * eqAtF (y9.drop 7) 3)
  else
    ∑ j' ∈ range 512, if 60 ≤ j' then eqAtF r12 (128 * baseChunk + j') * eqAtF y9 j' else 0

private theorem eqPt_sum_eq {F : Type} [Field F] (a b : List F) (k : ℕ) (ha : a.length = k) (hb : b.length = k) :
    ∑ u ∈ range (2 ^ k), eqAtF a u * eqAtF b u = KBB.eqPtPoly a b := by
  induction k generalizing a b with
  | zero =>
    cases a with
    | nil => cases b with
      | nil => simp [KBB.eqPtPoly, Lvm.E2V.eqAtF]
      | cons _ _ => simp at hb
    | cons _ _ => simp at ha
  | succ k ih =>
    cases a with
    | nil => simp at ha
    | cons a0 as =>
      cases b with
      | nil => simp at hb
      | cons b0 bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
        rw [pow_succ', sum_range_two_mulW, Finset.sum_add_distrib]
        have h0 : ∑ u ∈ range (2 ^ k), eqAtF (a0 :: as) (2 * u) * eqAtF (b0 :: bs) (2 * u) =
            (1 + a0) * (1 + b0) * KBB.eqPtPoly as bs := by
          rw [← ih as bs ha hb, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [Lvm.E2V.eqAtF, Nat.mul_mod_right, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
            Nat.mul_div_right _ (by norm_num : 0 < 2)]
          ring
        have h1 : ∑ u ∈ range (2 ^ k), eqAtF (a0 :: as) (2 * u + 1) * eqAtF (b0 :: bs) (2 * u + 1) =
            a0 * b0 * KBB.eqPtPoly as bs := by
          rw [← ih as bs ha hb, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [Lvm.E2V.eqAtF, show (2 * u + 1) % 2 = 1 by omega, ↓reduceIte,
            show (2 * u + 1) / 2 = u by omega]
          ring
        rw [h0, h1]
        simp only [KBB.eqPtPoly, List.zipWith_cons_cons, List.prod_cons]
        ring

private theorem sum_dyadic_shift (r12 y9 : List E2) (hr : r12.length = 12) (hy : y9.length = 9)
    (k qR qY : ℕ) (hk : k ≤ 9) :
    ∑ u ∈ range (2 ^ k), eqAtF r12 (qR * 2 ^ k + u) * eqAtF y9 (qY * 2 ^ k + u) =
      KBB.eqPtPoly (r12.take k) (y9.take k) * eqAtF (r12.drop k) qR * eqAtF (y9.drop k) qY := by
  have h1 : (r12.take k).length = k := by simp [hr, show k ≤ 12 by omega]
  have h2 : (y9.take k).length = k := by simp [hy, hk]
  rw [← eqPt_sum_eq (r12.take k) (y9.take k) k h1 h2, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_range.1 hu
  have hR : eqAtF r12 (qR * 2 ^ k + u) = eqAtF (r12.take k) u * eqAtF (r12.drop k) qR := by
    conv_lhs => rw [← List.take_append_drop k r12]
    rw [eqAtF_append, h1, eqAtF_mod (r12.take k), h1,
      Nat.mul_comm qR (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hu',
      Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hu', add_zero]
  have hY : eqAtF y9 (qY * 2 ^ k + u) = eqAtF (y9.take k) u * eqAtF (y9.drop k) qY := by
    conv_lhs => rw [← List.take_append_drop k y9]
    rw [eqAtF_append, h2, eqAtF_mod (y9.take k), h2,
      Nat.mul_comm qY (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hu',
      Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hu', add_zero]
  rw [hR, hY]; ring

theorem xChunkFactor_eq (r12 y9 : List E2) (baseChunk : ℕ) :
    xChunkFactor r12 y9 baseChunk =
      ∑ j' ∈ range 512, if 60 ≤ j' then eqAtF r12 (128 * baseChunk + j') * eqAtF y9 j' else 0 := by
  unfold xChunkFactor
  split_ifs with hlen
  · obtain ⟨hr, hy⟩ := hlen
    symm
    rw [show range 512 = range (((((60 + 4) + 64) + 128) + 128) + 128) from rfl,
      Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
      Finset.sum_range_add, Finset.sum_range_add]
    have hz60 : ∑ j' ∈ range 60, (if 60 ≤ j' then eqAtF r12 (128 * baseChunk + j') * eqAtF y9 j' else 0) = 0 :=
      Finset.sum_eq_zero fun j' hj' => ite_eq_right (by have := Finset.mem_range.1 hj'; omega)
    have h4 : ∑ u ∈ range 4, (if 60 ≤ 60 + u then eqAtF r12 (128 * baseChunk + (60 + u)) * eqAtF y9 (60 + u) else 0) =
        KBB.eqPtPoly (r12.take 2) (y9.take 2) * eqAtF (r12.drop 2) (32 * baseChunk + 15) * eqAtF (y9.drop 2) 15 := by
      rw [← sum_dyadic_shift r12 y9 hr hy 2 (32 * baseChunk + 15) 15 (by decide)]
      refine Finset.sum_congr rfl fun u _ => by
        rw [ite_eq_left (by omega), show 128 * baseChunk + (60 + u) = (32 * baseChunk + 15) * 2 ^ 2 + u by ring,
          show 60 + u = 15 * 2 ^ 2 + u by ring]
    have h64 : ∑ u ∈ range 64, (if 60 ≤ 60 + 4 + u then eqAtF r12 (128 * baseChunk + (60 + 4 + u)) * eqAtF y9 (60 + 4 + u) else 0) =
        KBB.eqPtPoly (r12.take 6) (y9.take 6) * eqAtF (r12.drop 6) (2 * baseChunk + 1) * eqAtF (y9.drop 6) 1 := by
      rw [← sum_dyadic_shift r12 y9 hr hy 6 (2 * baseChunk + 1) 1 (by decide)]
      refine Finset.sum_congr rfl fun u _ => by
        rw [ite_eq_left (by omega), show 128 * baseChunk + (60 + 4 + u) = (2 * baseChunk + 1) * 2 ^ 6 + u by ring,
          show 60 + 4 + u = 1 * 2 ^ 6 + u by ring]
    have h128a : ∑ u ∈ range 128, (if 60 ≤ 60 + 4 + 64 + u then eqAtF r12 (128 * baseChunk + (60 + 4 + 64 + u)) * eqAtF y9 (60 + 4 + 64 + u) else 0) =
        KBB.eqPtPoly (r12.take 7) (y9.take 7) * eqAtF (r12.drop 7) (baseChunk + 1) * eqAtF (y9.drop 7) 1 := by
      rw [← sum_dyadic_shift r12 y9 hr hy 7 (baseChunk + 1) 1 (by decide)]
      refine Finset.sum_congr rfl fun u _ => by
        rw [ite_eq_left (by omega), show 128 * baseChunk + (60 + 4 + 64 + u) = (baseChunk + 1) * 2 ^ 7 + u by ring,
          show 60 + 4 + 64 + u = 1 * 2 ^ 7 + u by ring]
    have h128b : ∑ u ∈ range 128, (if 60 ≤ 60 + 4 + 64 + 128 + u then eqAtF r12 (128 * baseChunk + (60 + 4 + 64 + 128 + u)) * eqAtF y9 (60 + 4 + 64 + 128 + u) else 0) =
        KBB.eqPtPoly (r12.take 7) (y9.take 7) * eqAtF (r12.drop 7) (baseChunk + 2) * eqAtF (y9.drop 7) 2 := by
      rw [← sum_dyadic_shift r12 y9 hr hy 7 (baseChunk + 2) 2 (by decide)]
      refine Finset.sum_congr rfl fun u _ => by
        rw [ite_eq_left (by omega), show 128 * baseChunk + (60 + 4 + 64 + 128 + u) = (baseChunk + 2) * 2 ^ 7 + u by ring,
          show 60 + 4 + 64 + 128 + u = 2 * 2 ^ 7 + u by ring]
    have h128c : ∑ u ∈ range 128, (if 60 ≤ 60 + 4 + 64 + 128 + 128 + u then eqAtF r12 (128 * baseChunk + (60 + 4 + 64 + 128 + 128 + u)) * eqAtF y9 (60 + 4 + 64 + 128 + 128 + u) else 0) =
        KBB.eqPtPoly (r12.take 7) (y9.take 7) * eqAtF (r12.drop 7) (baseChunk + 3) * eqAtF (y9.drop 7) 3 := by
      rw [← sum_dyadic_shift r12 y9 hr hy 7 (baseChunk + 3) 3 (by decide)]
      refine Finset.sum_congr rfl fun u _ => by
        rw [ite_eq_left (by omega), show 128 * baseChunk + (60 + 4 + 64 + 128 + 128 + u) = (baseChunk + 3) * 2 ^ 7 + u by ring,
          show 60 + 4 + 64 + 128 + 128 + u = 3 * 2 ^ 7 + u by ring]
    rw [hz60, h4, h64, h128a, h128b, h128c]; ring
  · rfl

theorem toE2_xChunkFactor (r12 y9 : List FE2) (baseChunk : ℕ) :
    FE2.toE2 (xChunkFactor r12 y9 baseChunk) = xChunkFactor (r12.map FE2.toE2) (y9.map FE2.toE2) baseChunk := by
  unfold xChunkFactor
  simp only [List.length_map]
  split_ifs
  · have hep : ∀ a b : List FE2, tE (KBB.eqPtPoly a b) = KBB.eqPtPoly (a.map tE) (b.map tE) := fun a b => by
      change FE2.toE2 (eqPtF a b) = eqPt (a.map FE2.toE2) (b.map FE2.toE2)
      exact toE2_eqPtF a b
    simp only [← coe_tE, map_add, map_mul, map_eqAtF, hep, List.map_take, List.map_drop]
  · rw [← coe_tE, map_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    split_ifs
    · rw [map_mul, map_eqAtF, map_eqAtF]
    · exact map_zero tE

/-- Helper: `eqAtF r12 (2048 * b + x) = eqAtF (r12.take 11) x * eqAtF (r12.drop 11) b` unconditionally for `r12.length ≤ 12`, `x < 2^11`. -/
private theorem eqAtF_r12_split (r12 : List E2) (hr : r12.length ≤ 12) (b x : ℕ) (hx : x < 2 ^ 11) :
    eqAtF r12 (2048 * b + x) = eqAtF (r12.take 11) x * eqAtF (r12.drop 11) b := by
  by_cases h11 : r12.length ≤ 11
  · rw [List.take_of_length_le h11, List.drop_eq_nil_of_le h11, show eqAtF ([] : List E2) b = 1 from rfl, mul_one]
    rw [eqAtF_mod r12]
    have hpow : 2 ^ r12.length ∣ 2048 := by
      have : 2048 = 2 ^ 11 := rfl
      rw [this]; exact Nat.pow_dvd_pow 2 h11
    obtain ⟨m, hm⟩ := hpow
    rw [hm, mul_assoc, Nat.mul_add_mod, ← eqAtF_mod r12]
  · have htl : (r12.take 11).length = 11 := by simp; omega
    conv_lhs => rw [← List.take_append_drop 11 r12]
    rw [eqAtF_append, htl, eqAtF_mod (r12.take 11), htl,
      show 2048 * b + x = x + 2 ^ 11 * b by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]

/-- Helper: `C44.cmTab ρ [] Y N 1 (4 * l) = ∑ x < N, eqAtF ρ x * eqAtF Y (17 * x + l)` for `l < 17`. -/
private theorem cmTab_lane (ρ Y : List E2) (N l : ℕ) :
    C44.cmTab ρ [] Y N 1 (4 * l) = ∑ x ∈ range N, eqAtF ρ x * eqAtF Y (17 * x + l) := by
  unfold C44.cmTab C44.cmF
  rw [show 4 * l / 4 = l by omega, show 4 * l / 2 % 2 = 0 by omega, show 4 * l % 2 = 0 by omega,
    Nat.add_zero, Nat.add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_range_one, Nat.add_zero, show eqAtF ([] : List E2) 0 = 1 from rfl, mul_one]

/-- Fast `O(1)` computable `FE2` twin of `SPB.spFrobWtB_bot` (all 6 `SP-NO-SEG0` components on `M_32 = 21`). -/
def spFrobWtB_botF (claim : KClaimF) (k : Fin 32) (pt : List FE2) : FE2 :=
  let ptK := claim.point.map (invFrobFE2 k.1)
  let wtK := claim.weights.toList.map (invFrobFE2 k.1)
  let r12 := ptK.take 12
  let m0 := eqAtF (ptK.drop 12) 0
  let ptLo := ptK.take 7
  let nLo := ptLo.length
  let c0 := eqPtF (bitsF 0 1) (pt.take 1)
  let c1 := eqPtF (bitsF 1 1) (pt.take 1)
  -- 1. Hi5 (`m ∈ 1..5`, slots `0..124`, `u < 29`)
  let tHi5 :=
    eqPtF ptLo ((pt.drop 1).take nLo) * eqMask29 (r12.drop 7) ((pt.drop (1 + nLo)).take 5) *
      ∑ c ∈ range 2, eqPtF (bitsF c 1) (pt.take 1) *
        ∑ m ∈ range 5, eqAtF (ptK.drop 12) (m + 1) *
          ∑ l ∈ range 25, eqPtF (bitsF (25 * m + l) 8) (pt.drop (6 + nLo)) * encKF wtK l c
  -- 2. YCont (`m = 0`, `contRowsB`, slots `125..149`)
  let tY :=
    m0 * contShiftFast SPB.contRowsB r12 ((pt.drop 1).take 12) *
      ∑ c ∈ range 2, eqPtF (bitsF c 1) (pt.take 1) *
        ∑ l ∈ range 25, eqPtF (bitsF (125 + l) 8) (pt.drop 13) * encKF wtK l c
  -- 3. Stream1 (`m = 0`, `STREAM_1` at `30 * 2^15`, `1590` rows)
  let tab1 := cmTabF (r12.take 11) [] ((pt.drop 1).take 15) 1590 1
  let tS1 :=
    m0 * eqAtF (r12.drop 11) 0 * eqPtF (bitsF 30 5) (pt.drop 16) *
      (c0 * (∑ l ∈ range 17, tab1.getD (4 * l) 0 * encKF wtK l 0) +
       c1 * (∑ l ∈ range 17, tab1.getD (4 * l) 0 * encKF wtK l 1))
  -- 4. Stream0 (`m = 0`, `STREAM_0` at `29 * 2^15`, `1163` rows)
  let tab0 := cmTabF (r12.take 11) [] ((pt.drop 1).take 15) 1163 1
  let tS0 :=
    m0 * eqAtF (r12.drop 11) 1 * eqPtF (bitsF 29 5) (pt.drop 16) *
      (c0 * (∑ l ∈ range 17, tab0.getD (4 * l) 0 * encKF wtK l 0) +
       c1 * (∑ l ∈ range 17, tab0.getD (4 * l) 0 * encKF wtK l 1))
  -- 5 & 6. X1 (`baseChunk = 12, copyBit = 1`) and X0 (`baseChunk = 25, copyBit = 0`)
  let lX :=
    c0 * (∑ l ∈ range 17, eqPtF (bitsF (992 + l) 10) (pt.drop 11) * encKF wtK l 0) +
    c1 * (∑ l ∈ range 17, eqPtF (bitsF (992 + l) 10) (pt.drop 11) * encKF wtK l 1)
  let y9 := (pt.drop 1).take 9
  let tX1 := m0 * xChunkFactor r12 y9 12 * eqPtF (bitsF 1 1) ((pt.drop 10).take 1) * lX
  let tX0 := m0 * xChunkFactor r12 y9 25 * eqPtF (bitsF 0 1) ((pt.drop 10).take 1) * lX
  tHi5 + tY + tS1 + tS0 + tX1 + tX0

/-- Exact equality of fast `O(1)` `spFrobWtB_botF` and spec `SPB.spFrobWtB_bot`! -/
theorem toE2_spFrobWtB_botF (claim : KClaimF) (k : Fin 32) (pt : List E2) :
    FE2.toE2 (spFrobWtB_botF claim k (pt.map FE2.ofE2)) = SPB.spFrobWtB_bot claim.dec k pt := by
  set ptK := claim.dec.point.map (invFrobE2 k.1)
  set wtK := claim.dec.weights.map (invFrobE2 k.1)
  have hptK : (claim.point.map (invFrobFE2 k.1)).map FE2.toE2 = ptK := by
    simp only [ptK, KClaimF.dec, List.map_map]
    exact List.map_congr_left fun x _ => toE2_invFrobFE2 k.1 x
  have hwtK : (claim.weights.toList.map (invFrobFE2 k.1)).map FE2.toE2 = wtK := by
    simp only [wtK, KClaimF.dec, List.map_map]
    exact List.map_congr_left fun x _ => toE2_invFrobFE2 k.1 x
  have hbf : ∀ n m, (bitsF n m : List FE2).map FE2.toE2 = bitsF n m := fun n m => by
    simpa only [← coe_tE] using map_bitsF tE n m
  -- Component 1 (`spBotWtHi5`)
  have hHi5 :
      eqPt (ptK.take 7) ((pt.drop 1).take (ptK.take 7).length) *
        eqMask29 ((ptK.take 12).drop 7) ((pt.drop (1 + (ptK.take 7).length)).take 5) *
        ∑ c ∈ range 2, eqPt (bitsF c 1) (pt.take 1) *
          ∑ m ∈ range 5, eqAtF (ptK.drop 12) (m + 1) *
            ∑ l ∈ range 25, eqPt (bitsF (25 * m + l) 8) (pt.drop (6 + (ptK.take 7).length)) * SPB.encK wtK l c =
      SPB.spBotWtHi5 claim.dec k pt := by
    unfold SPB.spBotWtHi5 eqMask29
    dsimp only
    set nLo := (ptK.take 7).length
    have hterm : ∀ c u m l,
        eqPt (bitsF c 1 ++ ptK.take 7 ++ bitsF u 5 ++ bitsF (25 * m + l) 8) pt =
          eqPt (ptK.take 7) ((pt.drop 1).take nLo) * eqAtF ((pt.drop (1 + nLo)).take 5) u *
            eqPt (bitsF c 1) (pt.take 1) * eqPt (bitsF (25 * m + l) 8) (pt.drop (6 + nLo)) := by
      intro c u m l
      have h1 : (bitsF c 1 ++ ptK.take 7 ++ bitsF u 5).length = 6 + nLo := by simp [nLo]; omega
      have h2 : (bitsF c 1 ++ ptK.take 7).length = 1 + nLo := by simp [nLo]
      rw [eqPt_appendB, eqPt_appendB, eqPt_appendB, h1, h2, bitsF_length]
      simp only [List.take_take, List.drop_take, Nat.min_eq_left (by omega : 1 ≤ 1 + nLo),
        Nat.min_eq_left (by omega : 1 + nLo ≤ 6 + nLo), min_self,
        show 1 + nLo - 1 = nLo by omega, show 6 + nLo - (1 + nLo) = 5 by omega, C44.eqPt_bitsF']
      ring
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [hterm c u m l]; ring
  -- Component 2 (`spBotWtYCont`)
  have hY :
      eqAtF (ptK.drop 12) 0 * contShiftF SPB.contRowsB (ptK.take 12) ((pt.drop 1).take 12) *
        ∑ c ∈ range 2, eqPt (bitsF c 1) (pt.take 1) *
          ∑ l ∈ range 25, eqPt (bitsF (125 + l) 8) (pt.drop 13) * SPB.encK wtK l c =
      SPB.spBotWtYCont claim.dec k pt := by
    unfold SPB.spBotWtYCont; dsimp only
    rw [contShiftF_eq 12 SPB.contRowsB_nodup SPB.contRowsB_bounds]
    rw [Finset.mul_sum (s := range 2)]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum (s := range (2 ^ 12)), Finset.sum_mul]; refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.mul_sum (s := range 25), Finset.mul_sum (s := range 25)]; refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : (bitsF c 1 ++ bitsF k' 12 : List E2).length = 13 := by simp
    rw [eqPt_appendB, eqPt_appendB, h1, bitsF_length]
    simp only [List.take_take, List.drop_take, Nat.min_eq_left (by decide : 1 ≤ 13),
      show 13 - 1 = 12 from rfl, C44.eqPt_bitsF', min_self]
    ring
  -- Helper for Stream0 & Stream1
  have hStream : ∀ (slot b N : ℕ), N ≤ 2 ^ 11 →
      eqAtF (ptK.drop 12) 0 * eqAtF ((ptK.take 12).drop 11) b * eqPt (bitsF slot 5) (pt.drop 16) *
        (eqPt (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, C44.cmTab ((ptK.take 12).take 11) [] ((pt.drop 1).take 15) N 1 (4 * l) * SPB.encK wtK l 0) +
         eqPt (bitsF 1 1) (pt.take 1) * (∑ l ∈ range 17, C44.cmTab ((ptK.take 12).take 11) [] ((pt.drop 1).take 15) N 1 (4 * l) * SPB.encK wtK l 1)) =
      ∑ c ∈ range 2, ∑ x ∈ range N, ∑ l ∈ range 17,
        (eqAtF (ptK.drop 12) 0 * eqAtF (ptK.take 12) (2048 * b + x) * SPB.encK wtK l c) *
        eqPt (bitsF c 1 ++ bitsF (17 * x + l) 15 ++ bitsF slot 5) pt := by
    intro slot b N hN
    have h2 : eqPt (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, C44.cmTab ((ptK.take 12).take 11) [] ((pt.drop 1).take 15) N 1 (4 * l) * SPB.encK wtK l 0) +
        eqPt (bitsF 1 1) (pt.take 1) * (∑ l ∈ range 17, C44.cmTab ((ptK.take 12).take 11) [] ((pt.drop 1).take 15) N 1 (4 * l) * SPB.encK wtK l 1) =
        ∑ c ∈ range 2, eqPt (bitsF c 1) (pt.take 1) *
          ∑ l ∈ range 17, C44.cmTab ((ptK.take 12).take 11) [] ((pt.drop 1).take 15) N 1 (4 * l) * SPB.encK wtK l c := by
      symm; rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [cmTab_lane, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : x < 2 ^ 11 := lt_of_lt_of_le (Finset.mem_range.1 hx) hN
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : (bitsF c 1 ++ bitsF (17 * x + l) 15 : List E2).length = 16 := by simp
    rw [eqPt_appendB, eqPt_appendB, h1, bitsF_length,
      eqAtF_r12_split (ptK.take 12) (List.length_take_le 12 ptK) b x hx']
    simp only [List.take_take, List.drop_take, Nat.min_eq_left (by decide : 1 ≤ 16),
      show 16 - 1 = 15 from rfl, C44.eqPt_bitsF', min_self]
    ring
  -- Helper for X0 & X1
  have hX : ∀ (baseChunk copyBit : ℕ), copyBit < 2 →
      eqAtF (ptK.drop 12) 0 * xChunkFactor (ptK.take 12) ((pt.drop 1).take 9) baseChunk *
        eqPt (bitsF copyBit 1) ((pt.drop 10).take 1) *
        (eqPt (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, eqPt (bitsF (992 + l) 10) (pt.drop 11) * SPB.encK wtK l 0) +
         eqPt (bitsF 1 1) (pt.take 1) * (∑ l ∈ range 17, eqPt (bitsF (992 + l) 10) (pt.drop 11) * SPB.encK wtK l 1)) =
      SPB.spBotWtX baseChunk copyBit claim.dec k pt := by
    intro baseChunk copyBit hcb
    unfold SPB.spBotWtX; dsimp only
    rw [xChunkFactor_eq]
    have h2 : eqPt (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, eqPt (bitsF (992 + l) 10) (pt.drop 11) * SPB.encK wtK l 0) +
        eqPt (bitsF 1 1) (pt.take 1) * (∑ l ∈ range 17, eqPt (bitsF (992 + l) 10) (pt.drop 11) * SPB.encK wtK l 1) =
        ∑ c ∈ range 2, eqPt (bitsF c 1) (pt.take 1) *
          ∑ l ∈ range 17, eqPt (bitsF (992 + l) 10) (pt.drop 11) * SPB.encK wtK l c := by
      symm; rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [h2, Finset.mul_sum (s := range 2)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum (s := range 512), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j' hj' => ?_
    have hj'' := Finset.mem_range.1 hj'
    by_cases h60 : 60 ≤ j'
    · rw [ite_eq_left h60, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ite_eq_left h60]
      have hbits10 : (bitsF (j' + 512 * copyBit) 10 : List E2) = bitsF j' 9 ++ bitsF copyBit 1 := by
        have h9 : ∀ n m, (bitsF n (m + 1) : List E2) = (if n % 2 = 1 then 1 else 0) :: bitsF (n / 2) m := fun _ _ => rfl
        have hsplit : ∀ (d x b : ℕ), x < 2 ^ d →
            (bitsF (x + 2 ^ d * b) (d + 1) : List E2) = bitsF x d ++ bitsF b 1 := by
          intro d
          induction d with
          | zero =>
            intro x b hx; have : x = 0 := by omega
            subst this; simp [bitsF]
          | succ d ih =>
            intro x b hx
            have hmod : (x + 2 ^ (d + 1) * b) % 2 = x % 2 := by
              rw [pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
            have hdiv : (x + 2 ^ (d + 1) * b) / 2 = x / 2 + 2 ^ d * b := by
              rw [pow_succ', mul_assoc, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
            show (if (x + 2 ^ (d + 1) * b) % 2 = 1 then (1 : E2) else 0) ::
                bitsF ((x + 2 ^ (d + 1) * b) / 2) (d + 1) =
              (if x % 2 = 1 then (1 : E2) else 0) :: (bitsF (x / 2) d ++ bitsF b 1)
            rw [hmod, hdiv, ih (x / 2) b (by omega)]
        exact hsplit 9 j' copyBit hj''
      rw [hbits10, ← List.append_assoc]
      have h1 : ((bitsF c 1 ++ bitsF j' 9) ++ bitsF copyBit 1 : List E2).length = 11 := by simp
      have h2' : (bitsF c 1 ++ bitsF j' 9 : List E2).length = 10 := by simp
      rw [eqPt_appendB, eqPt_appendB, eqPt_appendB, h1, h2', bitsF_length]
      simp only [List.take_take, List.drop_take, Nat.min_eq_left (by decide : 1 ≤ 10),
        Nat.min_eq_left (by decide : 10 ≤ 11), show 10 - 1 = 9 from rfl, show 11 - 10 = 1 from rfl,
        C44.eqPt_bitsF', min_self]
      ring
    · rw [ite_eq_right h60, mul_zero, zero_mul, zero_mul]
      symm; exact Finset.sum_eq_zero fun l _ => by rw [ite_eq_right h60, zero_mul]
  -- Assemble all 6 terms from `spFrobWtB_botF`
  unfold spFrobWtB_botF SPB.spFrobWtB_bot
  dsimp only
  simp only [toE2_add']
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_
  · -- 1. Hi5
    rw [← hHi5]
    have hlenK : ptK.length = claim.point.length := by simp [ptK, KClaimF.dec]
    simp only [toE2_mul', toE2_eqPtF, toE2_eqMask29, List.map_take, List.map_drop, hptK, map_toE2_ofE2,
      List.length_take, List.length_map, hlenK]
    refine congrArg₂ (· * ·) rfl ?_
    rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, coe_tE, toE2_eqPtF, hbf, List.map_take, map_toE2_ofE2]
    refine congrArg₂ (· * ·) rfl ?_
    rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, coe_tE, toE2_eqAtF, List.map_drop, hptK]
    refine congrArg₂ (· * ·) rfl ?_
    rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, coe_tE, toE2_eqPtF, hbf, List.map_drop, map_toE2_ofE2, toE2_encKF, hwtK]
  · -- 2. YCont
    rw [← hY, toE2_mul', toE2_mul', toE2_eqAtF, List.map_drop, hptK]
    have hcs : FE2.toE2 (contShiftFast SPB.contRowsB ((claim.point.map (invFrobFE2 k.1)).take 12)
        (((pt.map FE2.ofE2).drop 1).take 12)) =
        contShiftF SPB.contRowsB (ptK.take 12) ((pt.drop 1).take 12) := by
      rw [contShiftFast_eq, ← coe_tE, map_contShiftF, coe_tE, List.map_take, List.map_take,
        List.map_drop, hptK, map_toE2_ofE2]
    rw [hcs]
    refine congrArg₂ (· * ·) rfl ?_
    rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, coe_tE, toE2_eqPtF, hbf, List.map_take, map_toE2_ofE2]
    refine congrArg₂ (· * ·) rfl ?_
    rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, coe_tE, toE2_eqPtF, hbf, List.map_drop, map_toE2_ofE2, toE2_encKF, hwtK]
  · -- 3. Stream1
    unfold SPB.spBotWtStream1; dsimp only
    have hs1 := hStream 30 0 1590 (by norm_num)
    simp only [Nat.mul_zero, Nat.zero_add] at hs1
    rw [← hs1]
    simp only [toE2_mul', toE2_add', toE2_eqAtF, toE2_eqPtF, hbf, List.map_drop, List.map_take, hptK, map_toE2_ofE2]
    refine congrArg₂ (· * ·) rfl
      (congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl ?_) (congrArg₂ (· * ·) rfl ?_))
    · rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.1 hl
      rw [map_mul, coe_tE, cmTabF_spec _ _ _ _ _ _ (by omega), toE2_encKF, hwtK]
      simp only [List.map_take, List.map_drop, List.map_nil, hptK, map_toE2_ofE2]
    · rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.1 hl
      rw [map_mul, coe_tE, cmTabF_spec _ _ _ _ _ _ (by omega), toE2_encKF, hwtK]
      simp only [List.map_take, List.map_drop, List.map_nil, hptK, map_toE2_ofE2]
  · -- 4. Stream0
    unfold SPB.spBotWtStream0; dsimp only
    have hs0 := hStream 29 1 1163 (by norm_num)
    simp only [Nat.mul_one] at hs0
    rw [← hs0]
    simp only [toE2_mul', toE2_add', toE2_eqAtF, toE2_eqPtF, hbf, List.map_drop, List.map_take, hptK, map_toE2_ofE2]
    refine congrArg₂ (· * ·) rfl
      (congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl ?_) (congrArg₂ (· * ·) rfl ?_))
    · rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.1 hl
      rw [map_mul, coe_tE, cmTabF_spec _ _ _ _ _ _ (by omega), toE2_encKF, hwtK]
      simp only [List.map_take, List.map_drop, List.map_nil, hptK, map_toE2_ofE2]
    · rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.1 hl
      rw [map_mul, coe_tE, cmTabF_spec _ _ _ _ _ _ (by omega), toE2_encKF, hwtK]
      simp only [List.map_take, List.map_drop, List.map_nil, hptK, map_toE2_ofE2]
  · -- 5. X1
    rw [← hX 12 1 (by decide)]
    simp only [toE2_mul', toE2_add', toE2_eqAtF, toE2_eqPtF, toE2_xChunkFactor, hbf,
      List.map_drop, List.map_take, hptK, map_toE2_ofE2]
    refine congrArg₂ (· * ·) rfl
      (congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl ?_) (congrArg₂ (· * ·) rfl ?_))
    · rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, coe_tE, toE2_eqPtF, hbf, List.map_drop, map_toE2_ofE2, toE2_encKF, hwtK]
    · rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, coe_tE, toE2_eqPtF, hbf, List.map_drop, map_toE2_ofE2, toE2_encKF, hwtK]
  · -- 6. X0
    rw [← hX 25 0 (by decide)]
    simp only [toE2_mul', toE2_add', toE2_eqAtF, toE2_eqPtF, toE2_xChunkFactor, hbf,
      List.map_drop, List.map_take, hptK, map_toE2_ofE2]
    refine congrArg₂ (· * ·) rfl
      (congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl ?_) (congrArg₂ (· * ·) rfl ?_))
    · rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, coe_tE, toE2_eqPtF, hbf, List.map_drop, map_toE2_ofE2, toE2_encKF, hwtK]
    · rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, coe_tE, toE2_eqPtF, hbf, List.map_drop, map_toE2_ofE2, toE2_encKF, hwtK]

end Lvm6.V
