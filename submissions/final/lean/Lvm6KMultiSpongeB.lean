-- Unpacked multi-segment (D = 4, S = 6, slotBits = 8, packBits = 0) Keccak sponge batch (`spCaller6Multi`)
-- with `MITM-TOP` 2-round top layer + 2 standard `080` layers (`3` layers total) and Direct-Frobenius
-- opening (`spFrobWtB slotOff`), plus its schedule `Follows` and `Stmt.noCommit` proofs. Purely Shape-B-local.
import Lvm6KMultiLayerB
import Lvm6QKFollow
import Lvm6TowerBridge
import Lvm6KBridge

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

/-! ## The `GF(2^32)` `encode^T` sponge input end (`9` plain `(c, slot)` rounds, `E(31)`, 32 slices) -/

/-- Closed-form polynomial-basis sponge input-end weight of bit `z < 64` at slot point `ϱs`
(slots `25*m + l`, `m < 6`). -/
def spWtB {F : Type} [Field F] (rseg w ϱs : List F) (z : ℕ) : F :=
  ∑ m ∈ range 6, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱs (25 * m + l) * w.getD (64 * l + z) 0

/-- Closed-form `GF(2^32)` `encode^T` sponge input-end weight of `Subfield32` basis bit `b < 32`
at `(rc :: ϱs)` (length 9: `rc` is the limb-bit challenge, `ϱs` is the 8-bit slot challenge). -/
def spWt32B {F : Type} [Field F] (rseg w lv : List F) (b : ℕ) : F :=
  ∑ c ∈ range 2, eqAtF [lv.headD 0] c * encodeTW (spWtB rseg w lv.tail) c b

/-- 7/8 row-chunk inner-product mask on 3 bits (`x_hi < 7`): `Σ_{u < 7} eq(a, u) · eq(b, u)`. -/
def eqMask7 {F : Type} [Field F] (a b : List F) : F :=
  ∑ u ∈ range 7, eqAtF a u * eqAtF b u

/-- Closed-form `GF(2^32)` `encode^T` sponge input-end weight of `Subfield32` basis bit `b < 32`
at 12-coordinate `lv = rc :: (r_hi ++ slot)` (`rc`: limb, `r_hi`: 3 high row bits, `slot`: 8 slot bits). -/
def spWt32B7 {F : Type} [Field F] (h : ℕ) (point w lv : List F) (b : ℕ) : F :=
  eqMask7 ((point.take h).drop (h - 3)) ((lv.drop 1).take 3) *
    spWt32B (point.drop h) w (lv.headD 0 :: lv.drop 4) b

/-- 32 `Subfield32` basis-bit slices hold of a `GF(2^32)` stack `q32` on `n` variables at point `pt`. -/
def SlicesTrue32 (n : ℕ) (q32 : ℕ → K) (pt s : List E2) : Prop :=
  pt.length = n ∧ s.length = 32 ∧
    ∀ b : Fin 32, s.getD b.1 0 = ∑ idx ∈ range (2 ^ n), eqAtF pt idx * bitOf32 (q32 idx) b

section EndB

variable (h : ℕ)

theorem statesB_4 (col : ℕ → K) (m x : ℕ) {j : ℕ} (hj : j < 1600) :
    statesOfB (inState h col) 4 m x j =
      (col (x + 2 ^ h * (25 * m + j / 64))).toBitVec.getLsbD (j % 64) := by
  show sbit (inState h col m x) j = _
  rw [sbit, lane_inState _ _ _ _ (by omega)]
  rfl

/-- `Subfield32` slice `b` of limb `c ∈ {0, 1}` of `(o, x_hi)` at the low `h - 3` instance coordinates `aLo`. -/
def sliceMle32B (q32 : ℕ → K) (aLo : List E2) (o xHi c : ℕ) (b : Fin 32) : E2 :=
  ∑ xLo ∈ range (2 ^ (h - 3)),
    eqAtF aLo xLo * bitOf32 (q32 (2 * (xLo + 2 ^ (h - 3) * xHi + 2 ^ h * o) + c)) b

/-- The unpacked claim at depth 4 on segment `m` and instance `x`. -/
def GinFB (col : ℕ → K) (claim : KClaim E2) (m x : ℕ) : E2 :=
  ∑ j ∈ range 1600, claim.weights.getD j 0 *
    bitF ((col (x + 2 ^ h * (25 * m + j / 64))).toBitVec.getLsbD (j % 64))

theorem GinFB_eq (col : ℕ → K) (claim : KClaim E2) (m x : ℕ) :
    GinFB h col claim m x = ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
      bitF ((col (x + 2 ^ h * (25 * m + l))).toBitVec.getLsbD z) := by
  rw [GinFB, show 1600 = 25 * 64 from rfl, sum_range_mulK 25 64]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]

/-- Polynomial-basis slot weight for 6 segments (`0 ≤ o < 150`, `z < 64`). -/
def slotWtB (rseg w : List E2) (o z : ℕ) : E2 :=
  if o < 150 ∧ z < 64 then eqAtF rseg (o / 25) * w.getD (64 * (o % 25) + z) 0 else 0

/-- `encode^T` slot-and-limb weight for `u = 2 * o + c < 512`, `b < 32`. -/
def slotWt32B (rseg w : List E2) (u b : ℕ) : E2 :=
  encodeTW (slotWtB rseg w (u / 2)) (u % 2) b

/-- Masked 12-bit weight for `u = 16 * o + 2 * xHi + c < 4096` (`xHi < 7`). -/
def slotWt32B7 (rHi rseg w : List E2) (u b : ℕ) : E2 :=
  if (u / 2) % 8 < 7 then eqAtF rHi ((u / 2) % 8) * slotWt32B rseg w (2 * (u / 16) + u % 2) b else 0

/-- `encode^T` 7/8-masked weights extended over the 12 `(c, xHi, slot)` bits. -/
def WsFB32 (claim : KClaim E2) (b : ℕ) (pt : List E2) : E2 :=
  ∑ u ∈ range (2 ^ 12), eqAtF pt u *
    slotWt32B7 ((claim.point.take h).drop (h - 3)) (claim.point.drop h) claim.weights u b

/-- `Subfield32` slice `b` at low instance point `aLo`, extended over the 12 `(c, xHi, slot)` bits. -/
def QsFB32 (q32 : ℕ → K) (aLo : List E2) (b : Fin 32) (pt : List E2) : E2 :=
  ∑ u ∈ range (2 ^ 12), eqAtF pt u * sliceMle32B h q32 aLo (u / 16) ((u / 2) % 8) (u % 2) b

/-- The 12 `(c, xHi, slot)` rounds' family over 32 `Subfield32` basis slices. -/
def FsFB32 (q32 : ℕ → K) (claim : KClaim E2) (acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ ∑ b : Fin 32,
    WsFB32 h claim b.1 pt * QsFB32 h q32 (claim.point.take (h - 3)) b pt) 12 acc

theorem FsFB32_plain {β : Type} (qk : β → ℕ → K) (claim : KClaim E2) :
    PlainFamilyF (fun q acc ↦ FsFB32 h (qk q) claim acc) 2 12 :=
  cube_plainFamilyF (fun q pt ↦ ∑ b : Fin 32,
      WsFB32 h claim b.1 pt * QsFB32 h (qk q) (claim.point.take (h - 3)) b pt) 12
    fun _ pre post ↦ PolyLEF.sum _ fun _ _ ↦ polyLEF_mle_mul _ _ _ _ pre post

private theorem eqAtF_cons_two_mul (rc : E2) (slot : List E2) (o c : ℕ) (hc : c < 2) :
    eqAtF (rc :: slot) (2 * o + c) = eqAtF [rc] c * eqAtF slot o := by
  have h1 : (2 * o + c) / 2 = o := by omega
  have h2 : (2 * o + c) % 2 = c := by omega
  rw [eqAtF_succ, h1, h2]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> simp [eqAtF]

private theorem eqAtF_split12 (rc : E2) (rHi slot : List E2) (hr : rHi.length = 3)
    (o xHi c : ℕ) (hx : xHi < 8) (hc : c < 2) :
    eqAtF (rc :: (rHi ++ slot)) (16 * o + 2 * xHi + c) =
      eqAtF [rc] c * (eqAtF rHi xHi * eqAtF slot o) := by
  have h2 : 16 * o + 2 * xHi + c = 2 * (8 * o + xHi) + c := by ring
  rw [h2, eqAtF_cons_two_mul rc (rHi ++ slot) (8 * o + xHi) c hc,
    eqAtF_append, hr, eqAtF_mod rHi, hr, show (2 : ℕ) ^ 3 = 8 from rfl,
    show (8 * o + xHi) / 8 = o by omega, show (8 * o + xHi) % 8 = xHi by omega]

theorem FsFB32_nil (hh : 3 ≤ h) (q32 : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    (hlow : ∀ idx < 2 ^ (h + 9), q32 idx ∈ Lvm6.Subfield32.low) :
    FsFB32 h q32 claim [] =
      claimSumB (statesOfB (inState h (unpackStack32 q32)) 4) h claim.point claim.weights := by
  have ha : (claim.point.take h).length = h := by simp [hshape.1]
  have haLo : (claim.point.take (h - 3)).length = h - 3 := by simp [hshape.1]; omega
  have hpow : 2 ^ h = 8 * 2 ^ (h - 3) := two_pow_eq_eight_mul hh
  have h7 : 2 ^ h = 7 * 2 ^ (h - 3) + 2 ^ (h - 3) := two_pow_eq_seven_add hh
  have htake : claim.point.take (h - 3) = (claim.point.take h).take (h - 3) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [FsFB32, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 12), ∑ b : Fin 32, WsFB32 h claim b.1 (bitsF u 12) *
        QsFB32 h q32 (claim.point.take (h - 3)) b (bitsF u 12) =
      ∑ b : Fin 32, slotWt32B7 ((claim.point.take h).drop (h - 3)) (claim.point.drop h) claim.weights u b.1 *
        sliceMle32B h q32 (claim.point.take (h - 3)) (u / 16) ((u / 2) % 8) (u % 2) b := fun u hu ↦
    Finset.sum_congr rfl fun b _ ↦ by
      rw [WsFB32, QsFB32, sum_eqAtF_bitsF (Finset.mem_range.1 hu), sum_eqAtF_bitsF (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu, show (2 : ℕ) ^ 12 = 256 * 16 from rfl, sum_range_mulK 256 16]
  have hreidx : ∀ o ∈ range 256,
      ∑ v ∈ range 16, ∑ b : Fin 32,
        slotWt32B7 ((claim.point.take h).drop (h - 3)) (claim.point.drop h) claim.weights (16 * o + v) b.1 *
          sliceMle32B h q32 (claim.point.take (h - 3)) ((16 * o + v) / 16) (((16 * o + v) / 2) % 8) ((16 * o + v) % 2) b =
      ∑ x ∈ range (7 * 2 ^ (h - 3)), eqAtF (claim.point.take h) x *
        ∑ z ∈ range 64, slotWtB (claim.point.drop h) claim.weights o z *
          bitF ((unpackStack32 q32 (x + 2 ^ h * o)).toBitVec.getLsbD z) := by
    intro o ho
    have ho' := Finset.mem_range.1 ho
    rw [show (16 : ℕ) = 8 * 2 from rfl, sum_range_mulK 8 2, show (8 : ℕ) = 7 + 1 from rfl,
      Finset.sum_range_add]
    have h7zero : ∑ k ∈ range 1, ∑ c ∈ range 2, ∑ b : Fin 32,
        slotWt32B7 ((claim.point.take h).drop (h - 3)) (claim.point.drop h) claim.weights
          (16 * o + (2 * (7 + k) + c)) b.1 *
          sliceMle32B h q32 (claim.point.take (h - 3)) ((16 * o + (2 * (7 + k) + c)) / 16)
            (((16 * o + (2 * (7 + k) + c)) / 2) % 8) ((16 * o + (2 * (7 + k) + c)) % 2) b = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hk' := Finset.mem_range.1 hk
      have hc' := Finset.mem_range.1 hc
      rw [slotWt32B7, show ((16 * o + (2 * (7 + k) + c)) / 2) % 8 = 7 by omega, if_neg (by omega), zero_mul]
    rw [h7zero, add_zero, sum_range_mulK 7 (2 ^ (h - 3))]
    refine Finset.sum_congr rfl fun xHi hxHi ↦ ?_
    have hxHi' := Finset.mem_range.1 hxHi
    have hstep1 : ∑ c ∈ range 2, ∑ b : Fin 32,
          slotWt32B7 ((claim.point.take h).drop (h - 3)) (claim.point.drop h) claim.weights
            (16 * o + (2 * xHi + c)) b.1 *
            sliceMle32B h q32 (claim.point.take (h - 3)) ((16 * o + (2 * xHi + c)) / 16)
              (((16 * o + (2 * xHi + c)) / 2) % 8) ((16 * o + (2 * xHi + c)) % 2) b =
        ∑ xLo ∈ range (2 ^ (h - 3)), eqAtF (claim.point.take h) (2 ^ (h - 3) * xHi + xLo) *
          ∑ c ∈ range 2, ∑ b : Fin 32,
            encodeTW (slotWtB (claim.point.drop h) claim.weights o) c b.1 *
              bitOf32 (if c = 0 then q32 (2 * (2 ^ (h - 3) * xHi + xLo + 2 ^ h * o))
                else q32 (2 * (2 ^ (h - 3) * xHi + xLo + 2 ^ h * o) + 1)) b := by
      have hin : ∀ c ∈ range 2, ∑ b : Fin 32,
          slotWt32B7 ((claim.point.take h).drop (h - 3)) (claim.point.drop h) claim.weights
            (16 * o + (2 * xHi + c)) b.1 *
            sliceMle32B h q32 (claim.point.take (h - 3)) ((16 * o + (2 * xHi + c)) / 16)
              (((16 * o + (2 * xHi + c)) / 2) % 8) ((16 * o + (2 * xHi + c)) % 2) b =
          ∑ xLo ∈ range (2 ^ (h - 3)), eqAtF (claim.point.take h) (2 ^ (h - 3) * xHi + xLo) *
            ∑ b : Fin 32, encodeTW (slotWtB (claim.point.drop h) claim.weights o) c b.1 *
              bitOf32 (if c = 0 then q32 (2 * (2 ^ (h - 3) * xHi + xLo + 2 ^ h * o))
                else q32 (2 * (2 ^ (h - 3) * xHi + xLo + 2 ^ h * o) + 1)) b := by
        intro c hc
        have hc' := Finset.mem_range.1 hc
        have hd16 : (16 * o + (2 * xHi + c)) / 16 = o := by omega
        have hx8 : ((16 * o + (2 * xHi + c)) / 2) % 8 = xHi := by omega
        have hm2 : (16 * o + (2 * xHi + c)) % 2 = c := by omega
        simp only [slotWt32B7, slotWt32B, sliceMle32B, hd16, hx8, hm2, hxHi', ite_true,
          show (2 * o + c) / 2 = o by omega, show (2 * o + c) % 2 = c by omega, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xLo hxLo ↦ ?_
        have hxLo' := Finset.mem_range.1 hxLo
        have heq : eqAtF (claim.point.take h) (2 ^ (h - 3) * xHi + xLo) =
            eqAtF (claim.point.take (h - 3)) xLo * eqAtF ((claim.point.take h).drop (h - 3)) xHi := by
          conv_lhs => rw [← List.take_append_drop (h - 3) (claim.point.take h), ← htake]
          rw [eqAtF_append, haLo, eqAtF_mod (claim.point.take (h - 3)), haLo,
            Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (h - 3)), Nat.div_eq_of_lt hxLo', zero_add,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxLo']
        rw [heq]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have harg : xLo + 2 ^ (h - 3) * xHi + 2 ^ h * o = 2 ^ (h - 3) * xHi + xLo + 2 ^ h * o := by ring
        rw [harg]
        rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> simp <;> ring
      rw [Finset.sum_congr rfl hin, Finset.sum_comm]
      refine Finset.sum_congr rfl fun xLo _ ↦ (Finset.mul_sum ..).symm
    rw [hstep1]
    refine Finset.sum_congr rfl fun xLo hxLo ↦ congrArg (HMul.hMul _) ?_
    have hxLo' := Finset.mem_range.1 hxLo
    have hxlt : 2 ^ (h - 3) * xHi + xLo < 2 ^ h := by
      have : 2 ^ (h - 3) * xHi + xLo < 2 ^ (h - 3) * (xHi + 1) := by nlinarith
      have : 2 ^ (h - 3) * (xHi + 1) ≤ 8 * 2 ^ (h - 3) := by nlinarith
      omega
    have hlt0 : 2 * (2 ^ (h - 3) * xHi + xLo + 2 ^ h * o) < 2 ^ (h + 9) := by
      rw [pow_add]; nlinarith [Nat.two_pow_pos h]
    have hlt1 : 2 * (2 ^ (h - 3) * xHi + xLo + 2 ^ h * o) + 1 < 2 ^ (h + 9) := by
      rw [pow_add]; nlinarith [Nat.two_pow_pos h]
    exact (sum_bitF_unpack_eq_encodeTW (slotWtB (claim.point.drop h) claim.weights o)
      (hlow _ hlt0) (hlow _ hlt1)).symm
  rw [Finset.sum_congr rfl hreidx, show (256 : ℕ) = 6 * 25 + 106 from rfl, Finset.sum_range_add,
    sum_range_mulK 6 25]
  have hzero : ∑ r ∈ range 106, ∑ x ∈ range (7 * 2 ^ (h - 3)), eqAtF (claim.point.take h) x *
      ∑ z ∈ range 64, slotWtB (claim.point.drop h) claim.weights (6 * 25 + r) z *
        bitF ((unpackStack32 q32 (x + 2 ^ h * (6 * 25 + r))).toBitVec.getLsbD z) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun x _ ↦ by
      rw [Finset.sum_eq_zero (fun z _ ↦ by rw [slotWtB, ite_eq_right (by omega), zero_mul]), mul_zero]
  rw [hzero, add_zero, claimSumB, show 2 ^ (h + 3) = 8 * 2 ^ h by rw [pow_add]; ring,
    sum_range_mulK 8 (2 ^ h), show (8 : ℕ) = 6 + 2 by rfl, Finset.sum_range_add]
  have hzeroM : ∑ m ∈ range 2, ∑ x ∈ range (2 ^ h),
      (if activeZB h (2 ^ h * (6 + m) + x) then
        eqAtF claim.point (2 ^ h * (6 + m) + x) *
          ∑ j ∈ range 1600, claim.weights.getD j 0 *
            bitF (statesOfB (inState h (unpackStack32 q32)) 4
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
            bitF (statesOfB (inState h (unpackStack32 q32)) 4
              ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
      else 0) =
      (∑ x ∈ range (7 * 2 ^ (h - 3)),
        if activeZB h (2 ^ h * m + x) then
          eqAtF claim.point (2 ^ h * m + x) *
            ∑ j ∈ range 1600, claim.weights.getD j 0 *
              bitF (statesOfB (inState h (unpackStack32 q32)) 4
                ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
        else 0) +
      (∑ x ∈ range (2 ^ (h - 3)),
        if activeZB h (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) then
          eqAtF claim.point (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) *
            ∑ j ∈ range 1600, claim.weights.getD j 0 *
              bitF (statesOfB (inState h (unpackStack32 q32)) 4
                ((2 ^ h * m + (7 * 2 ^ (h - 3) + x)) / 2 ^ h)
                ((2 ^ h * m + (7 * 2 ^ (h - 3) + x)) % 2 ^ h) j)
        else 0) :=
    (congrArg (fun n ↦ ∑ x ∈ range n,
      if activeZB h (2 ^ h * m + x) then
        eqAtF claim.point (2 ^ h * m + x) *
          ∑ j ∈ range 1600, claim.weights.getD j 0 *
            bitF (statesOfB (inState h (unpackStack32 q32)) 4
              ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
      else 0) h7).trans (Finset.sum_range_add _ _ _)
  rw [hsplitM]
  have hhiM : ∑ x ∈ range (2 ^ (h - 3)),
      (if activeZB h (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) then
        eqAtF claim.point (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) *
          ∑ j ∈ range 1600, claim.weights.getD j 0 *
            bitF (statesOfB (inState h (unpackStack32 q32)) 4
              ((2 ^ h * m + (7 * 2 ^ (h - 3) + x)) / 2 ^ h)
              ((2 ^ h * m + (7 * 2 ^ (h - 3) + x)) % 2 ^ h) j)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hmod : (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) % 2 ^ h = 7 * 2 ^ (h - 3) + x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact if_neg (fun hc ↦ by have := hc.2; omega)
  rw [hhiM, add_zero]
  have hR : ∀ x ∈ range (7 * 2 ^ (h - 3)),
      (if activeZB h (2 ^ h * m + x) then
        eqAtF claim.point (2 ^ h * m + x) *
          ∑ j ∈ range 1600, claim.weights.getD j 0 *
            bitF (statesOfB (inState h (unpackStack32 q32)) 4
              ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
      else 0) =
      eqAtF (claim.point.drop h) m * (eqAtF (claim.point.take h) x * GinFB h (unpackStack32 q32) claim m x) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hxlt : x < 2 ^ h := by omega
    have hd : (2 ^ h * m + x) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hxlt, zero_add]
    have hmod : (2 ^ h * m + x) % 2 ^ h = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxlt]
    rw [if_pos (show activeZB h (2 ^ h * m + x) from ⟨by omega, by omega⟩), hd, hmod]
    conv_lhs => rw [← List.take_append_drop h claim.point]
    rw [eqAtF_append, ha, hd, eqAtF_mod (claim.point.take h), ha, hmod]
    have hGin : ∑ j ∈ range 1600, claim.weights.getD j 0 *
        bitF (statesOfB (inState h (unpackStack32 q32)) 4 m x j) = GinFB h (unpackStack32 q32) claim m x :=
      Finset.sum_congr rfl fun j hj ↦ by rw [statesB_4 h (unpackStack32 q32) m x (Finset.mem_range.1 hj)]
    rw [hGin]
    ring
  symm
  rw [Finset.sum_congr rfl hR]
  simp only [GinFB_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [slotWtB, ite_eq_left (show 25 * m + l < 150 ∧ z < 64 by omega),
    show (25 * m + l) / 25 = m by omega, show (25 * m + l) % 25 = l by omega]
  ring

theorem spWtB_eq (claim : KClaim E2) (slot : List E2) {z : ℕ} (hz : z < 64) :
    spWtB (claim.point.drop h) claim.weights slot z =
      ∑ o ∈ range (2 ^ 8), eqAtF slot o * slotWtB (claim.point.drop h) claim.weights o z := by
  rw [show 2 ^ 8 = 6 * 25 + 106 from rfl, Finset.sum_range_add, sum_range_mulK 6 25]
  have hzero : ∑ r ∈ range 106, eqAtF slot (6 * 25 + r) *
      slotWtB (claim.point.drop h) claim.weights (6 * 25 + r) z = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [slotWtB, ite_eq_right (by omega), mul_zero]
  rw [hzero, add_zero, spWtB]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [slotWtB, ite_eq_left (show 25 * m + l < 150 ∧ z < 64 by omega),
    show (25 * m + l) / 25 = m by omega, show (25 * m + l) % 25 = l by omega]
  ring

theorem spWt32B7_eq (claim : KClaim E2) {lv : List E2} (hlv : lv.length = 12) (b : ℕ) :
    spWt32B7 h claim.point claim.weights lv b = WsFB32 h claim b lv := by
  cases lv with
  | nil => simp at hlv
  | cons rc rest =>
    have hrest : rest.length = 11 := by simpa using hlv
    let rHi := rest.take 3
    let slot := rest.drop 3
    have hrHi : rHi.length = 3 := by simp [rHi, hrest]
    have hslot : slot.length = 8 := by simp [slot, hrest]
    have hsplit : rest = rHi ++ slot := (List.take_append_drop 3 rest).symm
    have hd1 : ((rc :: rest).drop 1).take 3 = rHi := rfl
    have hd4 : (rc :: rest).drop 4 = slot := by simp [slot, List.drop_succ_cons]
    rw [WsFB32, hsplit, show (2 : ℕ) ^ 12 = 256 * 16 from rfl, sum_range_mulK 256 16]
    have h16 : ∀ o ∈ range 256,
        ∑ v ∈ range 16, eqAtF (rc :: (rHi ++ slot)) (16 * o + v) *
          slotWt32B7 ((claim.point.take h).drop (h - 3)) (claim.point.drop h) claim.weights (16 * o + v) b =
        eqMask7 ((claim.point.take h).drop (h - 3)) rHi *
          (eqAtF slot o * ∑ c ∈ range 2, eqAtF [rc] c * slotWt32B (claim.point.drop h) claim.weights (2 * o + c) b) := by
      intro o _
      rw [show (16 : ℕ) = 8 * 2 from rfl, sum_range_mulK 8 2, show (8 : ℕ) = 7 + 1 from rfl,
        Finset.sum_range_add]
      have hz7 : ∑ k ∈ range 1, ∑ c ∈ range 2,
          eqAtF (rc :: (rHi ++ slot)) (16 * o + (2 * (7 + k) + c)) *
          slotWt32B7 ((claim.point.take h).drop (h - 3)) (claim.point.drop h) claim.weights
            (16 * o + (2 * (7 + k) + c)) b = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun c hc ↦ ?_
        have hk' := Finset.mem_range.1 hk
        have hc' := Finset.mem_range.1 hc
        rw [slotWt32B7, show ((16 * o + (2 * (7 + k) + c)) / 2) % 8 = 7 by omega, if_neg (by omega), mul_zero]
      rw [hz7, add_zero, eqMask7, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xHi hxHi ↦ ?_
      have hxHi' := Finset.mem_range.1 hxHi
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc' := Finset.mem_range.1 hc
      have heq : 16 * o + (2 * xHi + c) = 16 * o + 2 * xHi + c := by ring
      rw [heq, eqAtF_split12 rc rHi slot hrHi o xHi c (by omega) hc', slotWt32B7,
        show ((16 * o + 2 * xHi + c) / 2) % 8 = xHi by omega, if_pos hxHi',
        show (16 * o + 2 * xHi + c) / 16 = o by omega, show (16 * o + 2 * xHi + c) % 2 = c by omega]
      ring
    rw [Finset.sum_congr rfl h16, ← Finset.mul_sum, spWt32B7, ← hsplit, hd1, hd4, List.headD_cons]
    refine congrArg (HMul.hMul _) ?_
    rw [spWt32B, List.headD_cons, List.tail_cons]
    have hswap : ∑ o ∈ range 256, eqAtF slot o *
          ∑ c ∈ range 2, eqAtF [rc] c * slotWt32B (claim.point.drop h) claim.weights (2 * o + c) b =
        ∑ c ∈ range 2, eqAtF [rc] c *
          ∑ o ∈ range 256, eqAtF slot o * encodeTW (slotWtB (claim.point.drop h) claim.weights o) c b := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun o _ ↦ ?_
      have hc' := Finset.mem_range.1 hc
      rw [slotWt32B, show (2 * o + c) / 2 = o by omega, show (2 * o + c) % 2 = c by omega]
      ring
    rw [hswap]
    refine Finset.sum_congr rfl fun c _ ↦ congrArg (HMul.hMul _) ?_
    unfold encodeTW
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz' := Finset.mem_range.1 hz
    split_ifs
    · exact spWtB_eq h claim slot hz'
    · simp

theorem slices_eq32FB (hh : 3 ≤ h) (q32 : ℕ → K) {aLo lv : List E2} (ha : aLo.length = h - 3)
    (hlv : lv.length = 12) (b : Fin 32) :
    ∑ n ∈ range (2 ^ (h + 9)),
      eqAtF ([lv.headD 0] ++ aLo ++ (lv.drop 1).take 3 ++ lv.drop 4) n * bitOf32 (q32 n) b =
      QsFB32 h q32 aLo b lv := by
  have hpow : 2 ^ h = 8 * 2 ^ (h - 3) := two_pow_eq_eight_mul hh
  cases lv with
  | nil => simp at hlv
  | cons rc rest =>
    have hrest : rest.length = 11 := by simpa using hlv
    let rHi := rest.take 3
    let slot := rest.drop 3
    have hrHi : rHi.length = 3 := by simp [rHi, hrest]
    have hslot : slot.length = 8 := by simp [slot, hrest]
    have hsplit : rest = rHi ++ slot := (List.take_append_drop 3 rest).symm
    have hd1 : ((rc :: rest).drop 1).take 3 = rHi := rfl
    have hd4 : (rc :: rest).drop 4 = slot := by simp [slot, List.drop_succ_cons]
    rw [hd1, hd4, List.headD_cons, QsFB32, hsplit,
      show 2 ^ (h + 9) = 256 * (8 * (2 ^ (h - 3) * 2)) by rw [pow_add, hpow]; ring,
      sum_range_mulK 256 (8 * (2 ^ (h - 3) * 2)),
      show (2 : ℕ) ^ 12 = 256 * 16 from rfl, sum_range_mulK 256 16]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [sum_range_mulK 8 (2 ^ (h - 3) * 2), show (16 : ℕ) = 8 * 2 from rfl, sum_range_mulK 8 2]
    refine Finset.sum_congr rfl fun xHi hxHi ↦ ?_
    have hxHi' := Finset.mem_range.1 hxHi
    rw [sum_range_mulK (2 ^ (h - 3)) 2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc' := Finset.mem_range.1 hc
    have heq : 16 * o + (2 * xHi + c) = 16 * o + 2 * xHi + c := by ring
    rw [heq, eqAtF_split12 rc rHi slot hrHi o xHi c hxHi' hc',
      show (16 * o + 2 * xHi + c) / 16 = o by omega,
      show ((16 * o + 2 * xHi + c) / 2) % 8 = xHi by omega,
      show (16 * o + 2 * xHi + c) % 2 = c by omega, sliceMle32B, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xLo hxLo ↦ ?_
    have hxLo' := Finset.mem_range.1 hxLo
    have hidx : 8 * (2 ^ (h - 3) * 2) * o + (2 ^ (h - 3) * 2 * xHi + (2 * xLo + c)) =
        2 * (xLo + 2 ^ (h - 3) * xHi + 2 ^ h * o) + c := by rw [hpow]; ring
    rw [hidx, List.singleton_append, List.cons_append, List.cons_append,
      eqAtF_cons_two_mul rc (aLo ++ rHi ++ slot) (xLo + 2 ^ (h - 3) * xHi + 2 ^ h * o) c hc']
    have hlen2 : (aLo ++ rHi).length = h := by simp [ha, hrHi]; omega
    have hltH : xLo + 2 ^ (h - 3) * xHi < 2 ^ h := by
      have : xLo + 2 ^ (h - 3) * xHi < 2 ^ (h - 3) * (xHi + 1) := by nlinarith
      have : 2 ^ (h - 3) * (xHi + 1) ≤ 8 * 2 ^ (h - 3) := by nlinarith
      omega
    rw [eqAtF_append, hlen2, eqAtF_mod (aLo ++ rHi), hlen2,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos h), Nat.div_eq_of_lt hltH, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltH,
      eqAtF_append, ha, eqAtF_mod aLo, ha,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos (h - 3)), Nat.div_eq_of_lt hxLo', zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxLo']
    ring

theorem final_sp32FB (hh : 3 ≤ h) (q32 : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    {lv slices : List E2} (hlv : lv.length = 12) (value : E2)
    (hs : SlicesTrue32 (h + 9) q32 ([lv.headD 0] ++ claim.point.take (h - 3) ++ (lv.drop 1).take 3 ++ lv.drop 4) slices)
    (hc : ∑ b ∈ range 32, spWt32B7 h claim.point claim.weights lv b * slices.getD b 0 =
        value) :
    value = FsFB32 h q32 claim lv := by
  have ha : (claim.point.take (h - 3)).length = h - 3 := by simp [hshape.1]; omega
  rw [FsFB32, cubeSumF_full _ hlv, ← hc, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [spWt32B7_eq h claim hlv b.1, hs.2.2 b, slices_eq32FB h hh q32 ha hlv b]

end EndB

/-! ## Direct-Frobenius sponge stack weight (`spFrobWtB slotOff`, supports both `spBot` at `0` and `spTop` at `25`) -/

/-- Raw unpacked bit state at slot offset `slotOff` (`0` for `spBot`, `25` for `spTop`). -/
def spStateOff (slotOff h : ℕ) (col : ℕ → K) : States :=
  fun m x j ↦ (col (x + 2 ^ h * (slotOff + 25 * m + j / 64))).toBitVec.getLsbD (j % 64)

/-- Top committed state across all 6 segments: `inState (m+1)` for `m < 5`, and `Y` at `m = 5`. -/
def topStateOf (h : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K) : States :=
  fun m x j ↦
    if m < 5 then sbit (inState h col (m + 1) x) j
    else (Y (j / 64) x).toBitVec.getLsbD (j % 64)

/-- Direct-Frobenius conjugate `k : Fin 32` stack weight on `M_32 = h + 9` (`22`) vars at slot offset `slotOff`
(`0` for `spBot` slots `0..149`, `25` for `spTop` slots `25..174`; `7/8` active rows `u < 7`, `6` segments `m < 6`,
`25` lanes `l < 25`, `2` limbs `c < 2`). -/
noncomputable def spFrobWtB (slotOff h : ℕ) (claim : KClaim E2) (k : Fin 32) (pt : List E2) : E2 :=
  let ptK := claim.point.map (invFrobE2 k.1)
  let wtK := claim.weights.map (invFrobE2 k.1)
  ∑ c ∈ range 2, ∑ u ∈ range 7, ∑ m ∈ range 6, ∑ l ∈ range 25,
    (eqAtF ((ptK.take h).drop (h - 3)) u * eqAtF (ptK.drop h) m *
      ∑ b : Fin 32, tau32E2 b * encodeTW (fun z ↦ wtK.getD (64 * l + z) 0) c b.1) *
    eqPt (bitsF c 1 ++ ptK.take (h - 3) ++ bitsF u 3 ++ bitsF (slotOff + 25 * m + l) 8) pt

private theorem invFrobE2_encodeTW (k : ℕ) (W : ℕ → E2) (c b : ℕ) :
    invFrobE2 k (encodeTW W c b) = encodeTW (fun z ↦ invFrobE2 k (W z)) c b := by
  unfold encodeTW
  rw [invFrobE2_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs
  · rfl
  · exact invFrobE2_zero k

private theorem eqPt_spFrob_boolPt (h : ℕ) (hh : 3 ≤ h) (ptLo : List E2) (hLo : ptLo.length = h - 3)
    (c u o : ℕ) (hc : c < 2) (hu : u < 8) (ho : o < 256) (idx : ℕ) (hidx : idx < 2 ^ (h + 9)) :
    eqPt (bitsF c 1 ++ ptLo ++ bitsF u 3 ++ bitsF o 8) (boolPt (h + 9) idx) =
      if idx % 2 = c ∧ ((idx / 2) % 2 ^ h) / 2 ^ (h - 3) = u ∧ (idx / 2) / 2 ^ h = o then
        eqAtF ptLo (((idx / 2) % 2 ^ h) % 2 ^ (h - 3))
      else 0 := by
  have hpow : 2 ^ h = 8 * 2 ^ (h - 3) := two_pow_eq_eight_mul hh
  have hlen : (bitsF c 1 ++ ptLo ++ bitsF u 3 ++ bitsF o 8).length = h + 9 := by
    simp [hLo]; omega
  rw [show h + 9 = (bitsF c 1 ++ ptLo ++ bitsF u 3 ++ bitsF o 8).length from hlen.symm, eqPt_boolPt]
  have hc1 : (bitsF c 1 : List E2).length = 1 := bitsF_length c 1
  have hu3 : (bitsF u 3 : List E2).length = 3 := bitsF_length u 3
  have ho8 : (bitsF o 8 : List E2).length = 8 := bitsF_length o 8
  have h1 : (bitsF c 1 ++ ptLo ++ bitsF u 3).length = h + 1 := by simp [hLo]; omega
  have h2 : (bitsF c 1 ++ ptLo).length = h - 2 := by simp [hLo]; omega
  rw [eqAtF_append, h1, eqAtF_mod (bitsF c 1 ++ ptLo ++ bitsF u 3), h1,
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
  have hd1 : (idx % 2 ^ (h + 1)) / 2 ^ (h - 2) = ((idx / 2) % 2 ^ h) / 2 ^ (h - 3) := by
    have h2e : 2 ^ (h - 2) = 2 * 2 ^ (h - 3) := by
      rw [← pow_succ']; congr 1; omega
    rw [hm0, h2e, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by norm_num),
      show idx % 2 / 2 = 0 by omega, add_zero]
  have hm1 : (idx % 2 ^ (h + 1)) % 2 ^ (h - 2) = 2 * (((idx / 2) % 2 ^ h) % 2 ^ (h - 3)) + idx % 2 := by
    have h2e : 2 ^ (h - 2) = 2 * 2 ^ (h - 3) := by
      rw [← pow_succ']; congr 1; omega
    have hdiv := Nat.div_add_mod ((idx / 2) % 2 ^ h) (2 ^ (h - 3))
    have hlt := Nat.mod_lt ((idx / 2) % 2 ^ h) (Nat.two_pow_pos (h - 3))
    rw [hm0, h2e]
    have hEq : 2 * ((idx / 2) % 2 ^ h) + idx % 2 =
        (2 * 2 ^ (h - 3)) * (((idx / 2) % 2 ^ h) / 2 ^ (h - 3)) +
        (2 * (((idx / 2) % 2 ^ h) % 2 ^ (h - 3)) + idx % 2) := by
      conv_lhs => rw [← hdiv]
      ring
    rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hd2 : ((idx % 2 ^ (h + 1)) % 2 ^ (h - 2)) / 2 ^ 1 = ((idx / 2) % 2 ^ h) % 2 ^ (h - 3) := by
    rw [hm1, pow_one, Nat.mul_add_div (by norm_num), show idx % 2 / 2 = 0 by omega, add_zero]
  have hm2 : ((idx % 2 ^ (h + 1)) % 2 ^ (h - 2)) % 2 ^ 1 = idx % 2 := by
    rw [hm1, pow_one, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have ho_lt : (idx / 2) / 2 ^ h < 2 ^ 8 := by
    rw [← hd0]
    have : 2 ^ (h + 9) = 2 ^ (h + 1) * 2 ^ 8 := by rw [← pow_add]
    rw [this] at hidx
    exact Nat.div_lt_of_lt_mul hidx
  have hu_lt : ((idx / 2) % 2 ^ h) / 2 ^ (h - 3) < 2 ^ 3 := by
    have hmod : (idx / 2) % 2 ^ h < 2 ^ (h - 3) * 2 ^ 3 :=
      (Nat.mod_lt (idx / 2) (Nat.two_pow_pos h)).trans_eq (by rw [hpow, show (8 : ℕ) = 2 ^ 3 from rfl, mul_comm])
    exact Nat.div_lt_of_lt_mul hmod
  rw [hd0, hd1, hd2, hm2,
    eqAtF_bitsF_lt (by omega : c < 2 ^ 1) (by omega : idx % 2 < 2 ^ 1),
    eqAtF_bitsF_lt (by omega : u < 2 ^ 3) hu_lt,
    eqAtF_bitsF_lt (by omega : o < 2 ^ 8) ho_lt]
  split_ifs <;> simp_all

/-- **Exact Direct-Frobenius sponge soundness identity** at arbitrary slot offset `slotOff` (`slotOff + 150 ≤ 256`). -/
theorem spFrobWtB_sum_off (slotOff h : ℕ) (hh : 3 ≤ h) (hoff : slotOff + 150 ≤ 256)
    (q32 : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    (hlow : ∀ idx < 2 ^ (h + 9), q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ (h + 9)), spFrobWtB slotOff h claim k (boolPt (h + 9) idx) * ofK2 (q32 idx)) =
    claimSumB (spStateOff slotOff h (unpackStack32 q32)) h claim.point claim.weights := by
  have hpow : 2 ^ h = 8 * 2 ^ (h - 3) := two_pow_eq_eight_mul hh
  have h7 : 2 ^ h = 7 * 2 ^ (h - 3) + 2 ^ (h - 3) := two_pow_eq_seven_add hh
  have ha : (claim.point.take h).length = h := by simp [hshape.1]
  have haLo : (claim.point.take (h - 3)).length = h - 3 := by simp [hshape.1]; omega
  have htake : claim.point.take (h - 3) = (claim.point.take h).take (h - 3) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  let W : Fin 32 → ℕ → E2 := fun b idx ↦
    let c := idx % 2
    let x := (idx / 2) % 2 ^ h
    let xLo := x % 2 ^ (h - 3)
    let xHi := x / 2 ^ (h - 3)
    let o := (idx / 2) / 2 ^ h
    if xHi < 7 ∧ slotOff ≤ o ∧ o < slotOff + 150 then
      eqAtF (claim.point.take (h - 3)) xLo * eqAtF ((claim.point.take h).drop (h - 3)) xHi *
        eqAtF (claim.point.drop h) ((o - slotOff) / 25) *
        encodeTW (fun z ↦ claim.weights.getD (64 * ((o - slotOff) % 25) + z) 0) c b.1
    else 0
  have hwt : ∀ (k : Fin 32) (idx : Fin (2 ^ (h + 9))),
      spFrobWtB slotOff h claim k (boolPt (h + 9) idx) = ∑ b : Fin 32, tau32E2 b * invFrobE2 k.1 (W b idx.1) := by
    intro k idx
    unfold spFrobWtB
    dsimp only
    set c₀ := idx.1 % 2
    set x₀ := (idx.1 / 2) % 2 ^ h
    set xLo₀ := x₀ % 2 ^ (h - 3)
    set xHi₀ := x₀ / 2 ^ (h - 3)
    set o₀ := (idx.1 / 2) / 2 ^ h
    have hLoK : ((claim.point.map (invFrobE2 k.1)).take (h - 3)).length = h - 3 := by
      simp [hshape.1]; omega
    have hsp : ∀ c ∈ range 2, ∀ u ∈ range 7, ∀ m ∈ range 6, ∀ l ∈ range 25,
        eqPt (bitsF c 1 ++ (claim.point.map (invFrobE2 k.1)).take (h - 3) ++ bitsF u 3 ++ bitsF (slotOff + 25 * m + l) 8)
          (boolPt (h + 9) idx.1) =
        if c₀ = c ∧ xHi₀ = u ∧ o₀ = slotOff + 25 * m + l then
          eqAtF ((claim.point.map (invFrobE2 k.1)).take (h - 3)) xLo₀
        else 0 := fun c hc u hu m hm l hl ↦
      eqPt_spFrob_boolPt h hh _ hLoK c u (slotOff + 25 * m + l) (Finset.mem_range.1 hc)
        (by have := Finset.mem_range.1 hu; omega)
        (by have := Finset.mem_range.1 hm; have := Finset.mem_range.1 hl; omega)
        idx.1 idx.2
    have hrew : ∑ c ∈ range 2, ∑ u ∈ range 7, ∑ m ∈ range 6, ∑ l ∈ range 25,
          (eqAtF (((claim.point.map (invFrobE2 k.1)).take h).drop (h - 3)) u *
            eqAtF ((claim.point.map (invFrobE2 k.1)).drop h) m *
            ∑ b : Fin 32, tau32E2 b * encodeTW (fun z ↦ (claim.weights.map (invFrobE2 k.1)).getD (64 * l + z) 0) c b.1) *
          eqPt (bitsF c 1 ++ (claim.point.map (invFrobE2 k.1)).take (h - 3) ++ bitsF u 3 ++ bitsF (slotOff + 25 * m + l) 8)
            (boolPt (h + 9) idx.1) =
        if xHi₀ < 7 ∧ slotOff ≤ o₀ ∧ o₀ < slotOff + 150 then
          (eqAtF (((claim.point.map (invFrobE2 k.1)).take h).drop (h - 3)) xHi₀ *
            eqAtF ((claim.point.map (invFrobE2 k.1)).drop h) ((o₀ - slotOff) / 25) *
            ∑ b : Fin 32, tau32E2 b *
              encodeTW (fun z ↦ (claim.weights.map (invFrobE2 k.1)).getD (64 * ((o₀ - slotOff) % 25) + z) 0) c₀ b.1) *
          eqAtF ((claim.point.map (invFrobE2 k.1)).take (h - 3)) xLo₀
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
    dsimp only [W]
    split_ifs with hact
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [invFrobE2_mul, invFrobE2_encodeTW, invFrobE2_eqAtF, List.map_take, List.map_drop]
      have hgd : ∀ z, (claim.weights.map (invFrobE2 k.1)).getD (64 * ((o₀ - slotOff) % 25) + z) 0 =
          invFrobE2 k.1 (claim.weights.getD (64 * ((o₀ - slotOff) % 25) + z) 0) := fun z ↦ by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases claim.weights[64 * ((o₀ - slotOff) % 25) + z]? <;> simp [invFrobE2_zero]
      simp_rw [hgd]
      ring
    · simp [invFrobE2_zero]
  have hL : ∑ k : Fin 32, frobE2 k.1
        (∑ idx : Fin (2 ^ (h + 9)), spFrobWtB slotOff h claim k (boolPt (h + 9) idx) * ofK2 (q32 idx)) =
      ∑ idx : Fin (2 ^ (h + 9)), ∑ b : Fin 32, W b idx.1 * bitOf32 (q32 idx.1) b := by
    rw [sum_bitOf32_eq_frob32 (h + 9) q32 (fun x ↦ hlow x.1 x.2) W]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (frobE2 k.1) (Finset.sum_congr rfl fun idx _ ↦ ?_)
    rw [hwt k idx]
  rw [hL, Fin.sum_univ_eq_sum_range (fun idx ↦ ∑ b : Fin 32, W b idx * bitOf32 (q32 idx) b),
    show 2 ^ (h + 9) = 256 * (8 * (2 ^ (h - 3) * 2)) by rw [pow_add, hpow]; ring,
    sum_range_mulK 256 (8 * (2 ^ (h - 3) * 2))]
  have hoTerm : ∀ o ∈ range 256,
      ∑ v ∈ range (8 * (2 ^ (h - 3) * 2)), ∑ b : Fin 32,
        W b (8 * (2 ^ (h - 3) * 2) * o + v) * bitOf32 (q32 (8 * (2 ^ (h - 3) * 2) * o + v)) b =
      if slotOff ≤ o ∧ o < slotOff + 150 then
        eqAtF (claim.point.drop h) ((o - slotOff) / 25) *
          ∑ x ∈ range (7 * 2 ^ (h - 3)), eqAtF (claim.point.take h) x *
            ∑ z ∈ range 64, claim.weights.getD (64 * ((o - slotOff) % 25) + z) 0 *
              bitF ((unpackStack32 q32 (x + 2 ^ h * o)).toBitVec.getLsbD z)
      else 0 := by
    intro o ho
    have ho' := Finset.mem_range.1 ho
    rw [sum_range_mulK 8 (2 ^ (h - 3) * 2), show (8 : ℕ) = 7 + 1 from rfl, Finset.sum_range_add]
    have hhi : ∑ k ∈ range 1, ∑ u ∈ range (2 ^ (h - 3) * 2), ∑ b : Fin 32,
        W b (8 * (2 ^ (h - 3) * 2) * o + (2 ^ (h - 3) * 2 * (7 + k) + u)) *
          bitOf32 (q32 (8 * (2 ^ (h - 3) * 2) * o + (2 ^ (h - 3) * 2 * (7 + k) + u))) b = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hk' := Finset.mem_range.1 hk
      have hu' := Finset.mem_range.1 hu
      set idx := 8 * (2 ^ (h - 3) * 2) * o + (2 ^ (h - 3) * 2 * (7 + k) + u)
      have hk0 : k = 0 := by omega
      subst hk0
      have hidx_eq : idx = 2 * ((u / 2) + 2 ^ (h - 3) * 7 + 2 ^ h * o) + u % 2 := by
        calc idx = 8 * (2 ^ (h - 3) * 2) * o + (2 ^ (h - 3) * 2 * 7 + (2 * (u / 2) + u % 2)) := by
              dsimp only [idx]; rw [Nat.div_add_mod]
          _ = 2 * ((u / 2) + 2 ^ (h - 3) * 7 + 2 ^ h * o) + u % 2 := by rw [hpow]; ring
      have hdiv2 : idx / 2 = (u / 2) + 2 ^ (h - 3) * 7 + 2 ^ h * o := by rw [hidx_eq]; omega
      have hxm : (idx / 2) % 2 ^ h = (u / 2) + 2 ^ (h - 3) * 7 := by
        rw [hdiv2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hxHi : ((idx / 2) % 2 ^ h) / 2 ^ (h - 3) = 7 := by
        rw [hxm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (h - 3)), Nat.div_eq_of_lt (by omega), zero_add]
      dsimp only [W]
      rw [hxHi, if_neg (by omega), zero_mul]
    rw [hhi, add_zero]
    split_ifs with hact
    · rw [sum_range_mulK 7 (2 ^ (h - 3)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun xHi hxHi ↦ ?_
      have hxHi' := Finset.mem_range.1 hxHi
      rw [sum_range_mulK (2 ^ (h - 3)) 2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xLo hxLo ↦ ?_
      have hxLo' := Finset.mem_range.1 hxLo
      have hxlt : 2 ^ (h - 3) * xHi + xLo < 2 ^ h := by
        have : 2 ^ (h - 3) * xHi + xLo < 2 ^ (h - 3) * (xHi + 1) := by nlinarith
        have : 2 ^ (h - 3) * (xHi + 1) ≤ 8 * 2 ^ (h - 3) := by nlinarith
        omega
      have heqX : eqAtF (claim.point.take h) (2 ^ (h - 3) * xHi + xLo) =
          eqAtF (claim.point.take (h - 3)) xLo * eqAtF ((claim.point.take h).drop (h - 3)) xHi := by
        conv_lhs => rw [← List.take_append_drop (h - 3) (claim.point.take h), ← htake]
        rw [eqAtF_append, haLo, eqAtF_mod (claim.point.take (h - 3)), haLo,
          Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (h - 3)), Nat.div_eq_of_lt hxLo', zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxLo']
      have hlt0 : 2 * (2 ^ (h - 3) * xHi + xLo + 2 ^ h * o) < 2 ^ (h + 9) := by
        rw [pow_add]; nlinarith [Nat.two_pow_pos h]
      have hlt1 : 2 * (2 ^ (h - 3) * xHi + xLo + 2 ^ h * o) + 1 < 2 ^ (h + 9) := by
        rw [pow_add]; nlinarith [Nat.two_pow_pos h]
      have hunp := sum_bitF_unpack_eq_encodeTW (fun z ↦ claim.weights.getD (64 * ((o - slotOff) % 25) + z) 0)
        (hlow _ hlt0) (hlow _ hlt1)
      have hunp' : ∑ z ∈ range 64, claim.weights.getD (64 * ((o - slotOff) % 25) + z) 0 *
            bitF ((unpackStack32 q32 (2 ^ (h - 3) * xHi + xLo + 2 ^ h * o)).toBitVec.getLsbD z) =
          ∑ c ∈ range 2, ∑ b : Fin 32,
            encodeTW (fun z ↦ claim.weights.getD (64 * ((o - slotOff) % 25) + z) 0) c b.1 *
              bitOf32 (if c = 0 then q32 (2 * (2 ^ (h - 3) * xHi + xLo + 2 ^ h * o))
                else q32 (2 * (2 ^ (h - 3) * xHi + xLo + 2 ^ h * o) + 1)) b := hunp
      conv_rhs => rw [← mul_assoc, heqX, hunp', Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc' := Finset.mem_range.1 hc
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      set idx := 8 * (2 ^ (h - 3) * 2) * o + (2 ^ (h - 3) * 2 * xHi + (2 * xLo + c))
      have hidx_eq : idx = 2 * (2 ^ (h - 3) * xHi + xLo + 2 ^ h * o) + c := by rw [hpow]; ring
      have hmod2 : idx % 2 = c := by rw [hidx_eq]; omega
      have hdiv2 : idx / 2 = 2 ^ (h - 3) * xHi + xLo + 2 ^ h * o := by rw [hidx_eq]; omega
      have hxm : (idx / 2) % 2 ^ h = 2 ^ (h - 3) * xHi + xLo := by
        rw [hdiv2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxlt]
      have hxd : (idx / 2) / 2 ^ h = o := by
        rw [hdiv2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos h), Nat.div_eq_of_lt hxlt, zero_add]
      have hxLo_eq : ((idx / 2) % 2 ^ h) % 2 ^ (h - 3) = xLo := by
        rw [hxm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxLo']
      have hxHi_eq : ((idx / 2) % 2 ^ h) / 2 ^ (h - 3) = xHi := by
        rw [hxm, Nat.mul_add_div (Nat.two_pow_pos (h - 3)), Nat.div_eq_of_lt hxLo', add_zero]
      dsimp only [W]
      rw [hxLo_eq, hxHi_eq, hxd, hmod2, if_pos ⟨hxHi', hact⟩, hidx_eq]
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> simp <;> ring
    · refine Finset.sum_eq_zero fun xHi hxHi ↦ Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hxHi' := Finset.mem_range.1 hxHi
      have hu' := Finset.mem_range.1 hu
      set idx := 8 * (2 ^ (h - 3) * 2) * o + (2 ^ (h - 3) * 2 * xHi + u)
      have hidx_eq : idx = 2 * ((u / 2) + 2 ^ (h - 3) * xHi + 2 ^ h * o) + u % 2 := by
        calc idx = 8 * (2 ^ (h - 3) * 2) * o + (2 ^ (h - 3) * 2 * xHi + (2 * (u / 2) + u % 2)) := by
              rw [Nat.div_add_mod]
          _ = 2 * ((u / 2) + 2 ^ (h - 3) * xHi + 2 ^ h * o) + u % 2 := by rw [hpow]; ring
      have hdiv2 : idx / 2 = (u / 2) + 2 ^ (h - 3) * xHi + 2 ^ h * o := by rw [hidx_eq]; omega
      have hxlt : (u / 2) + 2 ^ (h - 3) * xHi < 2 ^ h := by
        have : u / 2 < 2 ^ (h - 3) := by omega
        have : (u / 2) + 2 ^ (h - 3) * xHi < 2 ^ (h - 3) * (xHi + 1) := by nlinarith
        have : 2 ^ (h - 3) * (xHi + 1) ≤ 8 * 2 ^ (h - 3) := by nlinarith
        omega
      have hxd : (idx / 2) / 2 ^ h = o := by
        rw [hdiv2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos h), Nat.div_eq_of_lt hxlt, zero_add]
      dsimp only [W]
      rw [hxd, if_neg (fun h3 ↦ hact h3.2), zero_mul]
  rw [Finset.sum_congr rfl hoTerm,
    show (256 : ℕ) = slotOff + (150 + (256 - (slotOff + 150))) by omega,
    Finset.sum_range_add, Finset.sum_range_add]
  have hzPre : ∑ o ∈ range slotOff,
      (if slotOff ≤ o ∧ o < slotOff + 150 then
        eqAtF (claim.point.drop h) ((o - slotOff) / 25) *
          ∑ x ∈ range (7 * 2 ^ (h - 3)), eqAtF (claim.point.take h) x *
            ∑ z ∈ range 64, claim.weights.getD (64 * ((o - slotOff) % 25) + z) 0 *
              bitF ((unpackStack32 q32 (x + 2 ^ h * o)).toBitVec.getLsbD z)
      else 0) = 0 :=
    Finset.sum_eq_zero fun o ho ↦ by have := Finset.mem_range.1 ho; rw [if_neg (by omega)]
  have hzPost : ∑ o ∈ range (256 - (slotOff + 150)),
      (if slotOff ≤ slotOff + (150 + o) ∧ slotOff + (150 + o) < slotOff + 150 then
        eqAtF (claim.point.drop h) ((slotOff + (150 + o) - slotOff) / 25) *
          ∑ x ∈ range (7 * 2 ^ (h - 3)), eqAtF (claim.point.take h) x *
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
      (∑ x ∈ range (7 * 2 ^ (h - 3)),
        if activeZB h (2 ^ h * m + x) then
          eqAtF claim.point (2 ^ h * m + x) *
            ∑ j ∈ range 1600, claim.weights.getD j 0 *
              bitF (spStateOff slotOff h (unpackStack32 q32)
                ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
        else 0) +
      (∑ x ∈ range (2 ^ (h - 3)),
        if activeZB h (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) then
          eqAtF claim.point (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) *
            ∑ j ∈ range 1600, claim.weights.getD j 0 *
              bitF (spStateOff slotOff h (unpackStack32 q32)
                ((2 ^ h * m + (7 * 2 ^ (h - 3) + x)) / 2 ^ h)
                ((2 ^ h * m + (7 * 2 ^ (h - 3) + x)) % 2 ^ h) j)
        else 0) :=
    (congrArg (fun n ↦ ∑ x ∈ range n,
      if activeZB h (2 ^ h * m + x) then
        eqAtF claim.point (2 ^ h * m + x) *
          ∑ j ∈ range 1600, claim.weights.getD j 0 *
            bitF (spStateOff slotOff h (unpackStack32 q32)
              ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j)
      else 0) h7).trans (Finset.sum_range_add _ _ _)
  rw [hsplitM]
  have hhiM : ∑ x ∈ range (2 ^ (h - 3)),
      (if activeZB h (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) then
        eqAtF claim.point (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) *
          ∑ j ∈ range 1600, claim.weights.getD j 0 *
            bitF (spStateOff slotOff h (unpackStack32 q32)
              ((2 ^ h * m + (7 * 2 ^ (h - 3) + x)) / 2 ^ h)
              ((2 ^ h * m + (7 * 2 ^ (h - 3) + x)) % 2 ^ h) j)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hmod : (2 ^ h * m + (7 * 2 ^ (h - 3) + x)) % 2 ^ h = 7 * 2 ^ (h - 3) + x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact if_neg (fun hc ↦ by have := hc.2; omega)
  rw [hhiM, add_zero]
  have hR : ∀ x ∈ range (7 * 2 ^ (h - 3)),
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

/-- **Direct-Frobenius sponge soundness for `spBot` (`slotOff = 0`, depth-4 input states)**. -/
theorem spFrobWtB_sum (h : ℕ) (hh : 3 ≤ h) (q32 : ℕ → K) (claim : KClaim E2)
    (hshape : ClaimShapeB h claim)
    (hlow : ∀ idx < 2 ^ (h + 9), q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ (h + 9)), spFrobWtB 0 h claim k (boolPt (h + 9) idx) * ofK2 (q32 idx)) =
    claimSumB (statesOfB (inState h (unpackStack32 q32)) 4) h claim.point claim.weights := by
  rw [spFrobWtB_sum_off 0 h hh (by norm_num) q32 claim hshape hlow]
  unfold claimSumB
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hm
  · refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [statesB_4 h _ _ _ (Finset.mem_range.1 hj), spStateOff, Nat.zero_add]
  · rfl

/-- **Direct-Frobenius sponge soundness for `spTop` (`slotOff = 25`, segments `1..5` + `Y` at `150..174`)**. -/
theorem spFrobWtB_sum_top (h : ℕ) (hh : 3 ≤ h) (q32 : ℕ → K) (claim : KClaim E2)
    (hshape : ClaimShapeB h claim)
    (hlow : ∀ idx < 2 ^ (h + 9), q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ (h + 9)), spFrobWtB 25 h claim k (boolPt (h + 9) idx) * ofK2 (q32 idx)) =
    claimSumB (topStateOf h (unpackStack32 q32) (fun l x ↦ unpackStack32 q32 (x + 2 ^ h * (150 + l))))
      h claim.point claim.weights := by
  rw [spFrobWtB_sum_off 25 h hh (by norm_num) q32 claim hshape hlow]
  unfold claimSumB
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hm
  · refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj' := Finset.mem_range.1 hj
    have hm6 : z / 2 ^ h < 6 := hm.1
    unfold spStateOff topStateOf
    split_ifs with hm5
    · rw [sbit, lane_inState h _ (z / 2 ^ h + 1) (z % 2 ^ h) (by omega)]
      refine congrArg (HMul.hMul _) (congrArg bitF ?_)
      exact congrArg (fun idx ↦ (unpackStack32 q32 idx).toBitVec.getLsbD (j % 64)) (by ring)
    · have hm5' : z / 2 ^ h = 5 := by omega
      rw [hm5']
  · rfl

/-! ## `MITM-TOP` unpacked multi-segment sponge program (`3` layers, single 28-coord start, Direct-Frobenius) -/

/-- Shape-B sponge caller output: `(spBot, spTop)` depth-4 & top-state `KClaim`s. -/
abbrev SpOutB : Type := KClaim E2 × KClaim E2

/-- The caller draws 28 coords `r = rxm(h+3) ++ rzy(9) ++ rc(3)` in ONE group (`G(6) D(h+14)`),
then runs `layersMitmMulti h rxm rzy rc` (`mitmTopLayer` + 2 standard `080` layers). -/
def spCaller6Multi (h : ℕ) : VerifierProgram SpOutB :=
  gPoint gMitmStartB (h + 14) >>= fun r ↦
  layersMitmMulti h (r.take (h + 3)) ((r.drop (h + 3)).take 9) (r.drop (h + 12))

/-! ## The single 28-bit `MITM-TOP` zero test (`mitmDeltaB`) -/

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

theorem valid_of_mitmDeltaB_zero (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K) (hh : 3 ≤ h) (hnt : nt ≤ 25)
    (hz : ZeroOnF (mitmDeltaB h col Y) [] (h + 15)) :
    RegionValidB h col ∧ OutRel7 h nt col Y := by
  rw [zeroOnF_nil] at hz
  have h7lt : 7 * 2 ^ (h - 3) < 2 ^ h := by
    have h8 := two_pow_eq_eight_mul hh
    have hpos := Nat.two_pow_pos (h - 3); omega
  have hbitEq : ∀ m < 6, ∀ x < 7 * 2 ^ (h - 3), ∀ j < 1600,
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
  have houtEq : ∀ m < 6, ∀ x < 7 * 2 ^ (h - 3), ∀ j < 1600,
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

theorem foldTF_mitmDeltaB (h : ℕ) (hh : 3 ≤ h) (col : ℕ → K) (Y : ℕ → ℕ → K)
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

theorem mitmDeltaB_zeroOn (h : ℕ) (hh : 3 ≤ h) (col : ℕ → K) (Y : ℕ → ℕ → K)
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

/-- Claims left by `spCaller6Multi h` on `sp32` (`sp = unpackStack32 sp32`) and `Y`:
depth-4 `spBot` + top-state `spTop`. -/
def SpongeClaimsB (h _nt : ℕ) (sp32 : ℕ → K) (Y : ℕ → ℕ → K) (out : SpOutB) : Prop :=
  ClaimTrueB (statesOfB (inState h (unpackStack32 sp32)) 4) h out.1 ∧
    ClaimTrueB (topStateOf h (unpackStack32 sp32) Y) h out.2

/-- Lengths of `spCaller6Multi h`'s output (`ClaimShapeB h spBot ∧ ClaimShapeB h spTop`). -/
def SpongeShapeB (h : ℕ) (out : SpOutB) : Prop :=
  ClaimShapeB h out.1 ∧ ClaimShapeB h out.2

variable {β : Type} {C : List Ev → Set β} [Finite β]

abbrev SpPostB (h nt : ℕ) (sp32 : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) (out : SpOutB)
    (hist : List Ev) : Prop :=
  SpongeShapeB h out ∧ Doomed C (fun q ↦ SpongeClaimsB h nt (sp32 q) (Y q) out ∧ R q) hist

private theorem mitmStart_err {h : ℕ} (hle : h + 15 ≤ 50) :
    (2 : ℝ≥0∞)⁻¹ ^ gMitmStartB * ((h + 14 + 1 : ℕ) * errG 0 1) + 0 ≤ εS := by
  have h1 : (2 : ℝ≥0∞)⁻¹ ^ gMitmStartB * ((h + 14 + 1 : ℕ) * errG 0 1) + 0 ≤
      (2 : ℝ≥0∞)⁻¹ ^ gMitmStartB * ((50 : ℕ) * errG 0 1) + 0 := by
    gcongr
  exact h1.trans (grp_le (c := 50) (g := gMitmStartB) (by unfold grpEps epsS gMitmStartB; norm_num))

open Classical in
noncomputable def spongeSpecMultiW (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (m nt : ℕ)
    (hm3 : 3 ≤ m + 1) (hmLe : m + 1 + 15 ≤ 50) (hnt : nt ≤ 25)
    (sp32 : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) :
    Spec (spCaller6Multi (m + 1))
      (Doomed C (fun q ↦ RegionValidB (m + 1) (unpackStack32 (sp32 q)) ∧
        OutRel7 (m + 1) nt (unpackStack32 (sp32 q)) (Y q) ∧ R q))
      (SpPostB (C := C) (m + 1) nt sp32 Y R) εS 0 0 :=
  let δ := fun q ↦ mitmDeltaB (m + 1) (unpackStack32 (sp32 q)) (Y q)
  ((gPointSpec (T := 0) hst hcard (g := gMitmStartB) (by norm_num) (m + 1 + 14)
      (ZeroAliveF δ R (m + 1 + 15)) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ R (m + 1 + 15) acc q hq)
      εS_lt_one (mitmStart_err hmLe)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦
      ⟨(valid_of_mitmDeltaB_zero (m + 1) nt (unpackStack32 (sp32 q)) (Y q) hm3 hnt hz).1,
        (valid_of_mitmDeltaB_zero (m + 1) nt (unpackStack32 (sp32 q)) (Y q) hm3 hnt hz).2, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr : r.length = m + 1 + 15 then
    (layersMitmSpec hst hcard R (fun q ↦ inState (m + 1) (unpackStack32 (sp32 q)))
        (fun q ↦ topStateOf (m + 1) (unpackStack32 (sp32 q)) (Y q))
        (m + 1) hm3 (r.take (m + 1 + 3)) ((r.drop (m + 1 + 3)).take 9) (r.drop (m + 1 + 12))
        (by simp [hr]) (by simp [hr])).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨heq, hR⟩ ↦
        ⟨by omega, mitmDeltaB_zeroOn (m + 1) hm3 (unpackStack32 (sp32 q)) (Y q) hr heq, hR⟩)
      (fun p _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, Doomed.mono hp.2.2 fun q ⟨⟨h1, h2⟩, hR⟩ ↦ ⟨h1, h2, hR⟩⟩)
      le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ h' ↦ h') le_rfl zero_le le_rfl

/-- Unpacked multi-segment `MITM-TOP` Direct-Frobenius sponge caller spec (`5 ≤ h ≤ 35, nt ≤ 25`). -/
theorem spongeSpecMulti (h nt : ℕ) (hh : 5 ≤ h) (hle : h + 15 ≤ 50) (hnt : nt ≤ 25)
    {β : Type} [Finite β] (C : List Ev → Set β) (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1)
    (sp32 : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) :
    Nonempty (Spec (spCaller6Multi h)
      (Doomed C (fun q ↦ RegionValidB h (unpackStack32 (sp32 q)) ∧
        OutRel7 h nt (unpackStack32 (sp32 q)) (Y q) ∧ R q))
      (SpPostB (C := C) h nt sp32 Y R) εS 0 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  exact ⟨spongeSpecMultiW hst hcard m nt (by omega) hle hnt sp32 Y R⟩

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
theorem spCaller6Multi_follows (h : ℕ) (_hh : 4 ≤ h) :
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
theorem spCaller6Multi_noCommit (h : ℕ) (hh : 4 ≤ h) : Stmt.noCommit (spCaller6Multi h) := by
  refine nc_of_follows (spCaller6Multi_follows [] h hh) (ops_nocap [] _ ?_)
  rw [spItemsB_eq]
  exact allS_append (by simp [AllS, simpleB]) (allS_append (allS_mitmLayerB h) (allS_rep (allS_layerB h) _))

end FollowB

end Lvm6.KBB
