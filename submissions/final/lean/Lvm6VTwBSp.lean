-- Fast computable twins of the Step-16 `1-SP` sponge body (`M_32 = 21`, `h = 12`, `29/32` `3,712` rows,
-- `D = 4, S = 6` `080` `MITM-TOP` 3-layer GKR, `SP-NO-SEG0` zero `spLink`):
-- `fSpongeBodyB`, `eqMask29`, `spFrobWtBF`, `xChunkFactor`, and joint `spFrobWtB_botF`.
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


/-- Input rows for the signature and the two final statement hashes. -/
def jointXWindow {F : Type} [Field F] (r12 y9 : List F) (row src n : ℕ) : F :=
  ∑ j ∈ range n, eqAtF r12 (row + j) * eqAtF y9 (src + j)

def xChunkFactor {F : Type} [Field F] (r12 y9 : List F) (copyBit : ℕ) : F :=
  if copyBit = 1 then jointXWindow r12 y9 3200 507 2 else jointXWindow r12 y9 2752 60 448

theorem toE2_xChunkFactor (r12 y9 : List FE2) (copyBit : ℕ) :
    FE2.toE2 (xChunkFactor r12 y9 copyBit) = xChunkFactor (r12.map FE2.toE2) (y9.map FE2.toE2) copyBit := by
  unfold xChunkFactor jointXWindow
  split_ifs <;> simp only [← coe_tE, map_sum, map_mul, map_eqAtF]

/-- The two source words of a one-byte shift need different lane weights. -/
def streamProjF (weights : List FE2) (l : ℕ) (next : Bool) : List FE2 :=
  (List.range 64).map fun z =>
    if next then (if z < 8 then weights.getD (64*l + (56+z)) 0 else 0)
    else (if 8 ≤ z then weights.getD (64*l + (z-8)) 0 else 0)

theorem streamProjF_dec (w : List FE2) (l : ℕ) (next : Bool) :
    (streamProjF w l next).map FE2.toE2 = SPB.streamProj (w.map FE2.toE2) l next := by
  unfold streamProjF SPB.streamProj
  rw [List.map_map]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply]
  split_ifs <;> first | exact toE2_getD _ _ | exact toE2_zero'

/-- The two limb weights of one lane. They are invariant across rows. -/
def streamScaleF (w : List FE2) (l : ℕ) (k : Fin 32) (pt : List FE2) : FE2 :=
  let wt := w.map (invFrobFE2 k.1)
  ∑ c ∈ range 2, encKF wt l c * eqAtF (pt.take 1) c

theorem streamScaleF_dec (w : List FE2) (l j : ℕ) (k : Fin 32) (pt : List E2) (coeff : E2) :
    invFrobE2 k.1 coeff * (FE2.toE2 (streamScaleF w l k (pt.map FE2.ofE2)) *
      eqAtF ((pt.drop 1).take 20) j) =
    SPB.streamLane (w.map FE2.toE2) l j coeff k pt := by
  have hw : (w.map (invFrobFE2 k.1)).map FE2.toE2 = (w.map FE2.toE2).map (invFrobE2 k.1) := by
    simp only [List.map_map]
    exact List.map_congr_left fun x _ => toE2_invFrobFE2 k.1 x
  unfold streamScaleF SPB.streamLane
  dsimp only
  rw [← coe_tE, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, coe_tE, toE2_encKF, hw, toE2_eqAtF, List.map_take, map_toE2_ofE2,
    eqPt_appendB, bitsF_length, C44.eqPt_bitsF', C44.eqPt_bitsF', List.take_take, min_self]
  ring

/-- Two ten-coordinate tables cover all 20-bit word addresses. -/
def streamLookupF (p : List FE2) : ℕ → FE2 :=
  let lo := eqKernelAF (p.take 10)
  let hi := eqKernelAF (p.drop 10)
  if p.length = 20 then fun w =>
    lo.getD (w%1024) 0 * hi.getD (w/1024%1024) 0
  else eqAtF p

theorem streamLookupF_eq (p : List FE2) : streamLookupF p = eqAtF p := by
  funext w
  unfold streamLookupF
  split
  · rename_i h
    dsimp only
    have hl : (p.take 10).length = 10 := by simp [h]
    have hh : (p.drop 10).length = 10 := by simp [h]
    rw [eqKernelAF_getD, eqKernelAF_getD, hl, hh, show (2 : ℕ)^10 = 1024 from rfl, ite_eq_left (Nat.mod_lt _ (show (0 : ℕ) < 1024 by decide)),
        ite_eq_left (Nat.mod_lt _ (show (0 : ℕ) < 1024 by decide))]
    conv_rhs => rw [← List.take_append_drop 10 p, eqAtF_append, hl]
    rw [eqAtF_mod (p.take 10) w, hl, eqAtF_mod (p.drop 10) (w/2^10), hh]
    rfl
  · rfl

def streamMixF (plain shifted carry : FE2) (lookup : ℕ → FE2) (i : ℕ) : FE2 :=
  if i < 19758 then plain * lookup (29*2^15+i)
  else if i < 46782 then
    let j := 30*2^15+(i-19758)
    shifted * lookup j + carry * lookup (j+1)
  else plain * lookup (29*2^15+(i-27013))

def spBotWtStreamF (claim : KClaimF) (k : Fin 32) (pt : List FE2) : FE2 :=
  let w := claim.weights.toList
  let lookup := streamLookupF ((pt.drop 1).take 20)
  ∑ l ∈ range 17,
    let plain := streamScaleF w l k pt
    let shifted := streamScaleF (streamProjF w l false) 0 k pt
    let carry := streamScaleF (streamProjF w l true) 0 k pt
    ∑ x ∈ range 2752, invFrobFE2 k.1
      (eqAtF (claim.point.drop 12) 0 * eqAtF (claim.point.take 12) x) *
      streamMixF plain shifted carry lookup (17*x+l)

theorem toE2_spBotWtStreamF (claim : KClaimF) (k : Fin 32) (pt : List E2) :
    FE2.toE2 (spBotWtStreamF claim k (pt.map FE2.ofE2)) = SPB.spBotWtStream claim.dec k pt := by
  unfold spBotWtStreamF SPB.spBotWtStream
  dsimp only
  simp only [← coe_tE, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, coe_tE, toE2_invFrobFE2, ← coe_tE, map_mul, coe_tE, toE2_eqAtF,
    toE2_eqAtF, List.map_drop, List.map_take, streamLookupF_eq]
  unfold streamMixF SPB.streamTerm
  split_ifs <;> simp only [← coe_tE, map_add, map_mul] <;> simp only [coe_tE, toE2_eqAtF, List.map_take, List.map_drop,
    map_toE2_ofE2, mul_add, streamScaleF_dec, streamProjF_dec, KClaimF.dec]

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

  let lX :=
    c0 * (∑ l ∈ range 17, eqPtF (bitsF (992 + l) 10) (pt.drop 11) * encKF wtK l 0) +
    c1 * (∑ l ∈ range 17, eqPtF (bitsF (992 + l) 10) (pt.drop 11) * encKF wtK l 1)
  let y9 := (pt.drop 1).take 9
  let tX1 := m0 * xChunkFactor r12 y9 1 * eqPtF (bitsF 1 1) ((pt.drop 10).take 1) * lX
  let tX0 := m0 * xChunkFactor r12 y9 0 * eqPtF (bitsF 0 1) ((pt.drop 10).take 1) * lX

  tHi5 + tY + spBotWtStreamF claim k pt + tX0 + tX1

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

  have hX : ∀ (row src n copyBit : ℕ), src + n ≤ 512 →
      eqAtF (ptK.drop 12) 0 *
        jointXWindow (ptK.take 12) ((pt.drop 1).take 9) row src n *
        eqPt (bitsF copyBit 1) ((pt.drop 10).take 1) *
        (eqPt (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, eqPt (bitsF (992 + l) 10) (pt.drop 11) * SPB.encK wtK l 0) +
         eqPt (bitsF 1 1) (pt.take 1) * (∑ l ∈ range 17, eqPt (bitsF (992 + l) 10) (pt.drop 11) * SPB.encK wtK l 1)) =
      SPB.spBotWtX row (src + 512 * copyBit) n claim.dec k pt := by
    intro row src n copyBit hsrc
    unfold SPB.spBotWtX jointXWindow; dsimp only
    have h2 : eqPt (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, eqPt (bitsF (992 + l) 10) (pt.drop 11) * SPB.encK wtK l 0) +
        eqPt (bitsF 1 1) (pt.take 1) * (∑ l ∈ range 17, eqPt (bitsF (992 + l) 10) (pt.drop 11) * SPB.encK wtK l 1) =
        ∑ c ∈ range 2, eqPt (bitsF c 1) (pt.take 1) *
          ∑ l ∈ range 17, eqPt (bitsF (992 + l) 10) (pt.drop 11) * SPB.encK wtK l c := by
      symm; rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [h2, Finset.mul_sum (s := range 2)]
    refine Finset.sum_congr rfl fun c _ => ?_

    rw [Finset.mul_sum (s := range n), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 := Finset.mem_range.mp hj
    have hj'' : src + j < 2 ^ 9 := by omega
    rw [Finset.mul_sum (s := range 17), Finset.mul_sum (s := range 17)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show src + 512 * copyBit + j = src + j + 512 * copyBit by omega]
    have hbits10 : (bitsF ((src + j) + 512 * copyBit) 10 : List E2) = bitsF (src + j) 9 ++ bitsF copyBit 1 := by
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
      exact hsplit 9 (src + j) copyBit hj''
    rw [hbits10, ← List.append_assoc]
    have h1 : ((bitsF c 1 ++ bitsF (src + j) 9) ++ bitsF copyBit 1 : List E2).length = 11 := by simp
    have h2' : (bitsF c 1 ++ bitsF (src + j) 9 : List E2).length = 10 := by simp
    rw [eqPt_appendB, eqPt_appendB, eqPt_appendB, h1, h2', bitsF_length]
    simp only [List.take_take, List.drop_take, Nat.min_eq_left (by decide : 1 ≤ 10),
      Nat.min_eq_left (by decide : 10 ≤ 11), show 10 - 1 = 9 from rfl, show 11 - 10 = 1 from rfl,
      C44.eqPt_bitsF', min_self]
    ring
  unfold spFrobWtB_botF SPB.spFrobWtB_bot
  dsimp only
  simp only [toE2_add']
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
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

  · exact toE2_spBotWtStreamF claim k pt
  · rw [← hX 2752 60 448 0 (by decide)]
    simp only [toE2_mul', toE2_add', toE2_eqAtF, toE2_eqPtF, toE2_xChunkFactor, hbf,
      List.map_drop, List.map_take, hptK, map_toE2_ofE2]
    refine congrArg₂ (· * ·) rfl
      (congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl ?_) (congrArg₂ (· * ·) rfl ?_))
    · rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, coe_tE, toE2_eqPtF, hbf, List.map_drop, map_toE2_ofE2, toE2_encKF, hwtK]
    · rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, coe_tE, toE2_eqPtF, hbf, List.map_drop, map_toE2_ofE2, toE2_encKF, hwtK]

  · rw [← hX 3200 507 2 1 (by decide)]
    simp only [toE2_mul', toE2_add', toE2_eqAtF, toE2_eqPtF, toE2_xChunkFactor, hbf,
      List.map_drop, List.map_take, hptK, map_toE2_ofE2]
    refine congrArg₂ (· * ·) rfl
      (congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl ?_) (congrArg₂ (· * ·) rfl ?_))
    · rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, coe_tE, toE2_eqPtF, hbf, List.map_drop, map_toE2_ofE2, toE2_encKF, hwtK]
    · rw [← coe_tE, map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, coe_tE, toE2_eqPtF, hbf, List.map_drop, map_toE2_ofE2, toE2_encKF, hwtK]

end Lvm6.V
