-- Fast computable twins of the shape-B sponge body (`A3b`: `M = 21` `K`-words / `M_32 = 22` `GF(2^32)`-words,
-- `7,168`-row `D = 4, S = 6` `080` 9-rd GKR, `12`-rd `encode^T` `E(31)` input end, asymmetric two-half link, `liftTowerF`).
import Lvm6VTwC
import Lvm6PhBSp
import Lvm6KMultiTwB

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.VBMulti Lvm6.Tower32
open Finset

/-! ## 32-slice fast phase output (`PhF32`) and `eqMask7` -/

/-- Shape-B sponge phase output in the word field: `(spBot, spTop)` `KClaimF` pair and lifted `FClaim`s. -/
abbrev PhF32 : Type := (KClaimF × KClaimF) × List FClaim

def PhF32.dec (p : PhF32) : SPB.TreeOut32 := ⟨(p.1.1.dec, p.1.2.dec), p.2.map FClaim.dec⟩

/-- 7-of-8 3-bit row selector `Σ_{u < 7} eq(r3, u)·eq(x3, u)` (for `7,168 = 7 * 2^10` active rows). -/
def eqMask7 {F : Type} [Field F] (r3 x3 : List F) : F :=
  ∑ u ∈ range 7, eqAtF r3 u * eqAtF x3 u

theorem toE2_eqMask7 (r3 x3 : List FE2) :
    FE2.toE2 (eqMask7 r3 x3) = eqMask7 (r3.map FE2.toE2) (x3.map FE2.toE2) := by
  unfold eqMask7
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

/-! ## The asymmetric two-half link `M` weight in closed form (`3072` @ `h23`, `2560` @ `h24`) -/

theorem cMB_half_weight (ρ lam pt : List E2) (t N : ℕ) (hN : 17 * N ≤ 2 ^ 16) :
    ∑ i ∈ range 17 ×ˢ range N, eqAtF lam i.1 *
      (eqAtF [ρ.getD 12 0] t * eqAtF (ρ.take 12) i.2) *
      eqPt (bitsF (17 * i.2 + i.1 + 2 ^ 16 * SPB.streamSlotB t) 21) pt =
    eqAtF [ρ.getD 12 0] t * eqAtF ((pt.take 21).drop 16) (SPB.streamSlotB t) *
      C44.cmTab (ρ.take 12) lam ((pt.take 21).take 16) N 17 0 := by
  have hslot : SPB.streamSlotB t < 2 ^ (21 - 16) := by unfold SPB.streamSlotB; split_ifs <;> norm_num
  have h1 := C44.cMW_eqW 21 16 (SPB.streamSlotB t) N hN lam (ρ.take 12) pt
  rw [mul_assoc, ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem cMB_fst (kc pt : List E2) :
    (SPB.cMB kc).1 pt =
      eqAtF [(kc.take 13).getD 12 0] 0 * eqAtF ((pt.take 21).drop 16) (SPB.streamSlotB 0) *
        C44.cmTab ((kc.take 13).take 12) (kc.drop 13) ((pt.take 21).take 16) 3072 17 0 +
      eqAtF [(kc.take 13).getD 12 0] 1 * eqAtF ((pt.take 21).drop 16) (SPB.streamSlotB 1) *
        C44.cmTab ((kc.take 13).take 12) (kc.drop 13) ((pt.take 21).take 16) 2560 17 0 := by
  unfold SPB.cMB
  dsimp only
  rw [cMB_half_weight _ _ _ 0 3072 (by norm_num), cMB_half_weight _ _ _ 1 2560 (by norm_num)]

/-- **Asymmetric two-half Link `M` as a fast `21`-var claim** (`ρ'`, `λ`, value). -/
def cMBF (ρ' lam : List FE2) (v : FE2) : FClaim :=
  ⟨fun x =>
    eqAtF [ρ'.getD 12 0] 0 * eqAtF ((x.take 21).drop 16) (SPB.streamSlotB 0) *
      (cmTabF (ρ'.take 12) lam ((x.take 21).take 16) 3072 17).getD 0 0 +
    eqAtF [ρ'.getD 12 0] 1 * eqAtF ((x.take 21).drop 16) (SPB.streamSlotB 1) *
      (cmTabF (ρ'.take 12) lam ((x.take 21).take 16) 2560 17).getD 0 0, v⟩

theorem cMBF_dec (kc : List FE2) : (cMBF (kc.take 13) (kc.drop 13) 0).dec = SPB.cMB (kc.map FE2.toE2) := by
  simp only [FClaim.dec, cMBF]
  refine Prod.ext (funext fun x => ?_) toE2_zero'
  dsimp only
  rw [cMB_fst, toE2_add', toE2_mul', toE2_mul', toE2_mul', toE2_mul',
    cmTabF_spec _ _ _ _ _ _ (by norm_num), cmTabF_spec _ _ _ _ _ _ (by norm_num)]
  simp only [toE2_eqAtF, List.map_cons, List.map_nil, toE2_getD, List.map_drop, List.map_take, map_toE2_ofE2]

/-! ## Link `in` in closed form -/

theorem cInB_fst (kc pt : List E2) :
    (SPB.cInB kc).1 pt =
      eqPt (kc.take 10) (pt.take (kc.take 10).length) *
      eqMask7 ((kc.take 13).drop 10) ((pt.drop (kc.take 10).length).take 3) *
      ∑ l ∈ range 25, eqAtF (kc.drop 13) l *
        eqPt ([] ++ bitsF (0 + l) 8) ((pt.drop (kc.take 10).length).drop 3) := by
  unfold SPB.cInB eqMask7
  dsimp only
  rw [Finset.mul_sum (s := range 7), Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [List.append_assoc, eqPt_appendB, eqPt_appendB, bitsF_length, C44.eqPt_bitsF', List.take_take, min_self, List.nil_append, Nat.zero_add]
  ring

/-- Link `in` (`21` vars, `7,168` rows) as a fast claim. -/
def cInBF (kc : List FE2) : FClaim :=
  ⟨fun x =>
    let rLo := kc.take 10
    let xHi := x.drop rLo.length
    eqPtF rLo (x.take rLo.length) *
      eqMask7 ((kc.take 13).drop 10) (xHi.take 3) *
      (laneSF (kc.drop 13) [] 0 25 8 0).f (xHi.drop 3), 0⟩

theorem cInBF_dec (kc : List FE2) : (cInBF kc).dec = SPB.cInB (kc.map FE2.toE2) := by
  refine Prod.ext (funext fun x => ?_) toE2_zero'
  rw [cInB_fst]
  have hL := congrFun (congrArg Prod.fst (laneSF_dec (kc.drop 13) [] 0 25 8 0))
    ((x.drop (kc.take 10).length).drop 3)
  simp only [FClaim.dec, List.map_drop, List.map_nil, List.length_take] at hL
  simp only [FClaim.dec, cInBF, toE2_mul', toE2_eqPtF, toE2_eqMask7, List.map_take, List.map_drop,
    map_toE2_ofE2, List.length_take, List.length_map]
  rw [hL]

/-! ## Claim 4 (`b1-link`, `7,168` rows, asymmetric two-half) in closed form -/

theorem wYB_eq (kc pt : List E2) : SPB.wYB kc pt =
    contShiftF SPB.contRowsB (kc.take 13) (pt.take 13) *
      ∑ l ∈ range 25, eqAtF (kc.drop 13) l * eqPt ([] ++ bitsF (150 + l) 8) (pt.drop 13) := by
  unfold SPB.wYB
  rw [contShiftF_eq 13 SPB.contRowsB_nodup SPB.contRowsB_bounds, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eqPt_appendB, bitsF_length, C44.eqPt_bitsF', List.take_take, min_self, List.nil_append]
  ring

theorem toE2_selX0B (ρ : List FE2) : FE2.toE2 (SPB.selX0B ρ) = SPB.selX0B (ρ.map FE2.toE2) := by
  simp only [SPB.selX0B, toE2_mul', toE2_eqAtF, List.map_cons, List.map_nil, toE2_getD]

theorem toE2_selX1B (ρ : List FE2) : FE2.toE2 (SPB.selX1B ρ) = SPB.selX1B (ρ.map FE2.toE2) := by
  simp only [SPB.selX1B, toE2_mul', toE2_eqAtF, List.map_cons, List.map_nil, toE2_getD]

/-- **Claim 4 (`21` vars) as a fast claim** (coordinates `kc = ρ ‖ λ`, value 0). -/
def cLinkBF (kc : List FE2) : FClaim :=
  let ρ := kc.take 13
  let lam := kc.drop 13
  ⟨fun x =>
    contShiftFast SPB.contRowsB ρ (x.take 13) * (laneSF lam [] 150 25 8 0).f (x.drop 13) +
    (cInBF kc).f x + (cMBF ρ lam 0).f x +
    SPB.selX0B ρ * (laneSF lam (ρ.take 10 ++ [0]) 704 17 10 0).f x +
    SPB.selX1B ρ * (laneSF lam (ρ.take 9 ++ [0, 1]) 704 17 10 0).f x, 0⟩

theorem cLinkBF_dec (kc : List FE2) : (cLinkBF kc).dec = SPB.cLinkB (kc.map FE2.toE2) := by
  refine Prod.ext (funext fun x => ?_) toE2_zero'
  have h1 := congrFun (congrArg Prod.fst (laneSF_dec (kc.drop 13) [] 150 25 8 0)) (x.drop 13)
  have h2 := congrFun (congrArg Prod.fst (cInBF_dec kc)) x
  have h3 := congrFun (congrArg Prod.fst (cMBF_dec kc)) x
  have h4 := congrFun (congrArg Prod.fst (laneSF_dec (kc.drop 13) ((kc.take 13).take 10 ++ [0]) 704 17 10 0)) x
  have h5 := congrFun (congrArg Prod.fst (laneSF_dec (kc.drop 13) ((kc.take 13).take 9 ++ [0, 1]) 704 17 10 0)) x
  simp only [FClaim.dec] at h1 h2 h3 h4 h5
  have hc : FE2.toE2 (contShiftFast SPB.contRowsB (kc.take 13) ((x.map FE2.ofE2).take 13)) =
      contShiftF SPB.contRowsB ((kc.map FE2.toE2).take 13) (x.take 13) := by
    rw [contShiftFast_eq, ← coe_tE, map_contShiftF, coe_tE, List.map_take, List.map_take, map_toE2_ofE2]
  simp only [FClaim.dec, cLinkBF, SPB.cLinkB, toE2_add', toE2_mul', hc, toE2_selX0B, toE2_selX1B]
  rw [wYB_eq]
  simp only [List.map_drop, List.map_take, List.map_nil, List.map_append, List.map_cons, toE2_zero', toE2_one']
    at h1 h2 h3 h4 h5 ⊢
  rw [h1, h2, h3, h4, h5]
  rfl

/-! ## The `M_32 = 22` lifted sponge output and body -/

/-- **The shape-B sponge output (`M_32 = 22`)** in the word field (`(spBot, spTop)` + `liftTowerF (cLinkBF kc)`). -/
def spSBF (o : KClaimF × KClaimF) (kc : List FE2) : PhF32 :=
  (o, [liftTowerF (cLinkBF kc)])

theorem spSBF_dec (o : KClaimF × KClaimF) (kc : List FE2) :
    PhF32.dec (spSBF o kc) = SPB.spSB (spDB o) (kc.map FE2.toE2) := by
  simp only [PhF32.dec, spSBF, SPB.spSB, List.map_cons, List.map_nil,
    liftTowerF_dec, cLinkBF_dec, spDB]

/-- **Fast `SPB.spongeBodyB`**: `MITM-TOP` 3-layer Direct-Frobenius caller/core at `h = 13`, plus `18` link coords. -/
def fSpongeBodyB : VF PhF32 :=
  VF.bind (VBMulti.fSpCaller6Multi 13) fun o =>
  VF.bind (fE2Samples gC1 (12 + 1 + 5)) fun kc =>
  VF.pure (spSBF o kc)

theorem tw_spongeBodyB : TwinF PhF32.dec SPB.spongeBodyB fSpongeBodyB := by
  unfold SPB.spongeBodyB fSpongeBodyB KsH.ksLinkProgB
  exact tw_bind (VBMulti.tw_spCaller6Multi 13) fun o =>
    tw_bind (tw_e2Samples _ _) fun kc =>
      tw_pure (spSBF_dec o kc)

/-- Closed-form `spFrobWtB slotOff` factored unconditionally into `(X[0], X[1..1+nLo], X[1+nLo..4+nLo], X[4+nLo..])`. -/
theorem spFrobWtB_fst (slotOff : ℕ) (claim : KClaim E2) (k : Fin 32) (pt : List E2) :
    KBB.spFrobWtB slotOff 13 claim k pt =
      let ptK := claim.point.map (invFrobE2 k.1)
      let wtK := claim.weights.map (invFrobE2 k.1)
      let ptLo := ptK.take 10
      let nLo := ptLo.length
      eqPt ptLo ((pt.drop 1).take nLo) *
        eqMask7 ((ptK.take 13).drop 10) ((pt.drop (1 + nLo)).take 3) *
        ∑ c ∈ range 2, eqPt (bitsF c 1) (pt.take 1) *
          ∑ m ∈ range 6, eqAtF (ptK.drop 13) m *
            ∑ l ∈ range 25, eqPt (bitsF (slotOff + 25 * m + l) 8) (pt.drop (4 + nLo)) *
              ∑ b : Fin 32, tau32E2 b * encodeTW (fun z ↦ wtK.getD (64 * l + z) 0) c b.1 := by
  unfold KBB.spFrobWtB eqMask7
  dsimp only
  set ptK := claim.point.map (invFrobE2 k.1)
  set wtK := claim.weights.map (invFrobE2 k.1)
  set ptLo := ptK.take 10
  set nLo := ptLo.length
  have hterm : ∀ c u m l,
      eqPt (bitsF c 1 ++ ptLo ++ bitsF u 3 ++ bitsF (slotOff + 25 * m + l) 8) pt =
        eqPt ptLo ((pt.drop 1).take nLo) * eqAtF ((pt.drop (1 + nLo)).take 3) u *
          eqPt (bitsF c 1) (pt.take 1) * eqPt (bitsF (slotOff + 25 * m + l) 8) (pt.drop (4 + nLo)) := by
    intro c u m l
    have h1 : (bitsF c 1 ++ ptLo ++ bitsF u 3).length = 4 + nLo := by simp [nLo]; omega
    have h2 : (bitsF c 1 ++ ptLo).length = 1 + nLo := by simp [nLo]
    rw [eqPt_appendB, eqPt_appendB, eqPt_appendB, h1, h2, bitsF_length]
    simp only [List.take_take, List.drop_take, Nat.min_eq_left (by omega : 1 ≤ 1 + nLo),
      Nat.min_eq_left (by omega : 1 + nLo ≤ 4 + nLo), min_self,
      show 1 + nLo - 1 = nLo by omega, show 4 + nLo - (1 + nLo) = 3 by omega, C44.eqPt_bitsF']
    ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (13 - 3 : ℕ) = 10 from rfl, hterm c u m l]
  ring

/-- Computable `FE2` Direct-Frobenius weight of `KClaimF` at slot offset `slotOff` and conjugate `k : Fin 32`. -/
def spFrobWtBF (slotOff : ℕ) (claim : KClaimF) (k : Fin 32) (pt : List FE2) : FE2 :=
  let ptK := claim.point.map (invFrobFE2 k.1)
  let wtK := claim.weights.map (invFrobFE2 k.1)
  let ptLo := ptK.take 10
  let nLo := ptLo.length
  eqPtF ptLo ((pt.drop 1).take nLo) *
    eqMask7 ((ptK.take 13).drop 10) ((pt.drop (1 + nLo)).take 3) *
    ∑ c ∈ range 2, eqPtF (bitsF c 1) (pt.take 1) *
      ∑ m ∈ range 6, eqAtF (ptK.drop 13) m *
        ∑ l ∈ range 25, eqPtF (bitsF (slotOff + 25 * m + l) 8) (pt.drop (4 + nLo)) *
          ∑ b : Fin 32, tau32FE2 b * encodeTW (fun z ↦ wtK.getD (64 * l + z) 0) c b.1

theorem toE2_spFrobWtBF (slotOff : ℕ) (claim : KClaimF) (k : Fin 32) (pt : List E2) :
    FE2.toE2 (spFrobWtBF slotOff claim k (pt.map FE2.ofE2)) = KBB.spFrobWtB slotOff 13 claim.dec k pt := by
  rw [spFrobWtB_fst slotOff claim.dec k pt]
  unfold spFrobWtBF
  dsimp only
  have hptK : (claim.point.map (invFrobFE2 k.1)).map FE2.toE2 = claim.dec.point.map (invFrobE2 k.1) := by
    simp only [KClaimF.dec, List.map_map]
    exact List.map_congr_left fun a _ => toE2_invFrobFE2 k.1 a
  have hwtK : ∀ i, FE2.toE2 ((claim.weights.map (invFrobFE2 k.1)).getD i 0) =
      (claim.dec.weights.map (invFrobE2 k.1)).getD i 0 := fun i => by
    simp only [KClaimF.dec, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
      ← Array.getElem?_toList, Array.toList_map, List.map_map, List.getElem?_map]
    cases claim.weights.toList[i]? with
    | none => exact toE2_zero'
    | some a => exact toE2_invFrobFE2 k.1 a
  have hnLo : ((claim.point.map (invFrobFE2 k.1)).take 10).length =
      ((claim.dec.point.map (invFrobE2 k.1)).take 10).length := by
    simp [KClaimF.dec]
  rw [hnLo, toE2_mul', toE2_mul', toE2_eqPtF, toE2_eqMask7]
  simp only [List.map_take, List.map_drop, map_toE2_ofE2, hptK]
  congr 1
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, coe_tE, toE2_eqPtF, List.map_take, map_toE2_ofE2,
    show (bitsF c 1 : List FE2).map FE2.toE2 = bitsF c 1 from by simpa only [← coe_tE] using map_bitsF tE c 1]
  congr 1
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, coe_tE, toE2_eqAtF, List.map_drop, hptK]
  congr 1
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, coe_tE, toE2_eqPtF, List.map_drop, map_toE2_ofE2,
    show (bitsF (slotOff + 25 * m + l) 8 : List FE2).map FE2.toE2 = bitsF (slotOff + 25 * m + l) 8 from by
      simpa only [← coe_tE] using map_bitsF tE (slotOff + 25 * m + l) 8]
  congr 1
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, coe_tE, toE2_tau32FE2, toE2_encodeTW]
  congr 1
  unfold encodeTW
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · exact hwtK (64 * l + z)
  · rfl

end Lvm6.V
