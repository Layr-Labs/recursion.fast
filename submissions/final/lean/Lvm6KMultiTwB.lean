-- Fast `FE2` and `m2B` twins for the unpacked multi-segment (D = 4, S = 6, `080` 9-rd local sumcheck,
-- `GF(2^32)` `encode^T` 9-round / `E(31)` input end) sponge caller (`spCaller6Multi`). Purely Shape-B-local;
-- reuses `WRep.tro` / `WRep.dot` / `Lvm6VTwL` / `Lvm6VTwH` / `Lvm6VTwS` / `Lvm6VM2K` symbolic kernels.
import Lvm6KMultiSpongeB
import PackedBundle0200
import Lvm6VM2K
import Lvm6VPhiU

set_option autoImplicit false

namespace Lvm6.VBMulti

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.KBB Lvm6.Tower32
open Finset

/-! ## Fast `iotaGB`, `080` 9-rd `Wt9F` / `batchWF9`, and multi-segment layers -/

theorem map_iotaGB {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F')
    (h step : ℕ) (point : List F) (rc : UInt64 → F) :
    φ (iotaGB h step point rc) = iotaGB h step (point.map φ) (fun x => φ (rc x)) := by
  simp only [iotaGB, activeMask29, map_sumF, List.map_map, Function.comp_def, map_mul, map_add, map_one,
    map_getD, ← List.map_drop, ← List.map_take, ← map_eqKernelF, map_eqAtF]

/-- 25-lane selector array placing `eqY[y]` at lane `x + 5 * y` (column `x < 5`), `0` elsewhere. -/
def eqLx9 {F : Type} [Field F] (eqY : Array F) (x : ℕ) : Array F :=
  (Array.range 25).map fun l => if l % 5 == x then eqY.getD (l / 5) 0 else 0

theorem map_eqLx9 {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F') (eqY : Array F) (x : ℕ) :
    (eqLx9 eqY x).map φ = eqLx9 (eqY.map φ) x := by
  simp only [eqLx9, Array.map_map]
  refine congrArg (fun f => (Array.range 25).map f) (funext fun l => ?_)
  dsimp only [Function.comp_def]
  split_ifs
  · exact (arr_getD_map φ eqY (l / 5)).symm
  · exact map_zero φ

/-- `Wt9F w x lv` equals `weightedRefF (eqKernelAF (lv.take 6)) (eqLx9 (eqKernelAF (lv.drop 6)) x) w` for `|lv| = 9`, `x < 5`. -/
theorem wt9_weightedRef {F : Type} [Field F] [Algebra K F] (lv w : List F) (hl : lv.length = 9)
    {x : ℕ} (hx : x < 5) :
    Wt9F w x lv = weightedRefF (eqKernelAF (lv.take 6)) (eqLx9 (eqKernelAF (lv.drop 6)) x) w := by
  have h6 : (lv.take 6).length = 6 := by simp [hl]
  have h3 : (lv.drop 6).length = 3 := by simp [hl]
  have hsplit : ∀ y < 5, ∀ z < 64, eqAtF lv (64 * y + z) = eqAtF (lv.take 6) z * eqAtF (lv.drop 6) y := by
    intro y hy z hz
    conv_lhs => rw [← List.take_append_drop 6 lv]
    rw [eqAtF_append, h6, eqAtF_mod (lv.take 6), h6, show (2 : ℕ) ^ 6 = 64 from rfl]
    congr 2 <;> omega
  rw [Wt9F, show (320 : ℕ) = 5 * 64 from rfl, sum_range_mulK 5 64]
  simp only [weightedRefF, sumF_map_range, array_getD_toArrayF, Finset.mul_sum]
  rw [show (25 : ℕ) = 5 * 5 from rfl, sum_range_mulK 5 5]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' := Finset.mem_range.1 hy
  -- On RHS, only `c = x` survives in `∑ c ∈ range 5`
  have hcol : ∑ c ∈ range 5, ∑ z ∈ range 64,
      (eqLx9 (eqKernelAF (lv.drop 6)) x).getD (5 * y + c) 0 *
        ((eqKernelAF (lv.take 6)).getD z 0 * w.getD ((5 * y + c) * 64 + z) 0) =
      ∑ z ∈ range 64, (eqKernelAF (lv.drop 6)).getD y 0 *
        ((eqKernelAF (lv.take 6)).getD z 0 * w.getD ((5 * y + x) * 64 + z) 0) := by
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun z _ => ?_
      have hlt : 5 * y + x < 25 := by omega
      simp only [eqLx9, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hlt,
        ite_true, Option.map_some, Option.getD_some, show (5 * y + x) % 5 = x by omega, beq_self_eq_true,
        show (5 * y + x) / 5 = y by omega]
    · intro c hc hne
      have hc' := Finset.mem_range.1 hc
      have hlt : 5 * y + c < 25 := by omega
      refine Finset.sum_eq_zero fun z _ => ?_
      simp only [eqLx9, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hlt,
        ite_true, Option.map_some, Option.getD_some, show (5 * y + c) % 5 = c by omega,
        beq_iff_eq, ite_eq_right hne, zero_mul]
    · intro hnx; exact absurd (Finset.mem_range.2 hx) hnx
  have hcol' : ∑ c ∈ range 5, ∑ z ∈ range 64,
      (eqLx9 (eqKernelAF (lv.drop 6)) x).getD (5 * y + c) 0 *
        ((eqKernelAF (lv.take 6)).getD z 0 * w.getD ((5 * y + c) * 64 + z) 0) =
      ∑ c ∈ range 5, ∑ z ∈ range 64,
        (eqLx9 (eqKernelAF (lv.drop 6)) x).getD (5 * y + c) 0 *
          ((eqKernelAF (lv.take 6)).getD z 0 * w.getD (64 * (5 * y + c) + z) 0) :=
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z _ => by rw [Nat.mul_comm (5 * y + c) 64]
  rw [← hcol', hcol]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' := Finset.mem_range.1 hz
  rw [eqKernelAF_getD, eqKernelAF_getD, h3, h6, ite_eq_left (by omega), ite_eq_left (by omega),
    hsplit y hy' z hz', show (64 * y + z) / 64 = y by omega, show (64 * y + z) % 64 = z by omega,
    show 64 * (x + 5 * y) + z = (5 * y + x) * 64 + z by ring]
  ring

/-- 25-lane weights for `batchWF9`: `eqY[l / 5] * beta ^ (l % 5)`. -/
def laneWA9 {F : Type} [Field F] (eqY : Array F) (beta : F) : Array F :=
  let b2 := beta * beta
  let b3 := b2 * beta
  let b4 := b2 * b2
  let bp : Array F := #[1, beta, b2, b3, b4]
  (Array.range 25).map fun l => eqY.getD (l / 5) 0 * bp.getD (l % 5) 0

theorem laneWA9_getD {F : Type} [Field F] (eqY : Array F) (beta : F) {l : ℕ} (hl : l < 25) :
    (laneWA9 eqY beta).getD l 0 = eqY.getD (l / 5) 0 * beta ^ (l % 5) := by
  simp only [laneWA9, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hl,
    ite_true, Option.map_some, Option.getD_some]
  congr 1
  have h5 : l % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rcases (show l % 5 = 0 ∨ l % 5 = 1 ∨ l % 5 = 2 ∨ l % 5 = 3 ∨ l % 5 = 4 by omega) with
    h | h | h | h | h <;> rw [h]
  · simp
  · simp
  · simp [pow_succ]
  · simp [pow_succ]
  · simp [pow_succ]; ring

theorem map_laneWA9 {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F']
    (φ : F →+* F') (eqY : Array F) (beta : F) :
    (laneWA9 eqY beta).map φ = laneWA9 (eqY.map φ) (φ beta) := by
  simp only [laneWA9, Array.map_map]
  refine congrArg (fun f => (Array.range 25).map f) (funext fun l => ?_)
  dsimp only [Function.comp_def]
  rw [map_mul, ← arr_getD_map φ eqY (l / 5)]
  congr 1
  have h5 : l % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rcases (show l % 5 = 0 ∨ l % 5 = 1 ∨ l % 5 = 2 ∨ l % 5 = 3 ∨ l % 5 = 4 by omega) with
    h | h | h | h | h <;> simp [h, map_mul, map_one]

/-- **`batchWF9` is a rank-1 outer product** (`|lv| = 9`), reusing `WRep.tro` with zero new constructors. -/
theorem batchWF9_outer {F : Type} [Field F] [Algebra K F] (lv : List F) (hl : lv.length = 9) (beta : F) :
    batchWF9 lv beta = outerUGF (eqKernelAF (lv.take 6)) (laneWA9 (eqKernelAF (lv.drop 6)) beta) := by
  unfold batchWF9 outerUGF
  refine List.map_congr_left fun j hj => ?_
  have hj : j < 1600 := by simpa [keccakBits] using hj
  rw [laneWA9_getD _ _ (by omega)]
  have h6 : (lv.take 6).length = 6 := by simp [hl]
  have h3 : (lv.drop 6).length = 3 := by simp [hl]
  have hz : j % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hy : j / 64 / 5 < 5 := by omega
  have hsp : eqAtF lv (64 * (j / 64 / 5) + j % 64) =
      eqAtF (lv.take 6) (j % 64) * eqAtF (lv.drop 6) (j / 64 / 5) := by
    conv_lhs => rw [← List.take_append_drop 6 lv]
    rw [eqAtF_append, h6, eqAtF_mod (lv.take 6), h6, show (2 : ℕ) ^ 6 = 64 from rfl]
    congr 2 <;> omega
  simp only [eqKernelF_getD, eqKernelAF_getD, hl, h6, h3, show (2 : ℕ) ^ 9 = 512 from rfl,
    show (2 : ℕ) ^ 6 = 64 from rfl, show (2 : ℕ) ^ 3 = 8 from rfl]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), hsp]
  ring

/-- Fast `laneWA9` using `m2B`. -/
def laneWA9B (eqY : Array FE2) (beta : FE2) : Array FE2 :=
  let b2 := m2B beta beta
  let b3 := m2B b2 beta
  let b4 := m2B b2 b2
  let bp : Array FE2 := #[1, beta, b2, b3, b4]
  (Array.range 25).map fun l => m2B (eqY.getD (l / 5) 0) (bp.getD (l % 5) 0)

theorem laneWA9B_eq (eqY : Array FE2) (beta : FE2) : laneWA9B eqY beta = laneWA9 eqY beta := by
  simp only [laneWA9B, laneWA9, m2B_mul]

theorem t5B_congr {F : Type} [Field F] {W W' : ℕ → F} (h : ∀ x < 5, W x = W' x) (fin : F) (b4 : List F) :
    t5B W fin b4 = t5B W' fin b4 := by
  simp only [t5B, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]

theorem map_t5B {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (W : ℕ → F) (fin : F) (b4 : List F) :
    (t5B W fin b4).map φ = t5B (fun x => φ (W x)) (φ fin) (b4.map φ) := by
  simp only [t5B, List.map_cons, List.map_nil, map_add, map_mul, map_inv₀, map_one, map_getD]

theorem map_chiCheck9 {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (W : ℕ → F) (t : List F) :
    φ (chiCheck9 W t) = chiCheck9 (fun x => φ (W x)) (t.map φ) := by
  simp only [chiCheck9, map_sum, map_mul, map_add, map_one, map_getD]

theorem map_horner5 {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (beta : F) (t : List F) :
    φ (horner5 beta t) = horner5 (φ beta) (t.map φ) := by
  simp only [horner5, map_add, map_mul, map_getD]

/-- `C_pow⁻¹` in `FE2`. -/
def cPowInvFE2 : FE2 := FE2.ofK cPowInvFK

/-- `ρ` (length 6) in `FE2`. -/
def rhoPowFE2 : List FE2 := rhoPowFK.map FE2.ofK

theorem toE2_cPowInvFE2 : FE2.toE2 cPowInvFE2 = cPowInvF := by
  show FE2.toE2 (FE2.ofK cPowInvFK) = kF (FK.toBF64 cPowInvFK)
  rw [FE2.toE2_ofK]
  rfl

theorem map_rhoPowFE2 : rhoPowFE2.map FE2.toE2 = rhoPowF := by
  simp only [rhoPowFE2, rhoPowF, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  show FE2.toE2 (FE2.ofK x) = kF (FK.toBF64 x)
  rw [FE2.toE2_ofK]
  rfl

/-- Generalized fast 5-column tail for arbitrary `Wf : ℕ → FE2`. -/
def fLayerTailMultiW (Wf : ℕ → FE2) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 4) fun b4 =>
  let eqZ := eqKernelAF (z6 lv.1)
  let eqY := eqKernelAF (lv.1.drop 6)
  let t := t5B Wf lv.2 b4
  VF.guard (decide (chiCheck9 Wf t = lv.2)) <|
  VF.bind (fE2Sample gC4B) fun beta =>
  VF.pure ⟨horner5 beta t, [], point,
    .tro (z6 lv.1) eqZ (laneWA9 eqY beta) (z6_length _) rfl⟩

theorem tw_layerTailMultiW (Wf : ℕ → FE2) (WE : ℕ → E2) (hW : ∀ x < 5, FE2.toE2 (Wf x) = WE x)
    (point : List FE2) (lv : List FE2 × FE2) (hlv : lv.1.length = 9) :
    TwinF LClaim.dec (layerTailBW WE (point.map FE2.toE2) (scD lv)) (fLayerTailMultiW Wf point lv) := by
  unfold layerTailBW fLayerTailMultiW
  refine tw_bind (tw_e2Reads 4) fun b4 => ?_
  have ht5 : (t5B Wf lv.2 b4).map FE2.toE2 = t5B WE (scD lv).2 (b4.map FE2.toE2) := by
    change (t5B Wf lv.2 b4).map tE = _
    rw [map_t5B]
    exact t5B_congr (fun x hx => hW x hx) _ _
  have hchi : FE2.toE2 (chiCheck9 Wf (t5B Wf lv.2 b4)) =
      chiCheck9 WE (t5B WE (scD lv).2 (b4.map FE2.toE2)) := by
    change tE (chiCheck9 _ _) = _
    rw [map_chiCheck9]
    have ht5' : (t5B Wf lv.2 b4).map tE = t5B WE (scD lv).2 (b4.map FE2.toE2) := ht5
    rw [ht5']
    refine Finset.sum_congr rfl fun x hx => ?_
    dsimp only
    change FE2.toE2 (Wf x) * _ = _
    rw [hW x (Finset.mem_range.1 hx)]
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC4B) fun beta => tw_pure ?_)
  · exact (Eq.congr_left hchi.symm).trans (toE2_eq_iff _ _)
  · have hl' : (lv.1.map FE2.toE2).length = 9 := by simp [hlv]
    simp only [LClaim.dec, WRep.dec, scD, List.map_nil]
    have hv : FE2.toE2 (horner5 beta (t5B Wf lv.2 b4)) =
        horner5 (FE2.toE2 beta) (t5B WE (FE2.toE2 lv.2) (b4.map FE2.toE2)) := by
      change tE (horner5 beta _) = _
      rw [map_horner5]
      exact congrArg (horner5 (tE beta)) ht5
    have hwt : outerUGF ((eqKernelAF (z6 lv.1)).map FE2.toE2) ((laneWA9 (eqKernelAF (lv.1.drop 6)) beta).map FE2.toE2) =
        batchWF9 (lv.1.map FE2.toE2) (FE2.toE2 beta) := by
      rw [z6_eq (by omega), batchWF9_outer _ hl', ← coe_tE, map_laneWA9, map_eqKernelAF, map_eqKernelAF,
        List.map_take, List.map_drop]
    exact congrArg₂ (fun v wt => KClaim.mk v [] (point.map FE2.toE2) (linearTransposeF wt)) hv hwt

theorem tw_packRoundsNL (g : ℕ) : ∀ (rs : List FE2) (value : FE2),
    TwinP (fun r => r.2.length = rs.length) pkD
      (Lvm6.KPack.packRoundsN g (rs.map FE2.toE2) (FE2.toE2 value)) (fPackRoundsN g rs value)
  | [], _ => twP_pure rfl rfl
  | r :: rs, value =>
    tw_bindG (f := fun msg => e2Sample g >>= fun c => Lvm6.KPack.packRoundsN g (rs.map FE2.toE2)
        (polyEvalF msg c) >>= fun res => pure (res.1, c :: res.2))
      (tw_roundPoly 3 value (some r)) fun msg =>
      tw_bindG (f := fun c => Lvm6.KPack.packRoundsN g (rs.map FE2.toE2) (polyEvalF (msg.map FE2.toE2) c) >>=
          fun res => pure (res.1, c :: res.2))
        (tw_e2Sample g) fun c => by
        try dsimp only
        rw [← toE2_polyEvalF]
        exact twP_bind (tw_packRoundsNL g rs _) fun res hres => twP_pure rfl (by simp [hres])

theorem map_chiInvCheck9 {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (W : ℕ → F) (t : List F) :
    φ (chiInvCheck9 W t) = chiInvCheck9 (fun x => φ (W x)) (t.map φ) := by
  simp only [chiInvCheck9, map_sum, map_mul, map_add, map_one, map_getD]

theorem map_eqPtPoly {F F' : Type} [Field F] [Field F'] (φ : F →+* F') : ∀ (a b : List F),
    φ (eqPtPoly a b) = eqPtPoly (a.map φ) (b.map φ)
  | [], _ => by simp [eqPtPoly]
  | _ :: _, [] => by simp [eqPtPoly]
  | a :: as, b :: bs => by
    simp only [eqPtPoly, List.map_cons, List.zipWith_cons_cons, List.prod_cons, map_mul, map_add, map_one]
    exact congrArg (HMul.hMul _) (map_eqPtPoly φ as bs)

/-- 25-lane weights for `mitmOutWt`: `eqY[l / 5] * eqC[l % 5]`. -/
def laneWMitm {F : Type} [Field F] (eqY eqC : Array F) : Array F :=
  (Array.range 25).map fun l => eqY.getD (l / 5) 0 * eqC.getD (l % 5) 0

theorem laneWMitm_getD {F : Type} [Field F] (eqY eqC : Array F) {l : ℕ} (hl : l < 25) :
    (laneWMitm eqY eqC).getD l 0 = eqY.getD (l / 5) 0 * eqC.getD (l % 5) 0 := by
  simp only [laneWMitm, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hl,
    ite_true, Option.map_some, Option.getD_some]

theorem map_laneWMitm {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F') (eqY eqC : Array F) :
    (laneWMitm eqY eqC).map φ = laneWMitm (eqY.map φ) (eqC.map φ) := by
  simp only [laneWMitm, Array.map_map]
  refine congrArg (fun f => (Array.range 25).map f) (funext fun l => ?_)
  dsimp only [Function.comp_def]
  rw [map_mul, ← arr_getD_map φ eqY (l / 5), ← arr_getD_map φ eqC (l % 5)]

/-- **`mitmOutWt` is a rank-1 outer product** (`|rzy| = 9`, `|rc| = 3`), reusing `WRep.tro`. -/
theorem mitmOutWt_outer {F : Type} [Field F] [Algebra K F] (rzy rc : List F) (hl : rzy.length = 9) (hc : rc.length = 3) :
    mitmOutWt rzy rc = outerUGF (eqKernelAF (rzy.take 6)) (laneWMitm (eqKernelAF (rzy.drop 6)) (eqKernelAF rc)) := by
  unfold mitmOutWt outerUGF
  refine List.map_congr_left fun j hj => ?_
  have hj : j < 1600 := by exact List.mem_range.1 hj
  rw [laneWMitm_getD _ _ (by omega)]
  have h6 : (rzy.take 6).length = 6 := by simp [hl]
  have h3 : (rzy.drop 6).length = 3 := by simp [hl]
  have hz : j % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hy : j / 64 / 5 < 5 := by omega
  have hx : j / 64 % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hsp : eqAtF rzy (64 * (j / 64 / 5) + j % 64) =
      eqAtF (rzy.take 6) (j % 64) * eqAtF (rzy.drop 6) (j / 64 / 5) := by
    conv_lhs => rw [← List.take_append_drop 6 rzy]
    rw [eqAtF_append, h6, eqAtF_mod (rzy.take 6), h6, show (2 : ℕ) ^ 6 = 64 from rfl]
    congr 2 <;> omega
  simp only [eqKernelAF_getD, h6, h3, hc, show (2 : ℕ) ^ 6 = 64 from rfl, show (2 : ℕ) ^ 3 = 8 from rfl]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), hsp]
  ring

/-- Fast `laneWMitm` using `m2B`. -/
def laneWMitmB (eqY eqC : Array FE2) : Array FE2 :=
  (Array.range 25).map fun l => m2B (eqY.getD (l / 5) 0) (eqC.getD (l % 5) 0)

theorem laneWMitmB_eq (eqY eqC : Array FE2) : laneWMitmB eqY eqC = laneWMitm eqY eqC := by
  simp only [laneWMitmB, laneWMitm, m2B_mul]

/-- Fast `outerUGF` into `Array FE2` using `m2B`. -/
def outerUGFArrB (a b : Array FE2) : Array FE2 :=
  (Array.range keccakBits).map fun j => m2B (a.getD (j % 64) 0) (b.getD (j / 64) 0)

theorem outerUGFArrB_eq (a b : Array FE2) : outerUGFArrB a b = (outerUGF a b).toArray := by
  apply Array.ext'
  simp only [outerUGFArrB, outerUGF, Array.toList_map, Array.toList_range, List.toList_toArray, m2B_mul]

/-- Fast `eqPtPoly` using `m2B`. -/
def eqPtPolyB : List FE2 → List FE2 → FE2
  | [], _ => 1
  | _ :: _, [] => 1
  | a :: as, b :: bs => m2B (m2B a b + m2B (1 + a) (1 + b)) (eqPtPolyB as bs)

theorem eqPtPolyB_eq : ∀ (a b : List FE2), eqPtPolyB a b = eqPtPoly a b
  | [], _ => by simp [eqPtPolyB, eqPtPoly]
  | _ :: _, [] => by simp [eqPtPolyB, eqPtPoly]
  | a :: as, b :: bs => by
    simp only [eqPtPolyB, eqPtPoly, List.zipWith_cons_cons, List.prod_cons, m2B_mul]
    exact congrArg (HMul.hMul _) (eqPtPolyB_eq as bs)

/-- Fast unpacked multi-segment layer (`layer6Multi h step`, Layers 2–3). -/
def fLayerMulti (h step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h step c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate 9 none)) fun lv =>
  let eqZ := eqKernelAF (z6 lv.1)
  let eqY := eqKernelAF (lv.1.drop 6)
  let W : Array FE2 := (Array.range 5).map fun x => c.W.dot (z6 lv.1) eqZ (eqLx9 eqY x)
  fLayerTailMultiW (fun x => W.getD x 0) vp.2 lv

theorem tw_layer6Multi (h step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (layer6Multi h step c.dec) (fLayerMulti h step c) := by
  unfold layer6Multi fLayerMulti
  have hval : c.dec.value + iotaSB h step c.dec =
      FE2.toE2 (c.value + iotaGB h step c.point c.W.rc) := by
    have hiota : iotaSB h step c.dec = iotaGB h step c.dec.point (rcRefF c.dec.weights) := rfl
    rw [hiota, toE2_add', LClaim.dec]
    congr 1
    rw [← coe_tE, map_iotaGB]
    congr 1
    funext x
    exact (toE2_rc c.W x).symm
  rw [hval]
  refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
  refine twP_bind (tw_sumcheckPlainL gC3 4 9 vp.1) fun lv hlv => ?_
  refine tw_layerTailMultiW _ _ (fun x hx => ?_) vp.2 lv hlv
  have hl : ((scD lv).1).length = 9 := by simp [scD, hlv]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hx, ite_true,
    Option.map_some, Option.getD_some]
  rw [toE2_dot _ _ (z6_length _), z6_eq (by omega), wt9_weightedRef _ _ hl hx]
  simp only [← coe_tE, map_eqLx9, map_eqKernelAF, LClaim.dec, scD, List.map_take, List.map_drop]

/-- Fast `MITM-TOP` tail (`E(9), G(3)`) returning `(c2 : LClaim, spTop : KClaimF)`. -/
def fMitmTailB (h : ℕ) (Wf Wb : ℕ → FE2) (point : List FE2) (lv : List FE2 × FE2) : VF (LClaim × KClaimF) :=
  VF.bind (fE2Reads 9) fun ab9 =>
  let tB := ab9.drop 4
  let bwdVal := chiInvCheck9 Wb tB
  let tA := t5B Wf (lv.2 + bwdVal) (ab9.take 4)
  VF.guard (decide (chiCheck9 Wf tA + bwdVal = lv.2)) <|
  VF.bind (fE2Sample gC4B) fun beta =>
  let eqZ := eqKernelAF (z6 lv.1)
  let eqY := eqKernelAF (lv.1.drop 6)
  let lA := laneWA9 eqY beta
  let wTopArr := (outerUGF eqZ lA).toArray
  let c2 : LClaim := ⟨horner5 beta tA, [], point, .tro (z6 lv.1) eqZ lA (z6_length _) rfl⟩
  let spTop : KClaimF := ⟨horner5 beta tB + iotaGB h 0 point (WRep.mat wTopArr).rc, [], point, wTopArr⟩
  VF.pure (c2, spTop)

theorem tw_mitmTailB (h : ℕ) (Wf Wb : ℕ → FE2) (WEf WEb : ℕ → E2)
    (hWf : ∀ x < 5, FE2.toE2 (Wf x) = WEf x) (hWb : ∀ x < 5, FE2.toE2 (Wb x) = WEb x)
    (point : List FE2) (lv : List FE2 × FE2) (hlv : lv.1.length = 9) :
    TwinF (fun p : LClaim × KClaimF => (p.1.dec, p.2.dec))
      (mitmTailB h WEf WEb (point.map FE2.toE2) (scD lv))
      (fMitmTailB h Wf Wb point lv) := by
  unfold mitmTailB mitmTailCont mitmMkPair fMitmTailB
  refine tw_bind (tw_e2Reads 9) fun ab9 => ?_
  have hbwd : FE2.toE2 (chiInvCheck9 Wb (ab9.drop 4)) =
      chiInvCheck9 WEb ((ab9.map FE2.toE2).drop 4) := by
    change tE (chiInvCheck9 _ _) = _
    rw [map_chiInvCheck9, List.map_drop]
    refine Finset.sum_congr rfl fun x hx => ?_
    dsimp only
    change FE2.toE2 (Wb x) * _ = _
    rw [hWb x (Finset.mem_range.1 hx)]
    rfl
  have ht5 : (t5B Wf (lv.2 + chiInvCheck9 Wb (ab9.drop 4)) (ab9.take 4)).map FE2.toE2 =
      t5B WEf ((scD lv).2 + chiInvCheck9 WEb ((ab9.map FE2.toE2).drop 4)) ((ab9.map FE2.toE2).take 4) := by
    change (t5B _ _ _).map tE = _
    rw [map_t5B, map_add, List.map_take]
    change t5B (fun x => FE2.toE2 (Wf x)) (FE2.toE2 lv.2 + FE2.toE2 (chiInvCheck9 Wb (ab9.drop 4))) _ = _
    rw [hbwd]
    exact t5B_congr hWf _ _
  have hchi : FE2.toE2 (chiCheck9 Wf (t5B Wf (lv.2 + chiInvCheck9 Wb (ab9.drop 4)) (ab9.take 4)) +
        chiInvCheck9 Wb (ab9.drop 4)) =
      chiCheck9 WEf (t5B WEf ((scD lv).2 + chiInvCheck9 WEb ((ab9.map FE2.toE2).drop 4)) ((ab9.map FE2.toE2).take 4)) +
        chiInvCheck9 WEb ((ab9.map FE2.toE2).drop 4) := by
    rw [toE2_add', hbwd]
    refine congrArg (fun a => a + _) ?_
    change tE (chiCheck9 _ _) = _
    rw [map_chiCheck9]
    have ht5' : (t5B Wf (lv.2 + chiInvCheck9 Wb (ab9.drop 4)) (ab9.take 4)).map tE = _ := ht5
    rw [ht5']
    refine Finset.sum_congr rfl fun x hx => ?_
    dsimp only
    change FE2.toE2 (Wf x) * _ = _
    rw [hWf x (Finset.mem_range.1 hx)]
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC4B) fun beta => tw_pure ?_)
  · exact (Eq.congr_left hchi.symm).trans (toE2_eq_iff _ _)
  · have hl' : (lv.1.map FE2.toE2).length = 9 := by simp [hlv]
    have hwt : outerUGF ((eqKernelAF (z6 lv.1)).map FE2.toE2)
          ((laneWA9 (eqKernelAF (lv.1.drop 6)) beta).map FE2.toE2) =
        batchWF9 (lv.1.map FE2.toE2) (FE2.toE2 beta) := by
      rw [z6_eq (by omega), batchWF9_outer _ hl', ← coe_tE, map_laneWA9, map_eqKernelAF, map_eqKernelAF,
        List.map_take, List.map_drop]
    have hwtArr : (outerUGF (eqKernelAF (z6 lv.1)) (laneWA9 (eqKernelAF (lv.1.drop 6)) beta)).toArray.toList.map FE2.toE2 =
        batchWF9 (lv.1.map FE2.toE2) (FE2.toE2 beta) := by
      rw [List.toList_toArray, ← coe_tE, map_outerUGF, coe_tE]
      exact hwt
    have hvA : FE2.toE2 (horner5 beta (t5B Wf (lv.2 + chiInvCheck9 Wb (ab9.drop 4)) (ab9.take 4))) =
        horner5 (FE2.toE2 beta)
          (t5B WEf ((scD lv).2 + chiInvCheck9 WEb ((ab9.map FE2.toE2).drop 4)) ((ab9.map FE2.toE2).take 4)) := by
      change tE (horner5 beta _) = _
      rw [map_horner5]
      exact congrArg (horner5 (tE beta)) ht5
    have hvB : FE2.toE2 (horner5 beta (ab9.drop 4)) =
        horner5 (FE2.toE2 beta) ((ab9.map FE2.toE2).drop 4) := by
      change tE (horner5 beta _) = _
      rw [map_horner5, List.map_drop]
      rfl
    have hiota : FE2.toE2 (iotaGB h 0 point (WRep.mat (outerUGF (eqKernelAF (z6 lv.1)) (laneWA9 (eqKernelAF (lv.1.drop 6)) beta)).toArray).rc) =
        iotaSB h 0 ⟨0, [], point.map FE2.toE2, batchWF9 (lv.1.map FE2.toE2) (FE2.toE2 beta)⟩ := by
      generalize (outerUGF (eqKernelAF (z6 lv.1)) (laneWA9 (eqKernelAF (lv.1.drop 6)) beta)).toArray = wA at hwtArr
      generalize batchWF9 (lv.1.map FE2.toE2) (FE2.toE2 beta) = wB at hwtArr
      change tE (iotaGB h 0 point (WRep.mat wA).rc) = iotaGB h 0 (point.map tE) (rcRefF wB)
      rw [map_iotaGB]
      refine congrArg (iotaGB h 0 _) (funext fun rc => ?_)
      have hrc := toE2_rc (WRep.mat wA) rc
      simp only [WRep.dec, hwtArr] at hrc
      exact hrc
    refine Prod.ext ?_ ?_
    · simp only [LClaim.dec, WRep.dec, scD, List.map_nil]
      exact congrArg₂ (fun v wt => KClaim.mk v [] (point.map FE2.toE2) (linearTransposeF wt)) hvA hwt
    · simp only [KClaimF.dec, scD, List.map_nil, toE2_add', hvB, hiota, hwtArr]

/-- Fast `MITM-TOP` top 2-round layer (`16` deg-3 equality rounds + `9` deg-4 plain rounds + `fMitmTailB`). -/
def fMitmTopLayer (h : ℕ) (rxm rzy rc : List FE2) : VF (LClaim × KClaimF) :=
  let eqZ := eqKernelAF (z6 rzy)
  let eqY := eqKernelAF (rzy.drop 6)
  let eqC := eqKernelAF rc
  let wFwd : WRep := .tro (z6 rzy) eqZ (laneWMitm eqY eqC) (z6_length _) rfl
  let init := iotaGB h 1 rxm wFwd.rc
  VF.bind (fSumcheck gC3 init 4 (rxm.map some)) fun vp =>
  VF.bind (fSumcheck gC4B vp.2 5 (List.replicate 9 none)) fun lv =>
  let eqZ' := eqKernelAF (z6 lv.1)
  let eqY' := eqKernelAF (lv.1.drop 6)
  let Wf : Array FE2 := (Array.range 5).map fun x => wFwd.dot (z6 lv.1) eqZ' (eqLx9 eqY' x)
  let eqRzy := eqPtPoly rzy lv.1
  fMitmTailB h (fun x => Wf.getD x 0) (fun x => eqRzy * eqAtF rc x) vp.1 lv

theorem tw_mitmTopLayer (h : ℕ) (rxm rzy rc : List FE2) (hrzy : rzy.length = 9) (hrc : rc.length = 3) :
    TwinF (fun p : LClaim × KClaimF => (p.1.dec, p.2.dec))
      (mitmTopLayer h (rxm.map FE2.toE2) (rzy.map FE2.toE2) (rc.map FE2.toE2))
      (fMitmTopLayer h rxm rzy rc) := by
  unfold mitmTopLayer fMitmTopLayer
  dsimp only
  set wFwd : WRep := .tro (z6 rzy) (eqKernelAF (z6 rzy))
    (laneWMitm (eqKernelAF (rzy.drop 6)) (eqKernelAF rc)) (z6_length _) rfl
  have hwDec : wFwd.dec = linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2)) := by
    change linearTransposeF (outerUGF ((eqKernelAF (z6 rzy)).map FE2.toE2)
        ((laneWMitm (eqKernelAF (rzy.drop 6)) (eqKernelAF rc)).map FE2.toE2)) =
      linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2))
    refine congrArg linearTransposeF ?_
    rw [z6_eq (by omega), mitmOutWt_outer _ _ (by simp [hrzy]) (by simp [hrc]),
      ← coe_tE, map_laneWMitm, map_eqKernelAF, map_eqKernelAF, map_eqKernelAF,
      List.map_take, List.map_drop]
  have hinit : iotaSB h 1 ⟨0, [], rxm.map FE2.toE2, linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2))⟩ =
      FE2.toE2 (iotaGB h 1 rxm wFwd.rc) := by
    change iotaGB h 1 (rxm.map tE) (rcRefF (linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2)))) =
      tE (iotaGB h 1 rxm wFwd.rc)
    rw [map_iotaGB]
    refine congrArg (iotaGB h 1 _) (funext fun rc_ => ?_)
    rw [← hwDec]
    exact (toE2_rc wFwd rc_).symm
  rw [hinit]
  have hmodes : (rxm.map some).map (Option.map FE2.toE2) = (rxm.map FE2.toE2).map some := by
    simp [List.map_map]
  refine tw_bind (hmodes ▸ tw_sumcheck gC3 4 (rxm.map some) _) fun vp => ?_
  refine twP_bind (tw_sumcheckPlainL gC4B 5 9 vp.2) fun lv hlv => ?_
  refine tw_mitmTailB h _ _ _ _ (fun x hx => ?_) (fun x _ => ?_) vp.1 lv hlv
  · have hl : ((scD lv).1).length = 9 := by simp [scD, hlv]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hx, ite_true,
      Option.map_some, Option.getD_some]
    rw [toE2_dot _ _ (z6_length _), z6_eq (by omega), wt9_weightedRef _ _ hl hx, hwDec]
    simp only [← coe_tE, map_eqLx9, map_eqKernelAF, scD, List.map_take, List.map_drop]
  · rw [toE2_mul', ← coe_tE, map_eqPtPoly, map_eqAtF]; rfl

/-- Fast 3-layer `MITM-TOP` sponge core (`fMitmTopLayer` + `fLayerMulti 2` + `fLayerMulti 3`). -/
def fLayersMitmMulti (h : ℕ) (rxm rzy rc : List FE2) : VF (KClaimF × KClaimF) :=
  VF.bind (fMitmTopLayer h rxm rzy rc) fun p =>
  VF.bind (fLayerMulti h 2 p.1) fun c3 =>
  VF.bind (fLayerMulti h 3 c3) fun spBot =>
  VF.pure (toKFB spBot, p.2)

theorem tw_layersMitmMulti (h : ℕ) (rxm rzy rc : List FE2) (hrzy : rzy.length = 9) (hrc : rc.length = 3) :
    TwinF (fun p : KClaimF × KClaimF => (p.1.dec, p.2.dec))
      (layersMitmMulti h (rxm.map FE2.toE2) (rzy.map FE2.toE2) (rc.map FE2.toE2))
      (fLayersMitmMulti h rxm rzy rc) :=
  tw_bind (tw_mitmTopLayer h rxm rzy rc hrzy hrc) fun p =>
  tw_bind (tw_layer6Multi h 2 p.1) fun c3 =>
  tw_bind (tw_layer6Multi h 3 c3) fun spBot =>
  tw_pure (by simp only [toKFB_eq, toKF_dec])

/-- Decode `fSpCaller6Multi`'s `(spBot, spTop)` to `KBB.SpOutB`. -/
def spDB (o : KClaimF × KClaimF) : SpOutB := (o.1.dec, o.2.dec)

theorem tw_dDrawsL : ∀ n, TwinP (fun l => l.length = n) (List.map FE2.toE2) (Lvm6.K.dDraws n) (fDDraws n)
  | 0 => twP_pure rfl rfl
  | n + 1 => tw_bindG (f := fun x => Lvm6.K.dDraws n >>= fun xs => pure (x :: xs)) tw_dDraw fun x =>
      twP_bind (tw_dDrawsL n) fun xs hxs => twP_pure rfl (by simp [hxs])

theorem tw_gPointL (g n : ℕ) :
    TwinP (fun l => l.length = n + 1) (List.map FE2.toE2) (Lvm6.K.gPoint g n) (fGPoint g n) :=
  tw_bindG (tw_e2Sample g) fun c => twP_bind (tw_dDrawsL n) fun cs hcs => twP_pure rfl (by simp [hcs])

/-- Fast `MITM-TOP` sponge caller (`G(6), D(h+14)` + 3-layer core). -/
def fSpCaller6Multi (h : ℕ) : VF (KClaimF × KClaimF) :=
  VF.bind (fGPoint gMitmStartB (h + 14)) fun r =>
  fLayersMitmMulti h (r.take (h + 3)) ((r.drop (h + 3)).take 9) (r.drop (h + 12))

theorem tw_spCaller6Multi (h : ℕ) : TwinF spDB (spCaller6Multi h) (fSpCaller6Multi h) := by
  unfold spCaller6Multi fSpCaller6Multi
  refine twP_bind (tw_gPointL gMitmStartB (h + 14)) fun r hr => ?_
  simp only [← List.map_take, ← List.map_drop]
  exact tw_layersMitmMulti h _ _ _ (by simp [hr]) (by simp [hr])

/-! ## `m2B`-accelerated twins (deployed `V_16` path) -/

/-- `fLayerTailMultiW` on `m2B`. -/
def fLayerTailMultiWB (Wf : ℕ → FE2) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 4) fun b4 =>
  let eqZ := eqKernelAFB (z6 lv.1)
  let eqY := eqKernelAFB (lv.1.drop 6)
  let t := t5B Wf lv.2 b4
  VF.guard (decide (chiCheck9 Wf t = lv.2)) <|
  VF.bind (fE2Sample gC4B) fun beta =>
  VF.pure ⟨horner5 beta t, [], point,
    .tro (z6 lv.1) eqZ (laneWA9B eqY beta) (z6_length _) (eqKernelAFB_eq _)⟩

theorem fLayerTailMultiWB_eq : fLayerTailMultiWB = fLayerTailMultiW := by
  funext Wf point lv
  simp only [fLayerTailMultiWB, fLayerTailMultiW, eqKernelAFB_eq, laneWA9B_eq]

def fLayerMultiB (h step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h step c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate 9 none)) fun lv =>
  let eqZ := eqKernelAFB (z6 lv.1)
  let eqY := eqKernelAFB (lv.1.drop 6)
  let W : Array FE2 := (Array.range 5).map fun x => c.W.dotB (z6 lv.1) eqZ (eqLx9 eqY x)
  fLayerTailMultiWB (fun x => W.getD x 0) vp.2 lv

theorem fLayerMultiB_eq : fLayerMultiB = fLayerMulti := by
  funext h step c
  simp only [fLayerMultiB, fLayerMulti, fLayerTailMultiWB_eq, fSumcheckB_eq, WRep.dotB_eq, eqKernelAFB_eq]

def fMitmTailBB (h : ℕ) (Wf Wb : ℕ → FE2) (point : List FE2) (lv : List FE2 × FE2) : VF (LClaim × KClaimF) :=
  VF.bind (fE2Reads 9) fun ab9 =>
  let tB := ab9.drop 4
  let bwdVal := chiInvCheck9 Wb tB
  let tA := t5B Wf (lv.2 + bwdVal) (ab9.take 4)
  VF.guard (decide (chiCheck9 Wf tA + bwdVal = lv.2)) <|
  VF.bind (fE2Sample gC4B) fun beta =>
  let eqZ := eqKernelAFB (z6 lv.1)
  let eqY := eqKernelAFB (lv.1.drop 6)
  let lA := laneWA9B eqY beta
  let wTopArr := outerUGFArrB eqZ lA
  let c2 : LClaim := ⟨horner5 beta tA, [], point, .tro (z6 lv.1) eqZ lA (z6_length _) (eqKernelAFB_eq _)⟩
  let spTop : KClaimF := ⟨horner5 beta tB + iotaGB h 0 point (WRep.mat wTopArr).rc, [], point, wTopArr⟩
  VF.pure (c2, spTop)

theorem fMitmTailBB_eq : fMitmTailBB = fMitmTailB := by
  funext h Wf Wb point lv
  simp only [fMitmTailBB, fMitmTailB, eqKernelAFB_eq, laneWA9B_eq, outerUGFArrB_eq]

def fMitmTopLayerB (h : ℕ) (rxm rzy rc : List FE2) : VF (LClaim × KClaimF) :=
  let eqZ := eqKernelAFB (z6 rzy)
  let eqY := eqKernelAFB (rzy.drop 6)
  let eqC := eqKernelAFB rc
  let wFwd : WRep := .tro (z6 rzy) eqZ (laneWMitmB eqY eqC) (z6_length _) (eqKernelAFB_eq _)
  let init := iotaGB h 1 rxm wFwd.rc
  VF.bind (fSumcheckB gC3 init 4 (rxm.map some)) fun vp =>
  VF.bind (fSumcheckB gC4B vp.2 5 (List.replicate 9 none)) fun lv =>
  let eqZ' := eqKernelAFB (z6 lv.1)
  let eqY' := eqKernelAFB (lv.1.drop 6)
  let Wf : Array FE2 := (Array.range 5).map fun x => wFwd.dotB (z6 lv.1) eqZ' (eqLx9 eqY' x)
  let eqRzy := eqPtPolyB rzy lv.1
  fMitmTailBB h (fun x => Wf.getD x 0) (fun x => m2B eqRzy (eqAtFB rc x)) vp.1 lv

theorem fMitmTopLayerB_eq : fMitmTopLayerB = fMitmTopLayer := by
  funext h rxm rzy rc
  simp only [fMitmTopLayerB, fMitmTopLayer, eqKernelAFB_eq, laneWMitmB_eq, fSumcheckB_eq,
    WRep.dotB_eq, eqPtPolyB_eq, fMitmTailBB_eq, eqAtFB_eq, m2B_mul]

def fLayersMitmMultiB (h : ℕ) (rxm rzy rc : List FE2) : VF (KClaimF × KClaimF) :=
  VF.bind (fMitmTopLayerB h rxm rzy rc) fun p =>
  VF.bind (fLayerMultiB h 2 p.1) fun c3 =>
  VF.bind (fLayerMultiB h 3 c3) fun spBot =>
  VF.pure (toKFB spBot, p.2)

theorem fLayersMitmMultiB_eq : fLayersMitmMultiB = fLayersMitmMulti := by
  funext h rxm rzy rc
  simp only [fLayersMitmMultiB, fLayersMitmMulti, fMitmTopLayerB_eq, fLayerMultiB_eq]

def fSpCaller6MultiB (h : ℕ) : VF (KClaimF × KClaimF) :=
  VF.bind (fGPoint gMitmStartB (h + 14)) fun r =>
  fLayersMitmMultiB h (r.take (h + 3)) ((r.drop (h + 3)).take 9) (r.drop (h + 12))

theorem fSpCaller6MultiB_eq : fSpCaller6MultiB = fSpCaller6Multi := by
  funext h
  simp only [fSpCaller6MultiB, fSpCaller6Multi, fLayersMitmMultiB_eq]

/-- Deployed `MITM-TOP` sponge output retaining the rank-1 factor `(eqZ2, lA2)` of `sp2.weights = outerUGFArrB eqZ2 lA2`
so `frobDot8` evaluates `sp2` in `O(64 + 25)` instead of `O(64 × 25)` per Frobenius conjugate. -/
structure SpPairBF where
  sp1 : KClaimF
  sp2 : KClaimF
  eqZ2 : Array FE2
  lA2 : Array FE2
  h2 : sp2.weights = outerUGFArrB eqZ2 lA2

structure MitmTopBF where
  spTop : KClaimF
  eqZ : Array FE2
  lA : Array FE2
  hEq : spTop.weights = outerUGFArrB eqZ lA

def mkMitmTopBF (h : ℕ) (val : FE2) (point : List FE2) (eqZ lA : Array FE2) : MitmTopBF :=
  (fun wTopArr (hw : wTopArr = outerUGFArrB eqZ lA) =>
    ⟨⟨val + iotaGB h 0 point (WRep.mat wTopArr).rc, [], point, wTopArr⟩, eqZ, lA, hw⟩)
    (outerUGFArrB eqZ lA) rfl

def fMitmTailBBF (h : ℕ) (Wf Wb : ℕ → FE2) (point : List FE2) (lv : List FE2 × FE2) :
    VF (LClaim × MitmTopBF) :=
  VF.bind (fE2Reads 9) fun ab9 =>
  let tB := ab9.drop 4
  let bwdVal := chiInvCheck9 Wb tB
  let tA := t5B Wf (lv.2 + bwdVal) (ab9.take 4)
  VF.guard (decide (chiCheck9 Wf tA + bwdVal = lv.2)) <|
  VF.bind (fE2Sample gC4B) fun beta =>
  let eqZ := eqKernelAFB (z6 lv.1)
  let eqY := eqKernelAFB (lv.1.drop 6)
  let lA := laneWA9B eqY beta
  let c2 : LClaim := ⟨horner5 beta tA, [], point, .tro (z6 lv.1) eqZ lA (z6_length _) (eqKernelAFB_eq _)⟩
  VF.pure (c2, mkMitmTopBF h (horner5 beta tB) point eqZ lA)

def fMitmTopLayerBF (h : ℕ) (rxm rzy rc : List FE2) :
    VF (LClaim × MitmTopBF) :=
  let eqZ := eqKernelAFB (z6 rzy)
  let eqY := eqKernelAFB (rzy.drop 6)
  let eqC := eqKernelAFB rc
  let wFwd : WRep := .tro (z6 rzy) eqZ (laneWMitmB eqY eqC) (z6_length _) (eqKernelAFB_eq _)
  let init := iotaGB h 1 rxm wFwd.rc
  VF.bind (fSumcheckB gC3 init 4 (rxm.map some)) fun vp =>
  VF.bind (fSumcheckB gC4B vp.2 5 (List.replicate 9 none)) fun lv =>
  let eqZ' := eqKernelAFB (z6 lv.1)
  let eqY' := eqKernelAFB (lv.1.drop 6)
  let Wf : Array FE2 := (Array.range 5).map fun x => wFwd.dotB (z6 lv.1) eqZ' (eqLx9 eqY' x)
  let eqRzy := eqPtPolyB rzy lv.1
  fMitmTailBBF h (fun x => Wf.getD x 0) (fun x => m2B eqRzy (eqAtFB rc x)) vp.1 lv

def fLayersMitmMultiBF (h : ℕ) (rxm rzy rc : List FE2) : VF SpPairBF :=
  VF.bind (fMitmTopLayerBF h rxm rzy rc) fun p =>
  VF.bind (fLayerMultiB h 2 p.1) fun c3 =>
  VF.bind (fLayerMultiB h 3 c3) fun spBot =>
  VF.pure ⟨toKFB spBot, p.2.spTop, p.2.eqZ, p.2.lA, p.2.hEq⟩

def fSpCaller6MultiBF (h : ℕ) : VF SpPairBF :=
  VF.bind (fGPoint gMitmStartB (h + 14)) fun r =>
  fLayersMitmMultiBF h (r.take (h + 3)) ((r.drop (h + 3)).take 9) (r.drop (h + 12))

private theorem vf_bind_congr' {α β : Type} (m : VF α) {f g : α → VF β} (h : ∀ a, f a = g a) :
    VF.bind m f = VF.bind m g := by
  funext π tr; unfold VF.bind; cases m π tr with | none => rfl | some p => exact congrFun (congrFun (h p.1) π) p.2

private theorem vf_bind_assoc' {α β γ : Type} (m : VF α) (f : α → VF β) (g : β → VF γ) :
    VF.bind (VF.bind m f) g = VF.bind m (fun a => VF.bind (f a) g) := by
  funext π tr; unfold VF.bind; cases m π tr <;> rfl

private theorem vf_bind_guard' {α β : Type} (b : Bool) (m : VF α) (f : α → VF β) :
    VF.bind (VF.guard b m) f = VF.guard b (VF.bind m f) := by
  funext π tr; unfold VF.guard VF.bind; cases b <;> rfl

private theorem vf_bind_pure' {α β : Type} (a : α) (f : α → VF β) :
    VF.bind (VF.pure a) f = f a := rfl

theorem fSpCaller6MultiBF_bind {α : Type} (h : ℕ) (f : KClaimF × KClaimF → VF α)
    (g : SpPairBF → VF α) (hfg : ∀ p : SpPairBF, g p = f (p.sp1, p.sp2)) :
    VF.bind (fSpCaller6MultiBF h) g = VF.bind (fSpCaller6MultiB h) f := by
  unfold fSpCaller6MultiBF fSpCaller6MultiB fLayersMitmMultiBF fLayersMitmMultiB
    fMitmTopLayerBF fMitmTopLayerB fMitmTailBBF fMitmTailBB mkMitmTopBF
  simp only [vf_bind_assoc', vf_bind_guard', vf_bind_pure']
  refine vf_bind_congr' _ fun r =>
    vf_bind_congr' _ fun vp =>
    vf_bind_congr' _ fun lv =>
    vf_bind_congr' _ fun ab9 => ?_
  unfold VF.guard
  split
  · refine vf_bind_congr' _ fun beta =>
      vf_bind_congr' _ fun c3 =>
      vf_bind_congr' _ fun spBot => hfg _
  · rfl

end Lvm6.VBMulti
