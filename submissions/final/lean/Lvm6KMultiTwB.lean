import Lvm6PhBSp
import Lvm6PhBTyCheck
import Lvm6VM2K
import Lvm6VPhiU
import PackedBundle0212
import PackedBundle0266
import Lvm6Inner4Rel
import Lvm6FormatInner4Ary
import Lvm6FSCert
import PackedBundle0220Part1
import PackedBundle0237Part1
import PackedBundle0144Part1
import Lvm6VPhiRK
import Lvm6WhirProg
import PackedBundle0202
import LvmLog
import Lvm6VHdr
import Lvm6Inner4Node
section
set_option autoImplicit false
namespace Lvm6.VBMulti
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.KBB Lvm6.Tower32
open Finset
theorem map_iotaGB {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F')
    (h step : ℕ) (point : List F) (rc : UInt64 → F) :
    φ (iotaGB h step point rc) = iotaGB h step (point.map φ) (fun x => φ (rc x)) := by
  simp only [iotaGB, activeMask29, map_sumF, List.map_map, Function.comp_def, map_mul, map_add, map_one,
    map_getD, ← List.map_drop, ← List.map_take, ← map_eqKernelF, map_eqAtF]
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
def laneWMitmB (eqY eqC : Array FE2) : Array FE2 :=
  (Array.range 25).map fun l => m2B (eqY.getD (l / 5) 0) (eqC.getD (l % 5) 0)
theorem laneWMitmB_eq (eqY eqC : Array FE2) : laneWMitmB eqY eqC = laneWMitm eqY eqC := by
  simp only [laneWMitmB, laneWMitm, m2B_mul]
def outerUGFArrB (a b : Array FE2) : Array FE2 :=
  (Array.range keccakBits).map fun j => m2B (a.getD (j % 64) 0) (b.getD (j / 64) 0)
theorem outerUGFArrB_eq (a b : Array FE2) : outerUGFArrB a b = (outerUGF a b).toArray := by
  apply Array.ext'
  simp only [outerUGFArrB, outerUGF, Array.toList_map, Array.toList_range, List.toList_toArray, m2B_mul]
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
def spDB (o : KClaimF × KClaimF) : SpOutB := (o.1.dec, o.2.dec)
theorem tw_dDrawsL : ∀ n, TwinP (fun l => l.length = n) (List.map FE2.toE2) (Lvm6.K.dDraws n) (fDDraws n)
  | 0 => twP_pure rfl rfl
  | n + 1 => tw_bindG (f := fun x => Lvm6.K.dDraws n >>= fun xs => pure (x :: xs)) tw_dDraw fun x =>
      twP_bind (tw_dDrawsL n) fun xs hxs => twP_pure rfl (by simp [hxs])
theorem tw_gPointL (g n : ℕ) :
    TwinP (fun l => l.length = n + 1) (List.map FE2.toE2) (Lvm6.K.gPoint g n) (fGPoint g n) :=
  tw_bindG (tw_e2Sample g) fun c => twP_bind (tw_dDrawsL n) fun cs hcs => twP_pure rfl (by simp [hcs])
def fSpCaller6Multi (h : ℕ) : VF (KClaimF × KClaimF) :=
  VF.bind (fGPoint gMitmStartB (h + 14)) fun r =>
  fLayersMitmMulti h (r.take (h + 3)) ((r.drop (h + 3)).take 9) (r.drop (h + 12))
theorem tw_spCaller6Multi (h : ℕ) : TwinF spDB (spCaller6Multi h) (fSpCaller6Multi h) := by
  unfold spCaller6Multi fSpCaller6Multi
  refine twP_bind (tw_gPointL gMitmStartB (h + 14)) fun r hr => ?_
  simp only [← List.map_take, ← List.map_drop]
  exact tw_layersMitmMulti h _ _ _ (by simp [hr]) (by simp [hr])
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
end Lvm6.VBMulti
end
section
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.VBMulti Lvm6.Tower32
open Finset
abbrev PhF32 : Type := KClaimF × KClaimF
def PhF32.dec (p : PhF32) : SPB.TreeOut32 := (p.1.dec, p.2.dec)
def fSpongeBodyB : VF PhF32 := VBMulti.fSpCaller6Multi 12
theorem tw_spongeBodyB : TwinF PhF32.dec SPB.spongeBodyB fSpongeBodyB :=
  VBMulti.tw_spCaller6Multi 12
def eqMask29 {F : Type} [Field F] (r5 x5 : List F) : F :=
  ∑ u ∈ range 29, eqAtF r5 u * eqAtF x5 u
theorem toE2_eqMask29 (r5 x5 : List FE2) :
    FE2.toE2 (eqMask29 r5 x5) = eqMask29 (r5.map FE2.toE2) (x5.map FE2.toE2) := by
  unfold eqMask29
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_eqAtF, map_eqAtF]
theorem eqPt_appendB : ∀ (a b x : List E2),
    eqPt (a ++ b) x = eqPt a (x.take a.length) * eqPt b (x.drop a.length)
  | [], b, x => by simp [eqPt]
  | _ :: _, _, [] => by simp [eqPt]
  | a0 :: a, b, x0 :: x => by
    rw [List.cons_append, C44.eqPt_cons', eqPt_appendB a b x, List.length_cons, List.take_succ_cons,
      List.drop_succ_cons, C44.eqPt_cons', mul_assoc]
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
def jointXWindow {F : Type} [Field F] (r12 y9 : List F) (row src n : ℕ) : F :=
  ∑ j ∈ range n, eqAtF r12 (row + j) * eqAtF y9 (src + j)
def xChunkFactor {F : Type} [Field F] (r12 y9 : List F) (copyBit : ℕ) : F :=
  if copyBit = 1 then jointXWindow r12 y9 3200 507 2 else jointXWindow r12 y9 2752 60 448
def streamProjF (weights : List FE2) (l : ℕ) (next : Bool) : List FE2 :=
  (List.range 64).map fun z =>
    if next then (if z < 8 then weights.getD (64*l + (56+z)) 0 else 0)
    else (if 8 ≤ z then weights.getD (64*l + (z-8)) 0 else 0)
def streamScaleF (w : List FE2) (l : ℕ) (k : Fin 32) (pt : List FE2) : FE2 :=
  let wt := w.map (invFrobFE2 k.1)
  ∑ c ∈ range 2, encKF wt l c * eqAtF (pt.take 1) c
def streamLookupF (p : List FE2) : ℕ → FE2 :=
  let lo := eqKernelAF (p.take 10)
  let hi := eqKernelAF (p.drop 10)
  if p.length = 20 then fun w =>
    lo.getD (w%1024) 0 * hi.getD (w/1024%1024) 0
  else eqAtF p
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
def spFrobWtB_botF (claim : KClaimF) (k : Fin 32) (pt : List FE2) : FE2 :=
  let ptK := claim.point.map (invFrobFE2 k.1)
  let wtK := claim.weights.toList.map (invFrobFE2 k.1)
  let r12 := ptK.take 12
  let m0 := eqAtF (ptK.drop 12) 0
  let ptLo := ptK.take 7
  let nLo := ptLo.length
  let c0 := eqPtF (bitsF 0 1) (pt.take 1)
  let c1 := eqPtF (bitsF 1 1) (pt.take 1)
  let tHi5 :=
    eqPtF ptLo ((pt.drop 1).take nLo) * eqMask29 (r12.drop 7) ((pt.drop (1 + nLo)).take 5) *
      ∑ c ∈ range 2, eqPtF (bitsF c 1) (pt.take 1) *
        ∑ m ∈ range 5, eqAtF (ptK.drop 12) (m + 1) *
          ∑ l ∈ range 25, eqPtF (bitsF (25 * m + l) 8) (pt.drop (6 + nLo)) * encKF wtK l c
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
end Lvm6.V
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 wGE virtE gTau gZero gGamma gWire regSumW regSumT)
open Lvm6.QD (TyLayOk)
open Lvm6.Inner4Ary.Ty2 (phiBothE)
open Finset
def ksConstPieceOk (Ti : TInst6) (p : YReg) : Bool :=
  let c0 := NodeB.jointConst (Ti.ksW p.base)
  (List.range (2 ^ p.log)).all fun i => NodeB.jointConst (Ti.ksW (p.base + i)) == c0
def splitKsConstB (Ti : TInst6) : ℕ → YReg → List YReg
  | 0, reg => [reg]
  | fuel + 1, reg =>
    if reg.log ≤ 1 ∨ ksConstPieceOk Ti reg then [reg]
    else
      splitKsConstB Ti fuel ⟨reg.base, reg.log - 1, reg.src⟩ ++
      splitKsConstB Ti fuel ⟨reg.base + 2 ^ (reg.log - 1), reg.log - 1, reg.src⟩
def ksConstChkB (Ti : TInst6) : Bool :=
  Ti.lay.yregs.all fun reg =>
    reg.src != .ks ||
      (splitKsConstB Ti 12 reg).all fun p =>
        decide (p.log ≤ yVars ∧ p.base % 2 ^ p.log = 0) && ksConstPieceOk Ti p
structure PubLayOk (Ti : TInst6) : Prop where
  sflat : ∃ bs, Ti.lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨bs, Lvm6.Ty.relayRounds, .sflat⟩]
  sigma : ∃ bg, Ti.lay.yregs.filter (fun r ↦ r.src == .sigma) = [⟨bg, Lvm6.QD.sigLog, .sigma⟩]
  pub : Ti.lay.yregs.filter (fun r ↦ r.src == .pub) = [⟨Lvm6.QD.pubBase Ti, 10, .pub⟩]
  noQlt : ∀ r ∈ Ti.lay.yregs, r.src ≠ .qlt
def fAccProgBoth (ev0 ev1 : List FE2 → FE2) (acc : List FE2 × FE2) : VF Unit :=
  let s := acc.1.getD 0 0
  let r := acc.1.drop 1
  VF.guard (decide ((1 + s) * ev0 r + s * ev1 r = acc.2)) (VF.pure ())
theorem tw_accProgBoth {Q0 : Program} {lay0 : Lvm.Typed.Lay} {Q1 : Program} {lay1 : Lvm.Typed.Lay}
    {ev0 ev1 : List FE2 → FE2} (htab0 : PhiOk ev0 Q0 lay0) (htab1 : PhiOk ev1 Q1 lay1)
    (acc : List FE2 × FE2) :
    TwinF id (PhB.accProgBoth Q0 lay0 Q1 lay1 (acc.1.map FE2.toE2, FE2.toE2 acc.2))
      (fAccProgBoth ev0 ev1 acc) := by
  unfold PhB.accProgBoth fAccProgBoth
  refine tw_guard _ _ ?_ (tw_pure rfl)
  unfold phiBothE
  have hs : (acc.1.map FE2.toE2).getD 0 0 = FE2.toE2 (acc.1.getD 0 0) := (toE2_getD acc.1 0).symm
  have h0 : Lvm6.Ty.PhiQE Q0 lay0 ((acc.1.map FE2.toE2).drop 1) = FE2.toE2 (ev0 (acc.1.drop 1)) := by
    rw [← List.map_drop, htab0, Lvm6.Ty.PhiQE, map_tofE2_toE2]
  have h1 : Lvm6.Ty.PhiQE Q1 lay1 ((acc.1.map FE2.toE2).drop 1) = FE2.toE2 (ev1 (acc.1.drop 1)) := by
    rw [← List.map_drop, htab1, Lvm6.Ty.PhiQE, map_tofE2_toE2]
  dsimp only
  rw [hs, h0, h1, ← toE2_one', ← toE2_add', ← toE2_mul', ← toE2_mul', ← toE2_add']
  exact toE2_eq_iff _ _
def phiG4F (ev : List FE2 → FE2) (γ : FE2) (rxy : List FE2) : FE2 :=
  ev ([0, 0] ++ rxy) + γ * ev ([1, 0] ++ rxy) +
    (γ * γ) * (ev ([0, 1] ++ rxy) + ev ([1, 1] ++ rxy))
abbrev WireOutF : Type := FE2 × (List FE2 × FE2) × FE2
def woD (r : WireOutF) : E2 × (List E2 × E2) × E2 :=
  (FE2.toE2 r.1, scD r.2.1, FE2.toE2 r.2.2)
def fWireSumQ2B (v : List FE2) : VF WireOutF :=
  VF.bind (fE2Sample gGamma) fun γ =>
  VF.bind (fSumcheck gWire (wBatchF γ v) 3 (List.replicate yVars none)) fun rf =>
  VF.bind fReadF fun wEval =>
  VF.pure (γ, rf, wEval)
theorem tw_wireSumQ2B (v : List FE2) (v' : List E2) (hv : v' = v.map FE2.toE2) :
    TwinP (fun r => r.2.1.1.length = yVars) woD (PhB.wireSumQ2B v') (fWireSumQ2B v) := by
  subst hv
  unfold PhB.wireSumQ2B fWireSumQ2B
  refine tw_bindG (tw_e2Sample gGamma) fun γ => ?_
  beta_reduce
  rw [← toE2_wBatchF]
  exact twP_bind (tw_sumcheckPlainL _ _ _ _) fun rf hrf =>
    tw_bindG tw_e2Read fun wEval => twP_pure (by simp only [woD, scD]) hrf
structure OutBF where
  ry : List FE2
  c0 : FE2
  c1 : FE2
  rv : List FE2
  wEval : FE2
end Lvm6.V
end
section
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 regSumW regSumT)
open Lvm6.Tower32 (liftTowerF liftTowerF_dec)
open Finset
def wFrobWtBF (o : OutBF) (k : Fin 32) (X : List FE2) : FE2 :=
  (∑ b : Fin 32, Lvm6.Tower32.tau32FE2 b * Lvm6.Tower32.invFrobFE2 k.1 (PhB.wPlaneWt o.ry o.c0 o.c1 b.1)) *
    eqPtF (List.ofFn (fun i : Fin 14 => Lvm6.Tower32.invFrobFE2 k.1 (o.ry.getD i.1 0)) ++ bitsF 127 7) X
end Lvm6.V
end
section
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring
section MB
open Lvm6.Ty (TyInst6)
end MB
def m2Bc (a b : FE2) : FE2 := m2B a b
def foldRowFB (x : FE2) : ℕ → List RndF → (ℕ → FE2) → (ℕ → FE2)
  | 0, _, L => L
  | j + 1, rs, L =>
    let r := rs.headD default
    let c := r.α + m2B r.β x
    foldRowFB x j rs.tail fun u => L (2 * u + 1) + m2Bc c (L (2 * u))
def colGoB : ℕ → List FK → List FE2 → FE2
  | 0, _, _ => 1
  | n + 1, W, y => m2B ((1 - y.headD 0) + FE2.mulK (y.headD 0) (W.headD 0)) (colGoB n W.tail y.tail)
end Lvm6.V
end
section
section BroadPackedBundle0268
section ScopeLvm6VTwBProg
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Lvm6.ProgB
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Lvm
open Lvm6.Ty (TInst6)
open Lvm6.Ring Lvm6.Tower32
structure InstB where
  Ti0 : TInst6
  Ti1 : TInst6
  pwA : ℕ → FK
  pwB : ℕ → FK
  acc : List E2 × E2
end Lvm6.ProgB
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring Lvm6.Tower32
open Lvm6.Ty (TInst6)
def frobBundleOfF (sp : KClaimF × KClaimF) (o : OutBF) (μ : FE2) (ts : List FE2) : FrobBundleF32 :=
  let tK : Fin 32 → FE2 := fun k =>
    if k.1 = 0 then
      sp.1.value + μ * sp.2.value + (μ * μ) * o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
    else
      ts.getD (k.1 - 1) 0
  ⟨fun k => ⟨fun pt =>
    spFrobWtB_botF sp.1 k pt + invFrobFE2 k.1 μ * spFrobWtBF 0 sp.2 k pt +
      invFrobFE2 k.1 (μ * μ) * wFrobWtBF o k pt, tK k⟩⟩
def ringOutB1F (as : List Digest) : (List FE2 × List FE2) × FE2 :=
  (((as.take 4).map fe2OfAns, ((as.drop 4).take 8).map fe2OfAns), ansAt as 12)
end Lvm6.V
end ScopeLvm6VTwBProg
section ScopeCombinedCommit
set_option autoImplicit false
namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
  Lvm.E2V Finset
open scoped ENNReal
theorem boolPt_bitsB (b : Fin 21 → Bool) :
    boolPt 21 (bitsToNat b) = List.ofFn fun i : Fin 21 ↦ if b i then (1 : E2) else 0 := by
  rw [Lvm6.Whir.boolPt_eq]
  exact List.ofFn_inj.mpr (funext fun i ↦ by rw [testBit_bitsToNat])
end Lvm6.Subfield32.Deployed
end ScopeCombinedCommit
section ScopeSubfield32Badge
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)
@[inline] def kOfNat (n : ℕ) : FK := ⟨(Lvm6.Subfield32.encode n).toUInt64⟩
@[inline] def eF (n : ℕ) : FK := kOfNat (2 ^ n)
def rootsUpTo : ℕ → List FK
  | 0 => []
  | n + 1 => rootsUpTo n ++ [(vanL (rootsUpTo n) (eF n)).getD n 0]
def rootsN : List FK := rootsUpTo 20
def invRootsN : List FK := rootsN.map (·⁻¹)
def nwFH (a : FK) : List FK := List.zipWith fkMulB (vanL rootsN a) invRootsN
def valAtFB (κ ℓ : ℕ) (rs : List RndF) (hi : List FE2) (p : ℕ) (lane : ℕ → FE2) : FE2 :=
  let a := kOfNat p
  foldRowFB (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwFH a)
end Lvm6.Subfield32.Fast
end ScopeSubfield32Badge
end BroadPackedBundle0268
section BroadLvm6VBRing
set_option autoImplicit false
namespace Lvm6
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset Polynomial
open Lvm6.Ring Lvm6.Tower32
open scoped ENNReal
section FrobSpecB
variable {β : Type} [Finite β] {C : List Ev → Set β}
end FrobSpecB
section CountB
variable (M : ℕ)
end CountB
section DslB
variable {β : Type}
end DslB
end Lvm6
end BroadLvm6VBRing
end
section
section BroadLvm6NodeBCopy
set_option autoImplicit false
namespace Lvm6.NodeB
open RecursionFast Lvm LeanVM.Protocol LeanVM.Parameters Lvm6.Ty Lvm6.Tower32
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Node
def wsB0 (q32 : Stack) : List Word :=
  (List.range (2 ^ 15)).map fun j ↦
    if j < 19771 then BF64.toBitVec (unpackStack32 q32 (29 * 2 ^ 15 + j)) else BF64.toBitVec 0
def wsB1 (q32 : Stack) : List Word :=
  (List.range (2 ^ 15)).map fun j ↦
    if j < 27072 then BF64.toBitVec (unpackStack32 q32 (30 * 2 ^ 15 + j)) else BF64.toBitVec 0
def sigB0 (q32 : Stack) : Sig :=
  Lvm.QSig.sigAt'
    (fun a ↦ FK.ofBF64 (unpackStack32 q32 (479 * 2 ^ 11 + (a - sigI4.sg)))) sigI4.sg
def sigB1 (q32 : Stack) : Sig :=
  Lvm.QSig.sigAt'
    (fun a ↦ FK.ofBF64 (unpackStack32 q32 (495 * 2 ^ 11 + (a - sigI4.sg)))) sigI4.sg
def childB0 (q32 : Stack) : Signed :=
  let tr := Lvm6.Q.decode6 planPure4_t7 (wsB0 q32)
  ⟨reassemble4 planPure4_t7 tr, tr, sigB0 q32⟩
def childB1 (q32 : Stack) : Signed :=
  let tr := Lvm6.Q.decode6 planLeaf4_t8 (wsB1 q32)
  ⟨reassemble4 planLeaf4_t8 tr, tr, sigB1 q32⟩
def witOfB (x : Lvm6.Hdr) (q32 : Stack) : Wit :=
  .node x.c' (leafStmt x.h x.n.toNat) (childB0 q32) (childB1 q32)
end Lvm6.NodeB
end BroadLvm6NodeBCopy
section BroadLvm6NodeBThm
set_option autoImplicit false
namespace Lvm6.NodeB
open RecursionFast Lvm LeanVM.Parameters Lvm6.Ty Lvm6.Tower32
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Asm
open Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
end Lvm6.NodeB
end BroadLvm6NodeBThm
end
