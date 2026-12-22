-- M-s3: the D = 3, S = 8 form (before S4), kept for its shared lemmas; names with an S4 counterpart carry `_d3`.
-- Unpacked multi-segment (D = 3, S = 8, slotBits = 8, packBits = 0) Keccak reduction head (`kHead6Multi_d3`)
-- in the doom calculus. Start group `G(4) D(7)` (3 segment + 5 lane coords), committed middle-states scalar
-- `c_st`, 3 unpacked layers, and the 8-round middle-state opening on committed slots `25 * (m + 1) + l`.
import Lvm6KMultiLayerD3
import Lvm6KHead

set_option autoImplicit false

namespace Lvm6.KB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Multi-segment start mismatch table (`8 × 25` in a `2^8` cube) -/

section StartB

variable {F : Type} [Field F] [Algebra K F] [CharP F 2] (h : ℕ)

/-- Segment 7's 3-round output matches the claimed output lanes at `inst`. -/
def outClaimsTrueMidB_d3 (I : ℕ → ℕ → KeccakState) (inst output : List F) : Prop :=
  ∀ l < 25, stepMleK h inst (fun x ↦ laneWord (segStateB_d3 I 7 3 x) l) = output.getD l 0

/-- Each segment `m < 7`'s 3-round output agrees with segment `m + 1`'s committed input at `inst`. -/
def midAgreeB_d3 (I : ℕ → ℕ → KeccakState) (inst : List F) : Prop :=
  ∀ m < 7, ∀ l < 25, stepMleK h inst (fun x ↦ laneWord (segStateB_d3 I m 3 x) l) =
    stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)

/-- `committed` equals the segment-and-lane-weighted sum of committed middle states `I 1 .. I 7`. -/
def OpenTrueB_d3 (I : ℕ → ℕ → KeccakState) (inst segment lanesPt : List F) (committed : F) : Prop :=
  committed = ∑ m ∈ range 7, eqAtF segment m *
    ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)

/-- The 200 segment-output mismatches, indexed by `u = m + 8 * l` (`m < 8, l < 25`) in `2^8`. -/
def startDeltaB_d3 (I : ℕ → ℕ → KeccakState) (inst output : List F) (u : ℕ) : F :=
  if u / 8 < 25 then
    stepMleK h inst (fun x ↦ laneWord (segStateB_d3 I (u % 8) 3 x) (u / 8)) +
      (if u % 8 = 7 then output.getD (u / 8) 0
        else stepMleK h inst (fun x ↦ laneWord (I (u % 8 + 1) x) (u / 8)))
  else 0

theorem claims_of_zeroOnB_d3 (I : ℕ → ℕ → KeccakState) (inst output : List F)
    (hz : ZeroOnF (startDeltaB_d3 h I inst output) [] 8) :
    outClaimsTrueMidB_d3 h I inst output ∧ midAgreeB_d3 h I inst := by
  rw [zeroOnF_nil] at hz
  refine ⟨fun l hl ↦ ?_, fun m hm l hl ↦ ?_⟩
  · have := hz (7 + 8 * l) (by omega)
    have e1 : (7 + 8 * l) / 8 = l := by omega
    have e2 : (7 + 8 * l) % 8 = 7 := by omega
    rw [startDeltaB_d3, e1, e2, if_pos hl, if_pos rfl] at this
    exact addF_eq_zero_iff.1 this
  · have := hz (m + 8 * l) (by omega)
    have e1 : (m + 8 * l) / 8 = l := by omega
    have e2 : (m + 8 * l) % 8 = m := by omega
    rw [startDeltaB_d3, e1, e2, if_pos hl, if_neg (by omega)] at this
    exact addF_eq_zero_iff.1 this

theorem zeroOn_of_firstB_d3 (I : ℕ → ℕ → KeccakState) {inst segment lanesPt output : List F}
    (hi : inst.length = h) (hs : segment.length = 3) (hl : lanesPt.length = 5)
    (ho : output.length = 25) (committed : F)
    (hopen : OpenTrueB_d3 h I inst segment lanesPt committed)
    (htrue : ClaimTrueB (statesOfB_d3 I 0) h
      (firstClaimB_d3 inst segment lanesPt output committed)) :
    ZeroOnF (startDeltaB_d3 h I inst output) (segment ++ lanesPt) 8 := by
  rw [zeroOnF_full _ (by simp [hs, hl])]
  rw [ClaimTrueB, firstClaimB_sum_d3 h I hi hl] at htrue
  have hdot : dotF ((eqKernelF lanesPt).take 25) output =
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [dotF_eq _ _ (by simp [eqKernelF_length, hl, ho])]
    simp only [List.length_take, eqKernelF_length, hl]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD, eqKernelF_getD, hl, ite_eq_left (by omega)]
  have hseg : (eqKernelF segment).getD 7 0 = eqAtF segment 7 := by
    rw [eqKernelF_getD, hs]; simp
  change committed + (eqKernelF segment).getD 7 0 *
    dotF ((eqKernelF lanesPt).take 25) output = _ at htrue
  rw [hseg, hdot] at htrue
  rw [OpenTrueB_d3] at hopen
  have hsplit : ∑ w ∈ range (2 ^ 8), eqAtF (segment ++ lanesPt) w *
        startDeltaB_d3 h I inst output w =
      ∑ m ∈ range 8, eqAtF segment m * ∑ l ∈ range 32, eqAtF lanesPt l *
        startDeltaB_d3 h I inst output (8 * l + m) := by
    rw [show 2 ^ 8 = 32 * 8 from rfl, sum_range_mulK 32 8, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (8 * l + m) / 8 = l := by omega
    rw [eqAtF_append, hs, eqAtF_mod segment, hs, show (2 : ℕ) ^ 3 = 8 from rfl, e1,
      show (8 * l + m) % 8 = m by omega]
    ring
  have hzero : ∀ m < 8, ∑ x ∈ range 7, eqAtF lanesPt (25 + x) *
      startDeltaB_d3 h I inst output (8 * (25 + x) + m) = 0 := fun m hm ↦
    Finset.sum_eq_zero fun x _ ↦ by
      rw [startDeltaB_d3, if_neg (by omega), mul_zero]
  have hm_lt : ∀ m < 7, ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaB_d3 h I inst output (8 * l + m) =
      ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateB_d3 I m 3 x) l) +
      ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l) := by
    intro m hm
    rw [show 32 = 25 + 7 from rfl, Finset.sum_range_add, hzero m (by omega), add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDeltaB_d3, show (8 * l + m) / 8 = l by omega, show (8 * l + m) % 8 = m by omega,
      if_pos hl'', if_neg (by omega), mul_add]
  have hm7 : ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaB_d3 h I inst output (8 * l + 7) =
      ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateB_d3 I 7 3 x) l) +
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [show 32 = 25 + 7 from rfl, Finset.sum_range_add, hzero 7 (by norm_num), add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDeltaB_d3, show (8 * l + 7) / 8 = l by omega, show (8 * l + 7) % 8 = 7 by omega,
      if_pos hl'', if_pos rfl, mul_add]
  have hsum7 : ∑ m ∈ range 7, eqAtF segment m *
        ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaB_d3 h I inst output (8 * l + m) =
      (∑ m ∈ range 7, eqAtF segment m *
        ∑ l ∈ range 25, eqAtF lanesPt l *
          stepMleK h inst (fun x ↦ laneWord (segStateB_d3 I m 3 x) l)) +
      (∑ m ∈ range 7, eqAtF segment m *
        ∑ l ∈ range 25, eqAtF lanesPt l *
          stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hm_lt m (Finset.mem_range.1 hm), mul_add]
  rw [hsplit, Finset.sum_range_succ (n := 7), hsum7, hm7]
  rw [Finset.sum_range_succ (n := 7)] at htrue
  linear_combination (-1 : F) * htrue + (-1 : F) * hopen +
    (CharTwo.two_eq_zero (R := F)) * (eqAtF segment 7 *
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 + committed)

end StartB

/-! ## The 8-slot-bit middle-state opening (`25 ≤ o < 200`) -/

/-- Closed-form middle-state weight at slot point `ϱ`:
`Σ_{m < 7} eq(rseg, m) · Σ_{l < 25} eq(ϱ, 25*(m+1) + l) · eq(rlane, l)`. -/
def midWtB_d3 (rseg rlane ϱ : List E2) : E2 :=
  ∑ m ∈ range 7, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * eqAtF rlane l

/-- Slice-0 weight of slot `o < 256` for the 7 committed middle states (`25 ≤ o < 200`). -/
def wmFB_d3 (rseg rlane : List E2) (o : ℕ) : E2 :=
  if 25 ≤ o ∧ o < 200 then eqAtF rseg (o / 25 - 1) * eqAtF rlane (o % 25) else 0

/-- Middle-state weights extended over the 8 slot bits. -/
def WmFB_d3 (rseg rlane pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 8), eqAtF pt o * wmFB_d3 rseg rlane o

/-- Table slots at `inst`, extended over the 8 slot bits. -/
def QmFB (h : ℕ) (col : ℕ → K) (inst pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 8), eqAtF pt o * stepMleK h inst (fun x ↦ col (x + 2 ^ h * o))

/-- The 8-round middle-state opening sumcheck family. -/
def FmFB_d3 (h : ℕ) (col : ℕ → K) (inst rseg rlane acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ WmFB_d3 rseg rlane pt * QmFB h col inst pt) 8 acc

theorem FmFB_plain_d3 {β : Type} (h : ℕ) (col : β → ℕ → K) (inst rseg rlane : List E2) :
    PlainFamilyF (fun q acc ↦ FmFB_d3 h (col q) inst rseg rlane acc) 2 8 :=
  cube_plainFamilyF (fun q pt ↦ WmFB_d3 rseg rlane pt * QmFB h (col q) inst pt) 8
    fun _ pre post ↦ polyLEF_mle_mul _ _ _ _ pre post

/-- Summing over the 256 slots a function supported on `[25, 200)`. -/
theorem sum_mid_slotsB (f : ℕ → E2) :
    ∑ o ∈ range (2 ^ 8), (if 25 ≤ o ∧ o < 200 then f o else 0) =
      ∑ m ∈ range 7, ∑ l ∈ range 25, f (25 * (m + 1) + l) := by
  rw [show 2 ^ 8 = 25 + (7 * 25 + 56) from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ o ∈ range 25, (if 25 ≤ o ∧ o < 200 then f o else 0) = 0 :=
    Finset.sum_eq_zero fun o ho ↦ by rw [if_neg (by have := Finset.mem_range.1 ho; omega)]
  have h3 : ∑ o ∈ range 56, (if 25 ≤ 25 + (7 * 25 + o) ∧ 25 + (7 * 25 + o) < 200 then
      f (25 + (7 * 25 + o)) else 0) = 0 :=
    Finset.sum_eq_zero fun o _ ↦ by rw [if_neg (by omega)]
  rw [h1, h3, zero_add, add_zero, sum_range_mulK 7 25]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have hl' := Finset.mem_range.1 hl
  rw [if_pos (by omega), show 25 + (25 * m + l) = 25 * (m + 1) + l by omega]

theorem FmFB_nil_d3 (h : ℕ) (col : ℕ → K) (inst rseg rlane : List E2) :
    FmFB_d3 h col inst rseg rlane [] =
      ∑ m ∈ range 7, eqAtF rseg m * ∑ l ∈ range 25, eqAtF rlane l *
        stepMleK h inst (fun x ↦ col (x + 2 ^ h * (25 * (m + 1) + l))) := by
  rw [FmFB_d3, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 8), WmFB_d3 rseg rlane (bitsF u 8) * QmFB h col inst (bitsF u 8) =
      (if 25 ≤ u ∧ u < 200 then eqAtF rseg (u / 25 - 1) * eqAtF rlane (u % 25) *
        stepMleK h inst (fun x ↦ col (x + 2 ^ h * u)) else 0) := by
    intro u hu
    have hu' := Finset.mem_range.1 hu
    rw [WmFB_d3, QmFB, sum_eqAtF_bitsF hu', sum_eqAtF_bitsF hu', wmFB_d3]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hu, sum_mid_slotsB]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [show (25 * (m + 1) + l) / 25 - 1 = m by omega, show (25 * (m + 1) + l) % 25 = l by omega]
  ring

theorem WmFB_eq_d3 (rseg rlane pt : List E2) : WmFB_d3 rseg rlane pt = midWtB_d3 rseg rlane pt := by
  rw [WmFB_d3, midWtB_d3]
  have h : ∀ o, eqAtF pt o * wmFB_d3 rseg rlane o =
      if 25 ≤ o ∧ o < 200 then eqAtF rseg (o / 25 - 1) * (eqAtF pt o * eqAtF rlane (o % 25)) else 0 := by
    intro o; rw [wmFB_d3]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun o _ ↦ h o, sum_mid_slotsB]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [show (25 * (m + 1) + l) / 25 - 1 = m by omega, show (25 * (m + 1) + l) % 25 = l by omega]

theorem QmFB_full {h : ℕ} (col : ℕ → K) {inst pt : List E2} (ha : inst.length = h)
    (hpt : pt.length = 8) : QmFB h col inst pt = stepMleK (h + 8) (inst ++ pt) col := by
  rw [stepMleK, ← hpt, col_splitF ha, QmFB, hpt]
  rfl

/-! ## The unpacked multi-segment head program and doom-calculus spec -/

/-- Unpacked multi-segment (`D = 3, S = 8`) reduction head: `G(4) D(7)` -> `(rseg, rlane)`, `c_st`,
3 unpacked layers, 8 slot rounds, `c_out`, check with `midWtB_d3`. -/
def kHead6Multi_d3 (h : ℕ) (inst output : List E2) : VerifierProgram HeadOut :=
  gPoint gSegB 7 >>= fun sl ↦
  e2Read >>= fun cst ↦
  layers6Multi_d3 h (List.range 3)
    (firstClaimB_d3 inst (sl.take 3) (sl.drop 3) output cst) >>= fun claim ↦
  sumcheckE2 gC2 cst 3 (List.replicate 8 none) >>= fun om ↦
  e2Read >>= fun cout ↦
  VerifierProgram.require (midWtB_d3 (sl.take 3) (sl.drop 3) om.1 * cout = om.2) >>= fun _ ↦
  pure ⟨sl, cst, claim, om.1, cout⟩

def kHead6MultiFlat_d3 (h : ℕ) (inst output : List E2) : VerifierProgram HeadOut :=
  gPoint gSegB 7 >>= fun sl ↦
  VerifierProgram.readScalar >>= fun c ↦
  layers6Multi_d3 h (List.range' 0 (2 + 1))
    (firstClaimB_d3 inst (sl.take 3) (sl.drop 3) output (e2OfE c)) >>= fun claim ↦
  sumcheckE2 gC2 (e2OfE c) 3 (List.replicate 8 none) >>= fun om ↦
  e2Read >>= fun cout ↦
  VerifierProgram.require (midWtB_d3 (sl.take 3) (sl.drop 3) om.1 * cout = om.2) >>= fun _ ↦
  pure ⟨sl, e2OfE c, claim, om.1, cout⟩

theorem kHead6Multi_flat_d3 (h : ℕ) (inst output : List E2) :
    kHead6Multi_d3 h inst output = kHead6MultiFlat_d3 h inst output := by
  have heq : List.range 3 = List.range' 0 (2 + 1) := by rw [List.range_eq_range']
  simp only [kHead6Multi_d3, kHead6MultiFlat_d3, heq]
  rfl

variable {β : Type} {C : List Ev → Set β} [Finite β]

abbrev HeadPostB_d3 (h : ℕ) (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (R : β → Prop)
    (inst : List E2) (out : HeadOut) (hist : List Ev) : Prop :=
  out.sl.length = 8 ∧ ClaimShapeB h out.claim ∧ out.ϱm.length = 8 ∧
    Doomed C (fun q ↦ ClaimTrueB (statesOfB_d3 (I q) 3) h out.claim ∧
      stepMleK (h + 8) (inst ++ out.ϱm) (col q) = out.cout ∧ R q) hist

open Classical in
/-- Unpacked multi-segment head spec (`kHead6Multi_d3`). -/
noncomputable def headSpecMulti_d3 (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (h : ℕ)
    (hI : ∀ q m, m < 7 → ∀ x, ∀ l < 25,
      laneWord (I q (m + 1) x) l = col q (x + 2 ^ h * (25 * (m + 1) + l)))
    {inst output : List E2} (hi : inst.length = h) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (kHead6Multi_d3 h inst output)
      (Doomed C (fun q ↦ outClaimsTrueMidB_d3 h (I q) inst output ∧
        midAgreeB_d3 h (I q) inst ∧ R q))
      (HeadPostB_d3 (C := C) h I col R inst) εS 0 T :=
  Spec.congr (kHead6Multi_flat_d3 h inst output).symm <|
  let δ : β → ℕ → E2 := fun q ↦ startDeltaB_d3 h (I q) inst output
  ((gPointSpec (T := 0) hst hcard (g := gSegB) (by norm_num) 7 (ZeroAliveF δ R 8) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ R 8 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦ by
      obtain ⟨h1, h2⟩ := claims_of_zeroOnB_d3 h (I q) inst output hz
      exact ⟨h1, h2, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun sl ↦
  if hsl : sl.length = 8 then
    have hs : (sl.take 3).length = 3 := by simp [hsl]
    have hl : (sl.drop 3).length = 5 := by simp [hsl]
    ((doomRead (T := 0) hst (fun q ↦ ZeroAliveF δ R 8 sl q) zero_le).mono (fun _ hd ↦ hd.2)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun c ↦
    ((layersSpecMulti_d3 (T := 0) hst hcard
        (fun q ↦ OpenTrueB_d3 h (I q) inst (sl.take 3) (sl.drop 3) (e2OfE c) ∧ R q)
        I h errG_c2' 2 0 rfl _ (firstClaimB_shape_d3 (e2OfE c) hi hs)).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hct, hop, hR⟩ ↦
        ⟨hsl.le, by
          have := zeroOn_of_firstB_d3 h (I q) hi hs hl ho _ hop hct
          rwa [List.take_append_drop] at this, hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun claim ↦
    if hc : ClaimShapeB h claim then
      let R' : β → Prop := fun q ↦ ClaimTrueB (statesOfB_d3 (I q) 3) h claim ∧ R q
      ((sumcheckGSpec (T := 0) hst hcard R' (FmFB_plain_d3 h col inst (sl.take 3) (sl.drop 3))
          (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 8 [] (e2OfE c)
          (by simp)).mono
        (fun _ (hd : ClaimShapeB h claim ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hct, hR⟩ ↦
          ⟨hct, by
            have hsum : ∀ m ∈ range 7, ∑ l ∈ range 25, eqAtF (sl.drop 3) l *
                stepMleK h inst (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                ∑ l ∈ range 25, eqAtF (sl.drop 3) l *
                stepMleK h inst (fun x ↦ laneWord (I q (m + 1) x) l) :=
              fun m hm ↦ Finset.sum_congr rfl fun l hl' ↦ by
                rw [show (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                  (fun x ↦ laneWord (I q (m + 1) x) l) from
                    funext fun x ↦ (hI q m (Finset.mem_range.1 hm) x l (Finset.mem_range.1 hl')).symm]
            rw [OpenTrueB_d3, hv, FmFB_nil_d3]
            exact Finset.sum_congr rfl fun m hm ↦ congrArg (HMul.hMul _) (hsum m hm), hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun om ↦
      if hom : om.1.length = 8 then
        ((e2ReadSpec (T := T) hst _ hT).mono (fun _ hd ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl
          le_rfl).bind' fun cout ↦
        (Spec.require
          (Pre := Doomed C (fun q ↦ om.2 = FmFB_d3 h (col q) inst (sl.take 3) (sl.drop 3)
            ([] ++ om.1) ∧ R' q))
          (Post := fun _ hh ↦ Doomed C (fun q ↦ ClaimTrueB (statesOfB_d3 (I q) 3) h claim ∧
            stepMleK (h + 8) (inst ++ om.1) (col q) = cout ∧ R q) hh)
          fun _ hd hcheck ↦ Doomed.mono hd fun q ⟨hct, hcol, hR⟩ ↦ ⟨by
            rw [List.nil_append, FmFB_d3, cubeSumF_full _ hom, ← hcheck, WmFB_eq_d3,
              QmFB_full _ hi hom, hcol], hct, hR⟩).bind' fun _ ↦
        (Spec.ret (Post := HeadPostB_d3 (C := C) h I col R inst)
          (⟨sl, e2OfE c, claim, om.1, cout⟩ : HeadOut)).mono
          (fun _ hd ↦ ⟨hsl, hc, hom, hd⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hd ↦ hom hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hsl hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

/-! ## The unpacked multi-segment sponge programs -/

/-- Closed-form sponge input-end weight of slice `z` at slot point `ϱs` (slots `25*m + l`, `m < 8`). -/
def spWtB_d3 {F : Type} [Field F] (rseg w ϱs : List F) (z : ℕ) : F :=
  ∑ m ∈ range 8, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱs (25 * m + l) * w.getD (64 * l + z) 0

/-- Unpacked multi-segment sponge input end (`8` plain slot rounds, 64 slices). -/
def spongeEnd6Multi_d3 (h : ℕ) (claim : KClaim E2) : VerifierProgram EndOut :=
  sumcheckE2 gC2 claim.value 3 (List.replicate 8 none) >>= fun lv ↦
  e2Reads 64 >>= fun s ↦
  VerifierProgram.require (∑ z ∈ range 64,
    spWtB_d3 (claim.point.drop h) claim.weights lv.1 z * s.getD z 0 = lv.2) >>= fun _ ↦
  pure ⟨lv.1, claim.point.take h ++ lv.1, s⟩

/-- Unpacked multi-segment sponge core (`D = 3, S = 8`, `packBits = 0`). -/
def spongeCore6Multi_d3 (h : ℕ) (inst output : List E2) : VerifierProgram (HeadOut × EndOut) :=
  kHead6Multi_d3 h inst output >>= fun hd ↦ spongeEnd6Multi_d3 h hd.claim >>= fun en ↦ pure (hd, en)

/-- Unpacked multi-segment sponge caller (`h` instance coords, 25 scalars, `D = 3, S = 8` core). -/
def spCaller6Multi_d3 (h : ℕ) : VerifierProgram SpOut :=
  e2Samples gC1 h >>= fun r ↦
  e2Reads 25 >>= fun v ↦
  spongeCore6Multi_d3 h r v >>= fun res ↦
  pure (r, v, res)

theorem spCaller6Multi_eq_d3 (m : ℕ) :
    spCaller6Multi_d3 (m + 1) = (e2Samples gC1 (m + 1) >>= fun r ↦ e2Reads (24 + 1) >>= fun v ↦
      spongeCore6Multi_d3 (m + 1) r v >>= fun res ↦ pure (r, v, res)) := rfl

end Lvm6.KB
