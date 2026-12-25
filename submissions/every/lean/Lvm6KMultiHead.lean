-- M-s2 (S4 package WP2): the unpacked multi-segment head (start table, middle-state opening, head spec) and the
-- sponge programs at `D = 6, S = 4` (`r_seg ∈ E^2`, the slot space kept at `2^8`: middle states at slots
-- `25..99`, inputs at `0..99`), next to `Lvm6KMultiHead` (`D = 3, S = 8`). `QmFB`/`QmFB_full` are shared.
import Lvm6KMultiHeadD3
import Lvm6KMultiLayer

set_option autoImplicit false

namespace Lvm6.KB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Multi-segment start mismatch table (`4 × 25` in a `2^7` cube) -/

section StartB

variable {F : Type} [Field F] [Algebra K F] [CharP F 2] (h : ℕ)

/-- Segment 3's 6-round output matches the claimed output lanes at `inst`. -/
def outClaimsTrueMidB (I : ℕ → ℕ → KeccakState) (inst output : List F) : Prop :=
  ∀ l < 25, stepMleK h inst (fun x ↦ laneWord (segStateB I 3 6 x) l) = output.getD l 0

/-- Each segment `m < 3`'s 6-round output agrees with segment `m + 1`'s committed input at `inst`. -/
def midAgreeB (I : ℕ → ℕ → KeccakState) (inst : List F) : Prop :=
  ∀ m < 3, ∀ l < 25, stepMleK h inst (fun x ↦ laneWord (segStateB I m 6 x) l) =
    stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)

/-- `committed` equals the segment-and-lane-weighted sum of committed middle states `I 1 .. I 3`. -/
def OpenTrueB (I : ℕ → ℕ → KeccakState) (inst segment lanesPt : List F) (committed : F) : Prop :=
  committed = ∑ m ∈ range 3, eqAtF segment m *
    ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)

/-- The 100 segment-output mismatches, indexed by `u = m + 4 * l` (`m < 4, l < 25`) in `2^7`. -/
def startDeltaB (I : ℕ → ℕ → KeccakState) (inst output : List F) (u : ℕ) : F :=
  if u / 4 < 25 then
    stepMleK h inst (fun x ↦ laneWord (segStateB I (u % 4) 6 x) (u / 4)) +
      (if u % 4 = 3 then output.getD (u / 4) 0
        else stepMleK h inst (fun x ↦ laneWord (I (u % 4 + 1) x) (u / 4)))
  else 0

theorem claims_of_zeroOnB (I : ℕ → ℕ → KeccakState) (inst output : List F)
    (hz : ZeroOnF (startDeltaB h I inst output) [] 7) :
    outClaimsTrueMidB h I inst output ∧ midAgreeB h I inst := by
  rw [zeroOnF_nil] at hz
  refine ⟨fun l hl ↦ ?_, fun m hm l hl ↦ ?_⟩
  · have := hz (3 + 4 * l) (by omega)
    have e1 : (3 + 4 * l) / 4 = l := by omega
    have e2 : (3 + 4 * l) % 4 = 3 := by omega
    rw [startDeltaB, e1, e2, if_pos hl, if_pos rfl] at this
    exact addF_eq_zero_iff.1 this
  · have := hz (m + 4 * l) (by omega)
    have e1 : (m + 4 * l) / 4 = l := by omega
    have e2 : (m + 4 * l) % 4 = m := by omega
    rw [startDeltaB, e1, e2, if_pos hl, if_neg (by omega)] at this
    exact addF_eq_zero_iff.1 this

theorem zeroOn_of_firstB (I : ℕ → ℕ → KeccakState) {inst segment lanesPt output : List F}
    (hi : inst.length = h) (hs : segment.length = 2) (hl : lanesPt.length = 5)
    (ho : output.length = 25) (committed : F)
    (hopen : OpenTrueB h I inst segment lanesPt committed)
    (htrue : ClaimTrueG (statesOfB I 0) h 2
      (firstClaimB inst segment lanesPt output committed)) :
    ZeroOnF (startDeltaB h I inst output) (segment ++ lanesPt) 7 := by
  rw [zeroOnF_full _ (by simp [hs, hl])]
  rw [ClaimTrueG, firstClaimB_sum h I hi hl] at htrue
  have hdot : dotF ((eqKernelF lanesPt).take 25) output =
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [dotF_eq _ _ (by simp [eqKernelF_length, hl, ho])]
    simp only [List.length_take, eqKernelF_length, hl]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD, eqKernelF_getD, hl, ite_eq_left (by omega)]
  have hseg : (eqKernelF segment).getD 3 0 = eqAtF segment 3 := by
    rw [eqKernelF_getD, hs]; simp
  change committed + (eqKernelF segment).getD 3 0 *
    dotF ((eqKernelF lanesPt).take 25) output = _ at htrue
  rw [hseg, hdot] at htrue
  rw [OpenTrueB] at hopen
  have hsplit : ∑ w ∈ range (2 ^ 7), eqAtF (segment ++ lanesPt) w *
        startDeltaB h I inst output w =
      ∑ m ∈ range 4, eqAtF segment m * ∑ l ∈ range 32, eqAtF lanesPt l *
        startDeltaB h I inst output (4 * l + m) := by
    rw [show 2 ^ 7 = 32 * 4 from rfl, sum_range_mulK 32 4, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (4 * l + m) / 4 = l := by omega
    rw [eqAtF_append, hs, eqAtF_mod segment, hs, show (2 : ℕ) ^ 2 = 4 from rfl, e1,
      show (4 * l + m) % 4 = m by omega]
    ring
  have hzero : ∀ m < 4, ∑ x ∈ range 7, eqAtF lanesPt (25 + x) *
      startDeltaB h I inst output (4 * (25 + x) + m) = 0 := fun m hm ↦
    Finset.sum_eq_zero fun x _ ↦ by
      rw [startDeltaB, if_neg (by omega), mul_zero]
  have hm_lt : ∀ m < 3, ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaB h I inst output (4 * l + m) =
      ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateB I m 6 x) l) +
      ∑ l ∈ range 25, eqAtF lanesPt l * stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l) := by
    intro m hm
    rw [show 32 = 25 + 7 from rfl, Finset.sum_range_add, hzero m (by omega), add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDeltaB, show (4 * l + m) / 4 = l by omega, show (4 * l + m) % 4 = m by omega,
      if_pos hl'', if_neg (by omega), mul_add]
  have hm7 : ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaB h I inst output (4 * l + 3) =
      ∑ l ∈ range 25, eqAtF lanesPt l *
        stepMleK h inst (fun x ↦ laneWord (segStateB I 3 6 x) l) +
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 := by
    rw [show 32 = 25 + 7 from rfl, Finset.sum_range_add, hzero 3 (by norm_num), add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDeltaB, show (4 * l + 3) / 4 = l by omega, show (4 * l + 3) % 4 = 3 by omega,
      if_pos hl'', if_pos rfl, mul_add]
  have hsum7 : ∑ m ∈ range 3, eqAtF segment m *
        ∑ l ∈ range 32, eqAtF lanesPt l * startDeltaB h I inst output (4 * l + m) =
      (∑ m ∈ range 3, eqAtF segment m *
        ∑ l ∈ range 25, eqAtF lanesPt l *
          stepMleK h inst (fun x ↦ laneWord (segStateB I m 6 x) l)) +
      (∑ m ∈ range 3, eqAtF segment m *
        ∑ l ∈ range 25, eqAtF lanesPt l *
          stepMleK h inst (fun x ↦ laneWord (I (m + 1) x) l)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hm_lt m (Finset.mem_range.1 hm), mul_add]
  rw [hsplit, Finset.sum_range_succ (n := 3), hsum7, hm7]
  rw [Finset.sum_range_succ (n := 3)] at htrue
  linear_combination (-1 : F) * htrue + (-1 : F) * hopen +
    (CharTwo.two_eq_zero (R := F)) * (eqAtF segment 3 *
      ∑ l ∈ range 25, eqAtF lanesPt l * output.getD l 0 + committed)

end StartB

/-! ## The 8-slot-bit middle-state opening (`25 ≤ o < 100`, `S = 4`) -/

/-- Closed-form middle-state weight at slot point `ϱ`:
`Σ_{m < 3} eq(rseg, m) · Σ_{l < 25} eq(ϱ, 25*(m+1) + l) · eq(rlane, l)`. -/
def midWtB (rseg rlane ϱ : List E2) : E2 :=
  ∑ m ∈ range 3, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * eqAtF rlane l

/-- Slice-0 weight of slot `o < 256` for the 3 committed middle states (`25 ≤ o < 100`). -/
def wmFB (rseg rlane : List E2) (o : ℕ) : E2 :=
  if 25 ≤ o ∧ o < 25 * 4 then eqAtF rseg (o / 25 - 1) * eqAtF rlane (o % 25) else 0

/-- Middle-state weights extended over the 8 slot bits. -/
def WmFB (rseg rlane pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 8), eqAtF pt o * wmFB rseg rlane o

/-- The 8-round middle-state opening sumcheck family. -/
def FmFB (h : ℕ) (col : ℕ → K) (inst rseg rlane acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ WmFB rseg rlane pt * QmFB h col inst pt) 8 acc

theorem FmFB_plain {β : Type} (h : ℕ) (col : β → ℕ → K) (inst rseg rlane : List E2) :
    PlainFamilyF (fun q acc ↦ FmFB h (col q) inst rseg rlane acc) 2 8 :=
  cube_plainFamilyF (fun q pt ↦ WmFB rseg rlane pt * QmFB h (col q) inst pt) 8
    fun _ pre post ↦ polyLEF_mle_mul _ _ _ _ pre post

theorem FmFB_nil (h : ℕ) (col : ℕ → K) (inst rseg rlane : List E2) :
    FmFB h col inst rseg rlane [] =
      ∑ m ∈ range 3, eqAtF rseg m * ∑ l ∈ range 25, eqAtF rlane l *
        stepMleK h inst (fun x ↦ col (x + 2 ^ h * (25 * (m + 1) + l))) := by
  rw [FmFB, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 8), WmFB rseg rlane (bitsF u 8) * QmFB h col inst (bitsF u 8) =
      (if 25 ≤ u ∧ u < 25 * 4 then eqAtF rseg (u / 25 - 1) * eqAtF rlane (u % 25) *
        stepMleK h inst (fun x ↦ col (x + 2 ^ h * u)) else 0) := by
    intro u hu
    have hu' := Finset.mem_range.1 hu
    rw [WmFB, QmFB, sum_eqAtF_bitsF hu', sum_eqAtF_bitsF hu', wmFB]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hu, sum_midSlotsS 4 (by norm_num)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [show (25 * (m + 1) + l) / 25 - 1 = m by omega, show (25 * (m + 1) + l) % 25 = l by omega]
  ring

theorem WmFB_eq (rseg rlane pt : List E2) : WmFB rseg rlane pt = midWtB rseg rlane pt := by
  rw [WmFB, midWtB]
  have h : ∀ o, eqAtF pt o * wmFB rseg rlane o =
      if 25 ≤ o ∧ o < 25 * 4 then eqAtF rseg (o / 25 - 1) * (eqAtF pt o * eqAtF rlane (o % 25)) else 0 := by
    intro o; rw [wmFB]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun o _ ↦ h o, sum_midSlotsS 4 (by norm_num)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [show (25 * (m + 1) + l) / 25 - 1 = m by omega, show (25 * (m + 1) + l) % 25 = l by omega]

/-! ## The unpacked multi-segment head program and doom-calculus spec -/

/-- Unpacked multi-segment (`D = 6, S = 4`) reduction head: `G(4) D(6)` -> `(rseg, rlane)`, `c_st`,
6 unpacked layers, 8 slot rounds, `c_out`, check with `midWtB`. -/
def kHead6Multi (h : ℕ) (inst output : List E2) : VerifierProgram HeadOut :=
  gPoint gSegB 6 >>= fun sl ↦
  e2Read >>= fun cst ↦
  layers6Multi h (List.range 6)
    (firstClaimB inst (sl.take 2) (sl.drop 2) output cst) >>= fun claim ↦
  sumcheckE2 gC2 cst 3 (List.replicate 8 none) >>= fun om ↦
  e2Read >>= fun cout ↦
  VerifierProgram.require (midWtB (sl.take 2) (sl.drop 2) om.1 * cout = om.2) >>= fun _ ↦
  pure ⟨sl, cst, claim, om.1, cout⟩

def kHead6MultiFlat (h : ℕ) (inst output : List E2) : VerifierProgram HeadOut :=
  gPoint gSegB 6 >>= fun sl ↦
  VerifierProgram.readScalar >>= fun c ↦
  layers6Multi h (List.range' 0 (5 + 1))
    (firstClaimB inst (sl.take 2) (sl.drop 2) output (e2OfE c)) >>= fun claim ↦
  sumcheckE2 gC2 (e2OfE c) 3 (List.replicate 8 none) >>= fun om ↦
  e2Read >>= fun cout ↦
  VerifierProgram.require (midWtB (sl.take 2) (sl.drop 2) om.1 * cout = om.2) >>= fun _ ↦
  pure ⟨sl, e2OfE c, claim, om.1, cout⟩

theorem kHead6Multi_flat (h : ℕ) (inst output : List E2) :
    kHead6Multi h inst output = kHead6MultiFlat h inst output := by
  have heq : List.range 6 = List.range' 0 (5 + 1) := by rw [List.range_eq_range']
  simp only [kHead6Multi, kHead6MultiFlat, heq]
  rfl

variable {β : Type} {C : List Ev → Set β} [Finite β]

abbrev HeadPostB (h : ℕ) (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (R : β → Prop)
    (inst : List E2) (out : HeadOut) (hist : List Ev) : Prop :=
  out.sl.length = 7 ∧ ClaimShapeG h 2 out.claim ∧ out.ϱm.length = 8 ∧
    Doomed C (fun q ↦ ClaimTrueG (statesOfB (I q) 6) h 2 out.claim ∧
      stepMleK (h + 8) (inst ++ out.ϱm) (col q) = out.cout ∧ R q) hist

open Classical in
/-- Unpacked multi-segment head spec (`kHead6Multi`). -/
noncomputable def headSpecMulti (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K) (h : ℕ)
    (hI : ∀ q m, m < 3 → ∀ x, ∀ l < 25,
      laneWord (I q (m + 1) x) l = col q (x + 2 ^ h * (25 * (m + 1) + l)))
    {inst output : List E2} (hi : inst.length = h) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (kHead6Multi h inst output)
      (Doomed C (fun q ↦ outClaimsTrueMidB h (I q) inst output ∧
        midAgreeB h (I q) inst ∧ R q))
      (HeadPostB (C := C) h I col R inst) εS 0 T :=
  Spec.congr (kHead6Multi_flat h inst output).symm <|
  let δ : β → ℕ → E2 := fun q ↦ startDeltaB h (I q) inst output
  ((gPointSpec (T := 0) hst hcard (g := gSegB) (by norm_num) 6 (ZeroAliveF δ R 7) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ R 7 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦ by
      obtain ⟨h1, h2⟩ := claims_of_zeroOnB h (I q) inst output hz
      exact ⟨h1, h2, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun sl ↦
  if hsl : sl.length = 7 then
    have hs : (sl.take 2).length = 2 := by simp [hsl]
    have hl : (sl.drop 2).length = 5 := by simp [hsl]
    ((doomRead (T := 0) hst (fun q ↦ ZeroAliveF δ R 7 sl q) zero_le).mono (fun _ hd ↦ hd.2)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun c ↦
    ((layersSpecMulti (T := 0) hst hcard
        (fun q ↦ OpenTrueB h (I q) inst (sl.take 2) (sl.drop 2) (e2OfE c) ∧ R q)
        I h errG_c2' 5 0 rfl _ (firstClaimB_shape (e2OfE c) hi hs)).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hct, hop, hR⟩ ↦
        ⟨hsl.le, by
          have := zeroOn_of_firstB h (I q) hi hs hl ho _ hop hct
          rwa [List.take_append_drop] at this, hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun claim ↦
    if hc : ClaimShapeG h 2 claim then
      let R' : β → Prop := fun q ↦ ClaimTrueG (statesOfB (I q) 6) h 2 claim ∧ R q
      ((sumcheckGSpec (T := 0) hst hcard R' (FmFB_plain h col inst (sl.take 2) (sl.drop 2))
          (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 8 [] (e2OfE c)
          (by simp)).mono
        (fun _ (hd : ClaimShapeG h 2 claim ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hct, hR⟩ ↦
          ⟨hct, by
            have hsum : ∀ m ∈ range 3, ∑ l ∈ range 25, eqAtF (sl.drop 2) l *
                stepMleK h inst (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                ∑ l ∈ range 25, eqAtF (sl.drop 2) l *
                stepMleK h inst (fun x ↦ laneWord (I q (m + 1) x) l) :=
              fun m hm ↦ Finset.sum_congr rfl fun l hl' ↦ by
                rw [show (fun x ↦ col q (x + 2 ^ h * (25 * (m + 1) + l))) =
                  (fun x ↦ laneWord (I q (m + 1) x) l) from
                    funext fun x ↦ (hI q m (Finset.mem_range.1 hm) x l (Finset.mem_range.1 hl')).symm]
            rw [OpenTrueB, hv, FmFB_nil]
            exact Finset.sum_congr rfl fun m hm ↦ congrArg (HMul.hMul _) (hsum m hm), hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun om ↦
      if hom : om.1.length = 8 then
        ((e2ReadSpec (T := T) hst _ hT).mono (fun _ hd ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl
          le_rfl).bind' fun cout ↦
        (Spec.require
          (Pre := Doomed C (fun q ↦ om.2 = FmFB h (col q) inst (sl.take 2) (sl.drop 2)
            ([] ++ om.1) ∧ R' q))
          (Post := fun _ hh ↦ Doomed C (fun q ↦ ClaimTrueG (statesOfB (I q) 6) h 2 claim ∧
            stepMleK (h + 8) (inst ++ om.1) (col q) = cout ∧ R q) hh)
          fun _ hd hcheck ↦ Doomed.mono hd fun q ⟨hct, hcol, hR⟩ ↦ ⟨by
            rw [List.nil_append, FmFB, cubeSumF_full _ hom, ← hcheck, WmFB_eq,
              QmFB_full _ hi hom, hcol], hct, hR⟩).bind' fun _ ↦
        (Spec.ret (Post := HeadPostB (C := C) h I col R inst)
          (⟨sl, e2OfE c, claim, om.1, cout⟩ : HeadOut)).mono
          (fun _ hd ↦ ⟨hsl, hc, hom, hd⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hd ↦ hom hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hsl hd.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

/-! ## The unpacked multi-segment sponge programs -/

/-- Closed-form sponge input-end weight of slice `z` at slot point `ϱs` (slots `25*m + l`, `m < 4`). -/
def spWtB {F : Type} [Field F] (rseg w ϱs : List F) (z : ℕ) : F :=
  ∑ m ∈ range 4, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱs (25 * m + l) * w.getD (64 * l + z) 0

/-- Unpacked multi-segment sponge input end (`8` plain slot rounds, 64 slices). -/
def spongeEnd6Multi (h : ℕ) (claim : KClaim E2) : VerifierProgram EndOut :=
  sumcheckE2 gC2 claim.value 3 (List.replicate 8 none) >>= fun lv ↦
  e2Reads 64 >>= fun s ↦
  VerifierProgram.require (∑ z ∈ range 64,
    spWtB (claim.point.drop h) claim.weights lv.1 z * s.getD z 0 = lv.2) >>= fun _ ↦
  pure ⟨lv.1, claim.point.take h ++ lv.1, s⟩

/-- Unpacked multi-segment sponge core (`D = 6, S = 4`, `packBits = 0`). -/
def spongeCore6Multi (h : ℕ) (inst output : List E2) : VerifierProgram (HeadOut × EndOut) :=
  kHead6Multi h inst output >>= fun hd ↦ spongeEnd6Multi h hd.claim >>= fun en ↦ pure (hd, en)

/-- Unpacked multi-segment sponge caller (`h` instance coords, 25 scalars, `D = 6, S = 4` core). -/
def spCaller6Multi (h : ℕ) : VerifierProgram SpOut :=
  e2Samples gC1 h >>= fun r ↦
  e2Reads 25 >>= fun v ↦
  spongeCore6Multi h r v >>= fun res ↦
  pure (r, v, res)

theorem spCaller6Multi_eq (m : ℕ) :
    spCaller6Multi (m + 1) = (e2Samples gC1 (m + 1) >>= fun r ↦ e2Reads (24 + 1) >>= fun v ↦
      spongeCore6Multi (m + 1) r v >>= fun res ↦ pure (r, v, res)) := rfl

end Lvm6.KB
