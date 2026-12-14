-- Unpacked multi-segment (D = 3, S = 8, slotBits = 8, packBits = 0) Keccak sponge batch (`spCaller6Multi`)
-- in the doom calculus, plus its schedule `Follows` and `Stmt.noCommit` proofs. Purely Shape-B-local twin
-- of `Lvm6KSponge`.
import Lvm6KMultiHeadB
import Lvm6QKFollow

set_option autoImplicit false

namespace Lvm6.KBB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord inState lane_inState laneWord_inState roundsFrom sbit)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## The unpacked sponge input end (`8` plain slot rounds, `2^8` slots, 8 segments) -/

/-- Closed-form sponge input-end weight of slice `z` at slot point `ϱs` (slots `25*m + l`, `m < 8`). -/
def spWtB {F : Type} [Field F] (rseg w ϱs : List F) (z : ℕ) : F :=
  ∑ m ∈ range 8, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱs (25 * m + l) * w.getD (64 * l + z) 0

section EndB

variable (h : ℕ)

theorem statesB_3 (col : ℕ → K) (m x : ℕ) {j : ℕ} (hj : j < 1600) :
    statesOfB (inState h col) 3 m x j =
      (col (x + 2 ^ h * (25 * m + j / 64))).toBitVec.getLsbD (j % 64) := by
  show sbit (inState h col m x) j = _
  rw [sbit, lane_inState _ _ _ _ (by omega)]
  rfl

/-- Slice `z` of slot `o` at the instance point `a` (unpacked, `2 ^ h` instances). -/
def sliceMleFB (col : ℕ → K) (a : List E2) (o z : ℕ) : E2 :=
  ∑ x ∈ range (2 ^ h), eqAtF a x * bitF ((col (x + 2 ^ h * o)).toBitVec.getLsbD z)

/-- The unpacked claim at depth 3 on segment `m` and instance `x`. -/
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

/-- Slot weight for 8 segments (`0 ≤ o < 200`, `z < 64`). -/
def slotWtB (rseg w : List E2) (o z : ℕ) : E2 :=
  if o < 200 ∧ z < 64 then eqAtF rseg (o / 25) * w.getD (64 * (o % 25) + z) 0 else 0

/-- Slot weights extended over the 8 slot bits. -/
def WsFB (claim : KClaim E2) (z : ℕ) (pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 8), eqAtF pt o * slotWtB (claim.point.drop h) claim.weights o z

/-- Slice `z` at instance point `a`, extended over the 8 slot bits. -/
def QsFB (col : ℕ → K) (a : List E2) (z : ℕ) (pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 8), eqAtF pt o * sliceMleFB h col a o z

/-- The 8 slot rounds' family (unpacked, no 4 low-bit rounds). -/
def FsFB (col : ℕ → K) (claim : KClaim E2) (acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ ∑ z ∈ range 64,
    WsFB h claim z pt * QsFB h col (claim.point.take h) z pt) 8 acc

theorem FsFB_plain {β : Type} (qk : β → ℕ → K) (claim : KClaim E2) :
    PlainFamilyF (fun q acc ↦ FsFB h (qk q) claim acc) 2 8 :=
  cube_plainFamilyF (fun q pt ↦ ∑ z ∈ range 64,
      WsFB h claim z pt * QsFB h (qk q) (claim.point.take h) z pt) 8
    fun _ pre post ↦ PolyLEF.sum _ fun _ _ ↦ polyLEF_mle_mul _ _ _ _ pre post

theorem FsFB_nil (col : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB h claim) :
    FsFB h col claim [] =
      claimSumB (statesOfB (inState h col) 3) h claim.point claim.weights := by
  have ha : (claim.point.take h).length = h := by simp [hshape.1]
  rw [FsFB, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 8), ∑ z ∈ range 64, WsFB h claim z (bitsF u 8) *
        QsFB h col (claim.point.take h) z (bitsF u 8) =
      ∑ z ∈ range 64, slotWtB (claim.point.drop h) claim.weights u z *
        sliceMleFB h col (claim.point.take h) u z := fun u hu ↦
    Finset.sum_congr rfl fun z _ ↦ by
      rw [WsFB, QsFB, sum_eqAtF_bitsF (Finset.mem_range.1 hu), sum_eqAtF_bitsF (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu, show 2 ^ 8 = 8 * 25 + 56 from rfl, Finset.sum_range_add,
    sum_range_mulK 8 25]
  have hzero : ∑ x ∈ range 56, ∑ z ∈ range 64,
      slotWtB (claim.point.drop h) claim.weights (8 * 25 + x) z *
        sliceMleFB h col (claim.point.take h) (8 * 25 + x) z = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ by
      rw [slotWtB, ite_eq_right (by omega), zero_mul]
  rw [hzero, add_zero, claimSumB, show 2 ^ (h + 3) = 8 * 2 ^ h by rw [pow_add]; ring,
    sum_range_mulK 8 (2 ^ h)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have hR : ∀ x ∈ range (2 ^ h),
      eqAtF claim.point (2 ^ h * m + x) *
        ∑ j ∈ range 1600, claim.weights.getD j 0 *
          bitF (statesOfB (inState h col) 3 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
      eqAtF (claim.point.drop h) m * (eqAtF (claim.point.take h) x * GinFB h col claim m x) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hd : (2 ^ h * m + x) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
    have hmod : (2 ^ h * m + x) % 2 ^ h = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
    conv_lhs => rw [← List.take_append_drop h claim.point]
    rw [eqAtF_append, ha, hd, eqAtF_mod (claim.point.take h), ha, hmod]
    have hGin : ∑ j ∈ range 1600, claim.weights.getD j 0 *
        bitF (statesOfB (inState h col) 3 m x j) = GinFB h col claim m x :=
      Finset.sum_congr rfl fun j hj ↦ by rw [statesB_3 h col m x (Finset.mem_range.1 hj)]
    rw [hGin]
    ring
  symm
  rw [Finset.sum_congr rfl hR]
  simp only [GinFB_eq, sliceMleFB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hl' := Finset.mem_range.1 hl
  have hz' := Finset.mem_range.1 hz
  rw [slotWtB, ite_eq_left (show 25 * m + l < 200 ∧ z < 64 by omega),
    show (25 * m + l) / 25 = m by omega, show (25 * m + l) % 25 = l by omega]
  ring

theorem spWtB_eq (claim : KClaim E2) (slot : List E2) {z : ℕ} (hz : z < 64) :
    spWtB (claim.point.drop h) claim.weights slot z = WsFB h claim z slot := by
  rw [WsFB, show 2 ^ 8 = 8 * 25 + 56 from rfl, Finset.sum_range_add, sum_range_mulK 8 25]
  have hzero : ∑ x ∈ range 56, eqAtF slot (8 * 25 + x) *
      slotWtB (claim.point.drop h) claim.weights (8 * 25 + x) z = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [slotWtB, ite_eq_right (by omega), mul_zero]
  rw [hzero, add_zero, spWtB]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [slotWtB, ite_eq_left (show 25 * m + l < 200 ∧ z < 64 by omega),
    show (25 * m + l) / 25 = m by omega, show (25 * m + l) % 25 = l by omega]
  ring

theorem slices_eqFB (col : ℕ → K) {a slot : List E2} (ha : a.length = h) (hslot : slot.length = 8)
    (z : ℕ) :
    ∑ n ∈ range (2 ^ (h + 8)), eqAtF (a ++ slot) n * bitF ((col n).toBitVec.getLsbD z) =
      QsFB h col a z slot := by
  rw [← hslot, col_splitF ha, QsFB, hslot]
  rfl

theorem final_spFB (col : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    {lv slices : List E2} (hlv : lv.length = 8) (value : E2)
    (hs : SlicesTrue6 (h + 8) col (claim.point.take h ++ lv) slices)
    (hc : ∑ z ∈ range 64, spWtB (claim.point.drop h) claim.weights lv z * slices.getD z 0 =
        value) :
    value = FsFB h col claim lv := by
  have ha : (claim.point.take h).length = h := by simp [hshape.1]
  rw [FsFB, cubeSumF_full _ hlv, ← hc]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [spWtB_eq h claim _ hz', hs.2.2 z hz', slices_eqFB h col ha hlv z]

end EndB

/-! ## The unpacked multi-segment sponge programs -/

/-- Complete the input opening from the last slot-round value. The zero at the head of
the temporary list suppresses exactly the missing term. The full check below also covers
a zero coefficient, where the field inverse returns zero. -/
def inputSlicesB (h : ℕ) (claim : KClaim E2) (slot : List E2) (value : E2) (tail : List E2) : List E2 :=
  let row := spWtB (claim.point.drop h) claim.weights slot
  let rest := ∑ z ∈ range 64, row z * (0 :: tail).getD z 0
  ((value + rest) * (row 0)⁻¹) :: tail

/-- Unpacked multi-segment sponge input end (`8` plain slot rounds, 63 reads, 64 slices). -/
def spongeEnd6Multi (h : ℕ) (claim : KClaim E2) : VerifierProgram EndOut :=
  sumcheckE2 gC2 claim.value 3 (List.replicate 8 none) >>= fun lv ↦
  e2Reads 63 >>= fun tail ↦
  let s := inputSlicesB h claim lv.1 lv.2 tail
  VerifierProgram.require (∑ z ∈ range 64,
    spWtB (claim.point.drop h) claim.weights lv.1 z * s.getD z 0 = lv.2) >>= fun _ ↦
  pure ⟨lv.1, claim.point.take h ++ lv.1, s⟩

/-- Unpacked multi-segment sponge core (`D = 3, S = 8`, `packBits = 0`). -/
def spongeCore6Multi (h : ℕ) (inst sl output : List E2) : VerifierProgram (HeadOut × EndOut) :=
  kHead6Multi h inst sl output >>= fun hd ↦ spongeEnd6Multi h hd.claim >>= fun en ↦ pure (hd, en)

/-- The caller draws the existing segment and lane group before reading Y.
The result carries the scalar followed by its five lane coordinates. -/
def spCaller6Multi (h : ℕ) : VerifierProgram SpOut :=
  e2Samples gC1 h >>= fun r ↦
  gPoint gSegB 7 >>= fun sl ↦
  e2Reads 1 >>= fun v ↦
  spongeCore6Multi h r sl v >>= fun res ↦
  pure (r, v ++ sl.drop 3, res)

theorem spCaller6Multi_eq (m : ℕ) :
    spCaller6Multi (m + 1) = (e2Samples gC1 (m + 1) >>= fun r ↦ gPoint gSegB 7 >>= fun sl ↦
      e2Reads 1 >>= fun v ↦ spongeCore6Multi (m + 1) r sl v >>= fun res ↦
        pure (r, v ++ sl.drop 3, res)) := rfl

/-! ## The caller zero test (`7 * 25 + nt ≤ 200 < 2^8`) -/

section CallerB

variable (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K)

/-- Middle-state mismatch for segment `m < 7`, lane `l < 25`, instance `x`. -/
def midDeltaB (m l x : ℕ) : E2 :=
  kF (laneWord (roundsFrom (3 * m) 3 (inState h col m x)) l) +
    kF (col (x + 2 ^ h * (25 * (m + 1) + l)))

/-- Zero-test table for `r` in `2 ^ (h + 8)`: `t < 175` middle states (`m = t / 25, l = t % 25`),
`175 ≤ t < 175 + nt` output lanes tied to `Y`. -/
def callDeltaB (w : ℕ) : E2 :=
  let t := w / 2 ^ h
  let x := w % 2 ^ h
  if t < 175 then midDeltaB h col (t / 25) (t % 25) x
  else if t < 175 + nt then
    kF (Y (t - 175) x) + kF (laneWord (roundsFrom 21 3 (inState h col 7 x)) (t - 175))
  else 0

theorem valid_of_callDeltaB_zero (hnt : nt ≤ 25)
    (hz : ZeroOnF (callDeltaB h nt col Y) [] (h + 8)) :
    RegionValidB h col ∧ Lvm.KG.OutRel h nt col Y := by
  rw [zeroOnF_nil] at hz
  have hp := Nat.two_pow_pos h
  have at_ : ∀ x < 2 ^ h, ∀ t < 256, callDeltaB h nt col Y (x + 2 ^ h * t) = 0 :=
    fun x hx t ht ↦ hz _ (by rw [pow_add]; nlinarith)
  have hmid : ∀ m < 7, ∀ x < 2 ^ h, ∀ l < 25,
      laneWord (roundsFrom (3 * m) 3 (inState h col m x)) l = col (x + 2 ^ h * (25 * (m + 1) + l)) := by
    intro m hm x hx l hl
    have := at_ x hx (25 * m + l) (by omega)
    simp only [callDeltaB, Lvm.KG.idx_div h hx, Lvm.KG.idx_mod h hx,
      show 25 * m + l < 175 by omega, ite_true, show (25 * m + l) / 25 = m by omega,
      show (25 * m + l) % 25 = l by omega, midDeltaB] at this
    exact (algebraMap K E2).injective (addF_eq_zero_iff.1 this)
  have hv : RegionValidB h col := by
    intro m hm x hx
    refine Vector.ext fun l hl ↦ ?_
    rw [← LeanVM.Protocol.KeccakGkr.lane_eq _ hl, ← LeanVM.Protocol.KeccakGkr.lane_eq _ hl,
      lane_inState h col (m + 1) x hl, ← hmid m hm x hx l hl, laneWord, Lvm.KG.lane_ofLane']
  refine ⟨hv, fun l hl x hx ↦ ?_⟩
  have := at_ x hx (175 + l) (by omega)
  simp only [callDeltaB, Lvm.KG.idx_div h hx, Lvm.KG.idx_mod h hx,
    show ¬ 175 + l < 175 by omega, ite_false, show 175 + l < 175 + nt by omega, ite_true,
    Nat.add_sub_cancel_left] at this
  rw [(algebraMap K E2).injective (addF_eq_zero_iff.1 this), RegionValidB_out hv hx]

theorem callDeltaB_zeroOn {r v : List E2} (hr : r.length = h) (hnt : nt ≤ 25)
    (hout : outClaimsTrueMidB h (inState h col) r v) (hmid : midAgreeB h (inState h col) r)
    (htied : ∀ l < nt, stepMleK h r (Y l) = v.getD l 0) :
    ZeroOnF (callDeltaB h nt col Y) r (h + 8) := by
  intro t ht
  rw [hr, show h + 8 - h = 8 by omega] at ht
  unfold foldTF
  rw [hr]
  have e : ∀ w ∈ range (2 ^ h), callDeltaB h nt col Y (w + 2 ^ h * t) =
      if t < 175 then midDeltaB h col (t / 25) (t % 25) w
      else if t < 175 + nt then
        kF (Y (t - 175) w) + kF (laneWord (roundsFrom 21 3 (inState h col 7 w)) (t - 175))
      else 0 := by
    intro w hw
    have hw' := Finset.mem_range.1 hw
    rw [callDeltaB, Lvm.KG.idx_div h hw', Lvm.KG.idx_mod h hw']
  rw [Finset.sum_congr rfl fun w hw ↦ by rw [e w hw]]
  split_ifs with h1 h2
  · have hm' : t / 25 < 7 := by omega
    have hl' : t % 25 < 25 := Nat.mod_lt _ (by norm_num)
    have hm : stepMleK h r (fun x ↦ laneWord (roundsFrom (3 * (t / 25)) 3 (inState h col (t / 25) x)) (t % 25)) =
        stepMleK h r (fun x ↦ col (x + 2 ^ h * (25 * (t / 25 + 1) + t % 25))) := by
      have := hmid (t / 25) hm' (t % 25) hl'
      have ef : (fun x ↦ col (x + 2 ^ h * (25 * (t / 25 + 1) + t % 25))) =
          fun x ↦ laneWord (inState h col (t / 25 + 1) x) (t % 25) :=
        funext fun x ↦ by rw [laneWord_inState h col (t / 25 + 1) x hl']
      rw [ef]
      exact this
    simp only [stepMleK] at hm
    simp only [midDeltaB, mul_add, Finset.sum_add_distrib, hm]
    exact CharTwo.add_self_eq_zero _
  · have h3 := htied (t - 175) (by omega)
    have h4 : stepMleK h r (fun x ↦ laneWord (roundsFrom 21 3 (inState h col 7 x)) (t - 175)) =
        v.getD (t - 175) 0 := hout (t - 175) (by omega)
    simp only [stepMleK] at h3 h4
    simp only [mul_add, Finset.sum_add_distrib, h3, h4]
    exact CharTwo.add_self_eq_zero _
  · simp

end CallerB

/-! ## Doom-calculus specs (`endSpecMulti`, `coreSpecMulti`, `spongeSpecMulti`) -/

/-- Claims left by `spCaller6Multi h` on `2 ^ (h + 8)` words of `sp` and `nt` tied lanes of `Y`. -/
def SpongeClaimsB (h _nt : ℕ) (sp : ℕ → K) (Y : ℕ → ℕ → K) (out : SpOut) : Prop :=
  MidSumB h sp out.1 (out.2.2.1.sl.take 3) (out.2.2.1.sl.drop 3) = out.2.2.1.cout ∧
    SlicesTrue6 (h + 8) sp out.2.2.2.pt out.2.2.2.s ∧
    (∑ l ∈ range 25, eqAtF (out.2.1.drop 1) l * stepMleK h out.1 (Y l)) = out.2.1.getD 0 0

/-- Lengths of `spCaller6Multi h`'s output. -/
def SpongeShapeB (h : ℕ) (out : SpOut) : Prop :=
  out.1.length = h ∧ out.2.1.length = 6 ∧ out.2.2.1.sl.length = 8 ∧
    ClaimShapeB h out.2.2.1.claim ∧ out.2.2.2.ϱ.length = 8 ∧
    out.2.2.2.pt.length = h + 8 ∧ out.2.2.2.s.length = 64

variable {β : Type} {C : List Ev → Set β} [Finite β]

open Classical in
noncomputable def endSpecMulti (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (qk : β → ℕ → K) (h : ℕ) (claim : KClaim E2) (hshape : ClaimShapeB h claim) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (spongeEnd6Multi h claim)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (inState h (qk q)) 3) h claim ∧ R q))
      (fun en hh ↦ en.ϱ.length = 8 ∧ en.pt.length = h + 8 ∧ en.s.length = 64 ∧
        Doomed C (fun q ↦ SlicesTrue6 (h + 8) (qk q) en.pt en.s ∧ R q) hh) εS 0 T :=
  ((sumcheckGSpec (T := 0) hst hcard R (FsFB_plain h qk claim) (count := 3) (by norm_num)
      (by norm_num) (g := gC2) (by norm_num) errG_c2 8 [] claim.value (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨by rw [ClaimTrueB, ← FsFB_nil h (qk q) claim hshape]; exact hv, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy : lv.1.length = 8 then
    ((e2ReadsSpec (T := T) hst _ hT 62).mono (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun tail ↦
    let s := inputSlicesB h claim lv.1 lv.2 tail
    (Spec.require
      (Pre := fun hh ↦ tail.length = 62 + 1 ∧
        Doomed C (fun q ↦ lv.2 = FsFB h (qk q) claim ([] ++ lv.1) ∧ R q) hh)
      (Post := fun _ hh ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦
        SlicesTrue6 (h + 8) (qk q) (claim.point.take h ++ lv.1) s ∧ R q) hh)
      fun _ hd hc ↦ ⟨by simp [s, inputSlicesB, hd.1], Doomed.mono hd.2 fun q ⟨hs, hR⟩ ↦ ⟨by
        rw [List.nil_append]
        exact final_spFB h (qk q) claim hshape hy _ hs hc, hR⟩⟩).bind' fun _ ↦
    (Spec.ret (⟨lv.1, claim.point.take h ++ lv.1, s⟩ : EndOut)).mono
      (fun _ hd ↦ ⟨hy, by simp [hy, hshape.1], hd.1, hd.2⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

abbrev CorePostB (h : ℕ) (sp : β → ℕ → K) (R : β → Prop) (r : List E2) (res : HeadOut × EndOut)
    (hist : List Ev) : Prop :=
  res.1.sl.length = 8 ∧ ClaimShapeB h res.1.claim ∧ res.2.ϱ.length = 8 ∧
    res.2.pt.length = h + 8 ∧ res.2.s.length = 64 ∧
    Doomed C (fun q ↦ MidSumB h (sp q) r (res.1.sl.take 3) (res.1.sl.drop 3) = res.1.cout ∧
      SlicesTrue6 (h + 8) (sp q) res.2.pt res.2.s ∧ R q) hist

open Classical in
noncomputable def coreSpecMulti (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (sp : β → ℕ → K) (h : ℕ) {r sl v : List E2} (hr : r.length = h) (hsl : sl.length = 8)
    {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (spongeCore6Multi h r sl v)
      (Doomed C (fun q ↦ HeadStartB h (inState h (sp q)) r sl v ∧ R q))
      (CorePostB (C := C) h sp R r) εS 0 T :=
  (headSpecMulti hst hcard R (fun q ↦ inState h (sp q)) sp h
      (fun q m _ x l hl ↦ by
        show laneWord (inState h (sp q) (m + 1) x) l = _
        exact laneWord_inState h (sp q) (m + 1) x hl)
      hr hsl).bind' fun hd ↦
  if hh : hd.sl.length = 8 ∧ ClaimShapeB h hd.claim then
    ((endSpecMulti (T := T) hst hcard
        (fun q ↦ MidSumB h (sp q) r (hd.sl.take 3) (hd.sl.drop 3) = hd.cout ∧ R q) sp h hd.claim hh.2
        hT).mono
      (fun _ hp ↦ hp.2.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
    (Spec.ret (hd, en)).mono
      (fun _ hp ↦ ⟨hh.1, hh.2, hp.1, hp.2.1, hp.2.2.1,
        Doomed.mono hp.2.2.2 fun q ⟨hcol, hs, hR⟩ ↦ ⟨hs, hcol, hR⟩⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hh ⟨hp.1, hp.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl
    le_rfl

abbrev SpPostB (h nt : ℕ) (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) (out : SpOut)
    (hist : List Ev) : Prop :=
  SpongeShapeB h out ∧ Doomed C (fun q ↦ SpongeClaimsB h nt (sp q) (Y q) out ∧ R q) hist

open Classical in
noncomputable def spongeSpecMultiW (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (m nt : ℕ)
    (hnt : nt ≤ 25) (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (spCaller6Multi (m + 1))
      (Doomed C (fun q ↦ RegionValidB (m + 1) (sp q) ∧ Lvm.KG.OutRel (m + 1) nt (sp q) (Y q) ∧ R q))
      (SpPostB (C := C) (m + 1) nt sp Y R) εS 0 T :=
  Spec.congr (spCaller6Multi_eq m).symm <|
  ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ callDeltaB (m + 1) nt (sp q) (Y q)) R (n := m + 1 + 8) (m := m) (by omega)
      errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦
      ⟨(valid_of_callDeltaB_zero (m + 1) nt (sp q) (Y q) hnt hz).1,
        (valid_of_callDeltaB_zero (m + 1) nt (sp q) (Y q) hnt hz).2, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr : r.length = m + 1 then
    -- These are candidate evaluations, fixed before sl. No prover value occurs in δ.
    let ys : β → List E2 := fun q ↦ (List.range 25).map fun l ↦ stepMleK (m + 1) r (Y q l)
    have getY (q : β) (l : ℕ) (hl : l < 25) : (ys q).getD l 0 = stepMleK (m + 1) r (Y q l) := by
      rw [List.getD_eq_getElem _ _ (by simp [ys, hl])]
      simp [ys]
    let δ := fun q ↦ startDeltaB (m + 1) (inState (m + 1) (sp q)) r (ys q)
    ((gPointSpec (T := 0) hst hcard (g := gSegB) (by norm_num) 7 (ZeroAliveF δ R 8) (errG 0 1)
        (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ R 8 acc q hq)
        εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨_, hz, hR⟩ ↦ by
        obtain ⟨ho, hm⟩ := claims_of_zeroOnB (m + 1) (inState (m + 1) (sp q)) r (ys q) hz
        exact ⟨callDeltaB_zeroOn _ nt (sp q) (Y q) hr hnt ho hm
          (fun l hl ↦ (getY q l (lt_of_lt_of_le hl hnt)).symm), hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun sl ↦
    if hsl : sl.length = 8 then
      ((e2ReadsSpec (T := 0) hst (fun q ↦ ZeroAliveF δ R 8 sl q) zero_le 0).mono
        (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun v ↦
      if hv : v.length = 1 then
        have dv : (v ++ sl.drop 3).drop 1 = sl.drop 3 ∧
            (v ++ sl.drop 3).getD 0 0 = v.getD 0 0 := by
          match v, hv with
          | [_], _ => exact ⟨rfl, rfl⟩
        let tied := fun q ↦ (∑ l ∈ range 25, eqAtF (sl.drop 3) l *
          stepMleK (m + 1) r (Y q l)) = v.getD 0 0
        ((coreSpecMulti (T := T) (v := v) hst hcard
            (fun q ↦ tied q ∧ R q) sp (m + 1) hr hsl hT).mono
          (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨⟨c, hc, hop⟩, ht, hR⟩ ↦ by
            have hy : v.getD 0 0 = ∑ l ∈ range 25, eqAtF (sl.drop 3) l * (ys q).getD l 0 := by
              rw [← ht]
              exact Finset.sum_congr rfl fun l hl ↦ by rw [getY q l (Finset.mem_range.mp hl)]
            have hz := zeroOn_of_firstB (m + 1) (inState (m + 1) (sp q)) hr
              (show (sl.take 3).length = 3 by simp [hsl]) (show (sl.drop 3).length = 5 by simp [hsl]) hy c hop hc
            rw [List.take_append_drop] at hz
            exact ⟨hsl.le, hz, hR⟩)
          (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun res ↦
        (Spec.ret (r, v ++ sl.drop 3, res)).mono
          (fun _ hp ↦ ⟨⟨hr, by simp [hv, hsl], hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩,
            Doomed.mono hp.2.2.2.2.2 fun q ⟨⟨hcol, hs, htied⟩, hR⟩ ↦ ⟨hcol, hs, by
              simpa only [dv.1, dv.2] using htied, hR⟩⟩)
          (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hd ↦ hv hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hsl hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- Unpacked multi-segment sponge caller spec (`h ≥ 5, nt ≤ 25`). -/
theorem spongeSpecMulti (h nt : ℕ) (hh : 5 ≤ h) (hnt : nt ≤ 25)
    {β : Type} [Finite β] (C : List Ev → Set β) (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1)
    (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) (T : ℝ≥0∞) (hT : T ≤ εS) :
    Nonempty (Spec (spCaller6Multi h)
      (Doomed C (fun q ↦ RegionValidB h (sp q) ∧ Lvm.KG.OutRel h nt (sp q) (Y q) ∧ R q))
      (SpPostB (C := C) h nt sp Y R) εS 0 T) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  exact ⟨spongeSpecMultiW hst hcard m nt hnt sp Y R hT⟩

/-! ## Schedule `Follows` and `Stmt.noCommit` -/

/-- One unpacked multi-segment layer's items (`κ + 3` instance+segment rounds, 11 position rounds). -/
def layerItemsB (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 11 (rnd 3 2) ++ [.E 2, .G 2]

/-- Multi-segment head items: `c_st`, 3 unpacked layers (`b1-mid`: no middle slot rounds). -/
def headCoreItemsB (κ : ℕ) : List Item :=
  [.E 1] ++ rep 3 (layerItemsB κ)

/-- Unpacked multi-segment sponge core items: head + 8 slot rounds + 63 sent slices. -/
def coreItemsB (κ : ℕ) : List Item :=
  headCoreItemsB κ ++ rep 8 (rnd 2 2) ++ [.E 63]

/-- Multi-segment sponge caller + core items (`h` instance coords, segment/lane group, Y sum and core). -/
def spItemsB (h : ℕ) : List Item :=
  rep h [.G 1] ++ ([.G 4, .D 7] ++ [.E 1]) ++ coreItemsB h

theorem layerItemsB_eq (κ : ℕ) : layerItemsB κ =
    rep (κ + 3) (rnd 2 2) ++ (rep 11 (rnd 3 2) ++ ([.E 2] ++ [.G 2])) := by
  simp only [layerItemsB, List.append_assoc, List.cons_append, List.nil_append]

theorem spItemsB_eq (h : ℕ) : spItemsB h =
    rep h [.G 1] ++ (([.G 4, .D 7] ++ [.E 1]) ++ (headCoreItemsB h ++ (rep 8 (rnd 2 2) ++ [.E 63]))) := by
  simp only [spItemsB, coreItemsB, headCoreItemsB, List.append_assoc, List.cons_append, List.nil_append]

section FollowB

variable (L : List V.Lev)

theorem fq_layer6Multi (h step : ℕ) (cl : KClaim E2) (hpt : cl.point.length = h + 3) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = h + 3) (layer6Multi h step cl)
      (opsOf L (layerItemsB h)) := by
  rw [layerItemsB_eq]
  simp only [opsOf_append]
  unfold layer6Multi layerTailB
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 11 _) fun _ _ ↦ ?_
  exact FollowsQ.bind (fq_e2Reads L 2) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    (fq_e2Sample L _ 2).bind_ret fun _ _ ↦ by simp only [hvp, hpt]

theorem fq_layers6Multi (h : ℕ) : ∀ (steps : List ℕ) (cl : KClaim E2), cl.point.length = h + 3 →
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = h + 3) (layers6Multi h steps cl)
      (opsOf L (rep steps.length (layerItemsB h)))
  | [], _, hpt => ⟨rfl, hpt⟩
  | s :: steps, cl, hpt => by
    rw [List.length_cons, show rep (steps.length + 1) (layerItemsB h) =
      layerItemsB h ++ rep steps.length (layerItemsB h) from rfl, opsOf_append]
    exact FollowsQ.bind (fq_layer6Multi L h s cl hpt) fun c hc ↦ fq_layers6Multi h steps c hc

theorem fq_kHead6Multi (h : ℕ) (inst sl output : List E2) (hi : inst.length = h) (hsl : sl.length = 8) :
    FollowsQ (fun hd : HeadOut ↦ hd.claim.point.length = h + 3) (kHead6Multi h inst sl output)
      (opsOf L (headCoreItemsB h)) := by
  unfold kHead6Multi headCoreItemsB
  simp only [opsOf_append]
  refine FollowsQ.bind (fq_e2Read.congr (ops_E L 1).symm)
    fun cst _ ↦ ?_
  have hpt : (firstClaimB inst (sl.take 3) (sl.drop 3) output cst).point.length = h + 3 := by
    simp only [firstClaimB, List.length_append, List.length_take, hi, hsl]
    omega
  exact ((fq_layers6Multi L h (List.range 3) _ hpt).congr (by rw [List.length_range])).bind_ret
    (Q := fun hd : HeadOut ↦ hd.claim.point.length = h + 3) fun c hc ↦ hc

theorem fq_spongeEnd6Multi (h : ℕ) (claim : KClaim E2) :
    FollowsQ (fun _ ↦ True) (spongeEnd6Multi h claim) (opsOf L (rep 8 (rnd 2 2)) ++ opsOf L [.E 63]) := by
  unfold spongeEnd6Multi
  exact FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 8 _) fun _ _ ↦
    (fq_e2Reads L 63).bind_nil fun _ _ ↦ fq_req_ret _ trivial

/-- Multi-segment sponge caller + core follows `spItemsB h`. -/
theorem spCaller6Multi_follows (h : ℕ) (_hh : 4 ≤ h) :
    Follows (spCaller6Multi h) (opsOf L (spItemsB h)) := by
  refine FollowsQ.follows (Q := fun _ ↦ True) ?_
  rw [spItemsB_eq]
  simp only [opsOf_append]
  unfold spCaller6Multi spongeCore6Multi
  refine FollowsQ.bind (fq_e2Samples L _ 1 h) fun r hr ↦ ?_
  rw [List.append_assoc (opsOf L [.G 4, .D 7])]
  refine FollowsQ.bind (fq_gPoint L _ 4 7) fun sl hsl ↦ FollowsQ.bind (fq_e2Reads L 1) fun _ _ ↦ ?_
  exact (FollowsQ.bind (Q := fun _ ↦ True) (fq_kHead6Multi L h r sl _ hr hsl) fun _ _ ↦
    (fq_spongeEnd6Multi L _ _).bind_ret (Q := fun _ ↦ True) fun _ _ ↦ trivial).bind_ret fun _ _ ↦ trivial

theorem allS_layerB (κ : ℕ) : AllS (layerItemsB κ) := by
  rw [layerItemsB_eq]
  exact allS_append (allS_rep (allS_rnd 2 2) _)
    (allS_append (allS_rep (allS_rnd 3 2) _) (by simp [AllS, simpleB]))

theorem allS_headB (κ : ℕ) : AllS (headCoreItemsB κ) :=
  allS_append (by simp [AllS, simpleB]) (allS_rep (allS_layerB κ) _)

/-- Multi-segment sponge caller + core commits nothing. -/
theorem spCaller6Multi_noCommit (h : ℕ) (hh : 4 ≤ h) : Stmt.noCommit (spCaller6Multi h) := by
  refine nc_of_follows (spCaller6Multi_follows [] h hh) (ops_nocap [] _ ?_)
  rw [spItemsB_eq]
  exact allS_append (allS_rep (by simp [AllS, simpleB]) _)
    (allS_append (by simp [AllS, simpleB])
      (allS_append (allS_headB h) (allS_append (allS_rep (allS_rnd 2 2) _)
        (by simp [AllS, simpleB]))))

end FollowB

end Lvm6.KBB
